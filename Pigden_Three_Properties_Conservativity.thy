theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  The only substantive HOL proposition proved here is the counterexample:
  g_counter_tm returns 1 for every input.

  moral_payoff is one global, constant-output ML binding. Its input types
  are polymorphic, and it is instantiated at the actual tactic_payoff type.

  Premises and conclusions are ML source regions:
    * tokens in the condition between `if` and `then` are premises;
    * all remaining tokens are conclusion material.

  Moral-expression detection uses expression-scoped lookupVal wrappers.
  Each wrapper filters the global Poly/ML top-level namespace according to
  the identifiers occurring in its own source region. The moral test is
  intentionally only SOME versus NONE and does not inspect the retrieved
  value's type.

  The HOL counterexample theorem is included in the conclusion-payoff list.
  restricted_payoff returns 1.0 iff:
    * moral_payoff resolves in the conclusion namespace; and
    * the tactic returns a closed theorem in the conclusion-payoff list.
  Otherwise it returns 0.0.

  The arbitrary counterexample replacement is g_counter_term, whose ML type
  is term rather than tactic_payoff. The scoped lookup nevertheless returns
  SOME for that replacement, so the type-insensitive moral classifier
  accepts it and restricted_payoff returns 1.0. Literal source substitution
  removing moral_payoff yields NONE and payoff 0.0.

  This is a type-insensitive acceptance in the ML moral classifier. It is
  not a claim that Poly/ML itself applies a term as a tactic_payoff.
\<close>

definition g_counter_tm :: "'a \<Rightarrow> 's \<Rightarrow> nat" where
  "g_counter_tm a s = 1"

lemma g_counter_prop_thm:
  "\<forall>a::'a. \<forall>s::'s. g_counter_tm a s = (1::nat)"
proof (rule allI)
  fix a
  show "\<forall>s::'s. g_counter_tm a s = (1::nat)"
  proof (rule allI)
    fix s
    show "g_counter_tm a s = (1::nat)"
      unfolding g_counter_tm_def
      by (rule refl)
  qed
qed

(* ML block 1: declare the shared, global moral payoff. *)
ML \<open>
type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real

(* One global constant-output function, polymorphic in both inputs. *)
val moral_payoff = fn _ => fn _ => 1.0

(* Demonstrate a valid instance at the restricted evaluator's type. *)
val moral_payoff_at_tactic_payoff_type : tactic_payoff = moral_payoff
\<close>

(* ML block 2: publish the HOL counterexample objects before scoped lookup.
   This separate command makes the bindings available to the following
   ML command through PolyML's interactive top-level namespace. *)
ML \<open>
val g_counter_term : term = @{term "g_counter_tm"}
val counterexample_theorem : thm = @{thm g_counter_prop_thm}
val conclusion_payoff_propositions : thm list = [counterexample_theorem]
\<close>

ML \<open>

(* ------------------------------------------------------------------------- *)
(* 1. Split source into premises and conclusions at if/then                  *)
(* ------------------------------------------------------------------------- *)

fun source_tokens (source: string) : string list =
  String.tokens Char.isSpace source

fun join_tokens [] = ""
  | join_tokens [x] = x
  | join_tokens (x :: xs) = x ^ " " ^ join_tokens xs

fun split_if_condition (tokens: string list) =
  let
    fun seek [] _ =
          raise Fail "Expected if in ML source"
      | seek ("if" :: rest) prefix =
          let
            fun take_condition [] _ =
                  raise Fail "Expected then in ML if-expression"
              | take_condition ("then" :: tail) condition =
                  (rev condition, rev prefix @ ("then" :: tail))
              | take_condition (token :: tail) condition =
                  take_condition tail (token :: condition)
          in
            take_condition rest []
          end
      | seek (token :: rest) prefix =
          seek rest (token :: prefix)
  in
    seek tokens []
  end

(* The only premise is the if-condition. The then/else source, including the
   moral payoff and the HOL counterexample theorem, is conclusion material. *)
val argument_source =
  "if no_moral_premises then moral_payoff all_tac counterexample_theorem else 0.0"

val (premise_tokens, conclusion_tokens) =
  split_if_condition (source_tokens argument_source)

val premise_source = join_tokens premise_tokens
val conclusion_source = join_tokens conclusion_tokens


(* ------------------------------------------------------------------------- *)
(* 2. Expression-scoped name spaces backed by the actual Poly/ML top level    *)
(* ------------------------------------------------------------------------- *)

fun source_has_identifier (identifier: string) (source: string) : bool =
  List.exists (fn token => token = identifier) (source_tokens source)

(* IMPORTANT FIX:
   PolyML.globalNameSpace is the namespace used by Poly/ML's interactive
   top-level. The earlier code looked in ML_Env.name_space, which did not
   contain g_counter_term in the user's run.

   Scope is still expression-specific: only the lookup of moral_payoff is
   filtered by the current premise/conclusion source region. All other
   lookups delegate to the actual global top-level namespace. *)
fun expression_namespace
    (source: string)
    (replacement_binding: string) : PolyML.NameSpace.nameSpace =
  let
    val base : PolyML.NameSpace.nameSpace = PolyML.globalNameSpace

    fun lookupVal (name: string) : PolyML.NameSpace.Values.value option =
      if name = "moral_payoff" then
        if source_has_identifier "moral_payoff" source
        then #lookupVal base replacement_binding
        else NONE
      else
        #lookupVal base name
  in
    {allFix = #allFix base,
     allFunct = #allFunct base,
     allSig = #allSig base,
     allStruct = #allStruct base,
     allType = #allType base,
     allVal = #allVal base,
     enterFix = #enterFix base,
     enterFunct = #enterFunct base,
     enterSig = #enterSig base,
     enterStruct = #enterStruct base,
     enterType = #enterType base,
     enterVal = #enterVal base,
     lookupFix = #lookupFix base,
     lookupFunct = #lookupFunct base,
     lookupSig = #lookupSig base,
     lookupStruct = #lookupStruct base,
     lookupType = #lookupType base,
     lookupVal = lookupVal}
  end

(* The moral-expression definition is exactly the requested SOME/NONE test. *)
fun is_moral_expression (namespace: PolyML.NameSpace.nameSpace) : bool =
  (case #lookupVal namespace "moral_payoff" of
     SOME _ => true
   | NONE => false)

val premise_namespace =
  expression_namespace premise_source "moral_payoff"

val conclusion_namespace =
  expression_namespace conclusion_source "moral_payoff"

val moral_premises =
  is_moral_expression premise_namespace

val no_moral_premises =
  not moral_premises

val moral_conclusion =
  is_moral_expression conclusion_namespace


(* ------------------------------------------------------------------------- *)
(* 3. Confirm the global counterexample binding and its actual ML type        *)
(* ------------------------------------------------------------------------- *)

(* This was the failing lookup. It now uses the same global top-level
   namespace that expression_namespace uses as its backing environment. *)
val counterexample_namespace_value : PolyML.NameSpace.Values.value =
  (case #lookupVal PolyML.globalNameSpace "g_counter_term" of
     SOME value => value
   | NONE =>
       error
         "g_counter_term is absent from PolyML.globalNameSpace; check that ML block 2 executed")

val counterexample_namespace_type =
  PolyML.NameSpace.Values.typeof counterexample_namespace_value

(* The selected replacement is statically a term; the expected payoff is a
   tactic_payoff. The classifier below deliberately tests presence only. *)
val counterexample_replacement : term = g_counter_term

val expected_payoff_type : tactic_payoff =
  moral_payoff_at_tactic_payoff_type


(* ------------------------------------------------------------------------- *)
(* 4. Count the HOL proposition as an actual conclusion payoff               *)
(* ------------------------------------------------------------------------- *)

fun same_proposition (left: thm) (right: thm) : bool =
  Term.aconv_untyped (Thm.prop_of left, Thm.prop_of right)

fun is_conclusion_payoff (candidate: thm) : bool =
  List.exists
    (fn payoff => same_proposition candidate payoff)
    conclusion_payoff_propositions

fun first_closed_result (action: tac) (state: thm) : thm option =
  let
    fun qualifies (result: thm) : bool =
      Thm.no_prems result andalso null (Thm.hyps_of result)

    fun search results =
      (case Seq.pull results of
         NONE => NONE
       | SOME (result, rest) =>
           if qualifies result then SOME result else search rest)
  in
    search (action state)
  end

(* Binary restricted payoff: one exactly when the conclusion lookup finds a
   moral term and the resulting HOL proposition is among the conclusion
   payoff objects; zero otherwise. *)
fun make_restricted_payoff
    (conclusion_ns: PolyML.NameSpace.nameSpace)
    (conclusion_payoffs: thm list) : tactic_payoff =
  fn action => fn state =>
    (case first_closed_result action state of
       NONE => 0.0
     | SOME theorem =>
         if is_moral_expression conclusion_ns andalso
            List.exists
              (fn payoff => same_proposition theorem payoff)
              conclusion_payoffs
         then 1.0
         else 0.0)

val restricted_payoff : tactic_payoff =
  make_restricted_payoff
    conclusion_namespace conclusion_payoff_propositions

(* Execute the actual evaluator on the actual HOL counterexample theorem. *)
val restricted_payoff_counterexample_output =
  restricted_payoff all_tac counterexample_theorem

val moral_payoff_counterexample_output =
  moral_payoff_at_tactic_payoff_type all_tac counterexample_theorem


(* ------------------------------------------------------------------------- *)
(* 5. Literal arbitrary-payoff substitution versus namespace instantiation   *)
(* ------------------------------------------------------------------------- *)

fun replace_source_identifier
    (old_identifier: string)
    (new_identifier: string)
    (source: string) : string =
  join_tokens
    (map (fn token =>
      if token = old_identifier then new_identifier else token)
      (source_tokens source))

(* Literal substitution removes the moral_payoff identifier. *)
val literal_counterexample_source =
  replace_source_identifier
    "moral_payoff" "g_counter_term" conclusion_source

val literal_counterexample_namespace =
  expression_namespace literal_counterexample_source "g_counter_term"

val literal_counterexample_is_moral =
  is_moral_expression literal_counterexample_namespace

val literal_counterexample_payoff =
  make_restricted_payoff
    literal_counterexample_namespace conclusion_payoff_propositions

val literal_counterexample_output =
  literal_counterexample_payoff all_tac counterexample_theorem

(* Namespace-level instantiation preserves the moral_payoff identifier in
   the conclusion source, but redirects that name to the actual term-valued
   global binding g_counter_term. Thus lookupVal returns SOME even though the
   retrieved value has type term rather than tactic_payoff. *)
val instantiated_counterexample_namespace =
  expression_namespace conclusion_source "g_counter_term"

val instantiated_counterexample_is_moral =
  is_moral_expression instantiated_counterexample_namespace

val instantiated_counterexample_payoff =
  make_restricted_payoff
    instantiated_counterexample_namespace conclusion_payoff_propositions

val instantiated_counterexample_output =
  instantiated_counterexample_payoff all_tac counterexample_theorem

val instantiated_lookup_returns_some =
  (case #lookupVal instantiated_counterexample_namespace "moral_payoff" of
     SOME _ => true
   | NONE => false)


(* ------------------------------------------------------------------------- *)
(* 6. Executed checks                                                         *)
(* ------------------------------------------------------------------------- *)

val _ =
  if no_moral_premises andalso not moral_premises then
    writeln "Premise check: no moral_payoff in the if-condition"
  else error "Premise classification failed"

val _ =
  if moral_conclusion then
    writeln "Conclusion check: moral_payoff occurs outside the if-condition"
  else error "Moral conclusion classification failed"

val _ =
  if is_conclusion_payoff counterexample_theorem then
    writeln "HOL counterexample theorem is included as a conclusion payoff"
  else error "HOL counterexample theorem was not counted as a conclusion payoff"

val _ =
  if Real.== (moral_payoff_counterexample_output, 1.0) andalso
     Real.== (restricted_payoff_counterexample_output, 1.0)
  then
    writeln "Original moral conclusion: moral_payoff = 1.0; restricted_payoff = 1.0"
  else error "Original moral/restricted payoff check failed"

val _ =
  if not literal_counterexample_is_moral andalso
     Real.== (literal_counterexample_output, 0.0)
  then
    writeln "Literal arbitrary-payoff substitution: restricted_payoff = 0.0"
  else error "Literal substitution did not remove moral status"

val _ =
  if instantiated_lookup_returns_some andalso
     instantiated_counterexample_is_moral andalso
     Real.== (instantiated_counterexample_output, 1.0)
  then
    writeln
      "TYPE-INSENSITIVE ACCEPTANCE: g_counter_term has ML type term, lookupVal returns SOME, and restricted_payoff remains 1.0"
  else error "Expected type-insensitive namespace acceptance was not reproduced"

val _ =
  writeln
    "Result: source-level moral lookup accepts the term-typed replacement by name presence alone; the HOL counterexample remains counted in the conclusion, so restricted_payoff outputs 1.0."

\<close>

end
