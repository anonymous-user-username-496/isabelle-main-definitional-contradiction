theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  The only substantive HOL proposition is the counterexample theorem:
  g_counter_tm returns 1 for every input.

  Conclusions and premises are ML source regions. Tokens in the condition
  between `if` and `then` are premises; every other token is conclusion
  material. moral_payoff is one global, constant-output, polymorphic ML
  binding.

  Moral-expression detection uses an expression-scoped Poly/ML nameSpace
  based on Isabelle's ML_Env.name_space. It uses the requested SOME/NONE
  lookup and deliberately does not inspect the retrieved value's type.

  The HOL counterexample theorem is included as a conclusion payoff.
  restricted_payoff returns 1.0 iff a moral binding is found in the
  conclusion namespace and the tactic returns a closed theorem in that
  conclusion-payoff collection. Otherwise it returns 0.0.

  The key test redirects moral_payoff lookup to g_counter_term. That binding
  has ML type term, not tactic_payoff. Nevertheless lookup returns SOME and
  the classifier accepts it as moral. Because the HOL counterexample theorem
  is in the conclusion, restricted_payoff returns 1.0. Literal source
  substitution removing moral_payoff instead returns 0.0.

  This demonstrates type-insensitive acceptance by the ML moral classifier.
  It does not claim that Poly/ML's compiler accepts an ill-typed function
  application: the term-valued replacement is never applied as a function.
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

ML \<open>

type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real
type payoff_observation = {value: real, proof: thm option}

(* One global, constant-output binding, polymorphic in its inputs. *)
val moral_payoff = fn _ => fn _ => 1.0
val moral_payoff_at_tactic_payoff_type : tactic_payoff = moral_payoff

(* The one HOL counterexample is also a conclusion-payoff object. *)
val g_counter_term : term = @{term "g_counter_tm"}
val counterexample_theorem : thm = @{thm g_counter_prop_thm}
val conclusion_payoff_propositions : thm list = [counterexample_theorem]


(* Premises are the if-condition before then; all other source is conclusion. *)

fun source_tokens (source: string) : string list =
  String.tokens Char.isSpace source

fun join_tokens [] = ""
  | join_tokens [x] = x
  | join_tokens (x :: xs) = x ^ " " ^ join_tokens xs

fun split_if_condition (tokens: string list) =
  let
    fun seek [] _ = raise Fail "Expected if in ML source"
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

val argument_source =
  "if no_moral_premises then moral_payoff all_tac counterexample_theorem else 0.0"

val (premise_tokens, conclusion_tokens) =
  split_if_condition (source_tokens argument_source)

val premise_source = join_tokens premise_tokens
val conclusion_source = join_tokens conclusion_tokens


(* Each expression gets an expression-scoped view of Isabelle's actual
   ML_Env namespace. Only lookupVal for moral_payoff is overridden. *)

fun source_has_identifier (identifier: string) (source: string) : bool =
  List.exists (fn token => token = identifier) (source_tokens source)

fun expression_namespace
    (source: string)
    (replacement_binding: string) : PolyML.NameSpace.nameSpace =
  let
    val base : PolyML.NameSpace.nameSpace = ML_Env.name_space

    fun lookupVal (name: string) : PolyML.NameSpace.Values.value option =
      if name = "moral_payoff" then
        if source_has_identifier "moral_payoff" source
        then #lookupVal base replacement_binding
        else NONE
      else #lookupVal base name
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

(* The morality test deliberately discards the type-bearing Values.value. *)
fun is_moral_expression (namespace: PolyML.NameSpace.nameSpace) : bool =
  (case #lookupVal namespace "moral_payoff" of
     SOME _ => true
   | NONE => false)

val premise_namespace = expression_namespace premise_source "moral_payoff"
val conclusion_namespace = expression_namespace conclusion_source "moral_payoff"

val moral_premises = is_moral_expression premise_namespace
val no_moral_premises = not moral_premises
val moral_conclusion = is_moral_expression conclusion_namespace


(* The mismatch: g_counter_term is term, while restricted payoff is
   tactic_payoff. lookupVal returns Values.value option and the SOME test
   below does not inspect Values.typeof. *)

val counterexample_replacement : term = g_counter_term

val restricted_payoff_expected_type : tactic_payoff =
  moral_payoff_at_tactic_payoff_type

val counterexample_namespace_value : PolyML.NameSpace.Values.value =
  (case #lookupVal ML_Env.name_space "g_counter_term" of
     SOME value => value
   | NONE => error "g_counter_term missing from Isabelle ML namespace")

val counterexample_namespace_type_metadata =
  PolyML.NameSpace.Values.typeof counterexample_namespace_value


(* Count the HOL proposition as a payoff in the conclusion. *)

fun same_proposition (left: thm) (right: thm) : bool =
  Term.aconv_untyped (Thm.prop_of left, Thm.prop_of right)

fun is_conclusion_payoff (candidate: thm) : bool =
  List.exists (fn payoff => same_proposition candidate payoff)
    conclusion_payoff_propositions

fun first_closed_result (action: tac) (state: thm) : thm option =
  let
    fun qualifies (result: thm) =
      Thm.no_prems result andalso null (Thm.hyps_of result)

    fun search results =
      (case Seq.pull results of
         NONE => NONE
       | SOME (result, rest) =>
           if qualifies result then SOME result else search rest)
  in
    search (action state)
  end

(* Restricted payoff = 1 iff the conclusion contains a moral lookup and
   the produced theorem is an object in the conclusion-payoff collection;
   otherwise it is 0. *)

fun make_restricted_payoff
    (conclusion_ns: PolyML.NameSpace.nameSpace)
    (conclusion_payoffs: thm list) : tactic_payoff =
  fn action => fn state =>
    (case first_closed_result action state of
       NONE => 0.0
     | SOME theorem =>
         if is_moral_expression conclusion_ns andalso
            List.exists (fn payoff => same_proposition theorem payoff)
              conclusion_payoffs
         then 1.0
         else 0.0)

val restricted_payoff : tactic_payoff =
  make_restricted_payoff conclusion_namespace conclusion_payoff_propositions

val restricted_payoff_counterexample_output =
  restricted_payoff all_tac counterexample_theorem

val moral_payoff_counterexample_output =
  moral_payoff_at_tactic_payoff_type all_tac counterexample_theorem


(* Literal arbitrary-payoff substitution removes the moral identifier. *)

fun replace_source_identifier
    (old_identifier: string) (new_identifier: string) (source: string) =
  join_tokens
    (map (fn token => if token = old_identifier then new_identifier else token)
      (source_tokens source))

val literal_counterexample_source =
  replace_source_identifier "moral_payoff" "g_counter_term" conclusion_source

val literal_counterexample_namespace =
  expression_namespace literal_counterexample_source "g_counter_term"

val literal_counterexample_moral =
  is_moral_expression literal_counterexample_namespace

val literal_counterexample_payoff =
  make_restricted_payoff
    literal_counterexample_namespace conclusion_payoff_propositions

val literal_counterexample_output =
  literal_counterexample_payoff all_tac counterexample_theorem


(* Namespace-level instantiation retains the moral_payoff identifier in the
   conclusion source, but its lookup resolves to the HOL term g_counter_term.
   Presence-only lookup returns SOME despite the type mismatch. *)

val instantiated_counterexample_namespace =
  expression_namespace conclusion_source "g_counter_term"

val instantiated_counterexample_moral =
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


(* Load-time assertions. *)

val _ =
  if no_moral_premises andalso not moral_premises then
    writeln "Premises: no moral_payoff identifier before then"
  else error "Premise classification failed"

val _ =
  if moral_conclusion then
    writeln "Conclusion: moral_payoff found in conclusion namespace"
  else error "Moral conclusion classification failed"

val _ =
  if is_conclusion_payoff counterexample_theorem then
    writeln "HOL counterexample theorem is included as a conclusion payoff"
  else error "Counterexample theorem missing from conclusion payoff"

val _ =
  if Real.== (moral_payoff_counterexample_output, 1.0) andalso
     Real.== (restricted_payoff_counterexample_output, 1.0)
  then writeln "Original moral conclusion: both payoff functions return 1.0"
  else error "Original conclusion payoff check failed"

val _ =
  if not literal_counterexample_moral andalso
     Real.== (literal_counterexample_output, 0.0)
  then writeln "Literal substitution: no moral lookup; restricted payoff = 0.0"
  else error "Literal substitution did not return zero"

val _ =
  if instantiated_lookup_returns_some andalso
     instantiated_counterexample_moral andalso
     Real.== (instantiated_counterexample_output, 1.0)
  then
    writeln
      "TYPE-INSENSITIVE ACCEPTANCE: term-valued g_counter_term resolves SOME as moral_payoff; the HOL conclusion payoff is counted; restricted payoff = 1.0"
  else error "Expected type-insensitive acceptance was not reproduced"

val _ =
  writeln
    "Result: the moral classifier admits a term-valued binding solely because lookupVal returns SOME, so the arbitrary-payoff namespace instantiation does not make the conclusion non-moral."

\<close>

end
