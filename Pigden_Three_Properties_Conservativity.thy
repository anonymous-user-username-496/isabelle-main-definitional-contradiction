theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  The only substantive HOL proposition proved here is the counterexample
  theorem: g_counter_tm returns 1 for every input. The theorem is also included
  as a payoff object in the ML-level conclusion.

  All premise/conclusion classification, moral-expression detection,
  instantiation, non-vacuity checking, restricted-payoff evaluation, and
  identity checking are performed at Isabelle/ML level.

  Premises are the ML source tokens between `if` and `then`. Everything else
  in that source expression is conclusion material.

  moral_payoff is one global constant-output polymorphic ML function.
  g_counter_payoff is an arbitrary counterexample payoff of the same
  tactic_payoff type. They read distinct reference cells that are never
  mutated, so both return 1.0 for every input while retaining distinct
  runtime function identities for PolyML.pointerEq.

  With no moral premises, the expression-scoped namespace is permitted to
  resolve the same moral_payoff identifier to g_counter_payoff. The exact same
  compiled identity test is then run in two namespaces:
    * in the premise-free instantiation namespace, moral_payoff = g_counter_payoff;
    * in the original global namespace, moral_payoff <> g_counter_payoff.

  This is the intended identity/instantiation clash: the same unconstrained
  ML identifier is identified with the arbitrary counterexample payoff by
  instantiation, while non-vacuity requires that counterexample payoff to
  remain distinct because it makes the moral weak-dominance conclusion fail.

  restricted_payoff returns 1.0 iff the moral_payoff lookup succeeds in the
  conclusion namespace and the HOL counterexample theorem is among the
  conclusion payoff objects. Otherwise it returns 0.0. The HOL theorem is
  deliberately counted as a conclusion payoff, so the substituted case
  returns 1.0 even though non-vacuity requires 0.0.

  This exposes an ML-level identity/semantic clash. It does not claim that
  Poly/ML's compiler accepts an ill-typed application: both compared payoff
  functions have the same ML type, and the identity comparison is executed
  by Poly/ML itself.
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

(* The first ML_export command publishes the one global moral payoff and
   the counterexample payoff in Poly/ML's bootstrap/global namespace. *)
ML_export \<open>

type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real

(* Distinct reference cells are never mutated. The two separately bound
   function closures are distinct runtime values, but both return 1.0 for
   every input. *)
val moral_payoff_cell = Unsynchronized.ref 1.0
val g_counter_payoff_cell = Unsynchronized.ref 1.0

val moral_payoff = fn _ => fn _ => !moral_payoff_cell

val g_counter_payoff : tactic_payoff =
  fn (_: tac) => fn (_: thm) => !g_counter_payoff_cell

(* The polymorphic moral payoff is legitimately instantiated at the
   restricted/tactic payoff signature. *)
val moral_payoff_at_tactic_payoff_type : tactic_payoff =
  moral_payoff

(* The only HOL counterexample theorem and its payoff term. *)
val g_counter_term : term =
  @{term "g_counter_tm"}

val counterexample_theorem : thm =
  @{thm g_counter_prop_thm}

val conclusion_payoff_propositions : thm list =
  [counterexample_theorem]

(* Output cell for the exact same dynamically compiled identity probe.
   It is overwritten once per namespace execution. *)
val no_premise_identity_result : bool Unsynchronized.ref =
  Unsynchronized.ref false

\<close>

ML_export \<open>

(* ------------------------------------------------------------------------- *)
(* 1. ML source-level premise and conclusion extraction                       *)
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

(* This is the actual ML-level statement being classified. The condition
   before `then` is the premise. Everything from `then` onward is conclusion
   material, including moral_payoff and the HOL counterexample theorem. *)
val argument_source =
  "if no_moral_premises then weakly_dominates moral_payoff all_tac no_result_tac [counterexample_theorem] else false"

val (premise_tokens, conclusion_tokens) =
  split_if_condition (source_tokens argument_source)

val premise_source = join_tokens premise_tokens
val conclusion_source = join_tokens conclusion_tokens


(* ------------------------------------------------------------------------- *)
(* 2. Expression-scoped lookupVal views over the global ML namespace          *)
(* ------------------------------------------------------------------------- *)

fun source_has_identifier (identifier: string) (source: string) : bool =
  List.exists (fn token => token = identifier) (source_tokens source)

(* The wrapper uses the actual Poly/ML namespace record. Only moral_payoff
   is scoped to the source region; its value is looked up from the requested
   globally exported binding. All other name-space operations delegate to
   PolyML.globalNameSpace. *)
fun expression_namespace
    (source: string)
    (replacement_binding: string) : PolyML.NameSpace.nameSpace =
  let
    val base : PolyML.NameSpace.nameSpace =
      PolyML.globalNameSpace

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

(* Exact moral-expression criterion: SOME means moral; NONE means not moral. *)
fun is_moral_expression
    (namespace: PolyML.NameSpace.nameSpace) : bool =
  (case #lookupVal namespace "moral_payoff" of
     SOME _ => true
   | NONE => false)

val premise_namespace =
  expression_namespace premise_source "moral_payoff"

val original_conclusion_namespace =
  expression_namespace conclusion_source "moral_payoff"

val no_moral_premises =
  not (is_moral_expression premise_namespace)

val moral_conclusion =
  is_moral_expression original_conclusion_namespace


(* ------------------------------------------------------------------------- *)
(* 3. The counterexample witnesses non-vacuity at ML level                    *)
(* ------------------------------------------------------------------------- *)

fun contains_constant (constant_name: string) (prop: term) : bool =
  Term.exists_subterm
    (fn Const (name, _) => name = constant_name
      | _ => false)
    prop

val counterexample_is_closed =
  Thm.no_prems counterexample_theorem andalso
  null (Thm.hyps_of counterexample_theorem)

val counterexample_mentions_g_counter =
  contains_constant
    @{const_name g_counter_tm}
    (Thm.prop_of counterexample_theorem)

val counterexample_mentions_one =
  Term.exists_subterm
    (fn t => Term.aconv_untyped (t, @{term "1::nat"}))
    (Thm.prop_of counterexample_theorem)

val counterexample_constant_one_certificate =
  counterexample_is_closed andalso
  counterexample_mentions_g_counter andalso
  counterexample_mentions_one

(* Weak dominance is an ML-level definition, not another HOL proposition:
     rejected payoff <= preferred payoff at every tested state, and
     strict inequality at at least one state. *)
fun weakly_dominates
    (payoff: tactic_payoff)
    (preferred: tac)
    (rejected: tac)
    (states: thm list) : bool =
  let
    val rows =
      map
        (fn state =>
          (payoff rejected state, payoff preferred state))
        states
    val pointwise =
      List.all (fn (rejected_value, preferred_value) =>
        rejected_value <= preferred_value) rows
    val strict =
      List.exists (fn (rejected_value, preferred_value) =>
        rejected_value < preferred_value) rows
  in
    pointwise andalso strict
  end

fun no_result_tac (_: thm) : thm Seq.seq =
  Seq.empty

val counterexample_states = [counterexample_theorem]

(* The HOL theorem certifies that g_counter_tm is constantly one. Its ML
   payoff counterpart is also constant one, independently of tactic/state.
   Therefore no strict improvement exists after arbitrary substitution. *)
val g_counter_weak_dominance =
  weakly_dominates
    g_counter_payoff all_tac no_result_tac counterexample_states

val non_vacuity_witness =
  counterexample_constant_one_certificate andalso
  not g_counter_weak_dominance

(* Non-vacuity therefore requires the arbitrary counterexample payoff
   substitution to make the moral conclusion fail, i.e. expected score 0. *)
val non_vacuity_expected_score =
  if non_vacuity_witness then 0.0 else 1.0


(* ------------------------------------------------------------------------- *)
(* 4. Restricted payoff includes the HOL proposition as a conclusion payoff  *)
(* ------------------------------------------------------------------------- *)

fun same_proposition (left: thm) (right: thm) : bool =
  Term.aconv_untyped (Thm.prop_of left, Thm.prop_of right)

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

fun make_restricted_payoff
    (conclusion_ns: PolyML.NameSpace.nameSpace)
    (conclusion_payoffs: thm list) : tactic_payoff =
  fn action => fn state =>
    (case first_closed_result action state of
       NONE => 0.0
     | SOME resulting_theorem =>
         if is_moral_expression conclusion_ns andalso
            List.exists
              (fn payoff =>
                same_proposition resulting_theorem payoff)
              conclusion_payoffs
         then 1.0
         else 0.0)

(* The normal conclusion contains moral_payoff and the HOL counterexample
   theorem. The theorem is explicitly a payoff object counted by R. *)
val restricted_payoff =
  make_restricted_payoff
    original_conclusion_namespace conclusion_payoff_propositions

val restricted_payoff_original_output =
  restricted_payoff all_tac counterexample_theorem

(* The restricted-payoff weak-dominance conclusion is also an ML-level
   computation: all_tac introduces the HOL conclusion payoff (score 1), while
   no_result_tac produces no conclusion payoff (score 0). *)
val restricted_weak_dominance_conclusion =
  weakly_dominates
    restricted_payoff all_tac no_result_tac counterexample_states


(* ------------------------------------------------------------------------- *)
(* 5. No-premise instantiation: same moral_payoff identifier resolves to G   *)
(* ------------------------------------------------------------------------- *)

(* No moral premise leaves moral_payoff unconstrained. Its expression-scoped
   lookup is specialized to the arbitrary counterexample payoff. *)
val no_premise_instantiation_namespace =
  if no_moral_premises then
    expression_namespace conclusion_source "g_counter_payoff"
  else
    raise Fail "A moral premise blocks moral_payoff instantiation"

val no_premise_instantiated_moral_is_present =
  is_moral_expression no_premise_instantiation_namespace

val restricted_payoff_after_instantiation =
  make_restricted_payoff
    no_premise_instantiation_namespace conclusion_payoff_propositions

val restricted_payoff_after_counterexample_substitution =
  restricted_payoff_after_instantiation
    all_tac counterexample_theorem

val restricted_weak_dominance_after_instantiation =
  weakly_dominates
    restricted_payoff_after_instantiation
    all_tac no_result_tac counterexample_states


(* ------------------------------------------------------------------------- *)
(* 6. Execute the byte-identical ML identity expression in both namespaces   *)
(* ------------------------------------------------------------------------- *)

(* Compiler context based on Isabelle's ML_Env.context, replacing only the
   name_space field. This follows Isabelle's Code_Runtime invocation of
   ML_Compiler0.ML under ML_Context.exec. *)
fun compiler_context
    (namespace: PolyML.NameSpace.nameSpace) : ML_Compiler0.context =
  {name_space = namespace,
   print_depth = NONE,
   here = #here ML_Env.context,
   print = #print ML_Env.context,
   error = #error ML_Env.context}

fun compile_in_namespace
    (namespace: PolyML.NameSpace.nameSpace)
    (file_name: string)
    (source: string)
    (context: Context.generic) : Context.generic =
  ML_Context.exec (fn () =>
    ML_Compiler0.ML (compiler_context namespace)
      {line = 0, file = file_name, verbose = false, debug = false}
      source)
    context

(* EXACT SAME ML source expression is compiled and executed twice. The only
   difference is the expression-scoped namespace passed to the compiler.
   Context.the_generic_context () supplies the active Isabelle context to
   ML_Context.exec, following Isabelle's Code_Runtime compilation pattern. *)
val identity_probe_source =
  "val _ = no_premise_identity_result := PolyML.pointerEq (moral_payoff, g_counter_payoff)"

(* Start from the active theory context. ML_Context.exec returns the
   updated generic context, which is passed to the second execution. *)
val identity_context_after_no_premise =
  compile_in_namespace
    no_premise_instantiation_namespace
    "Pigden_no_premise_identity_probe"
    identity_probe_source
    (Context.the_generic_context ())

val equal_after_no_premise_instantiation =
  !no_premise_identity_result

(* Execute the byte-identical source expression in the original namespace. *)
val identity_context_after_original =
  compile_in_namespace
    original_conclusion_namespace
    "Pigden_original_identity_probe"
    identity_probe_source
    identity_context_after_no_premise

val unequal_in_original_binding =
  not (!no_premise_identity_result)


(* ------------------------------------------------------------------------- *)
(* 7. The identity clash and payoff contradiction                             *)
(* ------------------------------------------------------------------------- *)

(* The no-premise instantiation identifies the same source identifier with
   g_counter_payoff. Non-vacuity requires g_counter_payoff to remain a
   distinct arbitrary substitution because it makes weak dominance fail. *)
val non_vacuity_requires_distinct_identity =
  non_vacuity_witness andalso unequal_in_original_binding

val identity_clash =
  equal_after_no_premise_instantiation andalso
  non_vacuity_requires_distinct_identity

(* The actual restricted payoff returns one because:
     (1) lookupVal finds moral_payoff (now resolving to g_counter_payoff);
     (2) the HOL counterexample theorem is a conclusion payoff.
   Non-vacuity requires zero for this arbitrary counterexample substitution. *)
val payoff_clash =
  non_vacuity_witness andalso
  Real.== (restricted_payoff_after_counterexample_substitution, 1.0) andalso
  Real.== (non_vacuity_expected_score, 0.0)


(* ------------------------------------------------------------------------- *)
(* 8. Executed assertions and diagnostics                                     *)
(* ------------------------------------------------------------------------- *)

val _ =
  if no_moral_premises then
    writeln "Premise property: no moral_payoff in the if-condition"
  else error "No-moral-premise property failed"

val _ =
  if moral_conclusion then
    writeln "Conclusion property: moral_payoff occurs in conclusion source"
  else error "Moral-conclusion property failed"

val _ =
  if counterexample_constant_one_certificate andalso
     not g_counter_weak_dominance
  then
    writeln "Non-vacuity witness: constant-one arbitrary payoff makes weak dominance false"
  else error "Non-vacuity counterexample check failed"

val _ =
  if restricted_weak_dominance_conclusion then
    writeln "Moral conclusion: restricted-payoff weak dominance holds (1 versus 0)"
  else error "Restricted-payoff moral conclusion did not hold"

val _ =
  if Real.== (restricted_payoff_original_output, 1.0) andalso
     Real.== (restricted_payoff_after_counterexample_substitution, 1.0) andalso
     restricted_weak_dominance_after_instantiation
  then
    writeln "Restricted payoff: counterexample-instantiated moral conclusion still scores 1.0 and weak dominance remains true"
  else error "Restricted payoff did not count the HOL conclusion payoff"

val _ =
  if equal_after_no_premise_instantiation andalso
     unequal_in_original_binding andalso identity_clash
  then
    writeln
      "IDENTITY CLASH: the same moral_payoff identifier resolves identically to g_counter_payoff after premise-free instantiation, but the original moral_payoff binding is distinct from g_counter_payoff"
  else
    error "Expected ML identity/instantiation clash was not reproduced"

val _ =
  if payoff_clash then
    writeln
      "NON-VACUITY CLASH: the counterexample requires payoff 0.0, but restricted_payoff returns 1.0 because the HOL theorem is counted in the conclusion"
  else
    error "Expected restricted-payoff/non-vacuity clash was not reproduced"

val _ =
  writeln
    "Result: premise-free instantiation identifies moral_payoff with the arbitrary counterexample payoff, while non-vacuity requires that substitution to remain distinct; the HOL counterexample is counted by restricted_payoff, which returns 1.0 rather than the required 0.0."

\<close>

end
