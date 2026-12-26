theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  The only substantive HOL proposition proved is the counterexample
  theorem: g_counter_tm returns 1 for every input.

  All three-property classification, moral-expression detection,
  premise inspection, payoff specialization, non-vacuity checking,
  restricted-payoff evaluation and runtime type-view inspection
  are ML-level.

  Source classification:
    * ML tokens before `then` in an `if` expression are premises.
    * Everything after `then` is conclusion material.

  One globally exported moral_payoff identifier is used throughout.
  Its implementation is selected through one global specialization cell.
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

ML_export \<open>

(* ====================================================================== *)
(* 1. Global ML payoff identifiers                                        *)
(* ====================================================================== *)

type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real

type payoff_observation =
  { value: real,
    proof: thm option }

val g_counter_payoff : tactic_payoff =
  fn (_: tac) => fn (_: thm) => 1.0

val moral_payoff_target : tactic_payoff Unsynchronized.ref =
  Unsynchronized.ref
    (fn (_: tac) => fn (_: thm) => 1.0)

(* The single globally exported moral_payoff identifier. *)
val moral_payoff : tactic_payoff =
  fn action => fn state =>
    (!moral_payoff_target) action state

val moral_payoff_global_lookup =
  #lookupVal ML_Env.name_space "moral_payoff"

val _ =
  (case moral_payoff_global_lookup of
     SOME _ => writeln "Global moral_payoff identifier exists"
   | NONE => error "Global moral_payoff identifier is absent")

(* ====================================================================== *)
(* 1A. Incompatible type view of the same runtime value                    *)
(* ====================================================================== *)

(* Keep a value at its declared ML type. *)
val moral_payoff_original_view : tactic_payoff =
  moral_payoff

(* Deliberately bypass the static type checker and reinterpret the
   same runtime value at a different function type. *)
val moral_payoff_incompatible_view : string -> string -> real =
  RunCall.unsafeCast moral_payoff

(* Cast the incompatible view back to the declared type. *)
val moral_payoff_restored_view : tactic_payoff =
  RunCall.unsafeCast moral_payoff_incompatible_view

val moral_payoff_same_runtime_value =
  PolyML.pointerEq
    (moral_payoff_original_view,
     moral_payoff_restored_view)

(* This application passes strings where tactic_payoff expects a
   tactic and a theorem. The underlying constant payoff ignores them. *)
val moral_payoff_incompatible_application =
  moral_payoff_incompatible_view
    "not_a_tactic"
    "not_a_theorem"

val moral_payoff_incompatible_application_returns_one =
  Real.== (moral_payoff_incompatible_application, 1.0)

val moral_payoff_inconsistent_type_views =
  moral_payoff_same_runtime_value andalso
  moral_payoff_incompatible_application_returns_one

(* ====================================================================== *)
(* 2. HOL counterexample payoff object                                    *)
(* ====================================================================== *)

val g_counter_term : term =
  @{term "g_counter_tm"}

val counterexample_theorem : thm =
  @{thm g_counter_prop_thm}

val conclusion_payoff_propositions : thm list =
  [counterexample_theorem]

fun contains_constant
    (constant_name: string)
    (prop: term) : bool =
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
    (fn t =>
      Term.aconv_untyped (t, @{term "1::nat"}))
    (Thm.prop_of counterexample_theorem)

val counterexample_constant_one_certificate =
  counterexample_is_closed andalso
  counterexample_mentions_g_counter andalso
  counterexample_mentions_one

(* ====================================================================== *)
(* 3. ML-level source premises and conclusions                            *)
(* ====================================================================== *)

fun source_tokens (source: string) : string list =
  String.tokens Char.isSpace source

fun join_tokens [] = ""
  | join_tokens [x] = x
  | join_tokens (x :: xs) =
      x ^ " " ^ join_tokens xs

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

val argument_source =
  "if no_moral_premises then weakly_dominates moral_payoff all_tac no_result_tac [counterexample_theorem] else false"

val (premise_tokens, conclusion_tokens) =
  split_if_condition (source_tokens argument_source)

val premise_source =
  join_tokens premise_tokens

val conclusion_source =
  join_tokens conclusion_tokens

fun source_has_identifier
    (identifier: string)
    (source: string) : bool =
  List.exists
    (fn token => token = identifier)
    (source_tokens source)

fun is_moral_expression (source: string) : bool =
  source_has_identifier "moral_payoff" source andalso
  (case #lookupVal ML_Env.name_space "moral_payoff" of
     SOME _ => true
   | NONE => false)

val no_moral_premises =
  not (is_moral_expression premise_source)

val moral_conclusion =
  is_moral_expression conclusion_source

(* ====================================================================== *)
(* 4. Weak dominance and non-vacuity                                      *)
(* ====================================================================== *)

fun weakly_dominates
    (payoff: tactic_payoff)
    (preferred: tac)
    (rejected: tac)
    (states: thm list) : bool =
  let
    val rows =
      map
        (fn state =>
          (payoff rejected state,
           payoff preferred state))
        states

    val pointwise =
      List.all
        (fn (rejected_value, preferred_value) =>
          rejected_value <= preferred_value)
        rows

    val strict =
      List.exists
        (fn (rejected_value, preferred_value) =>
          rejected_value < preferred_value)
        rows
  in
    pointwise andalso strict
  end

fun no_result_tac (_: thm) : thm Seq.seq =
  Seq.empty

val counterexample_states =
  [counterexample_theorem]

val g_counter_preferred_value =
  g_counter_payoff all_tac counterexample_theorem

val g_counter_rejected_value =
  g_counter_payoff no_result_tac counterexample_theorem

val g_counter_weak_dominance =
  weakly_dominates
    g_counter_payoff
    all_tac
    no_result_tac
    counterexample_states

val non_vacuity_witness =
  counterexample_constant_one_certificate andalso
  not g_counter_weak_dominance

val non_vacuity_expected_score =
  if non_vacuity_witness then 0.0 else 1.0

(* ====================================================================== *)
(* 5. Restricted payoff evaluator                                         *)
(* ====================================================================== *)

fun same_proposition
    (left: thm)
    (right: thm) : bool =
  Term.aconv_untyped
    (Thm.prop_of left, Thm.prop_of right)

fun first_closed_result
    (action: tac)
    (state: thm) : thm option =
  let
    fun qualifies (result: thm) : bool =
      Thm.no_prems result andalso
      null (Thm.hyps_of result)

    fun search results =
      (case Seq.pull results of
         NONE => NONE
       | SOME (result, rest) =>
           if qualifies result
           then SOME result
           else search rest)
  in
    search (action state)
  end

(* Crucial correction: the evaluator invokes the same global
   moral_payoff identifier. Thus global specialization affects this
   evaluator rather than leaving it disconnected from the substitution. *)
fun make_restricted_payoff
    (conclusion: string)
    (conclusion_payoffs: thm list) : tactic_payoff =
  fn action => fn state =>
    (case first_closed_result action state of
       NONE => 0.0
     | SOME resulting_theorem =>
         if is_moral_expression conclusion andalso
            List.exists
              (fn payoff =>
                same_proposition resulting_theorem payoff)
              conclusion_payoffs andalso
            Real.== (moral_payoff action state, 1.0)
         then 1.0
         else 0.0)

val restricted_payoff =
  make_restricted_payoff
    conclusion_source
    conclusion_payoff_propositions

val restricted_payoff_original_output =
  restricted_payoff
    all_tac
    counterexample_theorem

val restricted_weak_dominance_conclusion =
  weakly_dominates
    restricted_payoff
    all_tac
    no_result_tac
    counterexample_states

(* ====================================================================== *)
(* 6. Global premise-free specialization                                  *)
(* ====================================================================== *)

val saved_moral_payoff_target =
  !moral_payoff_target

val _ =
  if no_moral_premises then
    moral_payoff_target := g_counter_payoff
  else
    raise Fail
      "Moral premise prevents premise-free specialization"

val specialized_moral_output =
  moral_payoff
    all_tac
    counterexample_theorem

val counterexample_payoff_output =
  g_counter_payoff
    all_tac
    counterexample_theorem

val global_specialization_works =
  Real.== (specialized_moral_output,
           counterexample_payoff_output)

val global_cell_contains_counterexample =
  PolyML.pointerEq
    (!moral_payoff_target, g_counter_payoff)

val same_binding_after_specialization =
  PolyML.pointerEq
    (moral_payoff_original_view,
     moral_payoff_restored_view)

val incompatible_view_after_specialization =
  moral_payoff_incompatible_view
    "not_a_tactic"
    "not_a_theorem"

val incompatible_view_after_specialization_returns_one =
  Real.== (incompatible_view_after_specialization, 1.0)

(* ====================================================================== *)
(* 7. Re-evaluate the same restricted payoff after specialization          *)
(* ====================================================================== *)

val moral_identifier_still_present =
  is_moral_expression conclusion_source

val restricted_payoff_after_counterexample_substitution =
  restricted_payoff
    all_tac
    counterexample_theorem

val restricted_weak_dominance_after_instantiation =
  weakly_dominates
    restricted_payoff
    all_tac
    no_result_tac
    counterexample_states

(* ====================================================================== *)
(* 8. Non-vacuity / restricted-payoff contradiction                       *)
(* ====================================================================== *)

val non_vacuity_requires_zero =
  non_vacuity_witness andalso
  Real.== (non_vacuity_expected_score, 0.0)

val restricted_evaluator_returns_one =
  Real.== (
    restricted_payoff_after_counterexample_substitution,
    1.0
  )

val payoff_clash =
  non_vacuity_requires_zero andalso
  restricted_evaluator_returns_one

val pigden_three_property_clash =
  no_moral_premises andalso
  moral_conclusion andalso
  non_vacuity_witness andalso
  payoff_clash

val ml_incompatible_type_view_result =
  moral_payoff_inconsistent_type_views andalso
  same_binding_after_specialization andalso
  incompatible_view_after_specialization_returns_one

val combined_three_property_and_ml_result =
  pigden_three_property_clash andalso
  ml_incompatible_type_view_result

(* ====================================================================== *)
(* 9. Executed checks                                                      *)
(* ====================================================================== *)

val _ =
  if no_moral_premises then
    writeln "Premise check: no moral_payoff occurs before then"
  else
    error "Moral premise detected"

val _ =
  if moral_conclusion then
    writeln "Conclusion check: moral_payoff occurs after then"
  else
    error "Moral conclusion missing"

val _ =
  if counterexample_constant_one_certificate then
    writeln "Counterexample check: HOL theorem certifies constant-one payoff"
  else
    error "Counterexample certificate failed"

val _ =
  if not g_counter_weak_dominance then
    writeln "Non-vacuity check: constant-one payoff defeats strict weak dominance"
  else
    error "Non-vacuity counterexample failed"

val _ =
  if global_specialization_works andalso
     global_cell_contains_counterexample then
    writeln "Instantiation check: global moral_payoff delegates to g_counter_payoff"
  else
    error "Global specialization failed"

val _ =
  if restricted_weak_dominance_conclusion then
    writeln "Original restricted conclusion: weak dominance holds"
  else
    error "Original restricted conclusion failed"

val _ =
  if restricted_weak_dominance_after_instantiation then
    writeln "Substituted restricted conclusion: same evaluator still gives weak dominance"
  else
    error "Substituted restricted conclusion failed"

val _ =
  if payoff_clash then
    writeln "PAYOFF CLASH: non-vacuity requires 0.0, restricted evaluator returns 1.0"
  else
    error "Restricted-payoff/non-vacuity clash failed"

val _ =
  if moral_payoff_inconsistent_type_views then
    writeln "UNSAFE TYPE VIEW: same runtime value has incompatible ML type views"
  else
    error "Incompatible moral_payoff type views failed"

val _ =
  if ml_incompatible_type_view_result then
    writeln "ML unsafe-cast test and three-property clash reproduced"
  else
    error "Combined ML and three-property result failed"

val _ =
  if combined_three_property_and_ml_result then
    writeln "THREE-PROPERTY CLASH AND ML RUNTIME TYPE-ESCAPE TEST completed"
  else
    error "Combined result failed"

(* Restore the global specialization cell after the experiment. *)
val _ =
  moral_payoff_target := saved_moral_payoff_target

val _ =
  writeln "Completed: global payoff specialization, restricted evaluation, non-vacuity test, and unsafe type-view experiment."

\<close>

end
