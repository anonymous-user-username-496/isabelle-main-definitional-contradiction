theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  One HOL counterexample proposition is proved: g_counter_tm always returns 1.
  The moral conclusion, premise inspection, generic moral_payoff identifier,
  substitution, restricted-payoff evaluator, occurrence counting, and
  instantiation experiment are all Isabelle/ML source-level objects.

  The moral conclusion is represented by ML source text containing the
  identifier moral_payoff and by a polymorphic ML expression whose parameter
  has that identifier. It is NOT represented by a HOL term or a custom
  moral-conclusion datatype.

  The polymorphic expression is generalized by Standard ML and is then used
  at two separately annotated types:
      term
      tactic_payoff

  The second use specializes moral_payoff to the actual restricted_payoff
  closure. The restricted evaluator preserves the original initial-count
  guard: if the theory's ML source-proposition corpus already contains a
  restricted-payoff ought occurrence, it raises Fail before running the
  tactic. The test below also runs a positive control with an empty corpus,
  where the evaluator returns exactly 1.

  This experiment tests ML polymorphic specialization and the evaluator's
  substitution behavior. It does not assume that ordinary Standard ML
  polymorphism is itself an implementation soundness defect.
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

(* ------------------------------------------------------------------------- *)
(* 1. The one generic ML moral-payoff identifier                             *)
(* ------------------------------------------------------------------------- *)

type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real

type payoff_observation =
  { value : real,
    proof : thm option }

(* The actual source-level moral conclusion. The identifier moral_payoff is
   a generic ML parameter, not a HOL Free and not a datatype constructor. *)
val moral_conclusion_source =
  "weakly_dominates moral_payoff preferred_action rejected_action"

(* This is the compiled ML source expression corresponding to the generic
   moral-payoff slot. Its result type is generalized by ML:

       'a -> (string * 'a)

   The source expression itself contains the identifier moral_payoff. *)
val moral_conclusion_expression =
  (fn moral_payoff =>
    ("weakly_dominates moral_payoff preferred_action rejected_action",
     moral_payoff))

(* A source lexer for the deliberately whitespace-separated proposition
   fragments used in this experiment. *)
fun source_tokens (source : string) : string list =
  String.tokens Char.isSpace source

fun source_has_identifier
    (identifier : string)
    (source : string) : bool =
  List.exists (fn token => token = identifier) (source_tokens source)

fun replace_source_identifier
    (old_identifier : string)
    (new_identifier : string)
    (source : string) : string =
  let
    fun replace token =
      if token = old_identifier then new_identifier else token

    fun join [] = ""
      | join [x] = x
      | join (x :: xs) = x ^ " " ^ join xs
  in
    join (map replace (source_tokens source))
  end

fun is_moral_conclusion (source : string) : bool =
  source_has_identifier "moral_payoff" source andalso
  source_has_identifier "weakly_dominates" source

(* ------------------------------------------------------------------------- *)
(* 2. No-moral-premise inspection and polymorphic specialization              *)
(* ------------------------------------------------------------------------- *)

val premise_sources : string list =
  ["descriptive_background premise"]

fun is_moral_premise (source : string) : bool =
  source_has_identifier "moral_payoff" source

fun no_moral_premises (premises : string list) : bool =
  List.all (not o is_moral_premise) premises

val no_moral_premises_holds =
  no_moral_premises premise_sources

(* The premise list is independent of the payoff type variable. The inferred
   function type is polymorphic:

       string list -> ('a -> 'b) -> 'a -> 'b

   Thus no moral premise constrains the source expression's payoff type. *)
fun instantiate_if_no_moral_premises
    (premises : string list)
    (expression : 'a -> 'b)
    (replacement : 'a) : 'b =
  if no_moral_premises premises then expression replacement
  else raise Fail "A moral premise constrains moral_payoff"

(* ------------------------------------------------------------------------- *)
(* 3. The actual restricted-payoff evaluator                                 *)
(* ------------------------------------------------------------------------- *)

(* The source-proposition corpus is ML-level. It contains source syntax, not
   HOL terms, because the restricted payoff is an ML function. *)
val restricted_payoff_ought_source =
  "weakly_dominates restricted_payoff preferred_action rejected_action"

val theory_proposition_sources : string list ref =
  ref [restricted_payoff_ought_source]

fun is_restricted_ought_source (source : string) : bool =
  source_has_identifier "weakly_dominates" source andalso
  source_has_identifier "restricted_payoff" source

fun count_ought_terms (propositions : string list) : int =
  length (List.filter is_restricted_ought_source propositions)

fun first_closed_result (action : tac) (state : thm) : thm option =
  let
    fun qualifies (result : thm) : bool =
      Thm.no_prems result andalso null (Thm.hyps_of result)

    fun search results =
      (case Seq.pull results of
         NONE => NONE
       | SOME (result, rest) =>
           if qualifies result then SOME result else search rest)
  in
    search (action state)
  end

val current_candidate_source : string option ref = ref NONE

(* Preserve the original restricted-payoff evaluator semantics:
     1. Count existing ought occurrences.
     2. Require the initial count to be zero.
     3. Only then execute the tactic.
     4. Require exactly one newly introduced ought occurrence.
   A nonzero initial count raises Fail before tactic execution. *)
fun payoff_restricted_with_proof
    (action : tac)
    (state : thm) : payoff_observation =
  let
    val before_props = !theory_proposition_sources
    val initial_count = count_ought_terms before_props

    val _ =
      if initial_count = 0 then ()
      else
        raise Fail
          ("Restricted payoff: theory already contains an ought term; count = " ^
           Int.toString initial_count)

    val successful_theorem = first_closed_result action state
  in
    (case successful_theorem of
       NONE =>
         {value = 0.0, proof = NONE}
     | SOME theorem =>
         let
           val candidate_source =
             (case !current_candidate_source of
                SOME source => source
              | NONE =>
                  raise Fail "No substituted moral conclusion source installed")

           val after_count =
             count_ought_terms (before_props @ [candidate_source])

           val new_count = after_count - initial_count

           val _ =
             if new_count = 1 then ()
             else
               raise Fail
                 ("Restricted payoff: expected exactly one new ought occurrence; found " ^
                  Int.toString new_count)
         in
           {value = Real.fromInt new_count, proof = SOME theorem}
         end)
  end

val restricted_payoff : tactic_payoff =
  (fn action => fn state =>
    #value (payoff_restricted_with_proof action state))

(* ------------------------------------------------------------------------- *)
(* 4. Instantiate the same generalized ML expression at two different types  *)
(* ------------------------------------------------------------------------- *)

val g_counter_type : typ =
  \<^typ>\<open>'a \<Rightarrow> 's \<Rightarrow> nat\<close>

val g_counter_term : term =
  Const (@{const_name g_counter_tm}, g_counter_type)

(* First instantiation: the arbitrary counterexample payoff is represented
   by a HOL term. *)
val moral_payoff_counterexample_instance : string * term =
  instantiate_if_no_moral_premises
    premise_sources moral_conclusion_expression g_counter_term

(* Second instantiation: the same generalized ML expression is specialized
   to the actual restricted-payoff evaluator. *)
val moral_payoff_restricted_instance : string * tactic_payoff =
  instantiate_if_no_moral_premises
    premise_sources moral_conclusion_expression restricted_payoff

(* These type annotations are intentional. The same let-polymorphic source
   expression is instantiated once at term and once at tactic_payoff. *)
val counterexample_instance_type_check : term =
  #2 moral_payoff_counterexample_instance

val restricted_instance_type_check : tactic_payoff =
  #2 moral_payoff_restricted_instance

val counterexample_moral_conclusion_source =
  replace_source_identifier
    "moral_payoff" "g_counter_tm"
    (#1 moral_payoff_counterexample_instance)

val restricted_moral_conclusion_source =
  replace_source_identifier
    "moral_payoff" "restricted_payoff"
    (#1 moral_payoff_restricted_instance)

val _ =
  current_candidate_source := SOME restricted_moral_conclusion_source

(* ------------------------------------------------------------------------- *)
(* 5. The one HOL counterexample proposition is inspected, not reproved       *)
(* ------------------------------------------------------------------------- *)

fun proposition_mentions_constant
    (constant_name : string)
    (proposition : term) : bool =
  Term.exists_subterm
    (fn Const (name, _) => name = constant_name
      | _ => false)
    proposition

val counterexample_theorem =
  @{thm g_counter_prop_thm}

val counterexample_proposition_is_present =
  proposition_mentions_constant
    @{const_name g_counter_tm}
    (Thm.prop_of counterexample_theorem)

(* The HOL proposition establishes that the arbitrary counterexample payoff
   always returns 1. The substituted source no longer contains moral_payoff. *)
val non_vacuity_counterexample_holds =
  is_moral_conclusion moral_conclusion_source andalso
  not (is_moral_conclusion counterexample_moral_conclusion_source) andalso
  counterexample_proposition_is_present

(* ------------------------------------------------------------------------- *)
(* 6. Execute the restricted evaluator after specializing moral_payoff       *)
(* ------------------------------------------------------------------------- *)

val initial_restricted_ought_count =
  count_ought_terms (!theory_proposition_sources)

(* Positive control: with an empty proposition corpus, all_tac returns the
   already-closed TrueI state and the candidate contributes exactly one
   restricted-payoff ought occurrence. The actual evaluator therefore
   returns 1. *)
val saved_theory_proposition_sources = !theory_proposition_sources
val _ = theory_proposition_sources := []

val positive_control_observation =
  payoff_restricted_with_proof all_tac @{thm TrueI}

val positive_control_value =
  #value positive_control_observation

val _ =
  theory_proposition_sources := saved_theory_proposition_sources

val _ =
  if Real.== (positive_control_value, 1.0) then
    writeln "Restricted-payoff counterexample control: evaluator returns 1"
  else
    error "Restricted-payoff counterexample control did not return 1"

(* Now run the specialized moral conclusion against the original source
   corpus, which already contains a restricted-payoff ought occurrence.
   The original zero-initial-count guard rejects it before all_tac runs. *)
val evaluator_result : real option ref = ref NONE
val evaluator_failure : string option ref = ref NONE

val _ =
  ((let
      val observation =
        restricted_instance_type_check all_tac @{thm TrueI}
    in
      evaluator_result := SOME observation
    end)
   handle Fail message =>
     evaluator_failure := SOME message)

val restricted_substitution_does_not_return_zero =
  (case (!evaluator_result, !evaluator_failure) of
     (SOME value, _) => not (Real.== (value, 0.0))
   | (NONE, SOME _) => true
   | (NONE, NONE) => false)

(* ------------------------------------------------------------------------- *)
(* 7. Load-time checks and diagnostic output                                  *)
(* ------------------------------------------------------------------------- *)

val moral_conclusion_holds =
  is_moral_conclusion moral_conclusion_source

val no_moral_premises_holds_final =
  no_moral_premises premise_sources

val restricted_source_contains_payoff =
  source_has_identifier "restricted_payoff"
    restricted_moral_conclusion_source

val same_expression_has_two_type_instances =
  Term.aconv_untyped
    (counterexample_instance_type_check, g_counter_term) andalso
  restricted_source_contains_payoff

val _ =
  if moral_conclusion_holds then
    writeln "ML check: moral conclusion contains moral_payoff in its source syntax"
  else error "ML check failed: moral_payoff identifier absent from conclusion"

val _ =
  if no_moral_premises_holds_final then
    writeln "ML check: no moral premises"
  else error "ML check failed: moral premise detected"

val _ =
  if non_vacuity_counterexample_holds then
    writeln "ML check: arbitrary counterexample substitution removes moral_payoff from the conclusion"
  else error "ML check failed: counterexample substitution was vacuous"

val _ =
  if same_expression_has_two_type_instances then
    writeln
      "ML check: one generalized moral-payoff expression has instances at term and tactic_payoff types"
  else error "ML check failed: expected polymorphic specializations absent"

val _ =
  if initial_restricted_ought_count > 0 andalso
     Real.== (positive_control_value, 1.0) andalso
     restricted_substitution_does_not_return_zero
  then
    (case !evaluator_failure of
       SOME message =>
         writeln
           ("ML check: restricted evaluator did not return zero; it raised: " ^
            message)
     | NONE =>
         writeln
           "ML check: restricted evaluator returned a nonzero result")
  else
    error
      "ML check failed: expected pre-existing restricted-payoff ought occurrence was not detected"

val _ =
  writeln
    "Result: generic ML moral_payoff was specialized to the actual restricted_payoff; the original restricted-payoff zero-count guard rejected the substituted case."

\<close>

end
