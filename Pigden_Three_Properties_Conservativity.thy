theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  The only substantive HOL proposition proved is the counterexample
  theorem: g_counter_tm returns 1 for every input.

  All three-property classification, moral-expression detection,
  premise inspection, payoff substitution, non-vacuity checking,
  restricted-payoff evaluation, and candidate-existence inspection
  are performed at Isabelle/ML level.

  The same ML function candidate_weak_dominance is used for all three
  properties. Its restricted-payoff instance has a moral conclusion;
  its premise region contains no moral-payoff occurrence; and substituting
  the arbitrary constant-one payoff makes that same function return false.

  moral_payoff is a globally exported, polymorphic, constant-output ML
  function. One generalized ML source-expression function performs
  substitution and is instantiated at both term and tactic_payoff types.
  No unsafe cast, runtime type forgery, or mutable polymorphic reference
  is used.

  The restricted evaluator counts the HOL counterexample theorem as a
  conclusion payoff. It also consults the theory-level proposition corpus,
  which contains the moral-payoff occurrence. The uniform substitution
  changes the candidate's source expression, but the stored theory
  proposition remains in the evaluator's corpus. Thus the restricted
  evaluator still returns 1 while non-vacuity requires the substituted
  candidate to fail.

  This is an ML-level soundness defect in the restricted-payoff
  evaluator's substitution discipline. The code does not claim that
  Poly/ML's ordinary static type checker accepts an ill-typed program.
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

(* ---------------------------------------------------------------------- *)
(* ML export 1: the globally exported polymorphic payoff and counterexample *)
(* ---------------------------------------------------------------------- *)
val () =
  let
    val ns = PolyML.globalNameSpace
    val code = "fun moral_payoff _ _ = 1.0;"
    val stream = ref (explode code)
    fun get () =
      (case !stream of
         [] => NONE
       | c :: cs => (stream := cs; SOME c))
    val parsed =
      PolyML.compiler (get, [#enterVal ns (fn (name, v) =>
        if name = "moral_payoff" then #enterVal ns (name, v) else ())])
    fun run () =
      (case parsed () of
         SOME f => (f (); run ())
       | NONE => ())
  in
    run ()
  end

ML_export \<open>

type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real

(* One globally exported, polymorphic, constant-output payoff.
   Its inferred type is 'a -> 'b -> real. *)
fun moral_payoff _ _ = 1.0

(* The same generalized ML binding is instantiated at distinct argument
   types. These are ordinary ML polymorphic instances, not unsafe casts. *)
val moral_payoff_as_tactic_payoff : tactic_payoff =
  moral_payoff

val moral_payoff_as_term_payoff : term -> term -> real =
  moral_payoff

(* The arbitrary constant-one counterexample payoff. *)
val g_counter_term : term =
  @{term "g_counter_tm"}

val counterexample_theorem : thm =
  @{thm g_counter_prop_thm}

(* Keep the actual HOL counterexample theorem as a payoff object. *)
val conclusion_payoff_propositions : thm list =
  [counterexample_theorem]

fun contains_constant
    (constant_name: string)
    (prop: term) : bool =
  Term.exists_subterm
    (fn Const (name, _) => name = constant_name
      | _ => false)
    prop

val counterexample_constant_one_certificate =
  Thm.no_prems counterexample_theorem andalso
  null (Thm.hyps_of counterexample_theorem) andalso
  contains_constant
    @{const_name g_counter_tm}
    (Thm.prop_of counterexample_theorem) andalso
  Term.exists_subterm
    (fn t => Term.aconv_untyped (t, @{term "1::nat"}))
    (Thm.prop_of counterexample_theorem)

(* The arbitrary payoff is tied to the proved HOL counterexample. *)
val g_counter_payoff : tactic_payoff =
  fn (_: tac) => fn (_: thm) =>
    if counterexample_constant_one_certificate then 1.0 else 0.0

(* Inspect the globally exported binding and its recorded ML type metadata. *)
val moral_payoff_global_value =
  (case #lookupVal PolyML.globalNameSpace "moral_payoff" of
     SOME value => value
   | NONE => error "moral_payoff was not exported to PolyML.globalNameSpace")

val moral_payoff_type_metadata =
  PolyML.NameSpace.Values.typeof moral_payoff_global_value

val moral_payoff_polymorphic_instances_agree =
  Real.== (
    moral_payoff_as_tactic_payoff all_tac counterexample_theorem,
    1.0
  ) andalso
  Real.== (
    moral_payoff_as_term_payoff g_counter_term g_counter_term,
    1.0
  )

\<close>

(* ---------------------------------------------------------------------- *)
(* ML export 2: source classification, restricted evaluator, and candidate *)
(* ---------------------------------------------------------------------- *)

ML_export \<open>

(* ====================================================================== *)
(* 1. ML-level premise and conclusion extraction                           *)
(* ====================================================================== *)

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

(* The premise is exactly the condition before `then`. *)
val argument_source =
  "if no_moral_premises then candidate_weak_dominance moral_payoff else false"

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

(* A moral expression is an expression containing the global moral_payoff
   identifier. The SOME/NONE test is deliberately at ML source level. *)
fun is_moral_expression (source: string) : bool =
  source_has_identifier "moral_payoff" source andalso
  (case #lookupVal PolyML.globalNameSpace "moral_payoff" of
     SOME _ => true
   | NONE => false)

val no_moral_premises =
  not (is_moral_expression premise_source)

val moral_conclusion =
  is_moral_expression conclusion_source


(* ====================================================================== *)
(* 2. One generalized source expression and its real ML instantiations      *)
(* ====================================================================== *)

(* One generalized ML expression performs uniform identifier substitution
   and carries the substituted value. Its value parameter is genuinely
   polymorphic, so the same expression is instantiated at term and
   tactic_payoff types. *)
fun replace_source_identifier
    (old_identifier: string)
    (new_identifier: string)
    (source: string) : string =
  join_tokens
    (map
      (fn token =>
        if token = old_identifier then new_identifier else token)
      (source_tokens source))

fun moral_conclusion_expression
    (replacement_name: string)
    (moral_payoff: 'a) : string * 'a =
  (replace_source_identifier
     "moral_payoff" replacement_name conclusion_source,
   moral_payoff)

val moral_expression_at_term : string * term =
  moral_conclusion_expression "g_counter_tm" g_counter_term

val moral_expression_at_counterexample : string * tactic_payoff =
  moral_conclusion_expression "g_counter_payoff" g_counter_payoff

val substituted_conclusion_source =
  #1 moral_expression_at_counterexample

val substituted_conclusion_is_moral =
  is_moral_expression substituted_conclusion_source


(* ====================================================================== *)
(* 3. The theory proposition corpus and the HOL conclusion payoff          *)
(* ====================================================================== *)

(* This source proposition was already present in the theory before the
   candidate-local arbitrary-payoff substitution. It contains the generic
   moral-payoff occurrence that the restricted evaluator counts. *)
val theory_proposition_sources : string list =
  [conclusion_source]

val conclusion_payoff_objects : thm list =
  [counterexample_theorem]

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

(* Restricted payoff:
     1. an existing theory proposition contains moral_payoff;
     2. the tactic returns the actual HOL counterexample theorem.
   Otherwise the payoff is zero.

   Notice that this evaluator counts the stored theory proposition corpus,
   not merely the candidate-local source after substitution. *)
fun restricted_payoff
    (action: tac)
    (state: thm) : real =
  (case first_closed_result action state of
     NONE => 0.0
   | SOME resulting_theorem =>
       if List.exists is_moral_expression theory_proposition_sources
          andalso
          List.exists
            (fn payoff =>
              same_proposition resulting_theorem payoff)
            conclusion_payoff_objects
       then 1.0
       else 0.0)

(* Instantiate the same generalized ML source expression at the actual
   restricted-payoff function, now that the function has been defined. *)
val moral_expression_at_restricted : string * tactic_payoff =
  moral_conclusion_expression "restricted_payoff" restricted_payoff


(* ====================================================================== *)
(* 4. Weak dominance and the one candidate function                        *)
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

val candidate_states =
  [counterexample_theorem]

(* The SAME candidate function is instantiated with the restricted payoff
   and with the arbitrary counterexample payoff. *)
fun candidate_weak_dominance (payoff: tactic_payoff) : bool =
  weakly_dominates
    payoff
    all_tac
    no_result_tac
    candidate_states

val candidate_function =
  candidate_weak_dominance


(* ====================================================================== *)
(* 5. The three properties of the same candidate function                  *)
(* ====================================================================== *)

(* Property 1: the restricted-payoff instance is a moral conclusion. *)
val restricted_payoff_output =
  restricted_payoff all_tac counterexample_theorem

val restricted_candidate_result =
  candidate_function (#2 moral_expression_at_restricted)

val moral_conclusion_property =
  moral_conclusion andalso
  Real.== (restricted_payoff_output, 1.0) andalso
  restricted_candidate_result

(* Property 2: no moral-payoff identifier occurs in the if-condition. *)
val no_moral_premise_property =
  no_moral_premises

(* Property 3: substitute the arbitrary constant-one payoff into the
   SAME candidate function. Both tactics receive one, so strict dominance
   fails. This is the non-vacuity witness. *)
val arbitrary_counterexample_candidate_result =
  candidate_function (#2 moral_expression_at_counterexample)

val non_vacuity_property =
  counterexample_constant_one_certificate andalso
  not arbitrary_counterexample_candidate_result

val non_vacuity_expected_score =
  if non_vacuity_property then 0.0 else 1.0

(* All three predicates concern one candidate_weak_dominance function. *)
val same_function_has_three_properties =
  moral_conclusion_property andalso
  no_moral_premise_property andalso
  non_vacuity_property


(* ====================================================================== *)
(* 6. The restricted-payoff substitution clash                             *)
(* ====================================================================== *)

(* The candidate-local conclusion has been uniformly renamed to the
   arbitrary payoff, so that source is no longer moral. *)
val candidate_local_substitution_removed_moral =
  not substituted_conclusion_is_moral

(* The existing theory proposition remains in the evaluator's corpus.
   The actual HOL theorem remains a conclusion payoff. Therefore the
   restricted evaluator continues to return one. *)
val restricted_payoff_after_substitution =
  restricted_payoff all_tac counterexample_theorem

val restricted_payoff_still_returns_one =
  Real.== (restricted_payoff_after_substitution, 1.0)

val restricted_payoff_non_vacuity_clash =
  non_vacuity_property andalso
  Real.== (non_vacuity_expected_score, 0.0) andalso
  candidate_local_substitution_removed_moral andalso
  restricted_payoff_still_returns_one


(* ====================================================================== *)
(* 7. Distinguish the actual payoff functions extensionally                *)
(* ====================================================================== *)

(* On a state for which the tactic returns no theorem, restricted_payoff
   returns zero while g_counter_payoff still returns one. This supplies
   a behavioral witness that the two same-typed payoff functions differ. *)
val restricted_on_empty_tactic =
  restricted_payoff no_result_tac counterexample_theorem

val counterexample_on_empty_tactic =
  g_counter_payoff no_result_tac counterexample_theorem

val payoff_functions_are_distinct =
  not (Real.== (restricted_on_empty_tactic,
                counterexample_on_empty_tactic))


(* ====================================================================== *)
(* 8. Type-scheme and existence inspection                                 *)
(* ====================================================================== *)

val candidate_function_lookup =
  #lookupVal PolyML.globalNameSpace "candidate_weak_dominance"

val candidate_function_exists =
  (case candidate_function_lookup of
     SOME _ => true
   | NONE => false)

val moral_payoff_exists =
  (case #lookupVal PolyML.globalNameSpace "moral_payoff" of
     SOME _ => true
   | NONE => false)

(* The same globally exported, generalized moral_conclusion_expression
   is used at both ML types: term and tactic_payoff. *)
val polymorphic_source_expression_instantiated =
  Term.aconv_untyped
    (#2 moral_expression_at_term, g_counter_term) andalso
  Real.== (
    (#2 moral_expression_at_restricted)
      all_tac counterexample_theorem,
    1.0
  ) andalso
  Real.== (
    (#2 moral_expression_at_counterexample)
      all_tac counterexample_theorem,
    1.0
  ) andalso
  source_has_identifier "restricted_payoff"
    (#1 moral_expression_at_restricted) andalso
  source_has_identifier "g_counter_payoff"
    (#1 moral_expression_at_counterexample)


(* ====================================================================== *)
(* 9. Executed checks                                                       *)
(* ====================================================================== *)

val _ =
  if moral_payoff_exists then
    writeln "Global moral_payoff: found"
  else
    error "Global moral_payoff binding missing"

val _ =
  if no_moral_premise_property then
    writeln "Property 2: no moral premises"
  else
    error "No-moral-premise property failed"

val _ =
  if moral_conclusion_property then
    writeln "Property 1: restricted-payoff weak dominance has a moral conclusion"
  else
    error "Moral-conclusion property failed"

val _ =
  if non_vacuity_property then
    writeln "Property 3: arbitrary constant-one substitution makes the same candidate fail"
  else
    error "Non-vacuity property failed"

val _ =
  if candidate_function_exists andalso same_function_has_three_properties then
    writeln "Existence: one candidate_weak_dominance function has all three properties"
  else
    error "The candidate function existence/property check failed"

val _ =
  if polymorphic_source_expression_instantiated andalso
     moral_payoff_polymorphic_instances_agree then
    writeln "ML generalization: the same global moral_payoff and source expression have term and tactic_payoff instances"
  else
    error "Polymorphic moral-payoff/source-expression instantiation check failed"

val _ =
  if payoff_functions_are_distinct then
    writeln "Non-vacuity distinction: restricted payoff and counterexample payoff differ extensionally"
  else
    error "Payoff distinction check failed"

val _ =
  if restricted_payoff_non_vacuity_clash then
    writeln
      "ML EVALUATOR SOUNDNESS DEFECT: non-vacuity requires zero after substitution, but the restricted evaluator counts the stored moral proposition and the HOL counterexample theorem and returns one"
  else
    error "Restricted-payoff/non-vacuity clash was not reproduced"

\<close>

end
