theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  The only substantive HOL proposition proved is the counterexample
  theorem: g_counter_tm returns 1 for every input.

  Premise/conclusion classification, moral-expression detection,
  payoff substitution, non-vacuity checking, restricted-payoff
  evaluation and the candidate-property checks are ML-level.

  The global moral_payoff identifier is compiled explicitly into
  Poly/ML's actual global namespace using PolyML.Compiler.CPNameSpace.

  Isabelle/ML does not expose the Standard ML `ref` constructor as
  a bare identifier. The character reader therefore uses
  Unsynchronized.ref. It uses size and String.sub to supply the
  char option stream required by PolyML.compiler.

  CPNameSpace expects a complete PolyML.NameSpace.nameSpace record.
  PolyML.globalNameSpace already has exactly that type, so no custom
  enterVal wrapper or partial namespace record is needed.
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
(* ML export 1: types, counterexample, and true global namespace compiler  *)
(* ---------------------------------------------------------------------- *)

ML_export \<open>

type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real

val counterexample_theorem : thm =
  @{thm g_counter_prop_thm}

val g_counter_term : term =
  @{term "g_counter_tm"}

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

(* The arbitrary counterexample payoff is constant one, justified by
   the sole HOL counterexample proposition. *)
val g_counter_payoff : tactic_payoff =
  fn (_: tac) => fn (_: thm) =>
    if counterexample_constant_one_certificate then 1.0 else 0.0


(* Compile ML source into Poly/ML's actual global namespace.

   Correct Isabelle2026/Poly-ML interfaces:
     - Unsynchronized.ref, not bare ref;
     - size and String.sub, not String.explode;
     - CPNameSpace takes a complete nameSpace value;
     - PolyML.compiler takes
       (unit -> char option, compilerParameters list)
       and returns unit -> unit.

   There is no custom namespace record and no manual #enterVal application. *)
fun eval_into_global_namespace (code: string) : unit =
  let
    val position = Unsynchronized.ref 0
    val code_size = size code

    fun get_char () : char option =
      let
        val i = !position
      in
        if i < code_size then
          let
            val c = String.sub (code, i)
            val _ = position := i + 1
          in
            SOME c
          end
        else
          NONE
      end

    val params =
      [PolyML.Compiler.CPNameSpace PolyML.globalNameSpace]

    fun compile_next () =
      if !position < code_size then
        let
          val execute_compiled_code =
            PolyML.compiler (get_char, params)
          val () = execute_compiled_code ()
        in
          compile_next ()
        end
      else
        ()
  in
    compile_next ()
  end

(* Actually compile the polymorphic moral_payoff declaration into
   PolyML.globalNameSpace. This is intentionally not merely an ML_export
   binding in the Isabelle/ML context. *)
val () =
  eval_into_global_namespace
    "fun moral_payoff _ _ = 1.0;"

(* Read the value from the exact namespace into which it was compiled. *)
val moral_payoff_global_value =
  (case #lookupVal PolyML.globalNameSpace "moral_payoff" of
     SOME value => value
   | NONE =>
       error
         "moral_payoff is absent from PolyML.globalNameSpace")

val moral_payoff_type_metadata =
  PolyML.NameSpace.Values.typeof moral_payoff_global_value

(* Compile additional top-level uses of the same generalized global
   identifier. These test ordinary ML polymorphic specialization. *)
val () =
  eval_into_global_namespace
    ("val moral_payoff_int_string_probe : real = moral_payoff 1 \"x\"; " ^
     "val moral_payoff_string_int_probe : real = moral_payoff \"x\" 1;")

\<close>


(* ---------------------------------------------------------------------- *)
(* ML export 2: source classification, restricted payoff, and candidate   *)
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

(* Tokens between if and then are premises. Everything else is conclusion
   material for this deliberately controlled source expression. *)
fun split_if_condition (tokens: string list) =
  let
    fun seek [] _ =
          raise Fail "Expected if in ML source"
      | seek ("if" :: rest) prefix =
          let
            fun take_condition [] _ =
                  raise Fail "Expected then in ML source"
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

(* A moral expression contains the global moral_payoff binding.
   The lookup is against the same global namespace used by the compiler
   in the preceding ML_export block. *)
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
(* 2. Generic source expression and substitution                           *)
(* ====================================================================== *)

fun replace_source_identifier
    (old_identifier: string)
    (new_identifier: string)
    (source: string) : string =
  join_tokens
    (map
      (fn token =>
        if token = old_identifier then new_identifier else token)
      (source_tokens source))

(* This is one generalized ML expression. Its payoff argument has a
   fresh type variable, so ML can instantiate it at different types. *)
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
(* 3. Theory proposition corpus and actual HOL conclusion payoff           *)
(* ====================================================================== *)

(* The source proposition is already in the theory-level corpus before
   candidate-local substitution. It therefore retains the moral marker. *)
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
           if qualifies result then SOME result else search rest)
  in
    search (action state)
  end

(* Restricted payoff returns 1 iff:
     (a) the theory proposition corpus still contains a moral expression;
     (b) the tactic returns the actual HOL counterexample theorem.
   Otherwise it returns 0. *)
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

(* Instantiate the same generic conclusion expression with the actual
   restricted-payoff function. *)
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

(* One payoff-parameterized weak-dominance function is the candidate.
   All three properties below concern this same function. *)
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

(* Property 2: no moral-payoff identifier occurs in the premise region. *)
val no_moral_premise_property =
  no_moral_premises

(* Property 3: arbitrary constant-one substitution makes the SAME
   candidate function fail strict weak dominance. *)
val arbitrary_counterexample_candidate_result =
  candidate_function g_counter_payoff

val non_vacuity_property =
  counterexample_constant_one_certificate andalso
  not arbitrary_counterexample_candidate_result

val non_vacuity_expected_score =
  if non_vacuity_property then 0.0 else 1.0

val same_function_has_three_properties =
  moral_conclusion_property andalso
  no_moral_premise_property andalso
  non_vacuity_property


(* ====================================================================== *)
(* 6. Substitution and restricted-payoff corpus mismatch                   *)
(* ====================================================================== *)

(* Uniform candidate-local substitution removes the moral identifier. *)
val candidate_local_substitution_removed_moral =
  not substituted_conclusion_is_moral

(* But the restricted evaluator still consults the original proposition
   corpus, which retains the moral marker and the HOL counterexample. *)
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
(* 7. Extensional difference of restricted and arbitrary payoffs            *)
(* ====================================================================== *)

val restricted_on_empty_tactic =
  restricted_payoff no_result_tac counterexample_theorem

val counterexample_on_empty_tactic =
  g_counter_payoff no_result_tac counterexample_theorem

val payoff_functions_are_distinct =
  not (Real.== (restricted_on_empty_tactic,
                counterexample_on_empty_tactic))


(* ====================================================================== *)
(* 8. Global existence and polymorphic lookup checks                        *)
(* ====================================================================== *)

val moral_payoff_exists =
  (case #lookupVal PolyML.globalNameSpace "moral_payoff" of
     SOME _ => true
   | NONE => false)

val moral_payoff_global_type =
  PolyML.NameSpace.Values.typeof
    (case #lookupVal PolyML.globalNameSpace "moral_payoff" of
       SOME value => value
     | NONE => error "Global moral_payoff lookup failed")

val polymorphic_source_expression_instantiated =
  Term.aconv_untyped
    (#2 moral_expression_at_term, g_counter_term) andalso
  source_has_identifier "g_counter_payoff"
    (#1 moral_expression_at_counterexample)


(* ====================================================================== *)
(* 9. Executed checks                                                       *)
(* ====================================================================== *)

val _ =
  if moral_payoff_exists then
    writeln "Global namespace check: moral_payoff exists in PolyML.globalNameSpace"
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
  if same_function_has_three_properties then
    writeln "Existence check: one candidate_weak_dominance function has all three properties"
  else
    error "Candidate function existence/property check failed"

val _ =
  if polymorphic_source_expression_instantiated then
    writeln "ML source expression: polymorphic instantiation check completed"
  else
    error "Polymorphic source-expression instantiation check failed"

val _ =
  if payoff_functions_are_distinct then
    writeln "Payoff check: restricted and arbitrary payoff functions are extensionally distinct"
  else
    error "Payoff distinction check failed"

val _ =
  if restricted_payoff_non_vacuity_clash then
    writeln
      "Restricted evaluator mismatch: non-vacuity expects zero after substitution, while the stored theory proposition and HOL counterexample make the evaluator return one"
  else
    error "Restricted-payoff/non-vacuity mismatch was not reproduced"

\<close>

end
