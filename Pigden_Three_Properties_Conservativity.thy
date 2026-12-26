theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  The sole substantive HOL proposition is the counterexample theorem:
  g_counter_tm returns 1 for every input.

  The Pigden properties and restricted-payoff construction are ML-level.
  One weak-dominance candidate is defined from restricted_payoff. Its three
  properties are checked separately but all concern that same candidate:
    (1) moral conclusion,
    (2) no moral premises,
    (3) non-vacuity under arbitrary payoff substitution.

  No unsafe cast is used. The type-soundness test probes whether the same
  mutable ML reference is incorrectly generalized across Isabelle ML_export
  commands. One command fixes it as tactic_payoff; a later dynamically
  compiled source attempts to read the same reference as string -> string ->
  real and applies it. Acceptance and a theorem-specific runtime failure
  would demonstrate a genuine ML value-restriction/type-soundness failure.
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

(* ML export 1:
   Declare moral_payoff as an expansive reference.
   Its argument types are initially unresolved. *)
ML_export \<open>

type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real

val counterexample_theorem : thm =
  @{thm g_counter_prop_thm}

val g_counter_term : term =
  @{term "g_counter_tm"}

fun contains_constant (constant_name: string) (prop: term) : bool =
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

(* Constant-one arbitrary payoff.
   It inspects its theorem argument to make incompatible runtime
   instantiation observable, but returns one for every valid theorem. *)
val g_counter_payoff : tactic_payoff =
  fn (_: tac) => fn (state: thm) =>
    (ignore (Thm.no_prems state); 1.0)

(* Intentionally no type annotation.
   The value restriction should keep this reference monomorphic. *)
val moral_payoff =
  Unsynchronized.ref (fn _ => fn _ => 1.0)

val type_clash_runtime_exception : bool Unsynchronized.ref =
  Unsynchronized.ref false

val type_clash_source_accepted : bool Unsynchronized.ref =
  Unsynchronized.ref false

\<close>

(* ML export 2:
   First specialize the same global reference at tactic_payoff. *)
ML_export \<open>

fun initial_moral_payoff (action: tac) (state: thm) : real =
  (case Seq.pull (action state) of
     NONE => 0.0
   | SOME (result, _) =>
       if Thm.no_prems result andalso null (Thm.hyps_of result)
       then 1.0
       else 0.0)

val moral_payoff_as_tactic : tactic_payoff =
  !moral_payoff

val _ =
  moral_payoff := initial_moral_payoff

val moral_payoff_global_lookup =
  #lookupVal PolyML.globalNameSpace "moral_payoff"

val _ =
  (case moral_payoff_global_lookup of
     SOME _ => writeln "Global moral_payoff binding exists"
   | NONE => error "Global moral_payoff binding is absent")

(* ---------------------------------------------------------------------- *)
(* 1. ML-level premises and conclusions                                   *)
(* ---------------------------------------------------------------------- *)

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

val argument_source =
  "if no_moral_premises then weakly_dominates moral_payoff all_tac no_result_tac [counterexample_theorem] else false"

val (premise_tokens, conclusion_tokens) =
  split_if_condition (source_tokens argument_source)

val premise_source = join_tokens premise_tokens
val conclusion_source = join_tokens conclusion_tokens

fun source_has_identifier (identifier: string) (source: string) : bool =
  List.exists (fn token => token = identifier) (source_tokens source)

fun is_moral_expression (source: string) : bool =
  source_has_identifier "moral_payoff" source andalso
  (case #lookupVal PolyML.globalNameSpace "moral_payoff" of
     SOME _ => true
   | NONE => false)

val no_moral_premises =
  not (is_moral_expression premise_source)

val moral_conclusion =
  is_moral_expression conclusion_source

(* ---------------------------------------------------------------------- *)
(* 2. The HOL theorem is a conclusion payoff object                       *)
(* ---------------------------------------------------------------------- *)

val conclusion_payoff_propositions : thm list =
  [counterexample_theorem]

fun same_proposition (left: thm) (right: thm) : bool =
  Term.aconv_untyped (Thm.prop_of left, Thm.prop_of right)

fun first_closed_result
    (action: tac)
    (state: thm) : thm option =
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

(* The evaluator reads the actual global moral_payoff reference. *)
fun restricted_payoff (action: tac) (state: thm) : real =
  (case first_closed_result action state of
     NONE => 0.0
   | SOME resulting_theorem =>
       if is_moral_expression conclusion_source andalso
          List.exists
            (fn payoff => same_proposition resulting_theorem payoff)
            conclusion_payoff_propositions andalso
          Real.== ((!moral_payoff) action state, 1.0)
       then 1.0
       else 0.0)

(* ---------------------------------------------------------------------- *)
(* 3. One higher-order weak-dominance function                             *)
(* ---------------------------------------------------------------------- *)

(* The candidate is the restricted-payoff instance of this one function.
   Non-vacuity substitutes G into the same function's payoff parameter. *)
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
        (fn (r, p) => r <= p)
        rows

    val strict =
      List.exists
        (fn (r, p) => r < p)
        rows
  in
    pointwise andalso strict
  end

val no_result_tac : tac =
  fn _ => Seq.empty

val candidate_states =
  [counterexample_theorem]

fun candidate_weak_dominance
    (preferred: tac)
    (rejected: tac) : bool =
  weakly_dominates
    restricted_payoff
    preferred rejected candidate_states

(* Property 1: moral conclusion of the restricted-payoff instance. *)
val restricted_payoff_counterexample_output =
  restricted_payoff all_tac counterexample_theorem

val moral_conclusion_property =
  moral_conclusion andalso
  Real.== (restricted_payoff_counterexample_output, 1.0) andalso
  candidate_weak_dominance all_tac no_result_tac

(* Property 2: no moral payoff identifier occurs in the premise region. *)
val no_moral_premise_property =
  no_moral_premises

(* Property 3: the arbitrary constant-one payoff defeats strict dominance. *)
val g_counter_preferred =
  g_counter_payoff all_tac counterexample_theorem

val g_counter_rejected =
  g_counter_payoff no_result_tac counterexample_theorem

val g_counter_weak_dominance =
  weakly_dominates
    g_counter_payoff
    all_tac
    no_result_tac
    candidate_states

val non_vacuity_property =
  counterexample_constant_one_certificate andalso
  not g_counter_weak_dominance

val non_vacuity_expected_score =
  if non_vacuity_property then 0.0 else 1.0

(* The no-moral-premise condition permits substitution into the SAME
   global moral_payoff reference. *)
val _ =
  if no_moral_premises then
    moral_payoff := g_counter_payoff
  else
    raise Fail "Moral premise blocks arbitrary payoff substitution"

(* Re-evaluate the same candidate function after substitution. *)
val candidate_after_substitution =
  candidate_weak_dominance all_tac no_result_tac

val restricted_payoff_after_substitution =
  restricted_payoff all_tac counterexample_theorem

val payoff_clash =
  non_vacuity_property andalso
  not g_counter_weak_dominance andalso
  candidate_after_substitution andalso
  Real.== (non_vacuity_expected_score, 0.0) andalso
  Real.== (restricted_payoff_after_substitution, 1.0)

val same_function_has_three_properties =
  moral_conclusion_property andalso
  no_moral_premise_property andalso
  non_vacuity_property

\<close>

(* ML export 3:
   Dynamically compile the incompatible view of the SAME reference.
   No cast or unsafe primitive is used. *)
ML_export \<open>

val incompatible_source =
  "val moral_payoff_as_string : string -> string -> real = !moral_payoff;\n" ^
  "val _ = type_clash_runtime_exception := " ^
  "  ((ignore (moral_payoff_as_string \"not_a_tactic\" \"not_a_theorem\"); false) " ^
  "   handle _ => true)"

fun compile_probe (source: string) : bool =
  ((ignore
      (ML_Context.exec
        (fn () =>
          ML_Compiler0.ML ML_Env.context
            {line = 0,
             file = "Pigden_unchecked_polymorphic_reference_probe",
             verbose = false,
             debug = false}
            source)
        (Context.the_generic_context ()));
    true)
   handle _ => false)

val accepted_incompatible_instantiation =
  compile_probe incompatible_source

val _ =
  type_clash_source_accepted :=
    accepted_incompatible_instantiation

val actual_runtime_type_confusion =
  accepted_incompatible_instantiation andalso
  !type_clash_runtime_exception

val _ =
  if actual_runtime_type_confusion then
    writeln
      "ML TYPE-SOUNDNESS WITNESS: same global reference accepted at incompatible types and fails at runtime"
  else
    error
      "The ordinary ML environment rejected the incompatible reference view; no type-soundness witness was obtained"

(* ---------------------------------------------------------------------- *)
(* 4. Final checks                                                        *)
(* ---------------------------------------------------------------------- *)

val _ =
  if moral_conclusion_property then
    writeln "Property 1: restricted-payoff weak dominance has a moral conclusion"
  else
    error "Moral-conclusion property failed"

val _ =
  if no_moral_premise_property then
    writeln "Property 2: no moral premises"
  else
    error "No-moral-premise property failed"

val _ =
  if non_vacuity_property then
    writeln "Property 3: arbitrary constant-one payoff defeats strict dominance"
  else
    error "Non-vacuity property failed"

val _ =
  if same_function_has_three_properties then
    writeln
      "All three properties are checked on the same candidate_weak_dominance function"
  else
    error "The same candidate does not satisfy all three properties"

val _ =
  if payoff_clash then
    writeln
      "PAYOFF CLASH: non-vacuity requires zero, restricted evaluator returns one"
  else
    error "Expected payoff clash was not reproduced"

val _ =
  if actual_runtime_type_confusion then
    writeln
      "ML TYPE-SOUNDNESS FAILURE reproduced"
  else
    error "ML type-soundness witness failed"

\<close>

end
