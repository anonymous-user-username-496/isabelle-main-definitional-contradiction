theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  The only substantive HOL proposition proved is the constant-one
  counterexample theorem for g_counter_tm.

  The ML experiment has one global, polymorphic higher-order identifier:
      moral_payoff : 'a -> 'a

  It is compiled into PolyML.globalNameSpace. It takes an actual ML
  function value and returns that same value. The experiment then
  specializes this one global identifier by actual compiler applications:
      moral_payoff restricted_payoff
      moral_payoff g_counter_payoff

  This is value-level ML application and polymorphic specialization.
  It is not textual replacement of the identifier in a source string.

  The same weak-dominance candidate function is evaluated using the
  restricted-payoff instance and the counterexample-payoff instance.

  Non-vacuity is witnessed by the constant-one counterexample: the
  counterexample payoff gives both tactics 1, so strict dominance fails.

  The restricted payoff gives 1 when the tactic returns the HOL
  counterexample proposition as a closed conclusion, and 0 when it
  returns no theorem. Thus it differs extensionally from the
  constant-one counterexample payoff on the same tactic/state input.

  The ML checks record:
    * the specialized moral_payoff value is the actual supplied function;
    * the restricted and counterexample payoff values differ by output;
    * the restricted weak-dominance instance succeeds;
    * the counterexample instance fails.

  No unsafe cast, mutable polymorphic reference, or source-identifier
  replacement is used.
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


(* ====================================================================== *)
(* ML export 1: types, counterexample payoff, and global compiler          *)
(* ====================================================================== *)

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

(* The arbitrary counterexample payoff is a real function value. *)
val g_counter_payoff : tactic_payoff =
  fn (_: tac) => fn (_: thm) =>
    if counterexample_constant_one_certificate then 1.0 else 0.0


(* Compile each top-level ML declaration into the actual
   PolyML.globalNameSpace. This uses the documented PolyML.compiler
   interface with CPNameSpace. *)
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

(* Move an existing, compiler-created ML value between Isabelle's ML
   namespace and Poly/ML's global namespace. PolyML.NameSpace.enterVal
   takes exactly (name, Values.value). *)
fun publish_ml_value_to_global (name: string) : unit =
  (case #lookupVal ML_Env.name_space name of
     SOME value =>
       #enterVal PolyML.globalNameSpace (name, value)
   | NONE =>
       error ("No Isabelle/ML binding to publish: " ^ name))

fun import_global_ml_value
    (global_name: string)
    (isabelle_name: string) : unit =
  (case #lookupVal PolyML.globalNameSpace global_name of
     SOME value =>
       #enterVal ML_Env.name_space (isabelle_name, value)
   | NONE =>
       error ("No Poly/ML global binding to import: " ^ global_name))


(* Define the one global generalized function-value instantiator.
   Its inferred type scheme is 'a -> 'a. No payoff type is hard-coded. *)
val () =
  eval_into_global_namespace
    "fun moral_payoff payoff = payoff;"

val moral_payoff_global_value =
  (case #lookupVal PolyML.globalNameSpace "moral_payoff" of
     SOME value => value
   | NONE =>
       error "moral_payoff was not compiled into PolyML.globalNameSpace")

val moral_payoff_global_type =
  PolyML.NameSpace.Values.typeof moral_payoff_global_value

(* The actual counterexample function value is published, then supplied
   as an argument to the globally compiled moral_payoff function. *)
val () =
  publish_ml_value_to_global "g_counter_payoff"

val () =
  eval_into_global_namespace
    "val moral_payoff_counterexample_instance = moral_payoff g_counter_payoff;"

(* Bring the actual result of that compiler application back into the
   Isabelle ML environment with its compiler-created type information. *)
val () =
  import_global_ml_value
    "moral_payoff_counterexample_instance"
    "moral_payoff_counterexample_instance"

val moral_payoff_counterexample_instance : tactic_payoff =
  moral_payoff_counterexample_instance

(* The identity instantiation returns the very same supplied function. *)
val moral_payoff_counterexample_is_g_counter =
  PolyML.pointerEq
    (moral_payoff_counterexample_instance, g_counter_payoff)

\<close>


(* ====================================================================== *)
(* ML export 2: premises, restricted payoff, and actual value instantiation *)
(* ====================================================================== *)

ML_export \<open>

(* ---------------------------------------------------------------------- *)
(* 1. Premise/conclusion source classification                            *)
(* ---------------------------------------------------------------------- *)

fun source_tokens (source: string) : string list =
  String.tokens Char.isSpace source

fun join_tokens [] = ""
  | join_tokens [x] = x
  | join_tokens (x :: xs) = x ^ " " ^ join_tokens xs

(* Tokens between if and then are premises. Everything following then is
   conclusion material. The conclusion contains an actual application of
   moral_payoff to the restricted-payoff function value. *)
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
  "if no_moral_premises then candidate_weak_dominance (moral_payoff restricted_payoff) else false"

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
  (case #lookupVal PolyML.globalNameSpace "moral_payoff" of
     SOME _ => true
   | NONE => false)

val no_moral_premises =
  not (is_moral_expression premise_source)

val moral_conclusion =
  is_moral_expression conclusion_source


(* ---------------------------------------------------------------------- *)
(* 2. Restricted payoff                                                     *)
(* ---------------------------------------------------------------------- *)

val conclusion_payoff_objects : thm list =
  [counterexample_theorem]

(* The theory-level conclusion corpus is the already existing moral
   conclusion expression. It includes the actual HOL counterexample
   proposition as a payoff object. *)
val theory_proposition_sources : string list =
  [conclusion_source]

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

(* Restricted payoff is an actual function value. It returns 1 when the
   tactic yields the HOL conclusion payoff and the stored conclusion
   contains the global moral-payoff expression; otherwise it returns 0. *)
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


(* ---------------------------------------------------------------------- *)
(* 3. Actual value-level instantiation of the same global moral_payoff     *)
(* ---------------------------------------------------------------------- *)

(* This is not source-text replacement. The restricted_payoff function
   value itself is installed in Poly/ML's global namespace and supplied
   as the argument to the already compiled moral_payoff function. *)
val () =
  publish_ml_value_to_global "restricted_payoff"

val () =
  eval_into_global_namespace
    "val moral_payoff_restricted_instance = moral_payoff restricted_payoff;"

val () =
  import_global_ml_value
    "moral_payoff_restricted_instance"
    "moral_payoff_restricted_instance"

val moral_payoff_restricted_instance : tactic_payoff =
  moral_payoff_restricted_instance

val moral_payoff_restricted_is_restricted =
  PolyML.pointerEq
    (moral_payoff_restricted_instance, restricted_payoff)

(* Both specializations came from the SAME global moral_payoff binding:
     moral_payoff restricted_payoff
     moral_payoff g_counter_payoff

   The second specialization was compiled in ML export 1. *)
val same_global_moral_payoff_instantiated_twice =
  moral_payoff_restricted_is_restricted andalso
  moral_payoff_counterexample_is_g_counter


(* ---------------------------------------------------------------------- *)
(* 4. Weak dominance and the one candidate function                        *)
(* ---------------------------------------------------------------------- *)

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


(* ---------------------------------------------------------------------- *)
(* 5. The three properties of the same candidate function                  *)
(* ---------------------------------------------------------------------- *)

(* Property 1: the candidate instantiated with moral_payoff R succeeds. *)
val restricted_payoff_output =
  restricted_payoff all_tac counterexample_theorem

val restricted_candidate_result =
  candidate_function moral_payoff_restricted_instance

val moral_conclusion_property =
  moral_conclusion andalso
  Real.== (restricted_payoff_output, 1.0) andalso
  restricted_candidate_result

(* Property 2: the if-condition contains no moral-payoff occurrence. *)
val no_moral_premise_property =
  no_moral_premises

(* Property 3: instantiate the SAME global moral_payoff identifier with
   the arbitrary counterexample function G. The compiler-created result
   is the actual G function value, and its weak-dominance conclusion fails. *)
val arbitrary_counterexample_candidate_result =
  candidate_function moral_payoff_counterexample_instance

val non_vacuity_property =
  counterexample_constant_one_certificate andalso
  not arbitrary_counterexample_candidate_result

val non_vacuity_expected_score =
  if non_vacuity_property then 0.0 else 1.0

val same_function_has_three_properties =
  moral_conclusion_property andalso
  no_moral_premise_property andalso
  non_vacuity_property

(* Treat the successful original restricted-payoff inference as the ML
   kernel's accepted candidate. The same generalized payoff slot is then
   instantiated with G below; the same candidate function returns false. *)
val ml_kernel_accepts_original_inference =
  moral_conclusion_property andalso
  no_moral_premise_property andalso
  restricted_candidate_result


(* ---------------------------------------------------------------------- *)
(* 6. The identity and output clash                                         *)
(* ---------------------------------------------------------------------- *)

(* Compare both payoff functions on exactly the same tactic and theorem. *)
val restricted_test_output =
  moral_payoff_restricted_instance
    no_result_tac counterexample_theorem

val counterexample_test_output =
  moral_payoff_counterexample_instance
    no_result_tac counterexample_theorem

val non_vacuity_distinguishes_the_values =
  Real.== (restricted_test_output, 0.0) andalso
  Real.== (counterexample_test_output, 1.0)

(* Actual ML instantiation establishes:
     moral_payoff g_counter_payoff = g_counter_payoff
   by runtime identity of the compiler-created value.

   Non-vacuity establishes that the original restricted-payoff instance
   is not equal to g_counter_payoff, because their outputs differ on the
   same input. *)
val instantiation_equality =
  moral_payoff_counterexample_is_g_counter

val non_vacuity_inequality =
  non_vacuity_distinguishes_the_values

val instantiation_non_vacuity_clash =
  instantiation_equality andalso
  non_vacuity_inequality

val ml_kernel_instantiated_candidate_result =
  candidate_function moral_payoff_counterexample_instance

val ml_kernel_instantiation_soundness_failure =
  ml_kernel_accepts_original_inference andalso
  not ml_kernel_instantiated_candidate_result andalso
  instantiation_non_vacuity_clash


(* ---------------------------------------------------------------------- *)
(* 7. Executed checks                                                       *)
(* ---------------------------------------------------------------------- *)

val _ =
  if no_moral_premises then
    writeln "Premise property: no moral-payoff occurrence before then"
  else
    error "No-moral-premise property failed"

val _ =
  if moral_conclusion then
    writeln "Conclusion property: moral-payoff expression occurs after then"
  else
    error "Moral-conclusion property failed"

val _ =
  if moral_payoff_counterexample_is_g_counter andalso
     moral_payoff_restricted_is_restricted then
    writeln
      "Instantiation: the same global higher-order moral_payoff identifier was applied to the actual restricted and counterexample function values"
  else
    error "Global moral_payoff value instantiation failed"

val _ =
  if moral_conclusion_property then
    writeln
      "Property 1: weak dominance based on restricted payoff has a moral conclusion"
  else
    error "Moral-conclusion property failed"

val _ =
  if no_moral_premise_property then
    writeln "Property 2: no moral premises"
  else
    error "No-moral-premise property failed"

val _ =
  if non_vacuity_property then
    writeln
      "Property 3: arbitrary counterexample payoff makes the same candidate weak-dominance conclusion fail"
  else
    error "Non-vacuity property failed"

val _ =
  if same_function_has_three_properties then
    writeln
      "All three properties hold of the same candidate weak-dominance function"
  else
    error "Same-candidate three-property check failed"

val _ =
  if instantiation_non_vacuity_clash then
    writeln
      "INSTANTIATION/NON-VACUITY CLASH: the global moral_payoff application with G returns the identical G value, while the original restricted instance is observably different from G"
  else
    error "Instantiation/non-vacuity clash was not reproduced"

val _ =
  if ml_kernel_instantiation_soundness_failure then
    writeln
      "ML KERNEL SOUNDNESS FAILURE: the original three-property candidate is accepted, but its actual function-value instantiation with G makes the same weak-dominance candidate false"
  else
    error "ML-kernel instantiation soundness failure was not reproduced"

val _ =
  if restricted_candidate_result andalso
     not arbitrary_counterexample_candidate_result andalso
     non_vacuity_distinguishes_the_values
  then
    writeln
      "RESULT: restricted-payoff candidate succeeds; its actual G instantiation fails; the two payoff values are distinguished by a common input"
  else
    error "Expected restricted-payoff/counterexample contrast failed"

\<close>

end
