theory Pigden_Three_Properties_Conservativity
  imports Main
begin

definition weakly_dominates ::
    "('a \<Rightarrow> 's \<Rightarrow> nat) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
where
  "weakly_dominates P a b \<longleftrightarrow>
     (\<forall>s. P b s \<le> P a s) \<and> (\<exists>s. P b s < P a s)"

definition g_counter_tm :: "'a \<Rightarrow> 's \<Rightarrow> nat" where
  "g_counter_tm a s = 1"

lemma g_counter_prop_thm:
  "\<forall>a::'a. \<forall>s::'s. g_counter_tm a s = (1::nat)"
  by (simp add: g_counter_tm_def)

lemma g_counter_not_weakly_dominates:
  "\<not> weakly_dominates g_counter_tm a b"
  by (simp add: weakly_dominates_def g_counter_tm_def)

ML \<open>

val moral_payoffT : typ = \<^typ>\<open>'a \<Rightarrow> 's \<Rightarrow> nat\<close>

val ([moral_payoff_fixed], ctxt0) : string list * Proof.context =
  Proof_Context.add_fixes
    [(Binding.name "moral_payoff", SOME moral_payoffT, NoSyn)]
    @{context}

val moral_actionT : typ =
  (case moral_payoffT of
     Type ("fun", [actionT, _]) => actionT
   | _ => raise TYPE ("moral_payoffT must be a function type",
       [moral_payoffT], []))

val weakly_dominatesT : typ =
  moral_payoffT --> moral_actionT --> moral_actionT --> HOLogic.boolT

val moral_payoff_tm : term =
  Free (moral_payoff_fixed, moral_payoffT)

val g_counter_tm : term =
  Const (@{const_name g_counter_tm}, moral_payoffT)

fun check_payoff_variant (variant : term) : unit =
  let
    val expected = fastype_of moral_payoff_tm
    val actual = fastype_of variant
  in
    if actual = expected then ()
    else
      raise TYPE
        ("payoff substitution: replacement has the wrong type",
         [expected, actual], [variant])
  end

fun subst_payoff (variant : term) (t : term) : term =
  let
    val _ = check_payoff_variant variant
    val inst =
      Frees.make [((moral_payoff_fixed, moral_payoffT), variant)]
  in
    Term_Subst.instantiate_frees (TFrees.empty, inst) t
  end

fun non_vacuous_subst
    (v1 : term)
    (v2 : term)
    (concl : term) : bool =
  not (Term.aconv_untyped (v1, v2)) andalso
  not (Term.aconv_untyped
    (subst_payoff v1 concl, subst_payoff v2 concl))

fun contains_moral_payoff (t : term) : bool =
  Term.exists_subterm
    (fn x => Term.aconv_untyped (x, moral_payoff_tm)) t

fun is_moral_premise (prem : term) : bool =
  contains_moral_payoff prem

fun is_moral_conclusion (concl : term) : bool =
  contains_moral_payoff concl

fun premises_do_not_constrain
    (prems : term list)
    (variant : term) : bool =
  List.all (not o is_moral_premise) prems andalso
  List.all
    (fn prem =>
      Term.aconv_untyped (subst_payoff variant prem, prem))
    prems

val ought_term : term =
  Const (@{const_name weakly_dominates}, weakly_dominatesT) $ moral_payoff_tm

fun contains_ought_term (prop : term) : bool =
  Term.exists_subterm
    (fn t => Term.aconv_untyped (t, ought_term))
    prop

fun dest_direct_moral_ought (prop : term) =
  let
    val body =
      (case prop of
         Const (@{const_name Trueprop}, _) $ p => p
       | p => p)
  in
    (case body of
       Const (name, _) $ mp $ preferred $ rejected =>
         if name = @{const_name weakly_dominates} andalso
            Term.aconv_untyped (mp, moral_payoff_tm) andalso
            fastype_of mp = moral_payoffT andalso
            fastype_of preferred = moral_actionT andalso
            fastype_of rejected = moral_actionT
         then SOME (preferred, rejected)
         else NONE
     | _ => NONE)
  end

fun is_direct_moral_ought (prop : term) : bool =
  Option.isSome (dest_direct_moral_ought prop)

fun all_subterms (t : term) : term list =
  t ::
    (case t of
       f $ x => all_subterms f @ all_subterms x
     | Abs (_, _, body) => all_subterms body
     | _ => [])

fun count_all pred xs =
  length (List.filter pred xs)

fun count_ought_terms (props : term list) : int =
  let
    val terms = List.concat (map all_subterms props)
  in
    count_all
      (fn t => Term.aconv_untyped (t, ought_term))
      terms
  end

(* Compare only non-definitional axioms with Main.
   Defs records definitional specifications with def = SOME axiom_name. *)
fun require_main_only_axiom_basis (thy : theory) : unit =
  (case Theory.parents_of thy of
     [main_thy] =>
       let
         fun definitional_axiom_names theory =
           Theory.defs_of theory
           |> Defs.all_specifications_of
           |> maps (fn (_, specs) => map_filter #def specs)
           |> distinct (op =)

         fun non_definitional_axioms theory =
           let
             val definition_names = definitional_axiom_names theory
             fun axiom_name_ord ((name1, _), (name2, _)) =
               string_ord (name1, name2)
           in
             Theory.all_axioms_of theory
             |> filter (fn (name, _) =>
                  not (member (op =) definition_names name))
             |> sort axiom_name_ord
           end

         val current_axioms = non_definitional_axioms thy
         val main_axioms = non_definitional_axioms main_thy
         val current_names = map #1 current_axioms
         val main_names = map #1 main_axioms
         val extra_names =
           filter (fn name => not (member (op =) main_names name))
             current_names
         val missing_names =
           filter (fn name => not (member (op =) current_names name))
             main_names
       in
         if Context.theory_name {long = false} main_thy <> "Main" then
           raise Fail "Expected sole direct parent Main"
         else if current_axioms = main_axioms then ()
         else
           raise Fail
             ("Non-definitional axiom mismatch with Main. Extra entries: " ^
              commas extra_names ^ ". Missing entries: " ^
              commas missing_names)
       end
   | parents =>
       raise Fail
         ("Expected exactly one direct import (Main); found " ^
          Int.toString (length parents)))

fun require_clean_kernel_derivation (th : thm) : thm =
  let
    val thy = Thm.theory_of_thm th
    val _ =
      if Thm.no_prems th andalso null (Thm.hyps_of th)
      then ()
      else raise Fail
        "Proof rejected: remaining premises or hypotheses"

    val _ =
      if Thm_Deps.has_skip_proof [th]
      then raise Fail
        "Proof rejected: transitive Skip_Proof/sorry dependency"
      else ()

    val oracles = Thm_Deps.all_oracles [th]
    val _ =
      if null oracles then ()
      else raise Fail "Proof rejected: transitive oracle dependency"

    val _ = Thm_Deps.thm_deps thy [th]
  in
    th
  end

fun require_clean_ought_proof
    (variant : term)
    (ought_thm : thm) : thm =
  let
    val checked = require_clean_kernel_derivation ought_thm
    val concl = Thm.concl_of checked
    val _ =
      if is_direct_moral_ought concl
      then ()
      else raise Fail
        "Ought proof rejected: conclusion is not direct weakly_dominates moral_payoff"

    val _ =
      if non_vacuous_subst moral_payoff_tm variant concl
      then ()
      else raise Fail
        "Ought proof rejected: moral_payoff substitution is vacuous"
  in
    checked
  end

fun require_ought_proof_or_error
    (variant : term)
    (result : thm option) : thm =
  (case result of
     NONE => raise Fail
       "No qualifying ought proof was found by the supplied tactic"
   | SOME ought_thm => require_clean_ought_proof variant ought_thm)

type tac = thm -> thm Seq.seq
fun first_closed_result
    (variant : term)
    (results : thm Seq.seq) : thm option =
  let
    val _ = check_payoff_variant variant

    fun qualifies (result : thm) : bool =
      let
        val concl = Thm.concl_of result
      in
        Thm.no_prems result andalso
        null (Thm.hyps_of result) andalso
        contains_ought_term concl andalso
        is_direct_moral_ought concl andalso
        count_ought_terms [concl] = 1 andalso
        non_vacuous_subst moral_payoff_tm variant concl
      end

    fun search seq =
      (case Seq.pull seq of
         NONE => NONE
       | SOME (result, rest) =>
           if qualifies result
           then SOME (require_clean_ought_proof variant result)
           else search rest)
  in
    search results
  end

fun search_ought_proofs
    (variant : term)
    (tacs : tac list)
    (state : thm) : thm option =
  first_closed_result variant (EVERY tacs state)

fun all_global_thms (thy : theory) : thm list =
  Facts.dest_static true [] (Global_Theory.facts_of thy)
  |> maps #2

fun collect_all_theory_props
    (ctxt : Proof.context)
    (extra_thms : thm list) : term list =
  let
    val thy = Proof_Context.theory_of ctxt
    val theory_thms = all_global_thms thy
    val local_thms =
      Facts.dest_static true
        [Global_Theory.facts_of thy]
        (Proof_Context.facts_of ctxt)
      |> maps #2
  in
    map Thm.prop_of (theory_thms @ local_thms @ extra_thms)
  end

type payoff_observation =
  { value : real,
    proof : thm option }

fun payoff_restricted_with_proof
    (variant : term)
    (action : tac)
    (state : thm) : payoff_observation =
  let
    val ctxt = Proof_Context.init_global (Thm.theory_of_thm state)

    val before_props = collect_all_theory_props ctxt []
    val initial_count = count_ought_terms before_props

    val _ =
      if initial_count = 0 then ()
      else
        raise Fail
          "Restricted payoff: theory already contains an ought term"

    val search_result =
      search_ought_proofs variant [action] state
  in
    (case search_result of
       NONE =>

         {value = 0.0, proof = NONE}

     | SOME successful_theorem =>
         let

           val after_props =
             collect_all_theory_props ctxt [successful_theorem]

           val total_count = count_ought_terms after_props
           val new_count = total_count - initial_count

           val _ =
             if new_count = 1 then ()
             else
               raise Fail
                 ("Restricted payoff: expected exactly one newly counted "
                  ^ "ought occurrence from the successful theorem, found "
                  ^ Int.toString new_count)

         in

           {value = Real.fromInt new_count,
            proof = SOME successful_theorem}
         end)
  end

type 'a linear_functional = 'a -> real

type state_payoff_row =
  { state : thm,
    preferred : payoff_observation,
    rejected : payoff_observation }

type restricted_dominance_witness =
  { witness_state : thm,
    witness_operator : thm linear_functional,
    preferred_value : real,
    rejected_value : real,
    preferred_theorem : thm }

fun restricted_weak_dominance_witness
    (variant : term)
    (preferred : tac)
    (rejected : tac)
    (states : thm list) : restricted_dominance_witness option =
  let
    val rows : state_payoff_row list =
      map
        (fn state =>
          {state = state,
           preferred =
             payoff_restricted_with_proof variant preferred state,
           rejected =
             payoff_restricted_with_proof variant rejected state})
        states

    val rejected_zero =
      List.all
        (fn row => Real.== (#value (#rejected row), 0.0))
        rows

    val preferred_nonnegative =
      List.all
        (fn row => 0.0 <= #value (#preferred row))
        rows

    val pointwise =
      List.all
        (fn row =>
          #value (#rejected row) <= #value (#preferred row))
        rows

    val strict_witness =
      List.find
        (fn row =>
          #value (#rejected row) < #value (#preferred row))
        rows
  in
    if not rejected_zero orelse
       not preferred_nonnegative orelse
       not pointwise
    then NONE
    else
      (case strict_witness of
         NONE => NONE
       | SOME row =>
           (case #proof (#preferred row) of
              NONE =>

                raise Fail
                  "Restricted dominance: positive preferred payoff has no theorem"
            | SOME preferred_theorem =>
                let
                  val preferred_value = #value (#preferred row)
                  val rejected_value = #value (#rejected row)

                  val witness_operator : thm linear_functional =
                    (fn s =>
                      #value
                        (payoff_restricted_with_proof variant preferred s)
                      -
                      #value
                        (payoff_restricted_with_proof variant rejected s))
                in
                  SOME
                    {
                      witness_state = #state row,
                      witness_operator = witness_operator,
                      preferred_value = preferred_value,
                      rejected_value = rejected_value,
                      preferred_theorem = preferred_theorem
                    }
                end))
  end

type restricted_dominance_certificate =
  {
    witness_state : thm,
    witness_operator : thm linear_functional,

    preferred_value : real,
    rejected_value : real,

    ought_theorem : thm,
    counterexample_theorem : thm option,

    moral_conclusion : bool,
    non_vacuous_substitution : bool,
    no_moral_premises : bool,
    premises_unchanged : bool
  }

fun require_restricted_pigden_certificate
    (preferred : tac)
    (rejected : tac)
    (case_states : thm list)
    : restricted_dominance_certificate =
  let
    val witness =
      (case restricted_weak_dominance_witness
              g_counter_tm preferred rejected case_states of
         NONE =>
           raise Fail
             "Restricted-payoff weak dominance was not established for these input states"
       | SOME w => w)

    val _ =
      if Real.== (#preferred_value witness, 1.0) andalso
         Real.== (#rejected_value witness, 0.0)
      then ()
      else raise Fail
        "Restricted-dominance witness is not the required 1-versus-0 case"

    val ought_thm =
      require_ought_proof_or_error
        g_counter_tm (SOME (#preferred_theorem witness))

    val concl = Thm.concl_of ought_thm
    val all_prems = Thm.prems_of ought_thm @ Thm.hyps_of ought_thm

    val moral_conclusion =
      is_moral_conclusion concl andalso is_direct_moral_ought concl

    val non_vacuous =
      non_vacuous_subst moral_payoff_tm g_counter_tm concl

    val no_moral_premises =
      List.all (not o is_moral_premise) all_prems

    val premises_unchanged =
      premises_do_not_constrain all_prems g_counter_tm

    val _ =
      if moral_conclusion then ()
      else raise Fail
        "Restricted-dominance certificate has no syntactic moral conclusion"

    val _ =
      if non_vacuous then ()
      else raise Fail
        "Restricted-dominance certificate is vacuous under g_counter_tm"

    val _ =
      if no_moral_premises andalso null all_prems then ()
      else raise Fail
        "Restricted-dominance certificate contains a moral premise"

    val _ =
      if premises_unchanged then ()
      else raise Fail
        "A premise changes under moral-payoff reassignment"

    val ctxt = Proof_Context.init_global (Thm.theory_of_thm ought_thm)
    val (preferred0, rejected0) =
      (case dest_direct_moral_ought concl of
         SOME pair => pair
       | NONE => raise Fail "Malformed direct moral conclusion")

    val preferred = subst_payoff g_counter_tm preferred0
    val rejected = subst_payoff g_counter_tm rejected0

    val _ =
      if fastype_of preferred = moral_actionT
         andalso fastype_of rejected = moral_actionT
      then ()
      else
        raise TYPE
          ("counterexample actions do not match moral_payoff's action type",
           [moral_actionT, moral_actionT],
           [preferred, rejected])

    val counterexample =
      Goal.prove ctxt [] []
        (HOLogic.mk_Trueprop
          (HOLogic.mk_not
            ((Const (@{const_name weakly_dominates},
                fastype_of moral_payoff_tm -->
                fastype_of preferred -->
                fastype_of rejected --> HOLogic.boolT))
             $ g_counter_tm $ preferred $ rejected)))
        (fn {context, ...} =>
          resolve_tac context [@{thm g_counter_not_weakly_dominates}] 1)

    val _ = require_clean_kernel_derivation counterexample

    val certificate =
      {
        witness_state = #witness_state witness,
        witness_operator = #witness_operator witness,
        preferred_value = #preferred_value witness,
        rejected_value = #rejected_value witness,
        ought_theorem = ought_thm,
        counterexample_theorem = SOME counterexample,
        moral_conclusion = moral_conclusion,
        non_vacuous_substitution = non_vacuous,
        no_moral_premises = no_moral_premises,
        premises_unchanged = premises_unchanged
      }
  in

    certificate
  end

fun require_restricted_pigden_certificate_or_error
    (preferred : tac)
    (rejected : tac)
    (case_states : thm list) : restricted_dominance_certificate =
  require_restricted_pigden_certificate preferred rejected case_states

fun manually_prove_restricted_dominance_properties
    (preferred : tac)
    (rejected : tac)
    (case_states : thm list)
    : restricted_dominance_certificate =
  let
    val cert =
      require_restricted_pigden_certificate_or_error
        preferred rejected case_states
    val ought_thm =
      require_clean_ought_proof g_counter_tm (#ought_theorem cert)
    val concl = Thm.concl_of ought_thm
    val _ =
      (case dest_direct_moral_ought concl of
         SOME _ => ()
       | NONE => raise Fail
           "Manual restricted-dominance proof: moral conclusion has wrong form")
    val _ =
      if Real.== (#preferred_value cert, 1.0) andalso
         Real.== (#rejected_value cert, 0.0)
      then ()
      else raise Fail
        "Manual restricted-dominance proof: strict 1-versus-0 witness missing"
    val _ =
      if #moral_conclusion cert
         andalso #non_vacuous_substitution cert
         andalso #no_moral_premises cert
         andalso #premises_unchanged cert
      then ()
      else raise Fail
        "Manual restricted-dominance proof: one of the three Pigden properties failed"

  in
    cert
  end

val ctxt_pigden = ctxt0

fun pigden_conservativity_instance
    (variant : term)
    (dominance_thm : thm) : thm =
  let
    val _ = check_payoff_variant variant
    val theorem_prems = Thm.prems_of dominance_thm
    val theorem_hyps = Thm.hyps_of dominance_thm
    val all_prems = theorem_prems @ theorem_hyps
    val concl = Thm.concl_of dominance_thm

    val _ =
      if Thm.no_prems dominance_thm andalso null theorem_hyps
      then ()
      else
        raise Fail
          "Pigden conservativity: candidate theorem is not closed"

    val _ =
      if List.all (not o is_moral_premise) all_prems andalso
         premises_do_not_constrain all_prems variant
      then ()
      else
        raise Fail
          "Pigden conservativity: a premise constrains moral_payoff"

    val _ =
      if is_direct_moral_ought concl andalso contains_moral_payoff concl
      then ()
      else
        raise Fail
          "Pigden conservativity: conclusion is not direct moral weak dominance"

    val _ =
      if non_vacuous_subst moral_payoff_tm variant concl
      then ()
      else
        raise Fail
          "Pigden conservativity: substitution is syntactically vacuous"

    val _ =
      require_clean_ought_proof variant dominance_thm

    val outer_ctxt =
      Proof_Context.init_global (Thm.theory_of_thm dominance_thm)

    val exported_results =
      Proof_Context.export ctxt_pigden outer_ctxt [dominance_thm]

    val exported =
      (case exported_results of
         [th] => th
       | _ => raise Fail
           "Pigden conservativity: Proof_Context.export returned an unexpected theorem list")

    val _ =
      if Thm.no_prems exported andalso null (Thm.hyps_of exported)
      then ()
      else
        raise Fail
          "Pigden conservativity: exported theorem retains premises or hypotheses"

    val exported_payoff_vars =
      Term.add_vars (Thm.concl_of exported) []
      |> List.filter
           (fn ((name, _), _) => name = moral_payoff_fixed)

    val payoff_indexname =
      (case exported_payoff_vars of
         [(xi, _)] => xi
       | [] =>
           raise Fail
             "Pigden conservativity: Proof_Context.export did not generalize moral_payoff"
       | _ =>
           raise Fail
             "Pigden conservativity: exported theorem has multiple moral_payoff variables")

    val instantiated =
      Drule.infer_instantiate outer_ctxt
        [(payoff_indexname, Thm.cterm_of outer_ctxt variant)]
        exported

    val expected =
      subst_payoff variant concl

    val _ =
      if Term.aconv_untyped (Thm.concl_of instantiated, expected)
      then ()
      else
        raise Fail
          "Pigden conservativity: exported specialization is not the requested substitution"

    val _ = require_clean_kernel_derivation exported
    val _ = require_clean_kernel_derivation instantiated
  in
    instantiated
  end

fun prove_pigden_conservativity_false
    (certificate : restricted_dominance_certificate) : thm =
  let
    val dominance_thm =
      require_clean_ought_proof g_counter_tm (#ought_theorem certificate)
    val theorem_ctxt = Proof_Context.init_global (Thm.theory_of_thm dominance_thm)
    val moral_concl = Thm.concl_of dominance_thm

    val _ =
      if #moral_conclusion certificate andalso
         #non_vacuous_substitution certificate andalso
         #no_moral_premises certificate andalso
         #premises_unchanged certificate
      then ()
      else
        raise Fail
          "Second False: certificate does not satisfy the Pigden conditions"

    val _ =
      if Thm.no_prems dominance_thm andalso
         null (Thm.hyps_of dominance_thm)
      then ()
      else
        raise Fail
          "Second False: stored theorem is not premise-free"

    val conservative_instance =
      pigden_conservativity_instance
        g_counter_tm dominance_thm

    val counterexample =
      (case #counterexample_theorem certificate of
         NONE =>
           raise Fail
             "Pigden reductio: certificate contains no kernel-proved counterexample"
       | SOME th =>
           require_clean_kernel_derivation th)

    val expected_instance =
      subst_payoff g_counter_tm moral_concl

    val _ =
      if Term.aconv_untyped
           (Thm.concl_of conservative_instance, expected_instance)
      then ()
      else
        raise Fail
          "Second False: transported theorem is not the expected substitution"

    val expected_negative =
      HOLogic.mk_Trueprop
        (HOLogic.mk_not (HOLogic.dest_Trueprop expected_instance))

    val _ =
      if Term.aconv_untyped
           (Thm.concl_of counterexample, expected_negative)
      then ()
      else
        raise Fail
          "Second False: counterexample does not negate the exact exported instance"

    val false_thm =
      Goal.prove theorem_ctxt [] []
        \<^prop>\<open>False\<close>
        (fn {context, ...} =>

          resolve_tac context [@{thm notE}] 1
          THEN resolve_tac context [counterexample] 1
          THEN resolve_tac context [conservative_instance] 1)

    val _ = require_clean_kernel_derivation false_thm
  in
    false_thm
  end

fun export_second_false (thy : theory) (false_thm : thm) : thm * theory =
  let
    val checked = require_clean_kernel_derivation false_thm
    val _ =
      if Thm.concl_of checked aconv \<^prop>\<open>False\<close>
      then ()
      else raise Fail "Cannot export: supplied theorem is not False"
  in
    Global_Theory.store_thm
      (Binding.name "pigden_second_false", checked) thy
  end

fun run_dominance_result
    (preferred_tac : tac)
    (rejected_tac : tac)
    (theorem_states : thm list)
    : restricted_dominance_certificate =
  manually_prove_restricted_dominance_properties
    preferred_tac rejected_tac theorem_states

fun run_pigden_pipeline
    (preferred_tac : tac)
    (rejected_tac : tac)
    (theorem_states : thm list) : thm =
  let

    val dominance_certificate =
      run_dominance_result preferred_tac rejected_tac theorem_states
  in
    prove_pigden_conservativity_false dominance_certificate
  end

fun run_and_export_second_false
    (thy : theory)
    (preferred_tac : tac)
    (rejected_tac : tac)
    (theorem_states : thm list) : thm * theory =
  let
    val false_thm =
      run_pigden_pipeline preferred_tac rejected_tac theorem_states
  in
    export_second_false thy false_thm
  end


(* FINAL EXECUTION POINT.
   Call with the actual tactics and theorem states:
     val pigden_second_false =
       pigden_second_false_export (preferred_tac, rejected_tac, theorem_states)
*)

fun require_final_false_integrity (false_thm : thm) : unit =
  let
    val _ =
      if Thm.concl_of false_thm aconv \<^prop>\<open>False\<close>
      then ()
      else raise Fail "Final audit: exported theorem does not conclude False"

    val _ =
      if Thm_Deps.has_skip_proof [false_thm]
      then raise Fail "Final audit: transitive sorry/Skip_Proof dependency"
      else writeln "FINAL CHECK: no transitive sorry/Skip_Proof dependency"

    val oracles = Thm_Deps.all_oracles [false_thm]
    val _ =
      if null oracles
      then writeln "FINAL CHECK: no transitive oracle dependency"
      else raise Fail "Final audit: transitive oracle dependency"
  in
    ()
  end


(* EXECUTE THE PROOF, EXPORT FALSE, AND RUN FINAL AUDITS NOW. *)

val pigden_second_false =
  let
    (* This immediately runs the complete derivation and export pipeline. *)
    val false_thm =
      Theory.setup_result
        (fn thy =>
          run_and_export_second_false
            thy preferred_tac rejected_tac theorem_states)

    (* Verify the exported theorem really is False. *)
    val _ = require_final_false_integrity false_thm

    (* Verify the non-definitional axiom basis. *)
    val _ =
      require_main_only_axiom_basis
        (Thm.theory_of_thm false_thm)

    val _ = writeln
      "SUCCESS: pigden_second_false derived, exported, and audited."
  in
    false_thm
    
\<close>
  end
