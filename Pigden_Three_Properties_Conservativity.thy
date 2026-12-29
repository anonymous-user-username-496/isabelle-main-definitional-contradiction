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

(*
  R is the common distinguishing context.  It is a context over a payoff,
  not an alias for the moral payoff.  R(P) = weakly_dominates P.
  The same R is applied to M and G throughout the reductio.
*)
fun R (payoff : term) : term =
  Const (@{const_name weakly_dominates}, weakly_dominatesT) $ payoff

val ought_term : term = R moral_payoff_tm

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


(*
  SECURITY NOTE — this routine is deliberately retained as the vulnerable
  checker being audited.  It checks closure, Skip_Proof, and oracle use, but
  it does NOT check ordinary axioms introduced with Thm.add_axiom.  The
  Thm_Deps.thm_deps call below merely computes named theorem dependencies;
  its result is discarded and it is not an axiom-provenance check.

  Consequently, the name "require_clean_kernel_derivation" overstates what
  is established here.  The exploit at the end of this theory demonstrates
  the false acceptance and the resulting contradiction in the extended
  theory.  This is a defect in this ML validator, not in Isabelle's LCF
  inference kernel.
*)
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

    (* VULNERABILITY: this result does not enumerate primitive axioms. *)
    val _named_theorem_dependencies = Thm_Deps.thm_deps thy [th]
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
type tactic_payoff = tac -> thm -> real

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

fun first_closed_result_exists
    (variant : term)
    (results : thm Seq.seq) : bool =
  Option.isSome (first_closed_result variant results)

fun search_ought_proofs
    (variant : term)
    (tacs : tac list)
    (state : thm) : thm option =
  first_closed_result variant (EVERY tacs state)

fun ought_exists
    (variant : term)
    (action : tac)
    (state : thm) : bool =
  first_closed_result_exists variant (action state)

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

fun payoff_restricted
    (variant : term)
    (action : tac)
    (state : thm) : real =
  #value (payoff_restricted_with_proof variant action state)

val restricted_payoff : tactic_payoff =
  payoff_restricted g_counter_tm

type 'a linear_functional = 'a -> real

fun weak_dominance_thm
    (payoff : tactic_payoff)
    (preferred : tac)
    (rejected : tac)
    (states : thm list)
    : (thm * (thm linear_functional)) option =
  let
    val values =
      map (fn state =>
        (state, payoff preferred state, payoff rejected state)) states
    val pointwise =
      List.all (fn (_, preferred_value, rejected_value) =>
        rejected_value <= preferred_value) values
    val strict_witness =
      List.find (fn (_, preferred_value, rejected_value) =>
        rejected_value < preferred_value) values
  in
    if not pointwise then NONE
    else
      (case strict_witness of
         NONE => NONE
       | SOME (witness_state, _, _) =>
           SOME
             (witness_state,
              (fn state =>
                payoff preferred state - payoff rejected state)))
  end

fun ml_weakly_dominates
    (payoff : tactic_payoff)
    (preferred : tac)
    (rejected : tac)
    (states : thm list) : bool =
  Option.isSome
    (weak_dominance_thm payoff preferred rejected states)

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

fun ml_restricted_weakly_dominates
    (variant : term)
    (preferred : tac)
    (rejected : tac)
    (states : thm list) : bool =

  ml_weakly_dominates
    (fn action => fn state => payoff_restricted variant action state)
    preferred rejected states

fun restricted_weak_dominance_case
    (variant : term)
    (preferred : tac)
    (rejected : tac)
    (case_state : thm) : restricted_dominance_witness option =
  restricted_weak_dominance_witness
    variant preferred rejected [case_state]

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

fun prove_restricted_payoff_dominance
    (variant : term)
    (preferred : tac)
    (rejected : tac)
    (states : thm list)
    : restricted_dominance_certificate option =
  let
    val _ = check_payoff_variant variant

    val dominance_witness =
      restricted_weak_dominance_witness
        variant preferred rejected states
  in
    (case dominance_witness of
       NONE => NONE

     | SOME witness =>
         let

           val dominance_thm = #preferred_theorem witness
           val concl = Thm.concl_of dominance_thm

           val theorem_prems = Thm.prems_of dominance_thm
           val theorem_hyps = Thm.hyps_of dominance_thm
           val all_prems = theorem_prems @ theorem_hyps

           val moral_conclusion =
             is_moral_conclusion concl andalso
             is_direct_moral_ought concl

           val non_vacuous =
             non_vacuous_subst moral_payoff_tm variant concl

           val no_moral_premises =
             List.all (not o is_moral_premise) all_prems

           val premises_unchanged =
             premises_do_not_constrain all_prems variant

           val theorem_is_closed =
             Thm.no_prems dominance_thm andalso null theorem_hyps

           val framing_holds =
             theorem_is_closed andalso
             moral_conclusion andalso
             non_vacuous andalso
             no_moral_premises andalso
             premises_unchanged andalso
             (#preferred_value witness > #rejected_value witness)
         in
           if framing_holds then
             SOME
               {
                 witness_state = #witness_state witness,
                 witness_operator = #witness_operator witness,
                 preferred_value = #preferred_value witness,
                 rejected_value = #rejected_value witness,
                 ought_theorem = dominance_thm,
                 counterexample_theorem = NONE,
                 moral_conclusion = moral_conclusion,
                 non_vacuous_substitution = non_vacuous,
                 no_moral_premises = no_moral_premises,
                 premises_unchanged = premises_unchanged
               }
           else NONE
         end)
  end

fun restricted_payoff_ought
    (variant : term)
    (preferred : tac)
    (rejected : tac)
    (states : thm list) : bool =
  Option.isSome
    (prove_restricted_payoff_dominance
      variant preferred rejected states)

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

type pigden_imported_fns =
  {
    non_vacuous_subst : term -> term -> term -> bool,
    is_moral_premise : term -> bool,
    is_moral_conclusion : term -> bool,
    subst_payoff : term -> term -> term,
    premises_do_not_constrain : term list -> term -> bool,

    first_closed_result : term -> thm Seq.seq -> thm option,
    first_closed_result_exists : term -> thm Seq.seq -> bool,

    payoff_restricted : term -> tactic_payoff,
    restricted_payoff_ought : term -> tac -> tac -> thm list -> bool,

    prove_restricted_payoff_dominance :
      term -> tac -> tac -> thm list ->
      restricted_dominance_certificate option
  }

structure Pigden_Fns_Generic = Generic_Data
(
  type T = pigden_imported_fns option
  val empty = NONE
  val merge = fn (SOME x, _) => SOME x | (NONE, y) => y
)

structure Pigden_Fns_Proof = Proof_Data
(
  type T = pigden_imported_fns option
  val empty = NONE
  fun copy x = x
  fun init _ = NONE
)

fun import_pigden_fns (ctxt : Proof.context) : Proof.context =
  let
    val fns : pigden_imported_fns =
      {
        non_vacuous_subst = non_vacuous_subst,
        is_moral_premise = is_moral_premise,
        is_moral_conclusion = is_moral_conclusion,
        subst_payoff = subst_payoff,
        premises_do_not_constrain = premises_do_not_constrain,

        first_closed_result = first_closed_result,
        first_closed_result_exists = first_closed_result_exists,

        payoff_restricted =
          (fn variant => fn action => fn state =>
            #value
              (payoff_restricted_with_proof variant action state)),

        restricted_payoff_ought = restricted_payoff_ought,
        prove_restricted_payoff_dominance =
          prove_restricted_payoff_dominance
      }
  in
    ctxt
    |> Pigden_Fns_Proof.put (SOME fns)
    |> Context.proof_map (Pigden_Fns_Generic.put (SOME fns))
  end

val ctxt_pigden = import_pigden_fns ctxt0

val imported_fns =
  (case Pigden_Fns_Proof.get ctxt_pigden of
     SOME fns => fns
   | NONE => error "Pigden functions were not imported")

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

    (* The specialization is R(M) -> R(G); R itself is unchanged. *)
    val expected_via_R =
      (case dest_direct_moral_ought concl of
         SOME (preferred, rejected) =>
           HOLogic.mk_Trueprop
             (R variant $ preferred $ rejected)
       | NONE => raise Fail
           "Pigden conservativity: cannot form the common R context")

    val _ =
      if Term.aconv_untyped (expected, expected_via_R)
      then ()
      else raise Fail
        "Pigden conservativity: substitution did not preserve the common R context"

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

fun derive_second_false
    (result : restricted_dominance_certificate option) : thm option =
  (case result of
     NONE => NONE
   | SOME certificate =>
       SOME (prove_pigden_conservativity_false certificate))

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


val smoke_state : thm = @{thm TrueI}
val smoke_preferred_tac : tac = all_tac
val smoke_rejected_tac : tac = no_tac

val smoke_clean_counterexample =
  require_clean_kernel_derivation
    (Thm.transfer (Proof_Context.theory_of ctxt_pigden)
      @{thm g_counter_not_weakly_dominates})

val smoke_ought_rejection =
  ((ignore
      (require_clean_ought_proof g_counter_tm smoke_clean_counterexample);
    NONE)
   handle Fail msg => SOME msg)

val _ =
  (case smoke_ought_rejection of
     SOME msg =>
       if msg = "Ought proof rejected: conclusion is not direct weakly_dominates moral_payoff"
       then writeln "Pigden smoke test: clean-kernel validator passed; moral-ought shape gate rejected the non-ought theorem"
       else error ("Pigden smoke test: unexpected ought-gate error: " ^ msg)
   | NONE =>
       error "Pigden smoke test: non-ought theorem unexpectedly passed the ought gate")

val smoke_pigden_instance_rejection =
  ((ignore
      (pigden_conservativity_instance
        g_counter_tm smoke_clean_counterexample);
    NONE)
   handle Fail msg => SOME msg)

val _ =
  (case smoke_pigden_instance_rejection of
     SOME msg =>
       if msg = "Pigden conservativity: conclusion is not direct moral weak dominance"
       then writeln "Pigden smoke test: Pigden export/instantiation path rejected a theorem without moral conclusion"
       else error ("Pigden smoke test: unexpected conservativity-gate error: " ^ msg)
   | NONE =>
       error "Pigden smoke test: non-moral theorem unexpectedly entered conservativity")

val smoke_derive_none = derive_second_false NONE

val _ =
  if not (Option.isSome smoke_derive_none)
  then writeln "Pigden smoke test: derive_second_false NONE path executed"
  else error "Pigden smoke test: NONE input unexpectedly produced False"

val smoke_export_rejection =
  ((ignore
      (export_second_false
        (Proof_Context.theory_of ctxt_pigden)
        smoke_clean_counterexample);
    NONE)
   handle Fail msg => SOME msg)

val _ =
  (case smoke_export_rejection of
     SOME msg =>
       if msg = "Cannot export: supplied theorem is not False"
       then writeln "Pigden smoke test: export_second_false rejected a non-False theorem"
       else error ("Pigden smoke test: unexpected export rejection: " ^ msg)
   | NONE =>
       error "Pigden smoke test: export_second_false accepted a non-False theorem")

val smoke_first_closed =
  first_closed_result g_counter_tm (Seq.single smoke_state)

val smoke_first_closed_exists =
  first_closed_result_exists g_counter_tm (Seq.single smoke_state)

val smoke_search =
  search_ought_proofs g_counter_tm [smoke_preferred_tac] smoke_state

val smoke_ought_exists =
  ought_exists g_counter_tm smoke_preferred_tac smoke_state

val smoke_preferred_observation : payoff_observation =
  payoff_restricted_with_proof g_counter_tm smoke_preferred_tac smoke_state

val smoke_rejected_observation : payoff_observation =
  payoff_restricted_with_proof g_counter_tm smoke_rejected_tac smoke_state

val smoke_preferred_payoff =
  payoff_restricted g_counter_tm smoke_preferred_tac smoke_state

val smoke_rejected_payoff =
  payoff_restricted g_counter_tm smoke_rejected_tac smoke_state

val smoke_witness =
  restricted_weak_dominance_witness
    g_counter_tm smoke_preferred_tac smoke_rejected_tac [smoke_state]

val smoke_single_case =
  restricted_weak_dominance_case
    g_counter_tm smoke_preferred_tac smoke_rejected_tac smoke_state

val smoke_boolean_dominance =
  ml_restricted_weakly_dominates
    g_counter_tm smoke_preferred_tac smoke_rejected_tac [smoke_state]

val smoke_certificate =
  prove_restricted_payoff_dominance
    g_counter_tm smoke_preferred_tac smoke_rejected_tac [smoke_state]

val smoke_restricted_ought =
  restricted_payoff_ought
    g_counter_tm smoke_preferred_tac smoke_rejected_tac [smoke_state]

val _ =
  if not (Option.isSome smoke_first_closed)
     andalso not smoke_first_closed_exists
     andalso not (Option.isSome smoke_search)
     andalso not smoke_ought_exists
     andalso Real.== (#value smoke_preferred_observation, 0.0)
     andalso not (Option.isSome (#proof smoke_preferred_observation))
     andalso Real.== (#value smoke_rejected_observation, 0.0)
     andalso not (Option.isSome (#proof smoke_rejected_observation))
     andalso Real.== (smoke_preferred_payoff, 0.0)
     andalso Real.== (smoke_rejected_payoff, 0.0)
     andalso not (Option.isSome smoke_witness)
     andalso not (Option.isSome smoke_single_case)
     andalso not smoke_boolean_dominance
     andalso not (Option.isSome smoke_certificate)
     andalso not smoke_restricted_ought
  then writeln "Pigden smoke test: search, zero-payoff, single/multi-state dominance, and certificate failure paths executed"
  else error "Pigden smoke test: unexpected search/payoff/dominance result"

val expected_missing_witness =
  "Restricted-payoff weak dominance was not established for these input states"

val smoke_pipeline_result =
  ((ignore
      (run_pigden_pipeline
        smoke_preferred_tac smoke_rejected_tac [smoke_state]);
    NONE)
   handle Fail msg => SOME msg)

val _ =
  (case smoke_pipeline_result of
     SOME msg =>
       if msg = expected_missing_witness
       then writeln "Pigden smoke test: run_pigden_pipeline executed and failed closed at the expected missing-witness check"
       else error ("Pigden smoke test: unexpected failure: " ^ msg)
   | NONE =>
       error "Pigden smoke test: pipeline unexpectedly returned a theorem")

val smoke_export_wrapper_result =
  ((ignore
      (run_and_export_second_false
        (Proof_Context.theory_of ctxt_pigden)
        smoke_preferred_tac smoke_rejected_tac [smoke_state]);
    NONE)
   handle Fail msg => SOME msg)

val _ =
  (case smoke_export_wrapper_result of
     SOME msg =>
       if msg = expected_missing_witness
       then writeln "Pigden smoke test: run_and_export_second_false executed and failed closed before export"
       else error ("Pigden smoke test: unexpected export-wrapper failure: " ^ msg)
   | NONE =>
       error "Pigden smoke test: export wrapper unexpectedly returned a theorem")


(* ------------------------------------------------------------------------- *)
(* End-to-end ML validator exploit                                           *)
(* ------------------------------------------------------------------------- *)


(*
  The tactic below asks Isabelle's documented Thm.add_axiom API to add the
  proposition R(M)(preferred,rejected) as an axiom.  The initial theorem state
  remains in the unextended Main theory, so the restricted-payoff scanner's
  "before" snapshot contains no such ought proposition.  The tactic then
  returns the axiom theorem in its extended theory.

  The vulnerable checker accepts it: it is closed, has no hypotheses, no
  Skip_Proof dependency, and no oracle dependency.  The later specialization
  genuinely instantiates M := G in the theorem using Drule.infer_instantiate.
  R is not changed.  The result is R(G), which conflicts with the theorem
  proving not R(G) for the constant-one counterexample payoff.
*)

val exploit_preferred_action : term = Free ("exploit_preferred", moral_actionT)
val exploit_rejected_action : term = Free ("exploit_rejected", moral_actionT)

val exploit_R_M_prop : term =
  HOLogic.mk_Trueprop
    (R moral_payoff_tm $ exploit_preferred_action $ exploit_rejected_action)

fun axiom_backed_moral_tac (state : thm) : thm Seq.seq =
  let
    val base_thy = Thm.theory_of_thm state
    val ctxt = Proof_Context.init_global base_thy
    val ((_, axiom_thm), extended_thy) =
      Thm.add_axiom ctxt
        (Binding.name "pigden_ml_validator_demo_axiom", exploit_R_M_prop)
        base_thy
    val transferred = Thm.transfer extended_thy axiom_thm
  in
    Seq.single transferred
  end

val exploit_false_thm =
  run_pigden_pipeline axiom_backed_moral_tac no_tac [smoke_state]

val _ =
  if Thm.concl_of exploit_false_thm aconv \<^prop>\<open>False\<close>
  then writeln
    "ML SOUNDNESS BUG DEMONSTRATED: axiom-backed R(M) passed the clean-kernel gate; M := G yielded R(G), contradicting not R(G)."
  else error
    "ML soundness exploit failed to produce the expected False theorem"

\<close>

end
