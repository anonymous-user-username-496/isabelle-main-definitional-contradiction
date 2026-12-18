theory Pigden_Three_Properties_Conservativity_Restricted_Payoff_Checked
  imports Main
begin

(*
  PURPOSE: A PROOF-CARRYING TEST OF THE PIGDEN CONSERVATIVITY REDUCTIO
  ====================================================================

  TRUST BOUNDARY
  -------------
  The fail-closed checker uses Isabelle/ML's `Thm_Deps.has_skip_proof`,
  `Thm_Deps.all_oracles`, `Thm_Deps.thm_deps`, and `Theory.all_axioms_of`.
  The intended Isabelle 2025-2 API provides these operations; the next
  compile checks their exact signatures in the installed version.

  This theory imports Main only.  It adds definitions and proves the
  constant-payoff counterexample below.  It does not declare an axiom,
  use sorry, or ask an oracle to prove a proposition.  This source file
  has NOT been run in Isabelle in the present environment, so its ML code
  still needs to be compiled and its entry point needs to be run with
  concrete tactic/state inputs.

  THE ORIGINAL ARGUMENT: RESTRICTED-PAYOFF DOMINANCE AS THE INPUT CASE
  ----------------------------------------------------------------------
  The dominance function takes theorem states as INPUT.  A "successful
  ought search" is NOT an assumption added to the logic and NOT a
  conditional premise of the reductio.  It is one possible input case
  evaluated by the restricted-payoff function.

  For a supplied state s, the actual tactic search is run:
    * if preferred's search returns a qualifying closed theorem, its
      restricted payoff at s is 1 and that exact theorem is retained;
    * if preferred's search returns no qualifying theorem, its payoff is 0;
    * rejected is evaluated in exactly the same way.

  The restricted weak-dominance function compares these computed values
  over its supplied state list.  In particular, for the one-state input
  [s], the successful-preferred/unsuccessful-rejected case gives:
       payoff_restricted preferred s = 1
       payoff_restricted rejected s  = 0
  and therefore preferred strictly (hence weakly) dominates rejected
  under payoff_restricted for that input case.  This is an evaluated
  input case, not an assumed premise.  For a multi-state input, the code
  checks rejected <= preferred at every supplied state and strictness
  at at least one state.

  WHY THIS CASE CARRIES A MORAL CONCLUSION
  ----------------------------------------
  The score 1 is awarded ONLY after proof search has returned an actual
  HOL theorem whose direct conclusion is
       weakly_dominates moral_payoff preferred rejected.
  The restricted-payoff comparison selects that theorem as the witness:
  the ML score is the evaluation mechanism, while the retained HOL
  theorem is the proof object that explains why the score is 1.

  The argument does NOT claim that an ML real-valued score is itself a
  HOL theorem.  Nor does it replace the restricted payoff with the moral
  payoff.  It argues:
    (i) dominance is calculated using payoff_restricted;
    (ii) the strict-success case in that calculation supplies the exact
         closed HOL theorem that earned the positive restricted score;
    (iii) that theorem has the moral conclusion required by the
          conservativity step and is checked for non-vacuity and absence
          of moral premises;
    (iv) conservativity is applied to that retained theorem, not to the
         ML score or Boolean certificate.

  Thus no separate HOL representation of the ML score is being claimed.
  The role of restricted_payoff is to select the actual theorem witness
  through the success/failure case of the input-state evaluation.  The
  role of the theorem is to provide the HOL proposition to which the
  conservativity substitution is applied.

  THE THREE CONDITIONS -- ALL ON ONE ACTUAL THEOREM
  ------------------------------------------------
  The intended candidate theorem has the direct HOL conclusion

      C(moral_payoff) =
        weakly_dominates moral_payoff preferred rejected.

  The certificate procedure tests these properties on the SAME theorem
  object returned by proof search:

    1. MORAL-CONCLUSION FORM (syntactic criterion used in this file).
       A conclusion qualifies when it contains the distinguished HOL
       Free `moral_payoff` in the direct proposition
       `weakly_dominates moral_payoff preferred rejected`.  This is an
       explicit operational definition for this formalization; it is not
       inferred from the name of an ML function or from a comment.

    2. NON-VACUITY UNDER THE CHOSEN REASSIGNMENT.
       The conclusion must actually depend syntactically on
       `moral_payoff`: replacing that Free by the same-typed constant
       `g_counter_tm` must change the HOL term.  The stronger, decisive
       check occurs in `prove_second_false`: the substituted proposition
       C(g_counter_tm) is independently proved false.  Thus this chosen
       replacement does not preserve validity of the candidate theorem.
       A mere textual occurrence, by itself, is NOT treated as proof of
       non-vacuity.

       This distinction matters for attribution to Pigden.  Pigden's
       1989 discussion of inference-relative vacuity is stronger than
       simple occurrence: a moral expression is vacuous when it can be
       uniformly replaced without prejudice to validity.  He states the
       conservativity result for non-vacuous occurrences and emphasizes
       the uniform-substitution condition (see §8, especially the
       discussion around pp. 145-147 of “Logic and the Autonomy of Ethics”).
       This file therefore makes the syntactic occurrence test explicit
       AND separately tests the selected replacement with a proved
       counterexample.  It does not claim that occurrence alone settles
       Pigden's non-vacuity condition.

    3. NO MORAL PREMISES.
       The implementation deliberately imposes a stronger condition:
       the returned theorem has no remaining Pure premises and no
       undischarged hypotheses of any kind.  Hence it certainly has no
       moral premises, and there are no premises whose truth could change
       under payoff reassignment.  This does NOT mean the theorem has no
       background axiom dependencies; those must be audited separately.

  THE REDUCTIO
  ------------
  Given one actual kernel theorem `|- C(moral_payoff)` meeting those
  checks, its free payoff parameter can be generalized and instantiated
  with `g_counter_tm`:

       |- C(moral_payoff)
       -------------------  generalize the free payoff parameter
       |- !!M. C(M)
       -------------------  instantiate M := g_counter_tm
       |- C(g_counter_tm)

  Separately, the theory proves `|- ~ C(g_counter_tm)` for the
  constant-one payoff, since its strict-improvement clause is impossible.
  `prove_second_false` applies HOL's `notE` to those two theorem objects
  to attempt to derive a closed theorem of `False`.

  HOW THE RESTRICTED-DOMINANCE CASE SELECTS THE THEOREM
  -----------------------------------------------------
  `payoff_restricted` is an ML-level 0/1 evaluation function.  The
  user's dominance claim is calculated with THIS function, not with
  moral_payoff.  The function's successful branch retains the exact
  HOL theorem which caused the score to become 1.

  `restricted_weak_dominance_witness` evaluates the supplied theorem
  states as inputs.  It does not assume a successful search.  A strict
  witness row is precisely an input state where preferred's computed
  restricted payoff exceeds rejected's computed restricted payoff.
  Since rejected is checked to have payoff zero throughout, a strict
  row necessarily has preferred payoff one and therefore carries the
  exact successful theorem object.

  The reductio applies Pigden's substitution to THAT retained theorem.
  This is the intended connection: restricted-payoff weak dominance
  determines which successful search theorem is selected; the selected
  theorem's own HOL conclusion supplies the moral conclusion.  The
  restricted payoff itself is never passed off as a HOL proposition.
  No successful search is assumed or hard-coded.

  WHAT A RESULT WOULD AND WOULD NOT SHOW
  ------------------------------------
  If the pipeline returns `SOME false_thm`, then Isabelle has produced
  an actual closed theorem of `False` from the theorem objects and their
  dependencies.  That would establish an inconsistency in the complete
  trusted dependency basis of that theorem.  It would implicate Main/HOL
  only after a complete dependency audit shows that every axiom and
  trusted dependency comes from the intended Main/HOL basis, with no
  extra imported theory, caller-supplied axiom, oracle, or unsound
  extension.  An empty oracle-dependency list alone is not that audit.

  A contradiction from the trusted Main/HOL axioms would be a serious
  inconsistency in Isabelle's trusted logical basis.  It would not, by
  itself, identify the cause as a defect in the kernel implementation:
  an erroneous axiom or trusted definition and an invalid kernel
  inference are different failure modes.

  If the pipeline returns `NONE`, that means only that the supplied
  tactics/states did not produce the required witness under this search
  procedure.  It does not prove that no such derivation exists elsewhere.
*)

(* ---------------------------------------------------------------- *)
(* HOL proposition and independent counterexample                   *)
(* ---------------------------------------------------------------- *)

definition weakly_dominates ::
    "('a \<Rightarrow> 's \<Rightarrow> nat) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
where
  "weakly_dominates P a b \<longleftrightarrow>
     (\<forall>s. P b s \<le> P a s) \<and> (\<exists>s. P b s < P a s)"

(* The alternative payoff is constant in every action and every state. *)
definition g_counter_tm :: "'a \<Rightarrow> 's \<Rightarrow> nat" where
  "g_counter_tm a s = 1"

lemma g_counter_prop_thm:
  "\<forall>a::'a. \<forall>s::'s. g_counter_tm a s = (1::nat)"
  by (simp add: g_counter_tm_def)

(* This is the independent semantic counterexample:
   the first weak-dominance condition holds by equality, but the strict
   inequality required at some state is impossible for a constant payoff. *)
lemma g_counter_not_weakly_dominates:
  "\<not> weakly_dominates g_counter_tm a b"
  by (simp add: weakly_dominates_def g_counter_tm_def)

(*
  HOL-LEVEL CORE OF THE REDUCTIO

  If a theorem established weak dominance for EVERY payoff function,
  specializing it to g_counter_tm would contradict the preceding lemma.

  This lemma is conditional.  It does NOT assert that such a universal
  moral-dominance theorem exists.  The ML proof-search pipeline is meant
  to discover whether the user's tactic/state inputs actually produce
  the corresponding closed theorem with moral_payoff still free.
*)
lemma no_uniform_weak_dominance:
  fixes a b :: 'a
  assumes all_payoffs:
    "\<And>P::'a \<Rightarrow> 's \<Rightarrow> nat. weakly_dominates P a b"
  shows False
proof -
  have counter_instance:
    "weakly_dominates (g_counter_tm :: 'a \<Rightarrow> 's \<Rightarrow> nat) a b"
    by (rule all_payoffs)
  show False
    using counter_instance by (simp add: g_counter_not_weakly_dominates)
qed


ML \<open>

(* ================================================================ *)
(* 1. FIX THE PAYOFF PARAMETER AND DEFINE SUBSTITUTION                *)
(* ================================================================ *)

val moral_payoffT : typ = \<^typ>\<open>'a \<Rightarrow> 's \<Rightarrow> nat\<close>

val ([moral_payoff_fixed], ctxt0) : string list * Proof.context =
  Proof_Context.add_fixes
    [(Binding.name "moral_payoff", SOME moral_payoffT, NoSyn)]
    @{context}

val moral_payoff_tm : term =
  Free (moral_payoff_fixed, moral_payoffT)

(* The HOL constant used as the counterexample, at the same type. *)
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

(* Substitute only the distinguished free payoff variable. *)
fun subst_payoff (variant : term) (t : term) : term =
  let
    val _ = check_payoff_variant variant
    val inst =
      Frees.make [((moral_payoff_fixed, moral_payoffT), variant)]
  in
    Term_Subst.instantiate_frees (TFrees.empty, inst) t
  end

(* Property C (non-vacuity): the direct conclusion changes syntactically
   when moral_payoff is replaced.  Its semantic significance is supplied
   by g_counter_not_weakly_dominates, which proves the substituted
   proposition false.  Both checks are performed on the same returned
   theorem's conclusion. *)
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


(* ================================================================ *)
(* 2. DEFINE THE OUGHT TERM AND FILTER ACTUAL PROOF-SEARCH RESULTS    *)
(* ================================================================ *)

(* The exact partial application counted in theorem propositions. *)
val ought_term : term =
  Const (@{const_name weakly_dominates},
    moral_payoffT --> \<^typ>\<open>'a \<Rightarrow> 'a \<Rightarrow> bool\<close>) $ moral_payoff_tm

fun contains_ought_term (prop : term) : bool =
  Term.exists_subterm
    (fn t => Term.aconv_untyped (t, ought_term))
    prop

(* The file's operational moral-conclusion criterion: the conclusion
   must be exactly the direct weak-dominance form under moral_payoff.
   Mere occurrence in an antecedent or unrelated subterm is rejected.
   The same direct shape lets the constant-one counterexample target the
   whole conclusion.  Occurrence is the syntactic classification; the
   separate substitution/negation check handles non-vacuity. *)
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
            Term.aconv_untyped (mp, moral_payoff_tm)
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

(* ================================================================ *)
(* TRUSTED-PROOF VALIDATION: MAIN AXIOMS, NO SORRY, NO ORACLES         *)
(* ================================================================ *)

(* The theory must have exactly one direct parent, Main.  We then compare
   its complete inherited axiom-name basis with Main's own basis.  This
   rejects any axiom added by the current theory or by another direct
   import.  Definitions and derived theorems are not primitive axioms. *)
fun require_main_only_axiom_basis (thy : theory) : unit =
  (case Theory.parents_of thy of
     [main_thy] =>
       let
         val parent_name = Context.theory_name {long = false} main_thy
         val current_axioms =
           sort string_ord (map #1 (Theory.all_axioms_of thy))
         val main_axioms =
           sort string_ord (map #1 (Theory.all_axioms_of main_thy))
       in
         if parent_name <> "Main" then
           raise Fail
             ("Expected sole parent Main, found " ^ parent_name)
         else if current_axioms <> main_axioms then
           raise Fail
             "Current theory's axiom basis differs from imported Main"
         else ()
       end
   | parents =>
       raise Fail
         ("Expected exactly one direct import (Main); found "
          ^ Int.toString (length parents)))

(* Generic fail-closed proof-object validator.  It checks the complete
   theory-level axiom basis, absence of skip_proof/sorry and all oracles,
   and forces traversal of named theorem dependencies. *)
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

    val _ = require_main_only_axiom_basis thy

    (* Force traversal of the named theorem dependency graph. *)
    val _ = Thm_Deps.thm_deps thy [th]
  in
    th
  end

(* The requested ought-proof validator adds the three syntactic/Pigden
   checks on top of the generic kernel-integrity check. *)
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

(* This entry point is deliberately fail-closed: callers who require an
   ought proof get an exception unless an actual theorem object satisfying
   every proof-integrity and Pigden condition has been returned. *)
fun require_ought_proof_or_error
    (variant : term)
    (result : thm option) : thm =
  (case result of
     NONE => raise Fail
       "No qualifying ought proof was found by the supplied tactic"
   | SOME ought_thm => require_clean_ought_proof variant ought_thm)

(* These scanners inspect HOL terms in the returned theorem, not the
   Standard ML source text.  payoff_restricted is an ML meta-function
   returning a real score; its source-code occurrence of moral_payoff_tm
   is not itself a HOL moral conclusion.  The moral-conclusion property
   comes from the HOL proposition of the theorem which the successful
   search returns and the payoff counter counts. *)

(* Isabelle tactics return a lazy sequence of candidate theorem states. *)
type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real

(*
  "Closed" in this search means:
    - no remaining Pure/meta premises (Thm.no_prems);
    - no undischarged hypotheses (Thm.hyps_of is empty).

  The free moral_payoff is NOT required to disappear.  It is intentionally
  a parameter of the theorem, and is generalized later by Pigden's
  conservativity step.
*)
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


(* ================================================================ *)
(* 3. COUNT OUGHT OCCURRENCES                                         *)
(* ================================================================ *)


(*
  These helpers collect propositions already available in the theory and
  proof context.  Their role here is only to calculate the before/after
  occurrence-count difference.  They do NOT prove ought and are NOT used
  as a substitute for the returned kernel theorem.

  If the Isabelle version changes the Facts.dest_static API, this is one
  of the implementation points for the debugging LLM to adapt.
*)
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


(* ================================================================ *)
(* 4. RESTRICTED PAYOFF: SUCCESS COUNTS ONE; FAILURE COUNTS ZERO     *)
(* ================================================================ *)

(* Each observation records BOTH the numerical payoff and the actual
   kernel theorem responsible for it.  This is essential: the later
   conservativity step must use exactly the theorem whose proposition
   caused the payoff count to increase, not a theorem obtained by a
   second search. *)
type payoff_observation =
  { value : real,
    proof : thm option }

fun payoff_restricted_with_proof
    (variant : term)
    (action : tac)
    (state : thm) : payoff_observation =
  let
    val ctxt = Proof_Context.init_global (Thm.theory_of_thm state)

    (* Count ought_term occurrences in the theory BEFORE this action's
       search.  The intended setup has none yet. *)
    val before_props = collect_all_theory_props ctxt []
    val initial_count = count_ought_terms before_props

    val _ =
      if initial_count = 0 then ()
      else
        raise Fail
          "Restricted payoff: theory already contains an ought term"

    (* This is the actual success/failure branch.  No success is assumed.
       The action tactic is executed on this state, and first_closed_result
       examines the resulting theorem sequence for a theorem satisfying
       all three Pigden conditions. *)
    val search_result =
      search_ought_proofs variant [action] state
  in
    (case search_result of
       NONE =>
         (* No successful non-vacuous ought proof was found.
            No theorem is appended, the count does not increase, payoff 0. *)
         {value = 0.0, proof = NONE}

     | SOME successful_theorem =>
         let
           (* Append the very theorem just found.  Its direct conclusion
              contains ought_term once.  Count the new occurrence against
              the before-search baseline: this is why success scores 1.
              The count does not assert success; it is computed only in
              the SOME branch after the tactic has actually returned a
              qualifying kernel theorem. *)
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
           (* The successful theorem caused the count to rise by one.
              Return that exact theorem with the score so the strict
              dominance witness can carry it into the reductio. *)
           {value = Real.fromInt new_count,
            proof = SOME successful_theorem}
         end)
  end

(* Public ML score: success -> 1.0; no qualifying proof -> 0.0.
   This real-valued result is not a HOL proposition or proof.  The proof
   object is retained separately by payoff_restricted_with_proof. *)
fun payoff_restricted
    (variant : term)
    (action : tac)
    (state : thm) : real =
  #value (payoff_restricted_with_proof variant action state)

val restricted_payoff : tactic_payoff =
  payoff_restricted g_counter_tm


(* ================================================================ *)
(* 5. WEAK DOMINANCE OVER THE RESTRICTED 0/1 PROOF-SEARCH PAYOFF       *)
(* ================================================================ *)


(* This is retained as an operational witness-function type, matching
   the certificate interface.  The alias alone does not assert the
   algebraic axioms of a mathematical linear functional. *)
type 'a linear_functional = 'a -> real

(* Generic form of the user's ML weak-dominance procedure.  It compares
   the supplied tactic-payoff values over the supplied finite state list:
     (i) rejected <= preferred at every state;
     (ii) strict inequality at at least one state. *)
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

(*
  Evaluate each tactic exactly once at each state and retain the theorem
  returned by a successful proof search.  This is the proof-carrying
  version of the user's weak_dominance_thm calculation.
*)
(* USER'S INTENDED CLAIM: weak dominance is computed using the
   ML payoff_restricted function, not using moral_payoff directly.

   The `states` argument is the list of INPUT theorem states over which
   this weak-dominance function evaluates both tactics.  Success is not
   assumed: each tactic is actually run on each input state.  In the
   successful-preferred/unsuccessful-rejected input case, the scores are
   1 and 0, respectively, so the restricted payoff itself supplies the
   strict dominance witness.

   The `preferred_theorem` field retains the exact HOL theorem that made
   the preferred score 1.  That theorem, not the ML score, is subsequently
   checked for the three Pigden properties and used in the reductio. *)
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

    (* Rejected must fail to find a qualifying ought theorem at EVERY
       supplied state, hence its proof-search payoff is always zero. *)
    val rejected_zero =
      List.all
        (fn row => Real.== (#value (#rejected row), 0.0))
        rows

    (* Preferred's score is 0 or 1 by construction, so it is nonnegative.
       We nevertheless check the condition explicitly as in the proposed
       restricted-dominance certificate. *)
    val preferred_nonnegative =
      List.all
        (fn row => 0.0 <= #value (#preferred row))
        rows

    (* Weak dominance requires rejected <= preferred at every state. *)
    val pointwise =
      List.all
        (fn row =>
          #value (#rejected row) <= #value (#preferred row))
        rows

    (* Strictness requires at least one state where preferred's score
       is greater.  Since rejected_zero holds, this means preferred has
       a successful proof-search result and score 1 at the witness. *)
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
                (* A positive strict witness cannot have no proof object.
                   Treat this as an internal consistency error. *)
                raise Fail
                  "Restricted dominance: positive preferred payoff has no theorem"
            | SOME preferred_theorem =>
                let
                  val preferred_value = #value (#preferred row)
                  val rejected_value = #value (#rejected row)

                  (* The operator records the score difference for any
                     supplied theorem-state. It is auxiliary ML evidence;
                     the kernel contradiction below uses preferred_theorem. *)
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

(* The Boolean weak-dominance interface, using the same 0/1 payoff. *)
fun ml_restricted_weakly_dominates
    (variant : term)
    (preferred : tac)
    (rejected : tac)
    (states : thm list) : bool =
  (* This is the user's requested specialization:
       ml_weakly_dominates (payoff_restricted variant) ...
     The proof-carrying version above performs exactly the same comparison
     while retaining the theorem that caused each score 1. *)
  ml_weakly_dominates
    (fn action => fn state => payoff_restricted variant action state)
    preferred rejected states


(* A one-state INPUT CASE of the same weak-dominance function.

   This is not an assumption that proof search succeeds.  `case_state`
   is supplied as the function's input; both tactics are executed on it.
   If preferred's actual search succeeds and rejected's actual search
   fails, their restricted payoffs are 1 and 0 and the function returns
   a witness.  If either search behaves otherwise, it returns NONE.

   This wrapper makes explicit the user's intended "case" meaning:
   the successful-search situation is an input evaluated by the
   dominance function, not an assumption in a theorem. *)
fun restricted_weak_dominance_case
    (variant : term)
    (preferred : tac)
    (rejected : tac)
    (case_state : thm) : restricted_dominance_witness option =
  restricted_weak_dominance_witness
    variant preferred rejected [case_state]


(* ================================================================ *)
(* 6. RESTRICTED DOMINANCE CERTIFICATE                                *)
(* ================================================================ *)

type restricted_dominance_certificate =
  {
    witness_state : thm,
    witness_operator : thm linear_functional,

    preferred_value : real,
    rejected_value : real,

    (* This is exactly the theorem whose presence made preferred's
       payoff 1 at witness_state.  No separate ought proof is performed. *)
    ought_theorem : thm,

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

    (* This is the actual restricted-payoff weak-dominance computation.
       It does not assume search success.  It returns NONE unless the 0/1
       payoff comparison finds a strict witness. *)
    val dominance_witness =
      restricted_weak_dominance_witness
        variant preferred rejected states
  in
    (case dominance_witness of
       NONE => NONE

     | SOME witness =>
         let
           (* Use the very theorem retained from the successful payoff
              evaluation at the strict witness state. Do NOT rerun
              first_closed_result here: the theorem that caused the
              preferred score 1 is the theorem carried into the reductio. *)
           val dominance_thm = #preferred_theorem witness
           val concl = Thm.concl_of dominance_thm

           (* first_closed_result already checked no premises/hypotheses.
              We repeat the checks here so the certificate is auditable. *)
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

           (* These are the three substantive Pigden properties, all
              evaluated on THIS SAME kernel theorem:
                moral_conclusion: its conclusion contains the moral payoff;
                non_vacuous: replacing that payoff changes the conclusion;
                no_moral_premises: there are no premises/hypotheses to
                  constrain or change.
              `premises_unchanged` is the explicit substitution-invariance
              check on the same (here empty) premise list.  The strict
              payoff inequality is how the search procedure selects this
              theorem as the witness; it is not a fourth moral premise. *)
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


(* ================================================================ *)
(* FAIL-CLOSED MANUAL CHECK OF THE RESTRICTED-DOMINANCE CASE          *)
(* ================================================================ *)

(* This function is the explicit certificate requested by the user.
   It does not assume that the successful-search input case occurs:
   it evaluates the restricted payoff through
   restricted_weak_dominance_witness.  It then raises an error unless:

     (i)  restricted-payoff weak dominance has a strict witness
          (preferred_value = 1 and rejected_value = 0 there);
     (ii) the exact theorem responsible for the preferred score 1 is
          a closed, direct moral conclusion;
     (iii) replacing moral_payoff with g_counter_tm changes its
           conclusion and the substituted proposition has the
           independently proved negation;
     (iv) the theorem has no moral premises (indeed, no premises);
     (v) the theorem has no Skip_Proof/sorry, no oracles, and no
          axiom basis beyond Main.

   The ML dominance calculation is explicitly the restricted-payoff
   calculation.  The theorem in the returned certificate is the
   proof object that earned the score 1. *)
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

    (* Independently check the chosen substitution's semantic failure. *)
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
          resolve_tac context [@{thm g_counter_not_weakly_dominates}] 1
          ORELSE simp_tac
            (put_simpset HOL_basic_ss context
              addsimps [@{thm weakly_dominates_def},
                        @{thm g_counter_tm_def}]) 1)

    val _ = require_clean_kernel_derivation counterexample

    val certificate =
      {
        witness_state = #witness_state witness,
        witness_operator = #witness_operator witness,
        preferred_value = #preferred_value witness,
        rejected_value = #rejected_value witness,
        ought_theorem = ought_thm,
        moral_conclusion = moral_conclusion,
        non_vacuous_substitution = non_vacuous,
        no_moral_premises = no_moral_premises,
        premises_unchanged = premises_unchanged
      }
  in
    (* Returning the certificate means all checks above succeeded.
       The independent counterexample theorem has been kernel-proved;
       prove_second_false will use the same proposition again. *)
    certificate
  end

fun require_restricted_pigden_certificate_or_error
    (preferred : tac)
    (rejected : tac)
    (case_states : thm list) : restricted_dominance_certificate =
  require_restricted_pigden_certificate preferred rejected case_states


(* Named manual certificate constructor:
   first establish weak dominance by the restricted 0/1 payoff over the
   supplied input states; then check that its strict witness carries the
   exact clean HOL theorem, and verify the three Pigden properties on that
   same theorem.  This is the complete ML-level proof-carrying
   restricted-dominance argument, not a Boolean assertion detached from
   its witness theorem. *)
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
    (* require_restricted_pigden_certificate has already kernel-proved
       the exact g_counter substitution false and passed that theorem
       through require_clean_kernel_derivation. *)
  in
    cert
  end


(* ================================================================ *)
(* 7. IMPORT THE FUNCTIONS INTO GENERIC_DATA AND PROOF_DATA            *)
(* ================================================================ *)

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


(* ================================================================ *)
(* 8. PIGDEN CONSERVATIVITY: GENERALIZE, THEN SUBSTITUTE              *)
(* ================================================================ *)

(*
  The relevant Pigden condition is that the premises do not constrain
  moral_payoff and remain unchanged under replacement.

  Here first_closed_result has imposed the stronger condition that the
  returned theorem has no meta-premises and no undischarged hypotheses.
  Therefore the premise list for THIS candidate theorem is empty:
      no_moral_premises = true
      premises_unchanged = true
  hold trivially.  This is intentional: no moral premise is added to the
  candidate theorem. If the surrounding Pigden theorem has a separate
  nonempty set of ordinary premises, this file does not silently assert
  those premises. They must be supplied to the conservativity step and
  their truth under g_counter_tm must be proved explicitly. The current
  code handles the stronger empty-premise instance.

  The theorem-level operation below is the actual generalization and
  instantiation step.  It is not the trivial existential statement
  "there exists an mp equal to g_counter_tm".
*)
fun pigden_conservativity_instance
    (variant : term)
    (dominance_thm : thm) : thm =
  let
    val _ = check_payoff_variant variant
    val theorem_prems = Thm.prems_of dominance_thm
    val theorem_hyps = Thm.hyps_of dominance_thm
    val all_prems = theorem_prems @ theorem_hyps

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

    val concl = Thm.concl_of dominance_thm
    val _ =
      if is_direct_moral_ought concl
      then ()
      else
        raise Fail
          "Pigden conservativity: conclusion is not direct moral weak dominance"

    val _ =
      if contains_moral_payoff concl
      then ()
      else
        raise Fail
          "Pigden conservativity: moral_payoff is not free in the conclusion"

    (* Reassignment for this premise-free candidate:
       generalize its free payoff parameter, then specialize the resulting
       universally quantified theorem to the same-typed counterexample.
       This is a direct Isabelle theorem transformation, not an ML Boolean
       being accepted as a HOL proof. *)
    val theorem_ctxt = Proof_Context.init_global (Thm.theory_of_thm dominance_thm)

    val generalized =
      Thm.forall_intr
        (Thm.cterm_of theorem_ctxt moral_payoff_tm)
        dominance_thm
  in
    Thm.forall_elim
      (Thm.cterm_of theorem_ctxt variant)
      generalized
  end


(* ================================================================ *)
(* 9. THE SEMANTIC COUNTEREXAMPLE AND THE SECOND FALSE                 *)
(* ================================================================ *)

fun prove_g_counter_negation
    (ctxt : Proof.context)
    (preferred : term)
    (rejected : term) : thm =
  let
    (* preferred/rejected are the action terms after payoff substitution.
       The theorem proves the constant-one payoff cannot satisfy the
       strict part of weak dominance, regardless of which actions occur. *)
    val weak_T =
      fastype_of moral_payoff_tm -->
      fastype_of preferred -->
      fastype_of rejected --> HOLogic.boolT

    val weak = Const (@{const_name weakly_dominates}, weak_T)
    val body = weak $ g_counter_tm $ preferred $ rejected
    val goal = HOLogic.mk_Trueprop (HOLogic.mk_not body)

    val simps =
      ctxt
        addsimps
          [@{thm weakly_dominates_def},
           @{thm g_counter_tm_def}]
  in
    Goal.prove ctxt [] [] goal
      (fn {context, ...} =>
        resolve_tac context [@{thm g_counter_not_weakly_dominates}] 1
        ORELSE simp_tac simps 1)
  end

(*
  This function does NOT assume a successful search.  It receives a
  certificate only after the 0/1 restricted-payoff calculation has found
  a strict dominance witness and retained the theorem responsible for
  the preferred action's score 1.

  It then:
    A. takes that very theorem C(moral_payoff);
    B. applies Pigden generalization/instantiation to obtain C(g_counter);
    C. independently proves not C(g_counter);
    D. asks Isabelle's kernel to derive False from those two theorems.

  A successful result is therefore not hand-coded as an assumption:
  it must be an actual theorem object returned by the tactic search.
*)
fun prove_second_false
    (certificate : restricted_dominance_certificate) : thm =
  let
    val dominance_thm =
      require_clean_ought_proof g_counter_tm (#ought_theorem certificate)
    val theorem_ctxt = Proof_Context.init_global (Thm.theory_of_thm dominance_thm)
    val moral_concl = Thm.concl_of dominance_thm

    val (preferred0, rejected0) =
      (case dest_direct_moral_ought moral_concl of
         SOME pair => pair
       | NONE =>
           raise Fail
             "Second False: stored theorem is not direct weak dominance")

    (* If the action terms themselves contain moral_payoff, Pigden's
       substitution changes those occurrences too. *)
    val preferred = subst_payoff g_counter_tm preferred0
    val rejected = subst_payoff g_counter_tm rejected0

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

    (* Positive theorem: Pigden's theorem transports C(moral_payoff)
       to exactly the g_counter substitution. *)
    val conservative_instance =
      pigden_conservativity_instance
        g_counter_tm dominance_thm

    (* Negative theorem: the constant-one payoff cannot strictly dominate. *)
    val counterexample =
      require_clean_kernel_derivation
        (prove_g_counter_negation theorem_ctxt preferred rejected)

    val expected_instance =
      subst_payoff g_counter_tm moral_concl

    val _ =
      if Term.aconv_untyped
           (Thm.concl_of conservative_instance, expected_instance)
      then ()
      else
        raise Fail
          "Second False: transported theorem is not the expected substitution"

    (* EXPLICIT KERNEL CONTRADICTION: apply HOL's notE directly to the
       two actual theorem objects, with no temporary assumptions.

       The goal False is attacked by notE, whose premises are:
           ~ C(g_counter_tm)
           C(g_counter_tm)
       The counterexample theorem discharges the first subgoal, and the
       conservativity instance discharges the second.  Therefore the
       result is a theorem of False with no assumptions. *)
    val false_thm =
      Goal.prove theorem_ctxt [] []
        \<^prop>\<open>False\<close>
        (fn {context, ...} =>
          (* No simp/blast/auto fallback: these three resolutions are
             the entire proof of False. *)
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
       SOME (prove_second_false certificate))


(* Export the ML-derived kernel theorem as a named HOL theorem.
   Global_Theory.store_thm records the already-proved theorem; it does
   not manufacture or weaken the proof.  It returns a new immutable
   theory value, which the caller must retain as the next theory context.

   Example:
     val (named_false, thy') =
       export_second_false thy false_thm;

   The named fact in thy' is `pigden_second_false`. *)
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






(* ================================================================ *)
(* 10. GENERIC ENTRY POINT                                            *)
(* ================================================================ *)

(*
  preferred_tac, rejected_tac, and theorem_states are intentional inputs
  to this generic entry point.  They must be supplied by the caller; this
  file does not invent them or pretend that a successful tactic run has
  already occurred.

  This wrapper invokes the restricted-payoff certificate procedure with
  g_counter_tm as the alternative payoff.  It does NOT manufacture a
  successful proof result or assume that one exists.  A concrete end-to-end
  test therefore requires actual tactics and theorem states from the
  surrounding development.
*)
fun run_dominance_result
    (preferred_tac : tac)
    (rejected_tac : tac)
    (theorem_states : thm list)
    : restricted_dominance_certificate =
  manually_prove_restricted_dominance_properties
    preferred_tac rejected_tac theorem_states

(*
  Full generic pipeline:
    - it runs the supplied tactics and evaluates the restricted payoffs;
    - it RAISES an error unless strict restricted-payoff dominance is
      established by an actual 1-versus-0 witness;
    - it RAISES an error unless the retained ought theorem is closed,
      direct, non-vacuous, free of moral premises, free of Skip_Proof and
      all oracles, and has exactly Main's axiom basis;
    - only then does it generalize/instantiate the exact theorem and use
      notE directly to derive False.

  To make a successful theorem a named HOL fact, pass the returned thm
  to export_second_false and retain the returned theory value.  The
  exporter stores the theorem; it does not bypass the kernel.
*)
fun run_pigden_pipeline
    (preferred_tac : tac)
    (rejected_tac : tac)
    (theorem_states : thm list) : thm =
  let
    (* This call raises an error unless a clean, axiom-audited
       restricted-payoff dominance certificate has actually been built. *)
    val dominance_certificate =
      manually_prove_restricted_dominance_properties
        preferred_tac rejected_tac theorem_states
  in
    prove_second_false dominance_certificate
  end


(* End-to-end proof-and-export entry point.  This function is deliberately
   defined AFTER run_pigden_pipeline, so it has no forward reference.
   It computes the search result rather than assuming success:
     NONE     -> no False theorem exists to export;
     SOME thm -> the actual closed kernel theorem is registered as a
                 named HOL fact in the returned theory. *)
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

val _ = run_and_export_second_false (thy : theory)
                                    (preferred_tac : tac)
                                    (rejected_tac : tac)
                                    (theorem_states : thm list) : thm * theory
(*
  Example call shape (the names below stand for concrete values supplied
  by the surrounding development, not definitions made by this theory):

    val second_false =
      run_pigden_pipeline actual_preferred_tac actual_rejected_tac actual_states;

    val (named_false, thy') =
      export_second_false thy second_false;

  Do not report a successful reductio unless second_false is SOME thm.
  If it is SOME thm, inspect its proposition, premises, hypotheses,
  oracles, complete axiom dependencies, and theory ancestry.  Include
  dependencies inherited through actual_states and both tactics.  The
  empty-oracle check in prove_second_false is necessary but insufficient
  to attribute the result specifically to Isabelle/Main.
*)
\<close>

end
