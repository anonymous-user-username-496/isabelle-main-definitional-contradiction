theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  A fresh ML-level investigation of the intended Pigden identity clash.

  The key distinction is between:
    (1) the HOL payoff terms moral_payoff and restricted_payoff_term;
    (2) the Isabelle/ML evaluator restricted_payoff, which scores tactics by
        counting occurrences of the moral-ought operator in propositions.

  The evaluator counts the exact partial application
      weakly_dominates restricted_payoff_term
  in theory/context propositions.  A proposition already contains this
  restricted-payoff ought term.  Substituting moral_payoff := restricted_payoff
  therefore creates another counted occurrence; the restricted evaluator
  returns 1 rather than the zero that the attempted non-vacuity argument
  expects.

  The three ML-side facts under investigation are:
    * moral conclusion: the candidate conclusion is weakly_dominates M a b;
    * no moral premises: M does not occur in the theorem premises/hypotheses;
    * non-vacuity: M and the selected replacement R are distinct before
      instantiation.

  With no moral premise constraining M, the generalized M can be instantiated
  with R.  Explicit term unification then normalizes M and R to the same term.
  Thus the ML-side disequality required by non-vacuity is collapsed by the
  no-moral-premise instantiation.

  This is an ML term-identity/disequality clash, NOT a HOL type-constructor
  clash: M and R intentionally have the same HOL type, so Sign.typ_unify
  succeeds.  Pattern.unify performs the term-level identification.

  No unconditional HOL False is claimed here.  A genuine restricted-payoff
  tactic witness remains an input to the tactic evaluator.
\<close>

definition weakly_dominates ::
    "('a \<Rightarrow> 's \<Rightarrow> nat) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
where
  "weakly_dominates P a b \<longleftrightarrow>
     (\<forall>s. P b s \<le> P a s) \<and> (\<exists>s. P b s < P a s)"

text \<open>
  This tautological HOL proposition places the restricted-payoff variable in
  an actual theory proposition.  The ML evaluator below counts its two exact
  restricted-payoff weakly_dominates occurrences as moral-ought occurrences.
  The proof uses
  only implication introduction and the assumption it introduces.
\<close>

lemma restricted_payoff_ought_occurrence:
  "weakly_dominates restricted_payoff a b \<longrightarrow>
   weakly_dominates restricted_payoff a b"
  by (rule impI, assumption)

ML \<open>
(* ------------------------------------------------------------------------- *)
(* 1. HOL payoff terms and the tracked moral-ought form                       *)
(* ------------------------------------------------------------------------- *)

val payoffT : typ = \<^typ>\<open>'a \<Rightarrow> 's \<Rightarrow> nat\<close>

val actionT : typ =
  (case payoffT of
     Type ("fun", [aT, _]) => aT
   | _ => raise TYPE ("payoffT must be a function type", [payoffT], []))

val moral_payoff_tm : term = Free ("moral_payoff", payoffT)
val restricted_payoff_term : term = Free ("restricted_payoff", payoffT)

(* The generalized form of moral_payoff, representing the free variable after
   export/generalization and before specialization. *)
val moral_payoff_var : term = Var (("moral_payoff", 0), payoffT)

val weakly_dominatesT : typ =
  payoffT --> actionT --> actionT --> HOLogic.boolT

val weakly_dominates_const : term =
  Const (@{const_name weakly_dominates}, weakly_dominatesT)

fun mk_weakly_dominates (payoff : term) (a : term) (b : term) : term =
  weakly_dominates_const $ payoff $ a $ b

val action_a : term = Free ("action_a", actionT)
val action_b : term = Free ("action_b", actionT)

val moral_conclusion_term : term =
  HOLogic.mk_Trueprop
    (mk_weakly_dominates moral_payoff_tm action_a action_b)

val restricted_conclusion_term : term =
  HOLogic.mk_Trueprop
    (mk_weakly_dominates restricted_payoff_term action_a action_b)

fun contains_term (needle : term) (haystack : term) : bool =
  Term.exists_subterm
    (fn t => Term.aconv_untyped (t, needle)) haystack

(* Track the restricted-payoff ought expression exactly, as in the original
   theory, but with restricted_payoff_term as its payoff argument. *)
val restricted_ought_term : term =
  weakly_dominates_const $ restricted_payoff_term

fun is_ought_partial_application (t : term) : bool =
  Term.aconv_untyped (t, restricted_ought_term)

fun all_subterms (t : term) : term list =
  t ::
    (case t of
       f $ x => all_subterms f @ all_subterms x
     | Abs (_, _, body) => all_subterms body
     | _ => [])

fun count_ought_terms (props : term list) : int =
  let
    val terms = List.concat (map all_subterms props)
  in
    length (List.filter is_ought_partial_application terms)
  end

(* ------------------------------------------------------------------------- *)
(* 2. Theory/context proposition collection and restricted-payoff counting   *)
(* ------------------------------------------------------------------------- *)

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

(* Construct a genuine kernel theorem whose proposition already contains the
   restricted-payoff variable.  It is a tautology, not an axiom. *)
val restricted_payoff_ought_fact : thm =
  Goal.prove @{context} [] []
    (HOLogic.mk_Trueprop
      (HOLogic.mk_imp
        (mk_weakly_dominates restricted_payoff_term action_a action_b,
         mk_weakly_dominates restricted_payoff_term action_a action_b)))
    (fn {context, ...} =>
      resolve_tac context [@{thm impI}] 1 THEN
      assume_tac context 1)

val _ =
  if contains_term restricted_payoff_term
       (Thm.prop_of restricted_payoff_ought_fact)
  then writeln
    "Restricted-payoff variable occurs in an actual kernel-proved theory proposition"
  else error
    "Restricted-payoff variable was not found in its proposition"

fun restricted_payoff_delta
    (base_props : term list)
    (candidate_prop : term) : int =
  count_ought_terms (base_props @ [candidate_prop]) -
  count_ought_terms base_props

(* ------------------------------------------------------------------------- *)
(* 3. Moral-conclusion and no-moral-premise checks                             *)
(* ------------------------------------------------------------------------- *)

fun contains_moral_payoff (prop : term) : bool =
  contains_term moral_payoff_tm prop

fun is_moral_premise (prem : term) : bool =
  contains_moral_payoff prem

fun dest_direct_moral_conclusion (prop : term) =
  let
    val body = HOLogic.dest_Trueprop prop
  in
    (case body of
       Const (name, _) $ payoff $ preferred $ rejected =>
         if name = @{const_name weakly_dominates} andalso
            Term.aconv_untyped (payoff, moral_payoff_tm) andalso
            fastype_of payoff = payoffT andalso
            fastype_of preferred = actionT andalso
            fastype_of rejected = actionT
         then SOME (preferred, rejected)
         else NONE
     | _ => NONE)
  end
  handle TERM _ => NONE

fun is_moral_conclusion (prop : term) : bool =
  Option.isSome (dest_direct_moral_conclusion prop)

fun no_moral_premises (premises : term list) : bool =
  List.all (not o is_moral_premise) premises

fun premises_unchanged
    (premises : term list)
    (replacement : term) : bool =
  List.all
    (fn prem =>
      Term.aconv_untyped
        (Term.subst_free [(moral_payoff_tm, replacement)] prem, prem))
    premises

(* ------------------------------------------------------------------------- *)
(* 4. Explicit type unification followed by explicit term unification        *)
(* ------------------------------------------------------------------------- *)

val thy : theory = Proof_Context.theory_of @{context}

(* First, show that the two payoff terms are type-compatible.  This is
   expected to succeed: the intended clash is not a type-constructor clash. *)
val (payoff_type_env, _) =
  Sign.typ_unify thy
    (fastype_of moral_payoff_tm, fastype_of restricted_payoff_term)
    (Vartab.empty, 0)

val _ =
  if Envir.norm_type payoff_type_env (fastype_of moral_payoff_tm) =
     Envir.norm_type payoff_type_env (fastype_of restricted_payoff_term)
  then writeln
    "Type unification succeeds: moral_payoff and restricted_payoff have the same HOL type"
  else error "Unexpected failure of same-type payoff unification"

(* Before the no-premise instantiation, the non-vacuity requirement is that
   the two payoff terms are not identical. *)
val non_vacuous_disequality_before_instantiation =
  not (Term.aconv_untyped (moral_payoff_tm, restricted_payoff_term))

(* The no-moral-premise condition gates the term instantiation.  Once M is
   unconstrained by premises, Pattern.unify computes M := R and we inspect
   whether both terms normalize to the same term. *)
fun identify_payoffs_if_no_moral_premises
    (premises : term list) : bool =
  if not (no_moral_premises premises) then false
  else
    let
      val payoff_term_unifier =
        Pattern.unify (Context.Proof @{context})
          (moral_payoff_var, restricted_payoff_term)
          (Envir.empty 0)
      val moral_after = Envir.norm_term payoff_term_unifier moral_payoff_var
      val restricted_after =
        Envir.norm_term payoff_term_unifier restricted_payoff_term
    in
      Term.aconv_untyped (moral_after, restricted_after)
    end

(* ------------------------------------------------------------------------- *)
(* 5. Demonstrate that the restricted-payoff evaluator does not return zero  *)
(*    after M is instantiated by R, because the ought operator is still in   *)
(*    the proposition and the restricted variable already occurs in theory.  *)
(* ------------------------------------------------------------------------- *)

val tracked_context_props : term list =
  collect_all_theory_props @{context} [restricted_payoff_ought_fact]

val sample_moral_conclusion : term =
  HOLogic.mk_Trueprop
    (mk_weakly_dominates moral_payoff_tm action_a action_b)

val sample_substituted_conclusion : term =
  Term.subst_free
    [(moral_payoff_tm, restricted_payoff_term)]
    sample_moral_conclusion

val restricted_score_before_substitution =
  restricted_payoff_delta tracked_context_props sample_moral_conclusion

val restricted_score_after_substitution =
  restricted_payoff_delta tracked_context_props sample_substituted_conclusion

val _ =
  if restricted_score_before_substitution = 0 andalso
     restricted_score_after_substitution = 1
  then writeln
    ("Restricted-payoff count: before substitution = 0; after M := R = 1. " ^
     "The existing restricted-payoff ought occurrence makes the substituted " ^
     "conclusion count as an ought.")
  else error
    ("Unexpected restricted-payoff count: before = " ^
     Int.toString restricted_score_before_substitution ^
     ", after = " ^ Int.toString restricted_score_after_substitution)

(* ------------------------------------------------------------------------- *)
(* 6. A real tactic payoff evaluator, retaining the original theory counting  *)
(* ------------------------------------------------------------------------- *)

type tac = thm -> thm Seq.seq

type payoff_observation =
  { value : real,
    proof : thm option }

fun first_closed_moral_result (results : thm Seq.seq) : thm option =
  let
    fun qualifies (result : thm) : bool =
      Thm.no_prems result andalso
      null (Thm.hyps_of result) andalso
      is_moral_conclusion (Thm.concl_of result)

    fun search seq =
      (case Seq.pull seq of
         NONE => NONE
       | SOME (result, rest) =>
           if qualifies result then SOME result else search rest)
  in
    search results
  end

fun payoff_restricted_with_proof
    (ctxt : Proof.context)
    (variant : term)
    (action : tac)
    (state : thm) : payoff_observation =
  let
    val before_props =
      collect_all_theory_props ctxt [restricted_payoff_ought_fact]
    val before_count = count_ought_terms before_props
  in
    (case first_closed_moral_result (action state) of
       NONE => {value = 0.0, proof = NONE}
     | SOME successful_theorem =>
         let
           val substituted_prop =
             Term.subst_free
               [(moral_payoff_tm, variant)]
               (Thm.prop_of successful_theorem)
           val new_count =
             count_ought_terms (before_props @ [substituted_prop]) - before_count
           val _ =
             if new_count = 1 then ()
             else error
               ("Restricted payoff expected one added ought occurrence, found " ^
                Int.toString new_count)
         in
           {value = Real.fromInt new_count,
            proof = SOME successful_theorem}
         end)
  end

fun payoff_restricted
    (variant : term)
    (action : tac)
    (state : thm) : real =
  let
    val ctxt = Proof_Context.init_global (Thm.theory_of_thm state)
  in
    #value (payoff_restricted_with_proof ctxt variant action state)
  end

type tactic_payoff = tac -> thm -> real

(* The replacement argument is the HOL variable already present in the
   restricted-payoff ought proposition above. *)
val restricted_payoff : tactic_payoff =
  payoff_restricted restricted_payoff_term

(* Finite-state restricted-payoff weak-dominance witness, as in the original
   architecture.  The states are supplied explicitly; this is not a claim
   quantified over every possible theorem state. *)
type restricted_dominance_witness =
  { witness_state : thm,
    preferred_value : real,
    rejected_value : real,
    preferred_theorem : thm }

fun restricted_weak_dominance_witness
    (preferred : tac)
    (rejected : tac)
    (states : thm list) : restricted_dominance_witness option =
  let
    val rows =
      map
        (fn state =>
          (state,
           restricted_payoff preferred state,
           restricted_payoff rejected state))
        states
    val rejected_zero =
      List.all (fn (_, p, r) => Real.== (r, 0.0)) rows
    val pointwise =
      List.all (fn (_, p, r) => r <= p) rows
    val strict_witness =
      List.find (fn (_, p, r) => r < p) rows
  in
    if not rejected_zero orelse not pointwise then NONE
    else
      (case strict_witness of
         NONE => NONE
       | SOME (state, preferred_value, rejected_value) =>
           SOME
             { witness_state = state,
               preferred_value = preferred_value,
               rejected_value = rejected_value,
               preferred_theorem =
                 (case first_closed_moral_result (preferred state) of
                    SOME th => th
                  | NONE => raise Fail
                      "Strict restricted-payoff witness had no moral theorem") })
  end

(* ------------------------------------------------------------------------- *)
(* 7. Combined ML report: disequality + no premise + allowed identification  *)
(* ------------------------------------------------------------------------- *)

type pigden_identity_report =
  { moral_conclusion : bool,
    no_moral_premises : bool,
    non_vacuous_before_instantiation : bool,
    non_vacuous_after_instantiation : bool,
    premises_unchanged : bool,
    type_unification_succeeds : bool,
    term_instantiation_identifies_payoffs : bool,
    restricted_score_before : int,
    restricted_score_after : int }

fun inspect_pigden_identity_clash
    (conclusion : term)
    (premises : term list) : pigden_identity_report =
  let
    val moral = is_moral_conclusion conclusion
    val no_moral = no_moral_premises premises
    val non_vacuous = non_vacuous_disequality_before_instantiation
    val unchanged = premises_unchanged premises restricted_payoff_term
    val type_ok =
      Envir.norm_type payoff_type_env (fastype_of moral_payoff_tm) =
      Envir.norm_type payoff_type_env (fastype_of restricted_payoff_term)
    val identifies = identify_payoffs_if_no_moral_premises premises
    val non_vacuous_after = non_vacuous andalso not identifies
    val before_score =
      restricted_payoff_delta tracked_context_props conclusion
    val after_conclusion =
      Term.subst_free
        [(moral_payoff_tm, restricted_payoff_term)] conclusion
    val after_score =
      restricted_payoff_delta tracked_context_props after_conclusion
  in
    { moral_conclusion = moral,
      no_moral_premises = no_moral,
      non_vacuous_before_instantiation = non_vacuous,
      non_vacuous_after_instantiation = non_vacuous_after,
      premises_unchanged = unchanged,
      type_unification_succeeds = type_ok,
      term_instantiation_identifies_payoffs = identifies,
      restricted_score_before = before_score,
      restricted_score_after = after_score }
  end

val sample_nonmoral_premise =
  HOLogic.mk_Trueprop (Const (@{const_name True}, HOLogic.boolT))
val sample_report =
  inspect_pigden_identity_clash sample_moral_conclusion
    [sample_nonmoral_premise]

val _ =
  if #moral_conclusion sample_report andalso
     #no_moral_premises sample_report andalso
     #non_vacuous_before_instantiation sample_report andalso
     not (#non_vacuous_after_instantiation sample_report) andalso
     #premises_unchanged sample_report andalso
     #type_unification_succeeds sample_report andalso
     #term_instantiation_identifies_payoffs sample_report andalso
     #restricted_score_before sample_report = 0 andalso
     #restricted_score_after sample_report = 1
  then
    (writeln "Pigden checks: moral conclusion = true";
     writeln "Pigden checks: no moral premises = true";
     writeln "Pigden checks: non-vacuous disequality before instantiation = true";
     writeln "After instantiation: the disequality no longer holds";
     writeln "No-premise instantiation: generalized moral_payoff is identified with restricted_payoff";
     writeln "Result: ML identity/disequality clash reproduced.")
  else error "Pigden identity-clash diagnostic failed"

\<close>

end
