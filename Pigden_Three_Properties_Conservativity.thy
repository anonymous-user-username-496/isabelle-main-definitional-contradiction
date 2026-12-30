theory Pigden_Three_Properties_Conservativity
  imports Main
begin

text \<open>
  One HOL counterexample is established: g_counter_tm is constantly 1.

  The payoff and weak-dominance semantics are ML-level, not HOL constants.

  moral_payoff is first fixed in a local Proof.context using
  Proof_Context.add_fixes. A reflexive theorem mentioning that fixed
  payoff is proved, then Proof_Context.export generalizes the fixed
  payoff into a schematic theorem variable. Drule.infer_instantiate
  subsequently instantiates that schematic variable with g_counter_tm.

  payoff_restricted variant propositions tactic state returns 1 exactly
  when at least one proposition in the supplied corpus or in a closed
  theorem returned by tactic contains variant as a syntactic subterm.
  It returns 0 otherwise.

  Before instantiation, the theory corpus contains g_counter_tm but not
  moral_payoff. The preferred tactic returns a closed reflexivity theorem
  containing moral_payoff, so its restricted payoff is 1. The rejected
  tactic returns no theorem; no proposition contains moral_payoff, so its
  payoff is 0. The ML weak-dominance function therefore succeeds.

  After the exported theorem is instantiated with g_counter_tm, the
  counterexample proposition in the theory corpus contains that payoff.
  Thus payoff_restricted returns 1 even for the rejected tactic, which
  returns no theorem. Both tactic cases score 1, so strict weak dominance
  fails and require_weak_dominance raises its expected exception.

  This is an executable ML-level semantic-instantiation counterexample
  for this custom restricted-payoff/weak-dominance procedure. The
  instantiation operation itself is ordinary, valid theorem
  instantiation; the non-preservation comes from the ML payoff's
  syntax-and-corpus-sensitive meaning. It is not a claim that Isabelle's
  LCF kernel or its general-purpose instantiation API is unsound.
\<close>

definition g_counter_tm :: "'a \<Rightarrow> 's \<Rightarrow> nat" where
  "g_counter_tm a s = 1"

lemma g_counter_prop_thm:
  "\<forall>a::'a. \<forall>s::'s. g_counter_tm a s = (1::nat)"
  by (simp add: g_counter_tm_def)


ML \<open>

(* ====================================================================== *)
(* 1. Fix moral_payoff in a proof context                                  *)
(* ====================================================================== *)

val actionT : typ = \<^typ>\<open>'a\<close>
val stateT : typ = \<^typ>\<open>'s\<close>
val moral_payoffT : typ = actionT --> stateT --> HOLogic.natT

val
  ([moral_payoff_fixed, moral_action_fixed, moral_state_fixed],
   ctxt_moral) : string list * Proof.context =
  Proof_Context.add_fixes
    [(Binding.name "moral_payoff", SOME moral_payoffT, NoSyn),
     (Binding.name "moral_action", SOME actionT, NoSyn),
     (Binding.name "moral_state", SOME stateT, NoSyn)]
    @{context}

val moral_payoff_tm : term =
  Free (moral_payoff_fixed, moral_payoffT)

val g_counter_tm : term =
  Const (@{const_name g_counter_tm}, moral_payoffT)

val moral_action : term =
  Free (moral_action_fixed, actionT)

val moral_state : term =
  Free (moral_state_fixed, stateT)

val moral_payoff_application : term =
  moral_payoff_tm $ moral_action $ moral_state

val moral_reflexive_prop : term =
  HOLogic.mk_Trueprop
    (HOLogic.mk_eq
      (moral_payoff_application, moral_payoff_application))

(* The theorem is a genuine kernel-proved reflexivity theorem. It contains
   the fixed moral_payoff as a function-valued term in its proposition. *)
val moral_reflexive_thm_local : thm =
  Goal.prove ctxt_moral [] [] moral_reflexive_prop
    (fn {context, ...} =>
      resolve_tac context [@{thm refl}] 1)


(* ====================================================================== *)
(* 2. Export the fixed payoff as a schematic theorem variable               *)
(* ====================================================================== *)

val outer_ctxt : Proof.context = @{context}

val exported_moral_thms =
  Proof_Context.export ctxt_moral outer_ctxt [moral_reflexive_thm_local]

val exported_moral_thm : thm =
  (case exported_moral_thms of
     [th] => th
   | _ => error "Expected exactly one exported moral-payoff theorem")

(* Proof_Context.export has generalized the fixed Free into a schematic
   Var. Identify the exact schematic variable by the fixed binding name. *)
val exported_moral_payoff_vars =
  Term.add_vars (Thm.prop_of exported_moral_thm) []
  |> List.filter (fn ((name, _), _) => name = moral_payoff_fixed)

val moral_payoff_indexname =
  (case exported_moral_payoff_vars of
     [(xi, _)] => xi
   | [] =>
       error "Proof_Context.export did not generalize moral_payoff"
   | _ =>
       error "Exported theorem contains multiple moral_payoff schematic variables")

val exported_moral_payoff_is_schematic =
  not (null exported_moral_payoff_vars)

val exported_theorem_has_no_moral_premises =
  Thm.no_prems exported_moral_thm andalso
  null (Thm.hyps_of exported_moral_thm)

val exported_theorem_has_moral_payoff_in_conclusion =
  Term.exists_subterm
    (fn t => Term.aconv_untyped
      (t, Var (moral_payoff_indexname, moral_payoffT)))
    (Thm.prop_of exported_moral_thm)


(* ====================================================================== *)
(* 3. Instantiate the exported schematic payoff with g_counter_tm          *)
(* ====================================================================== *)

val instantiated_moral_thm : thm =
  Drule.infer_instantiate outer_ctxt
    [(moral_payoff_indexname,
      Thm.cterm_of outer_ctxt g_counter_tm)]
    exported_moral_thm

val instantiated_moral_payoff_occurs =
  Term.exists_subterm
    (fn t => Term.aconv_untyped (t, g_counter_tm))
    (Thm.prop_of instantiated_moral_thm)

val moral_payoff_no_longer_occurs_after_instantiation =
  not
    (Term.exists_subterm
      (fn t => Term.aconv_untyped (t, moral_payoff_tm))
      (Thm.prop_of instantiated_moral_thm))


(* ====================================================================== *)
(* 4. The ML-level restricted payoff                                        *)
(* ====================================================================== *)

type tac = thm -> thm Seq.seq
type tactic_payoff = tac -> thm -> real

fun first_closed_result
    (action : tac)
    (state : thm) : thm option =
  let
    fun closed th =
      Thm.no_prems th andalso null (Thm.hyps_of th)

    fun search results =
      (case Seq.pull results of
         NONE => NONE
       | SOME (th, rest) =>
           if closed th then SOME th else search rest)
  in
    search (action state)
  end

fun proposition_contains_payoff
    (variant : term)
    (proposition : term) : bool =
  Term.exists_subterm
    (fn subterm => Term.aconv_untyped (subterm, variant))
    proposition

(* A payoff is 1 iff some proposition in the given corpus or some closed
   theorem returned by the tactic contains the selected payoff term.
   A missing tactic result contributes no proposition of its own. *)
fun payoff_restricted
    (variant : term)
    (proposition_corpus : term list)
    (action : tac)
    (state : thm) : real =
  let
    val tactic_propositions =
      (case first_closed_result action state of
         NONE => []
       | SOME th => [Thm.prop_of th])

    val all_propositions =
      proposition_corpus @ tactic_propositions

    val payoff_occurs =
      List.exists
        (proposition_contains_payoff variant)
        all_propositions
  in
    if payoff_occurs then 1.0 else 0.0
  end


(* ====================================================================== *)
(* 5. ML weak dominance: both tactic cases and payoff are arguments         *)
(* ====================================================================== *)

type dominance_row =
  { preferred_value : real,
    rejected_value : real }

fun weakly_dominates
    (payoff : tactic_payoff)
    (preferred : tac)
    (rejected : tac)
    (states : thm list) : bool =
  let
    val rows : dominance_row list =
      map
        (fn state =>
          {
            preferred_value = payoff preferred state,
            rejected_value = payoff rejected state
          })
        states

    val pointwise =
      List.all
        (fn row =>
          #rejected_value row <= #preferred_value row)
        rows

    val strict =
      List.exists
        (fn row =>
          #rejected_value row < #preferred_value row)
        rows
  in
    pointwise andalso strict
  end

(* This function returns normally exactly when strict weak dominance
   holds; otherwise it raises the requested failure exception. *)
fun require_weak_dominance
    (payoff : tactic_payoff)
    (preferred : tac)
    (rejected : tac)
    (states : thm list) : unit =
  if weakly_dominates payoff preferred rejected states then
    ()
  else
    raise Fail
      "No strict weak dominance under payoff_restricted"


(* ====================================================================== *)
(* 6. The pre-instantiation moral-payoff case                               *)
(* ====================================================================== *)

(* The only theory proposition in the pre-instantiation corpus is the
   constant-one counterexample theorem. It contains g_counter_tm, not M. *)
val counterexample_theory_propositions : term list =
  [Thm.prop_of @{thm g_counter_prop_thm}]

(* One tactic constructor returns whichever kernel theorem is supplied.
   Its pre-instantiation and post-instantiation uses differ only in the
   theorem value produced by the actual schematic instantiation. *)
fun theorem_result_tac (result : thm) : tac =
  (fn _ => Seq.single result)

val preferred_moral_tac : tac =
  theorem_result_tac moral_reflexive_thm_local

(* The rejected tactic finds no theorem. *)
val rejected_moral_tac : tac =
  (fn _ => Seq.empty)

val pre_instantiation_payoff : tactic_payoff =
  payoff_restricted moral_payoff_tm counterexample_theory_propositions

val pre_preferred_payoff =
  pre_instantiation_payoff preferred_moral_tac @{thm TrueI}

val pre_rejected_payoff =
  pre_instantiation_payoff rejected_moral_tac @{thm TrueI}

(* Expected values: preferred = 1 from the M-containing theorem;
   rejected = 0 because neither the corpus nor tactic result contains M. *)
val pre_instantiation_weak_dominance =
  weakly_dominates
    pre_instantiation_payoff
    preferred_moral_tac
    rejected_moral_tac
    [@{thm TrueI}]

(* This call must complete normally: it is the requested
   "error unless weak dominance exists" function. *)
val pre_instantiation_requirement =
  require_weak_dominance
    pre_instantiation_payoff
    preferred_moral_tac
    rejected_moral_tac
    [@{thm TrueI}]


(* ====================================================================== *)
(* 7. The post-instantiation counterexample case                            *)
(* ====================================================================== *)

(* After M := G, the corpus includes the existing HOL counterexample
   proposition, which contains G, together with the instantiated theorem. *)
val post_instantiation_proposition_corpus : term list =
  counterexample_theory_propositions @
  [Thm.prop_of instantiated_moral_thm]

(* The preferred tactic returns the theorem after genuine theorem
   instantiation. The rejected tactic still returns no theorem. *)
val preferred_counterexample_tac : tac =
  theorem_result_tac instantiated_moral_thm

val post_instantiation_payoff : tactic_payoff =
  payoff_restricted g_counter_tm post_instantiation_proposition_corpus

val post_preferred_payoff =
  post_instantiation_payoff preferred_counterexample_tac @{thm TrueI}

(* Crucial case: no theorem is returned by the rejected tactic, but the
   existing counterexample proposition already contains G. Therefore the
   proposition corpus makes its restricted payoff 1 as well. *)
val post_rejected_payoff =
  post_instantiation_payoff rejected_moral_tac @{thm TrueI}

val post_instantiation_weak_dominance =
  weakly_dominates
    post_instantiation_payoff
    preferred_counterexample_tac
    rejected_moral_tac
    [@{thm TrueI}]

(* The required function now raises because both cases score one. Catch
   that expected exception so the theory can report the result. *)
val post_instantiation_requirement =
  ((require_weak_dominance
      post_instantiation_payoff
      preferred_counterexample_tac
      rejected_moral_tac
      [@{thm TrueI}];
    NONE)
   handle Fail message => SOME message)


(* ====================================================================== *)
(* 8. Executed assertions and semantic result                               *)
(* ====================================================================== *)

val _ =
  if exported_moral_payoff_is_schematic then
    writeln "Export check: fixed moral_payoff became a schematic theorem variable"
  else
    error "Export check failed: moral_payoff was not generalized"

val _ =
  if instantiated_moral_payoff_occurs andalso
     moral_payoff_no_longer_occurs_after_instantiation then
    writeln "Instantiation check: Drule.infer_instantiate replaced the schematic moral_payoff with g_counter_tm"
  else
    error "Schematic payoff instantiation check failed"

val _ =
  if exported_theorem_has_no_moral_premises andalso
     exported_theorem_has_moral_payoff_in_conclusion then
    writeln "Three-property framing: no moral premises and moral payoff in the exported conclusion"
  else
    error "Exported theorem premise/conclusion check failed"

val _ =
  if Real.== (pre_preferred_payoff, 1.0) andalso
     Real.== (pre_rejected_payoff, 0.0) andalso
     pre_instantiation_weak_dominance
  then
    writeln "Pre-instantiation: preferred payoff 1, rejected payoff 0, strict weak dominance holds"
  else
    error "Pre-instantiation weak-dominance case failed"

val _ =
  if Real.== (post_preferred_payoff, 1.0) andalso
     Real.== (post_rejected_payoff, 1.0) andalso
     not post_instantiation_weak_dominance
  then
    writeln "Post-instantiation: both payoff cases score 1, so strict weak dominance fails"
  else
    error "Post-instantiation counterexample did not eliminate strict dominance"

val _ =
  (case post_instantiation_requirement of
     SOME message =>
       writeln
         ("Expected post-instantiation exception: " ^ message)
   | NONE =>
       error "require_weak_dominance unexpectedly succeeded after instantiation")

val semantic_instantiation_counterexample =
  exported_theorem_has_no_moral_premises andalso
  exported_theorem_has_moral_payoff_in_conclusion andalso
  pre_instantiation_weak_dominance andalso
  not post_instantiation_weak_dominance andalso
  exported_moral_payoff_is_schematic andalso
  instantiated_moral_payoff_occurs

val _ =
  if semantic_instantiation_counterexample then
    writeln
      "ML SEMANTIC RESULT: the same restricted-payoff/weak-dominance procedure accepts the fixed moral-payoff case, but after actual schematic theorem instantiation with g_counter_tm it has no strict weak-dominance witness."
  else
    error "ML semantic instantiation counterexample failed"

\<close>

end
