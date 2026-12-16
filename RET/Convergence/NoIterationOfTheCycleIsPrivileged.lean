/-
Copyright (c) 2026 RET program. GPL-3.0.

# NoIterationOfTheCycleIsPrivileged — a halt of the passage's advance is a distinction it draws on the
  tower's stages; when that distinction is preserved by the passage's own step (no iteration is
  privileged), the advance never stops, so `ForcedAdvance`'s stoppage clause follows from its other
  four clauses; the carry privileges no iteration; and without that condition the other four clauses
  admit an advance that stops

## §1 — a halt is a distinction

If the advance stops at some stage of depth `k` and not at another, "stops here" is a
`DistinguishingStructure` on the stages (`a_halt_is_a_distinction`).

## §2 — no privileged iteration, no stoppage

`NoIterationIsPrivileged adv`: wherever stopping distinguishes stages, the carry's step preserves it.
With the clause on a leg arriving within (`WithinClause`) and the rung clause (`RungClause`: each
closure of the traversal runs to the next), the
advance never stops (`no_stoppage_of_no_privileged_iteration`): a stage on the forward leg lands, and the
step after a stage on the return leg is on the forward leg (`legOf_next_of_ne_forward`). So any advance
meeting the other four clauses of `ForcedAdvance` and privileging no iteration is a forced advance
(`forcedAdvance_of_no_privileged_iteration`).

## §3 — the condition is met, and it does work

The carry privileges no iteration (`the_carry_privileges_no_iteration`). Without the condition, the
other four clauses admit an advance that stops at the sink end of every rung at every depth `≥ 1`
(`without_it_the_advance_can_stop`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheCarryAndTheGluingAreForced
import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
import Mathlib

namespace RET.Convergence.NoIterationOfTheCycleIsPrivileged

open RET.Convergence.TheCarryAndTheGluingAreForced
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg End)

/-! ## §1 — a halt is a distinction -/

/-- The advance stops at the stage `x` of depth `k`. -/
def StopsAt {E : Type} (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) (k : ℕ) (x : Stage k) : Prop :=
  adv k x = none

/-- **F — a halt is a distinction**: if the advance stops at some stage of depth `k` and not at
another, "stops here" is a `DistinguishingStructure` on the stages of depth `k`. -/
theorem a_halt_is_a_distinction {E : Type} (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) (k : ℕ)
    (hs : ∃ x, StopsAt adv k x) (hn : ∃ y, ¬ StopsAt adv k y) :
    Nonempty (RET.Philosophy.Q1ImpossibilityOfAbsenceTyped.DistinguishingStructure (Stage k)) :=
  ⟨⟨StopsAt adv k, hs, hn⟩⟩

/-! ## §2 — no privileged iteration, no stoppage -/

/-- **No iteration is privileged**: wherever stopping distinguishes the stages of a depth, the carry's
step preserves it. -/
def NoIterationIsPrivileged {E : Type} (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) : Prop :=
  ∀ k, (∃ x, StopsAt adv k x) → (∃ y, ¬ StopsAt adv k y) →
    ∀ x : Stage k, StopsAt adv k x ↔ StopsAt adv k (next x)

/-- The clause on a leg arriving within, as a hypothesis. -/
abbrev WithinClause {E : Type} (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) : Prop :=
  ∀ k (p : Stage k) (l l' : Leg), l.arrival = none → l'.departure = l.arrival →
    adv (k + 1) (legHalf p l) = some (Sum.inl (legHalf p l'))

/-- The clause on a leg arriving at the sink, as a hypothesis. -/
abbrev SinkClause {E : Type} (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) : Prop :=
  ∀ k (p q : Stage k) (l l' : Leg) (s : Stage (k + 1)),
    l.arrival = some End.sink → l'.departure = some End.source → adv k p = some (Sum.inl q) →
    adv (k + 1) (legHalf p l) = some (Sum.inl s) → s = legHalf q l'

/-- The rung clause, as a hypothesis: at depth `0` the advance runs each closure of the traversal to the
next (`ForcedAdvance.the_closure_runs_to_the_next_closure`; the step by the returns is then a theorem,
`TheCarryAndTheGluingAreForced.the_closure_clause_iff_rung_clause`). -/
abbrev RungClause {E : Type} (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) : Prop :=
  ∀ x : BuiltStage 0, adv 0 x.present = some (Sum.inl x.passage.present)

theorem legOf_next_of_ne_forward {k : ℕ} (x : Stage (k + 1)) (h : legOf x ≠ Leg.forward) :
    legOf (next x) = Leg.forward := by
  have hb : legOf x = Leg.back := by simpa using eq_reverse_of_ne h
  obtain ⟨p, l, rfl⟩ := exists_legHalf x
  rw [legOf_legHalf] at hb
  subst hb
  rw [← legStep_eq_next, legStep, stepOver_legHalf, legOf_legHalf]; rfl

/-- **F — no privileged iteration, no stoppage**: with the clause on a leg arriving within and the
rung clause, an advance privileging no iteration never stops. -/
theorem no_stoppage_of_no_privileged_iteration {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)} (hiter : NoIterationIsPrivileged adv)
    (hwl : WithinClause adv) (hrung : RungClause adv) : ∀ k x, adv k x ≠ none := by
  intro k x hx
  cases k with
  | zero =>
    have hx0 : x = bedrockAt 0 x.rung := by
      have := x.lt
      ext
      · rfl
      · simp only [bedrockAt]; simp at this; omega
    rw [hx0, (the_closure_clause_iff_rung_clause adv).mp hrung] at hx
    exact Option.some_ne_none _ hx
  | succ k =>
    have hland : ∀ y : Stage (k + 1), legOf y = Leg.forward → ¬ StopsAt adv (k + 1) y := by
      intro y hy hn
      have hs := hwl k (trunc y) Leg.forward Leg.back rfl rfl
      rw [← hy, legHalf_trunc_legOf] at hs
      unfold StopsAt at hn
      rw [hs] at hn; exact Option.some_ne_none _ hn
    have hxf : legOf x ≠ Leg.forward := fun h => hland x h hx
    have hy : ¬ StopsAt adv (k + 1) (legHalf (trunc x) Leg.forward) := hland _ (legOf_legHalf _ _)
    exact hland (next x) (legOf_next_of_ne_forward x hxf) ((hiter (k + 1) ⟨x, hx⟩ ⟨_, hy⟩ x).mp hx)

/-- **F — the stoppage clause follows**: an advance meeting the other clauses of `ForcedAdvance` and
privileging no iteration is a forced advance. -/
theorem forcedAdvance_of_no_privileged_iteration {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (hext : ∀ k x e, adv k x ≠ some (Sum.inr e)) (hwl : WithinClause adv) (hsink : SinkClause adv)
    (hrung : RungClause adv) (hiter : NoIterationIsPrivileged adv) : ForcedAdvance E adv where
  no_stoppage := no_stoppage_of_no_privileged_iteration hiter hwl hrung
  no_external_basis := hext
  the_leg_after_arriving_within := hwl
  the_leg_after_arriving_at_the_sink := hsink
  the_closure_runs_to_the_next_closure := hrung

/-! ## §3 — the condition is met, and it does work -/

/-- **F — the carry privileges no iteration.** -/
theorem the_carry_privileges_no_iteration : NoIterationIsPrivileged carryAdvance := by
  rintro k ⟨x, hx⟩
  simp [StopsAt, carryAdvance] at hx

/-- The advance that stops at the sink end of every rung at every depth `≥ 1`, and is the carry
elsewhere. -/
def stoppingAdvance (k : ℕ) (x : Stage k) : Option (Stage k ⊕ Empty) :=
  if 1 ≤ k ∧ x.cell + 1 = 2 ^ k then none else carryAdvance k x

/-- The stopping advance lands on `s` exactly when it does not stop at `x` and `s` is the carry's
step of `x`. -/
theorem stoppingAdvance_eq_some {k : ℕ} {x s : Stage k} :
    stoppingAdvance k x = some (Sum.inl s) ↔ ¬ (1 ≤ k ∧ x.cell + 1 = 2 ^ k) ∧ next x = s := by
  unfold stoppingAdvance
  split_ifs with h <;> simp [h, carryAdvance]

/-- **F — without the condition the advance can stop**: the other clauses of `ForcedAdvance` admit an
advance that stops somewhere. -/
theorem without_it_the_advance_can_stop :
    ∃ adv : (k : ℕ) → Stage k → Option (Stage k ⊕ Empty),
      (∀ k x e, adv k x ≠ some (Sum.inr e)) ∧ WithinClause adv ∧ SinkClause adv ∧ RungClause adv ∧
      ∃ k x, adv k x = none := by
  refine ⟨stoppingAdvance, fun k x e => e.elim, ?_, ?_, ?_, ?_⟩
  · intro k p l l' hl hl'
    have hf : l = Leg.forward := by cases l <;> simp_all
    subst hf
    have hb : l' = Leg.back := by cases l' <;> simp_all
    subst hb
    rw [stoppingAdvance_eq_some, ← legStep_eq_next, legStep, stepOver_legHalf, if_pos arrival_forward]
    refine ⟨fun ⟨_, hc⟩ => ?_, rfl⟩
    have := p.lt
    simp only [legHalf, halfIndex_forward] at hc
    rw [pow_succ] at hc; omega
  · intro k p q l l' s hl hl' hq hs
    have hb : l = Leg.back := by cases l <;> simp_all
    subst hb
    have hf : l' = Leg.forward := by cases l' <;> simp_all
    subst hf
    rw [stoppingAdvance_eq_some] at hq hs
    rw [← hs.2, ← hq.2, ← legStep_eq_next, ← legStep_eq_next, legStep, stepOver_legHalf,
      if_neg (by simp)]
    rfl
  · intro x
    rw [stoppingAdvance_eq_some]
    refine ⟨fun h => by omega, ?_⟩
    rw [← legStep_eq_next, BuiltStage.present_passage_eq_legStep]
  · exact ⟨1, sinkEndAt 1 0, by simp [stoppingAdvance, sinkEndAt]⟩

/-- **F — NO ITERATION OF THE CYCLE IS PRIVILEGED**: the conjunction of the results above. -/
theorem no_iteration_of_the_cycle_is_privileged :
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) (k : ℕ),
      (∃ x, StopsAt adv k x) → (∃ y, ¬ StopsAt adv k y) →
      Nonempty (RET.Philosophy.Q1ImpossibilityOfAbsenceTyped.DistinguishingStructure (Stage k))) ∧
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)), NoIterationIsPrivileged adv →
      WithinClause adv → RungClause adv → ∀ k x, adv k x ≠ none) ∧
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)),
      (∀ k x e, adv k x ≠ some (Sum.inr e)) → WithinClause adv → SinkClause adv → RungClause adv →
      NoIterationIsPrivileged adv → ForcedAdvance E adv) ∧
    NoIterationIsPrivileged carryAdvance ∧
    (∃ adv : (k : ℕ) → Stage k → Option (Stage k ⊕ Empty),
      (∀ k x e, adv k x ≠ some (Sum.inr e)) ∧ WithinClause adv ∧ SinkClause adv ∧ RungClause adv ∧
      ∃ k x, adv k x = none) :=
  ⟨fun _ adv k hs hn => a_halt_is_a_distinction adv k hs hn,
    fun _ _ hiter hwl hrung => no_stoppage_of_no_privileged_iteration hiter hwl hrung,
    fun _ _ hext hwl hsink hrung hiter =>
      forcedAdvance_of_no_privileged_iteration hext hwl hsink hrung hiter,
    the_carry_privileges_no_iteration, without_it_the_advance_can_stop⟩

/-! ## Axiom footprint -/

#print axioms a_halt_is_a_distinction
#print axioms no_stoppage_of_no_privileged_iteration
#print axioms forcedAdvance_of_no_privileged_iteration
#print axioms the_carry_privileges_no_iteration
#print axioms without_it_the_advance_can_stop
#print axioms no_iteration_of_the_cycle_is_privileged

end RET.Convergence.NoIterationOfTheCycleIsPrivileged
