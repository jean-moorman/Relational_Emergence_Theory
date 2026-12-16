/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStagesBearNoDerivedDistinction — the passage's step reaches every stage of a depth; a predicate
  on the stages that the step carries is constant; a predicate derived from the self-relation (carried
  by every map commuting with the step) is exactly a constant one, so no distinguishing structure on
  the stages is derived; `NoIterationIsPrivileged` is uniform halting; and derived halting, with the
  other four clauses of `ForcedAdvance`, is a forced advance

## §1 — the step reaches every stage

`count (next^[n] x) = count x + n` (`count_iterate`, from `TheCarryAndTheGluingAreForced.count_next`),
and `count` is injective, so of any two stages of a depth one is reached from the other by iterating the
step (`the_step_reaches_every_stage`).

## §2 — a predicate the step carries is constant

If `P x ↔ P (next x)` for every stage, then `P x ↔ P y` for every two stages (`carried_is_constant`).

## §3 — derived structure on the stages

`Derived P`: every map of the stages commuting with the step carries `P`. The step is such a map, so a
derived predicate is carried by the step (`derived_is_carried`); a predicate is derived exactly when it
is constant (`derived_iff_constant`); so no `DistinguishingStructure` on the stages is derived
(`no_distinction_is_derived`).

## §4 — the halt

`NoIterationOfTheCycleIsPrivileged.NoIterationIsPrivileged adv` holds exactly when, at each depth, the
advance stops at every stage or at none (`noIterationIsPrivileged_iff_uniform`). Halting derived at every
depth gives it (`derived_halting_privileges_no_iteration`), and with the other four clauses of
`ForcedAdvance` a forced advance (`forcedAdvance_of_derived_halting`). The legs' advance halts nowhere, so
its halting is derived (`the_legs_advance_has_derived_halting`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.NoIterationOfTheCycleIsPrivileged

namespace RET.Convergence.TheStagesBearNoDerivedDistinction

open RET.Convergence.TheCarryAndTheGluingAreForced
open RET.Convergence.NoIterationOfTheCycleIsPrivileged

/-! ## §1 — the step reaches every stage -/

theorem count_iterate {k : ℕ} (x : Stage k) (n : ℕ) : count (next^[n] x) = count x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', count_next, ih]; push_cast; ring

/-- **F — the passage's step reaches every stage of a depth from every other, one way or the
other.** -/
theorem the_step_reaches_every_stage {k : ℕ} (x y : Stage k) :
    (∃ n : ℕ, next^[n] x = y) ∨ (∃ n : ℕ, next^[n] y = x) := by
  rcases le_total (count x) (count y) with h | h
  · refine Or.inl ⟨(count y - count x).toNat, count_injective ?_⟩
    rw [count_iterate, Int.toNat_of_nonneg (by omega)]; ring
  · refine Or.inr ⟨(count x - count y).toNat, count_injective ?_⟩
    rw [count_iterate, Int.toNat_of_nonneg (by omega)]; ring

/-! ## §2 — a predicate the step carries is constant -/

theorem carried_along_iterates {k : ℕ} {P : Stage k → Prop} (hP : ∀ x, P x ↔ P (next x))
    (x : Stage k) (n : ℕ) : P x ↔ P (next^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; exact hP _

/-- **F — A PREDICATE ON THE STAGES THAT THE STEP CARRIES IS CONSTANT.** -/
theorem carried_is_constant {k : ℕ} {P : Stage k → Prop} (hP : ∀ x, P x ↔ P (next x))
    (x y : Stage k) : P x ↔ P y := by
  rcases the_step_reaches_every_stage x y with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact carried_along_iterates hP x n
  · exact (carried_along_iterates hP y n).symm

/-! ## §3 — derived structure on the stages -/

/-- A predicate on the stages is **derived from the self-relation**: every map of the stages that
commutes with the passage's step carries it. -/
def Derived {k : ℕ} (P : Stage k → Prop) : Prop :=
  ∀ f : Stage k → Stage k, (∀ x, f (next x) = next (f x)) → ∀ x, P (f x) ↔ P x

/-- **F — the step is one of those maps, so a derived predicate is carried by the step.** -/
theorem derived_is_carried {k : ℕ} {P : Stage k → Prop} (hP : Derived P) (x : Stage k) :
    P x ↔ P (next x) :=
  (hP next (fun _ => rfl) x).symm

/-- **F — THE STAGES BEAR NO DERIVED DISTINCTION**: a derived predicate on the stages is constant, and
every constant predicate is derived. -/
theorem derived_iff_constant {k : ℕ} (P : Stage k → Prop) :
    Derived P ↔ ∀ x y : Stage k, P x ↔ P y := by
  constructor
  · intro hP x y
    exact carried_is_constant (derived_is_carried hP) x y
  · intro hc f _ x
    exact hc (f x) x

/-- **F — so a distinguishing structure on the stages is never derived.** -/
theorem no_distinction_is_derived {k : ℕ}
    (D : RET.Philosophy.Q1ImpossibilityOfAbsenceTyped.DistinguishingStructure (Stage k)) :
    ¬ Derived D.predicate := by
  intro hD
  obtain ⟨x, hx⟩ := D.yes_witness
  obtain ⟨y, hy⟩ := D.no_witness
  exact hy (((derived_iff_constant _).mp hD x y).mp hx)

/-! ## §4 — the halt -/

/-- **F — the premise of `NoIterationOfTheCycleIsPrivileged` is uniform halting at each depth.** -/
theorem noIterationIsPrivileged_iff_uniform {E : Type}
    (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) :
    NoIterationIsPrivileged adv ↔
      ∀ k, (∀ x : Stage k, StopsAt adv k x) ∨ (∀ x : Stage k, ¬ StopsAt adv k x) := by
  constructor
  · intro h k
    by_cases hs : ∃ x, StopsAt adv k x
    · by_cases hn : ∃ y, ¬ StopsAt adv k y
      · obtain ⟨x, hx⟩ := hs
        obtain ⟨y, hy⟩ := hn
        exact absurd ((carried_is_constant (h k ⟨x, hx⟩ ⟨y, hy⟩) x y).mp hx) hy
      · push Not at hn; exact Or.inl hn
    · push Not at hs; exact Or.inr hs
  · intro h k ⟨x, hx⟩ ⟨y, hy⟩
    rcases h k with ha | hb
    · exact absurd (ha y) hy
    · exact absurd hx (hb x)

/-- **F — derived halting privileges no iteration.** If at every depth the advance's halting is
derived from the self-relation, the advance privileges no iteration. -/
theorem derived_halting_privileges_no_iteration {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)} (h : ∀ k, Derived (StopsAt adv k)) :
    NoIterationIsPrivileged adv :=
  fun k _ _ x => derived_is_carried (h k) x

/-- **F — DERIVED HALTING IS A FORCED ADVANCE.** The other four clauses of `ForcedAdvance`, with halting
derived from the self-relation, give a forced advance. -/
theorem forcedAdvance_of_derived_halting {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (hext : ∀ k x e, adv k x ≠ some (Sum.inr e)) (hwl : WithinClause adv) (hsink : SinkClause adv)
    (hrung : RungClause adv) (hder : ∀ k, Derived (StopsAt adv k)) : ForcedAdvance E adv :=
  forcedAdvance_of_no_privileged_iteration hext hwl hsink hrung
    (derived_halting_privileges_no_iteration hder)

/-- **F — the legs' advance halts nowhere, so its halting is derived at every depth.** -/
theorem the_legs_advance_has_derived_halting (k : ℕ) : Derived (StopsAt legAdvance k) := by
  intro f _ x
  simp [StopsAt, legAdvance]

/-! ## §5 — capstone -/

/-- **F (capstone) — the stages bear no derived distinction.**
(i) Of any two stages of a depth, one is reached from the other by iterating the step.
(ii) A predicate derived from the self-relation is exactly a constant one, and no distinguishing
structure on the stages is derived.
(iii) `NoIterationIsPrivileged` is uniform halting; derived halting gives it, and with the other four
clauses of `ForcedAdvance` a forced advance. -/
theorem the_stages_bear_no_derived_distinction :
    (∀ (k : ℕ) (x y : Stage k), (∃ n : ℕ, next^[n] x = y) ∨ (∃ n : ℕ, next^[n] y = x)) ∧
    (∀ (k : ℕ) (P : Stage k → Prop), Derived P ↔ ∀ x y : Stage k, P x ↔ P y) ∧
    (∀ (k : ℕ) (D : RET.Philosophy.Q1ImpossibilityOfAbsenceTyped.DistinguishingStructure (Stage k)),
      ¬ Derived D.predicate) ∧
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)),
      NoIterationIsPrivileged adv ↔
        ∀ k, (∀ x : Stage k, StopsAt adv k x) ∨ (∀ x : Stage k, ¬ StopsAt adv k x)) ∧
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)),
      (∀ k, Derived (StopsAt adv k)) → NoIterationIsPrivileged adv) :=
  ⟨fun _ x y => the_step_reaches_every_stage x y, fun _ P => derived_iff_constant P,
   fun _ D => no_distinction_is_derived D, fun _ adv => noIterationIsPrivileged_iff_uniform adv,
   fun _ _ h => derived_halting_privileges_no_iteration h⟩

#print axioms the_stages_bear_no_derived_distinction

#print axioms the_step_reaches_every_stage
#print axioms carried_is_constant
#print axioms derived_iff_constant
#print axioms no_distinction_is_derived
#print axioms noIterationIsPrivileged_iff_uniform
#print axioms forcedAdvance_of_derived_halting
#print axioms the_legs_advance_has_derived_halting

end RET.Convergence.TheStagesBearNoDerivedDistinction
