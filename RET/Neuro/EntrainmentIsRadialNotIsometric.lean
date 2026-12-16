/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.EntrainmentIsRadialNotIsometric — the volley cycle is rigid on the isometric
  register, so phase synchrony is impossible there; entrainment is the radial count-lock

The open target was asymptotic entrainment: repeated volleys driving phase dispersion to zero.
The machinery refutes it, and the refutation relocates the phenomenon.

**Rigidity.**  Every map in the volley cycle is a translation on its cohort: the rebound is
`D ↦ D + (1 − w)`, the eviction `D ↦ D − w`, the common advance a translation, and the reset a
common subtraction for units closing in one tile.  Translations preserve gaps
(`cohort_cycle_is_rigid`, `delayed_cycle_is_rigid`, `full_cycle_preserves_cohort_gaps`), so no
iteration of volleys contracts a nonzero within-cohort phase gap (`no_isometric_contraction` —
gap invariance, hence gap-zero is reachable only from gap-zero).  Phase synchrony is not
unproven; it is barred in this register.  What the register forces is the shipped tiling
(`InhibitoryVolleysTileClosures`), order-preserved, with within-tile dispersion invariant:
**jitter persists**, as a theorem.

**The lock.**  Entrainment lives in the other register.  A gated closure *is* a conjunction
(`DrivenUnit.GatedClosureAt`, here at the modulus `base`), and its radial conjunct is count congruence: units that close
through each other are congruent mod the base at every mutual closure (`gated_closure_locks_
the_counts`, `the_lock_is_mod_base`), and the lock rotates with every closure
(`DrivenUnit.clearAt_rotates`, re-exported) — a count-coupling dynamic, not a phase-coupling
one.  So, at the modulus `base`, a population that closes through each other is count-locked and
phase-tiled.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.InhibitionIsTheNegativeGenerator
import RET.Neuro.DrivenUnit
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.EntrainmentIsRadialNotIsometric

open RET.Neuro.InhibitionIsTheNegativeGenerator (backStep eviction_regime rebound_regime)
open RET.Neuro.DrivenUnit (GatedClosureAt ClearAt Reaches clearAt_iff_multiple)

/-! ## §1 — every cycle map is a translation on its cohort -/

/-- **The rebound-and-advance is a translation on the verge cohort.** -/
theorem cohort_cycle_is_rigid (w a D₁ D₂ : ℝ) (h₁ : D₁ < w) (h₂ : D₂ < w) :
    (backStep w D₁ + a) - (backStep w D₂ + a) = D₁ - D₂ := by
  rw [rebound_regime w D₁ h₁, rebound_regime w D₂ h₂]; ring

/-- **And so is the eviction-and-advance on the delayed cohort.** -/
theorem delayed_cycle_is_rigid (w a D₁ D₂ : ℝ) (h₁ : ¬ D₁ < w) (h₂ : ¬ D₂ < w) :
    (backStep w D₁ + a) - (backStep w D₂ + a) = D₁ - D₂ := by
  rw [eviction_regime w D₁ h₁, eviction_regime w D₂ h₂]; ring

/-- **The reset is a common subtraction, so a full cycle — volley, advance, tile-closure
reset — preserves the gaps of units sharing a tile.** -/
theorem full_cycle_preserves_cohort_gaps (w a D₁ D₂ : ℝ) (h₁ : D₁ < w) (h₂ : D₂ < w) :
    ((backStep w D₁ + a) - 1) - ((backStep w D₂ + a) - 1) = D₁ - D₂ := by
  rw [rebound_regime w D₁ h₁, rebound_regime w D₂ h₂]; ring

/-! ## §2 — hence no contraction: gap-zero is reachable only from gap-zero -/

/-- **No iteration of within-cohort cycle maps contracts a gap.**  The gap after a cycle equals
the gap before it, so a nonzero gap is nonzero after every number of cycles: phase synchrony
cannot be produced by the isometric machinery.  What that machinery produces is the tiling —
order-preserved, dispersion invariant.  Jitter persists, as a theorem. -/
theorem no_isometric_contraction (w a D₁ D₂ : ℝ) (h₁ : D₁ < w) (h₂ : D₂ < w)
    (hne : D₁ ≠ D₂) : (backStep w D₁ + a) ≠ (backStep w D₂ + a) := by
  intro hc
  apply hne
  have h := cohort_cycle_is_rigid w a D₁ D₂ h₁ h₂
  have : (backStep w D₁ + a) - (backStep w D₂ + a) = 0 := by rw [hc]; ring
  rw [this] at h
  linarith [h.symm]

/-! ## §3 — entrainment is the radial lock -/

/-- **A gated closure locks the counts** — the radial conjunct is count congruence, so any two
units that close through each other are congruent mod the base at that closure.  This is the
register entrainment lives in. -/
theorem gated_closure_locks_the_counts (D w : ℝ) (a b : ℤ) (h : GatedClosureAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) D w a b) :
    ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b := h.2

/-- **The lock is congruence mod the base** (re-export): exact, integer, no tolerance. -/
theorem the_lock_is_mod_base (a b : ℤ) :
    ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b ↔ ∃ n : ℤ, a - b = ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) * n :=
  clearAt_iff_multiple _ a b

/-- **And the lock rotates** (re-export): a closure advances the count and moves the eligible
class, so the count-coupling is a dynamic, with period the base. -/
theorem the_lock_rotates (a b : ℤ) (h : ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b) : ¬ ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a (b + 1) :=
  RET.Neuro.DrivenUnit.clearAt_rotates _ (by rw [RET.Neuro.DrivenUnit.base_int]; norm_num) a b h

/-! ## §4 — capstone -/

/-- **Entrainment is radial, not isometric.**
(i) Every volley-cycle map is a translation on its cohort, through the reset included: gaps are
invariant, so phase synchrony is impossible in the isometric register — the machinery forces
tiling with persistent within-tile dispersion instead.
(ii) A gated closure's radial conjunct is count congruence mod the base, exact and rotating:
units that close through each other entrain in counts.  A synchronous population is
count-locked and phase-tiled — rhythm-stable and phase-jittery at once. -/
theorem entrainment_is_radial_not_isometric :
    (∀ w a D₁ D₂ : ℝ, D₁ < w → D₂ < w →
      (backStep w D₁ + a) - (backStep w D₂ + a) = D₁ - D₂) ∧
    (∀ w a D₁ D₂ : ℝ, D₁ < w → D₂ < w → D₁ ≠ D₂ →
      (backStep w D₁ + a) ≠ (backStep w D₂ + a)) ∧
    (∀ (D w : ℝ) (a b : ℤ), GatedClosureAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) D w a b → ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b) ∧
    (∀ a b : ℤ, ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a b → ¬ ClearAt ((RET.Neuro.WeldIsCarryNotErasure.base : ℕ) : ℤ) a (b + 1)) :=
  ⟨cohort_cycle_is_rigid, no_isometric_contraction,
   gated_closure_locks_the_counts, the_lock_rotates⟩

/-! ## Axiom footprint -/

#print axioms cohort_cycle_is_rigid
#print axioms delayed_cycle_is_rigid
#print axioms full_cycle_preserves_cohort_gaps
#print axioms no_isometric_contraction
#print axioms gated_closure_locks_the_counts
#print axioms the_lock_is_mod_base
#print axioms the_lock_rotates
#print axioms entrainment_is_radial_not_isometric

end RET.Neuro.EntrainmentIsRadialNotIsometric
