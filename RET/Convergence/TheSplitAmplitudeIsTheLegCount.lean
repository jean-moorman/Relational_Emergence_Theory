/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSplitAmplitudeIsTheLegCount — the squared split amplitude `k` of the ℤ/3 split is the number of
  the arrow's legs, exactly when the generative share sits at the weld of the end exchange

`HopfVibrationDegeneracyBreaking` splits a degenerate frequency over three iterates as
`1 + √k · cos(δ + 2πa/3)` and computes two norms over the iterates: the democratic singlet's,
`trivialNormSq = 3`, and the oscillation's, `generativeNormSq k δ = k · (3/2)` for `k ≥ 0`. It defines
the generative share `share` and proves that the share is fixed by the end exchange exactly when
`k = Fintype.card Leg` (`share_at_the_weld_iff_leg_count`), which is its amplitude result; the
equal-norm lemma `sqrt2_from_equipartition` derives `k = 2` from equal norms.

This module reads the norms in native counts and adds the remaining equivalent forms:

* the singlet's norm is the trinary count: `trivialNormSq = base` (`singlet_norm_is_the_trinary`);
* the oscillation's norm is the trinary count times the weld: `generativeNormSq k δ = k · base · ½`,
  with `½ = balance`, the end exchange's fixed point (`oscillation_norm_is_trinary_times_weld`);
* the **generative share** (`HopfVibrationDegeneracyBreaking.share`) lies on the ruler `[0, 1]`
  (`share_mem_unit`);
* it is fixed by the end exchange `σ ↦ 1 − σ` exactly when `k = Fintype.card Leg`
  (`HopfVibrationDegeneracyBreaking.share_at_the_weld_iff_leg_count`), and it equals the real part of a
  return's image — `(gccCollapse s).re` for any `s` — exactly then
  (`share_is_a_returned_value_iff_leg_count`);
* equal norms is the same condition (`HopfVibrationDegeneracyBreaking.equal_norms_iff_share_at_the_weld`),
  so the equal-norm hypothesis of `sqrt2_from_equipartition` follows from a share at the weld
  (`hweld_from_the_weld`). The share at the weld remains a premise of these theorems.

0-sorry, no `native_decide`.
-/

import RET.Convergence.HopfVibrationDegeneracyBreaking
import RET.Convergence.RHConverterFixedPointAssembly
import RET.Convergence.GCCSpectralCollapse
import RET.Neuro.WeldIsCarryNotErasure
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSplitAmplitudeIsTheLegCount

open RET.Convergence.HopfVibrationDegeneracyBreaking
  (trivialNormSq generativeNormSq generativeNormSq_eq sqrt2_from_equipartition share share_eq
    share_at_the_weld_iff_leg_count equal_norms_iff_share_at_the_weld)
open RET.Convergence.RHConverterFixedPointAssembly (feScale balance dyad_balance_point)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card)

/-! ## §1 — the two norms, in native counts -/

/-- **F — the singlet's norm is the trinary count.** -/
theorem singlet_norm_is_the_trinary : trivialNormSq = (base : ℝ) := by
  rw [base_eq_three]; unfold trivialNormSq; norm_num

/-- **F — the oscillation's norm is `k` times the trinary count times the weld.** -/
theorem oscillation_norm_is_trinary_times_weld (k δ : ℝ) (hk : 0 ≤ k) :
    generativeNormSq k δ = k * ((base : ℝ) * balance) := by
  rw [generativeNormSq_eq k δ hk, base_eq_three]; unfold balance; push_cast; ring

/-! ## §2 — the generative share on the ruler -/

/-- **F — the share lies on the ruler `[0, 1]`.** -/
theorem share_mem_unit (k δ : ℝ) (hk : 0 ≤ k) : share k δ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [share_eq k δ hk]
  have h2 : (0 : ℝ) < 2 + k := by linarith
  refine ⟨div_nonneg hk h2.le, ?_⟩
  rw [div_le_one h2]; linarith

/-! ## §3 — the weld and the leg count: the returned-value form -/

/-- **F — the share is the real part of a return's image exactly when `k` is the number of legs.** -/
theorem share_is_a_returned_value_iff_leg_count (k δ : ℝ) (hk : 0 ≤ k) (s : ℂ) :
    share k δ = (gccCollapse s).re ↔ k = (Fintype.card Leg : ℝ) := by
  rw [← share_at_the_weld_iff_leg_count k δ hk, dyad_balance_point]
  simp [balance]

/-- **F — the equal-norm hypothesis of `sqrt2_from_equipartition`, from a share at the weld.** -/
theorem hweld_from_the_weld (k δ : ℝ) (hk : 0 ≤ k) (hw : feScale (share k δ) = share k δ) :
    trivialNormSq = generativeNormSq k δ :=
  (equal_norms_iff_share_at_the_weld k δ hk).2 hw

/-- **F — and with it, `k = 2`.** -/
theorem k_from_the_weld (k δ : ℝ) (hk : 0 ≤ k) (hw : feScale (share k δ) = share k δ) : k = 2 :=
  sqrt2_from_equipartition k δ hk (hweld_from_the_weld k δ hk hw)

/-! ## §4 — capstone -/

/-- **F (capstone) — the squared split amplitude is the leg count at the weld.**

(i) The singlet's norm is the trinary count; the oscillation's is `k` times the trinary count times
the weld `½`.
(ii) The generative share lies on `[0, 1]`.
(iii) It is fixed by the end exchange, equivalently it is the real part of a return's image, exactly
when `k` is the number of the arrow's legs.
(iv) Equal norms is the same condition, so the equal-norm hypothesis follows from a share at the
weld. -/
theorem the_split_amplitude_is_the_leg_count :
    trivialNormSq = (base : ℝ) ∧
    (∀ k δ : ℝ, 0 ≤ k → generativeNormSq k δ = k * ((base : ℝ) * balance)) ∧
    (∀ k δ : ℝ, 0 ≤ k → share k δ ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ k δ : ℝ, 0 ≤ k → (feScale (share k δ) = share k δ ↔ k = (Fintype.card Leg : ℝ))) ∧
    (∀ k δ : ℝ, 0 ≤ k → ∀ s : ℂ,
      (share k δ = (gccCollapse s).re ↔ k = (Fintype.card Leg : ℝ))) ∧
    (∀ k δ : ℝ, 0 ≤ k →
      (trivialNormSq = generativeNormSq k δ ↔ feScale (share k δ) = share k δ)) :=
  ⟨singlet_norm_is_the_trinary, oscillation_norm_is_trinary_times_weld, share_mem_unit,
   share_at_the_weld_iff_leg_count, share_is_a_returned_value_iff_leg_count,
   equal_norms_iff_share_at_the_weld⟩

/-! ## Axiom footprint -/

#print axioms singlet_norm_is_the_trinary
#print axioms oscillation_norm_is_trinary_times_weld
#print axioms share_mem_unit
#print axioms share_is_a_returned_value_iff_leg_count
#print axioms hweld_from_the_weld
#print axioms k_from_the_weld
#print axioms the_split_amplitude_is_the_leg_count

end RET.Convergence.TheSplitAmplitudeIsTheLegCount
