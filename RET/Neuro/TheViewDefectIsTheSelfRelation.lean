/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheViewDefectIsTheSelfRelation — a level's displacement from its own weld IS the
  self-relation defect; the cascade scales it, the fixed locus is where it vanishes, and the
  out-and-back leaves it unchanged

`Convergence.InternalSelfRelationClosure` settles the internal/intrinsic-recursive question in the
physics: the within-view endomorphism carries **both** relation kinds, because
`cascadeStable_iff_selfRelates` proves the iteration face (`∀ n, f^[n] x = x`) and the self-relation
face (`x = f x`) are the **same locus**. What separates the two faces is not a second coupling but a
*quantity* — the module's own words, "the radial is the self-relation DEFECT" — scaled by `lam^n`
under the cascade.

This module carries that to a neural level, where the weld is not at `½` but at the level's own
centre. `TheLevelsExchangeIsForced` derives the level's exchange as the unique affine involution
swapping its ground `0` and its period `base`, with fixed point `base/2`
(`the_centre_is_half_the_period`). So:

  > **`viewDisp D = D − base/2`** is the level's self-relation defect, and it vanishes exactly on
  > the level's own weld (`defect_zero_iff_at_the_weld`) — the same statement as `radialDisp s =
  > Re s − ½` one presentation over.

Then everything descends verbatim:

  * the cascade **scales the defect** (`viewCascade_scales_defect`), geometrically under iteration
    (`viewCascade_iterate_defect`, `lam^n`);
  * **self-relating ⟺ at the weld** (`viewCascade_fixed_iff_at_the_weld`), and by
    `cascadeStable_iff_selfRelates` **cascade-stable ⟺ at the weld**
    (`cascade_stable_iff_at_the_weld`) — one endomorphism, two kinds, one locus;
  * **off the weld the defect escapes** (`off_weld_escapes`), non-vacuously at the forced
    `lam = φ²` (`phiSq_gt_one`);
  * and the **out-and-back is the identity on the defect** (`out_and_back_is_the_identity`) — the
    descended `det = 1`, the neural face of `VerticalCycleThroughCouplings.verticalCycle_radial`.

**The seam is the point.** `out_and_back_is_the_identity` and `off_weld_escapes` hold *together*:
the cycle returning to itself net does not make the defect vanish. A level can close exactly while
its displacement grows by `φ²` per closure — which is why one measurement is not two.

## Honest scope

F (0-sorry, no `native_decide`, this module): the defect and its vanishing on the level's weld; the
cascade's action on it and the iterate law; fixed ⟺ at the weld and cascade-stable ⟺ at the weld;
the escape off the weld; `1 < φ²`; and the out-and-back identity.

IDENTIFIED: that this defect is what a level's own self-relation fails by, and hence that the
internal and intrinsic-recursive kinds at a level are the two faces of this one map. The equivalence
of the faces is `cascadeStable_iff_selfRelates`, a theorem; that the neural level's endomorphism is
this map is the reading. No domain term occurs in any statement.
-/

import RET.Neuro.TheLevelsExchangeIsForced
import RET.Convergence.InternalSelfRelationClosure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheViewDefectIsTheSelfRelation

open RET.Neuro.WeldIsCarryNotErasure (base)
open RET.Neuro.WeldSetIsTheFixedLocus (base_real base_real_pos radialSwap open_axis_sees_only_one)
open RET.Convergence.InternalSelfRelationClosure (CascadeStable cascadeStable_iff_selfRelates)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi one_lt_phi)

/-! ## §1 — the defect: a level's displacement from its own weld -/

/-- **The level's self-relation defect**: its displacement from the centre of its own span. The
level runs from its ground `0` to its period `base`, and its forced exchange `radialSwap D = base −
D` fixes `base/2`; the defect is the distance from that fixed point. -/
noncomputable def viewDisp (D : ℝ) : ℝ := D - ((base : ℕ) : ℝ) / 2

/-- **F — the defect vanishes EXACTLY on the level's own weld.** `viewDisp D = 0` iff the level's
forced exchange fixes `D` — so the defect is not a chosen coordinate but the failure of the level's
own involution to fix it. -/
theorem defect_zero_iff_at_the_weld (D : ℝ) : viewDisp D = 0 ↔ radialSwap D = D := by
  rw [open_axis_sees_only_one D]
  unfold viewDisp
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

/-! ## §2 — the cascade scales the defect -/

/-- The level's **within-view cascade**: the closure acting locally, scaling the defect by `lam`
and leaving the level's centre fixed. This is `InternalSelfRelationClosure.internalSelfRel` at the
level's own weld instead of at `½`. -/
noncomputable def viewCascade (lam D : ℝ) : ℝ := ((base : ℕ) : ℝ) / 2 + lam * viewDisp D

/-- **F — the cascade scales the defect by `lam`.** -/
theorem viewCascade_scales_defect (lam D : ℝ) :
    viewDisp (viewCascade lam D) = lam * viewDisp D := by
  simp only [viewCascade, viewDisp]; ring

/-- **F — and by `lam^n` under iteration.** The defect is what the cascade moves, geometrically. -/
theorem viewCascade_iterate_defect (lam D : ℝ) (n : ℕ) :
    viewDisp ((viewCascade lam)^[n] D) = lam ^ n * viewDisp D := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ k ih =>
      rw [Function.iterate_succ_apply', viewCascade_scales_defect, ih, pow_succ]; ring

/-! ## §3 — self-relating ⟺ at the weld ⟺ cascade-stable -/

/-- **F — the level self-relates exactly at its own weld.** For `lam ≠ 1`, `D = viewCascade lam D`
iff the defect vanishes iff the level's exchange fixes `D`. -/
theorem viewCascade_fixed_iff_at_the_weld (lam : ℝ) (hlam : lam ≠ 1) (D : ℝ) :
    D = viewCascade lam D ↔ radialSwap D = D := by
  rw [← defect_zero_iff_at_the_weld]
  unfold viewCascade viewDisp
  constructor
  · intro h
    have hz : (1 - lam) * (D - ((base : ℕ) : ℝ) / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact absurd (by linarith : lam = 1) hlam
    · linarith
  · intro h
    have hD : D = ((base : ℕ) : ℝ) / 2 := by linarith
    rw [hD]; ring

/-- **F — ONE ENDOMORPHISM, TWO KINDS, ONE LOCUS.** The cascade face (stable under *every* iterate)
and the self-relation face (fixed by the map) are the same set, and it is the level's weld. This is
`cascadeStable_iff_selfRelates` — the physics theorem, general over any endomorphism — landed at the
neural level. It is why the internal and intrinsic-recursive kinds at a level need no discriminator:
there is one map, and the kinds are two readings of its locus. -/
theorem cascade_stable_iff_at_the_weld (lam : ℝ) (hlam : lam ≠ 1) (D : ℝ) :
    CascadeStable (viewCascade lam) D ↔ radialSwap D = D := by
  rw [cascadeStable_iff_selfRelates]
  exact viewCascade_fixed_iff_at_the_weld lam hlam D

/-! ## §4 — off the weld the defect escapes, non-vacuously -/

/-- **F — `1 < φ²`**, so the cascade at the forced factor is genuinely expanding. -/
theorem phiSq_gt_one : 1 < phi ^ 2 := by nlinarith [one_lt_phi]

/-- **F — off the weld, the level is NOT cascade-stable.** For `1 < lam`, a level displaced from its
own centre does not self-relate: its defect escapes under iteration
(`viewCascade_iterate_defect`). So the locus is not a vacuous fixed point — being at the weld is a
real condition. -/
theorem off_weld_escapes (lam : ℝ) (hlam : 1 < lam) (D : ℝ) (hoff : radialSwap D ≠ D) :
    ¬ CascadeStable (viewCascade lam) D := by
  rw [cascade_stable_iff_at_the_weld lam (by linarith) D]; exact hoff

/-- **F — at the forced factor `φ²`, off-weld content escapes.** The instantiation: `lam = φ²` is
the trace-scaling factor (`VerticalCycleThroughCouplings.cascade_factor_is_traceScaling`), not a
free parameter. -/
theorem off_weld_escapes_at_phiSq (D : ℝ) (hoff : radialSwap D ≠ D) :
    ¬ CascadeStable (viewCascade (phi ^ 2)) D :=
  off_weld_escapes (phi ^ 2) phiSq_gt_one D hoff

/-! ## §5 — the out-and-back is the identity on the defect -/

/-- **F — OUT AND BACK IS THE IDENTITY.** Descending with `lam` and returning with `lam⁻¹` leaves
the level's defect exactly where it was. This is the neural face of `verticalCycle_radial` — the
ambient's `det = 1` descended to a level's own radial. -/
theorem out_and_back_is_the_identity (lam : ℝ) (hlam : lam ≠ 0) (D : ℝ) :
    viewDisp (viewCascade lam⁻¹ (viewCascade lam D)) = viewDisp D := by
  rw [viewCascade_scales_defect, viewCascade_scales_defect, ← mul_assoc,
    inv_mul_cancel₀ hlam, one_mul]

/-- **F — THE SEAM: the cycle closing is not the closure.** At the forced `φ²` the out-and-back
returns the defect unchanged **and** off-weld content still escapes. Both hold at once, so a level
returning to itself net says nothing about whether its defect vanishes: one measurement is not two. -/
theorem closing_is_not_closure (D : ℝ) (hoff : radialSwap D ≠ D) :
    viewDisp (viewCascade (phi ^ 2)⁻¹ (viewCascade (phi ^ 2) D)) = viewDisp D ∧
    ¬ CascadeStable (viewCascade (phi ^ 2)) D := by
  refine ⟨out_and_back_is_the_identity (phi ^ 2) ?_ D, off_weld_escapes_at_phiSq D hoff⟩
  have : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi
  positivity

/-! ## §6 — WHICH DYNAMIC A LEVEL CARRIES: translation, not dilation

The dilation `viewCascade lam` above is the *spectral* coordinate's motion — the source/sink
position with a single fixed point, where `Re s − ½` is unbounded and may grow geometrically. A
neural level's radial register is not that coordinate. It is the polar radius of `ℍ∖{0} ≅ ℝ₊ × S³`,
and two facts decide the dynamic:

  * on `S³` the magnitude is fixed, so no motion of the sphere is radial at all — conjugation and
    unit left-multiplication are isometries. Radial motion lives only on the `ℝ₊` factor;
  * `ℝ₊` under multiplication has one structure-preserving coordinate, its logarithm, on which the
    action is **translation**. That is `scaleAddress`, and it is why the level's register is an
    address rather than a magnitude.

And the level's own span is **bounded** — `residue_lt` puts the deck in `[0, base)` — so a dilation
with `lam > 1` provably cannot be its dynamic: some iterate leaves the span
(`dilation_leaves_the_span`). Translation by the systole cannot, because the overflow is the carry.

So the level's closure is `viewTranslate`: `+ systole/2` on the address per closure, which is `× φ`
on the magnitude (`viewTranslate_is_phi_on_the_magnitude`) and `× φ²` per cycle. Nothing is lost by
the change of presentation — the geometric growth is still there, on the magnitude. -/

/-- The level's **closure on its own register**: translation by half a systole. -/
noncomputable def viewTranslate (D : ℝ) : ℝ :=
  D + RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole / 2

/-- **F — translation moves the defect additively.** -/
theorem viewTranslate_moves_defect (D : ℝ) :
    viewDisp (viewTranslate D) = viewDisp D +
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole / 2 := by
  simp only [viewDisp, viewTranslate]; ring

/-- **F — and on the MAGNITUDE that is multiplication by `φ`.** The additive address and the
geometric magnitude are one motion in two coordinates, so choosing translation loses no growth. -/
theorem viewTranslate_is_phi_on_the_magnitude (D : ℝ) :
    Real.exp (viewTranslate D) = phi * Real.exp D := by
  have hφ : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi
  have h : RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole
      / 2 = Real.log phi := by
    show 2 * Real.log phi / 2 = Real.log phi
    ring
  rw [viewTranslate, h, Real.exp_add, Real.exp_log hφ, mul_comm]

/-- **F — A DILATION CANNOT BE THE LEVEL'S DYNAMIC: the span is bounded and the dilation is not.**
For `lam > 1` and any non-zero defect, some iterate exceeds the level's whole span `base`. Since
`residue_lt` keeps the deck inside `[0, base)`, no dilation with `lam > 1` acts on it. Translation
does act on it, because its overflow is the carry rather than an escape from the coordinate. -/
theorem dilation_leaves_the_span (lam : ℝ) (hlam : 1 < lam) (d : ℝ) (hd : d ≠ 0) :
    ∃ n : ℕ, ((base : ℕ) : ℝ) < |lam ^ n * d| := by
  have hdp : (0 : ℝ) < |d| := abs_pos.mpr hd
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((base : ℕ) : ℝ) / |d|) hlam
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ hdp] at hn
  rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < lam)]
  linarith

/-- **F — the two dynamics are different maps**, so the choice is a real one and not a change of
notation: translation by half a systole is not multiplication by `φ²` on the defect. -/
theorem translation_is_not_dilation :
    ∃ D : ℝ, viewTranslate D ≠ viewCascade (phi ^ 2) D := by
  refine ⟨((base : ℕ) : ℝ) / 2, ?_⟩
  have hz : viewDisp (((base : ℕ) : ℝ) / 2) = 0 := by simp [viewDisp]
  have hs : (0 : ℝ) < Real.log phi := Real.log_pos one_lt_phi
  simp only [viewTranslate, viewCascade, hz, mul_zero, add_zero,
    RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole]
  intro h
  linarith

/-! ## §7 — capstone -/

/-- **F (capstone) — a level's displacement from its own weld is its self-relation defect.**

(i) The defect vanishes exactly where the level's own forced exchange fixes it.
(ii) The cascade scales the defect, by `lam^n` under iteration — the defect is what it moves.
(iii) Self-relating, cascade-stable and at-the-weld are one condition: one endomorphism, two
relation kinds, one locus.
(iv) Off the weld the defect escapes at the forced `φ² > 1`, so the locus is a real condition.
(v) The out-and-back leaves the defect unchanged — and (iv) still holds, so the cycle closing is
not the closure. -/
theorem the_view_defect_is_the_self_relation :
    (∀ D : ℝ, viewDisp D = 0 ↔ radialSwap D = D) ∧
    (∀ lam D : ℝ, viewDisp (viewCascade lam D) = lam * viewDisp D) ∧
    (∀ (lam D : ℝ) (n : ℕ),
      viewDisp ((viewCascade lam)^[n] D) = lam ^ n * viewDisp D) ∧
    (∀ lam : ℝ, lam ≠ 1 → ∀ D : ℝ,
      (CascadeStable (viewCascade lam) D ↔ radialSwap D = D)) ∧
    (1 < phi ^ 2) ∧
    (∀ D : ℝ, radialSwap D ≠ D → ¬ CascadeStable (viewCascade (phi ^ 2)) D) ∧
    (∀ lam : ℝ, lam ≠ 0 → ∀ D : ℝ,
      viewDisp (viewCascade lam⁻¹ (viewCascade lam D)) = viewDisp D) :=
  ⟨defect_zero_iff_at_the_weld, viewCascade_scales_defect, viewCascade_iterate_defect,
   fun lam h D => cascade_stable_iff_at_the_weld lam h D, phiSq_gt_one,
   fun D h => off_weld_escapes_at_phiSq D h,
   fun lam h D => out_and_back_is_the_identity lam h D⟩

/-! ## Axiom footprint -/

#print axioms defect_zero_iff_at_the_weld
#print axioms viewCascade_scales_defect
#print axioms viewCascade_iterate_defect
#print axioms viewCascade_fixed_iff_at_the_weld
#print axioms cascade_stable_iff_at_the_weld
#print axioms phiSq_gt_one
#print axioms off_weld_escapes
#print axioms off_weld_escapes_at_phiSq
#print axioms out_and_back_is_the_identity
#print axioms closing_is_not_closure
#print axioms viewTranslate_moves_defect
#print axioms viewTranslate_is_phi_on_the_magnitude
#print axioms dilation_leaves_the_span
#print axioms translation_is_not_dilation
#print axioms the_view_defect_is_the_self_relation

end RET.Neuro.TheViewDefectIsTheSelfRelation
