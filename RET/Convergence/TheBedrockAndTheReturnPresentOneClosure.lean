/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBedrockAndTheReturnPresentOneClosure — a positive, multiplicative, directed map of the positive
  scales that carries the bedrock's closure `eNative` to a stretch of the rung's generator is
  `F x = scaleAddress (depth x) = x ^ rungDepth` when monotone and `F⁻¹` when antitone, and both are
  such maps; so the change of presentation between the two closures is unique up to its direction

## §1 — every positive scale is a power of `eNative`

`eNative > 1` (`one_lt_eNative`, from `depth eNative = 1` and `depth 1 = 0`), and for `x > 0`,
`eNative ^ depth x = x` (`eNative_rpow_depth`, from `depth_rpow` and `depth_injective`).

## §2 — a presentation change

`IsPresentationChange G`: `G` is positive and multiplicative on the positive scales, monotone or antitone
there, and carries `eNative` to a leg's generator stretch
(`TheLegRestsOnlyAtTheOrigin.IsALegsGeneratorStretch`). A leg's generator stretches are the genuine pair
`φ²` and `ψ² = (φ²)⁻¹` (`TheLegsGeneratorStretchesAreTheGenuinePair.isALegsGeneratorStretch_iff_pair`);
`G 1 = 1`, so a monotone change carries the closure to `φ²` and an antitone one to `(φ²)⁻¹`
(`the_closure_is_carried_to_the_pair`). Its depth along the powers of `eNative`,
`d ↦ depth (G (eNative ^ d))`, is additive (`depthAlong`) and directed (`depthAlong_directed`), hence
linear (`TheCircleForcesTheWindingReading.directed_additive_is_linear`), so
`depth (G x) = depth x · depth (G eNative)` (`depth_of_the_presentation_change`), with
`depth (φ²) = rungDepth`.

  > **`the_presentation_change_is_F_or_its_inverse`** — for `x > 0`, `G x = F x = x ^ rungDepth` when `G`
  > is monotone and `G x = (F x)⁻¹` when it is antitone.

`F` and `F⁻¹` are presentation changes (`F_is_a_presentation_change`, `F_inv_is_a_presentation_change`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator
import RET.Convergence.TheCircleForcesTheWindingReading
import RET.Convergence.TheLegsGeneratorStretchesAreTheGenuinePair

namespace RET.Convergence.TheBedrockAndTheReturnPresentOneClosure

open RET.Convergence.EIsTheScaleOfUnitDepth
  (depth depth_mul depth_one depth_le_iff depth_injective depth_eNative eNative eNative_pos
   depth_phi_sq_is_the_rung_depth)
open RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate (depth_rpow depth_inv)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung (rungDepth rungDepth_pos)
open RET.Convergence.TheClosuresRadialExtentCrossesThroughTheMediator (F F_eq_rpow depth_F F_eNative F_pos)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi one_lt_phi)
open RET.Convergence.TheCircleForcesTheWindingReading (directed_additive_is_linear)
open RET.Convergence.TheLegRestsOnlyAtTheOrigin (IsALegsGeneratorStretch)
open RET.Convergence.TheLegsGeneratorStretchesAreTheGenuinePair (isALegsGeneratorStretch_iff_pair psi_sq_eq_inv)

/-! ## §1 — every positive scale is a power of `eNative` -/

/-- **F — `eNative > 1`.** -/
theorem one_lt_eNative : 1 < eNative := by
  by_contra h
  push Not at h
  have := (depth_le_iff eNative_pos one_pos).mpr h
  rw [depth_eNative, depth_one] at this
  linarith

/-- **F — every positive scale is the power of `eNative` at its depth.** -/
theorem eNative_rpow_depth {x : ℝ} (hx : 0 < x) : eNative ^ depth x = x := by
  apply depth_injective (Real.rpow_pos_of_pos eNative_pos _) hx
  rw [depth_rpow eNative_pos, depth_eNative, mul_one]

/-! ## §2 — a presentation change -/

/-- **F — a leg's generator stretches are `φ²` and `(φ²)⁻¹`**
(`TheLegsGeneratorStretchesAreTheGenuinePair.isALegsGeneratorStretch_iff_pair`, `psi_sq_eq_inv`). -/
theorem stretch_iff_pair {r : ℝ} : IsALegsGeneratorStretch r ↔ r = phi ^ 2 ∨ r = (phi ^ 2)⁻¹ := by
  rw [isALegsGeneratorStretch_iff_pair, psi_sq_eq_inv]; exact Iff.rfl

/-- A **presentation change** between the two closures: positive and multiplicative on the positive
scales, monotone or antitone there, carrying the bedrock's closure to a leg's generator stretch. -/
structure IsPresentationChange (G : ℝ → ℝ) : Prop where
  positive : ∀ x, 0 < x → 0 < G x
  mul : ∀ x y, 0 < x → 0 < y → G (x * y) = G x * G y
  directed : MonotoneOn G (Set.Ioi 0) ∨ AntitoneOn G (Set.Ioi 0)
  carries_the_closure : IsALegsGeneratorStretch (G eNative)

section
variable {G : ℝ → ℝ} (hG : IsPresentationChange G)
include hG

theorem G_one : G 1 = 1 := by
  have h := hG.mul 1 1 one_pos one_pos
  have hp := hG.positive 1 one_pos
  rw [one_mul] at h
  nlinarith

/-- **F — monotone, it carries the bedrock's closure to the expanding member `φ²`; antitone, to the
contracting member `ψ² = (φ²)⁻¹`.** -/
theorem the_closure_is_carried_to_the_pair :
    (MonotoneOn G (Set.Ioi 0) → G eNative = phi ^ 2) ∧
    (AntitoneOn G (Set.Ioi 0) → G eNative = (phi ^ 2)⁻¹) := by
  have hp1 : (1 : ℝ) < phi ^ 2 := by have := one_lt_phi; nlinarith
  have hpsi1 : (phi ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hc := stretch_iff_pair.mp hG.carries_the_closure
  refine ⟨fun hm => ?_, fun ha => ?_⟩
  · have hge : G 1 ≤ G eNative := hm (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr eNative_pos)
      one_lt_eNative.le
    rw [G_one hG] at hge
    rcases hc with h | h
    · exact h
    · rw [h] at hge; linarith
  · have hle : G eNative ≤ G 1 := ha (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr eNative_pos)
      one_lt_eNative.le
    rw [G_one hG] at hle
    rcases hc with h | h
    · rw [h] at hle; linarith
    · exact h

theorem depthAlong_add (d d' : ℝ) :
    depth (G (eNative ^ (d + d'))) = depth (G (eNative ^ d)) + depth (G (eNative ^ d')) := by
  have he := eNative_pos
  rw [Real.rpow_add he, hG.mul _ _ (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _),
    depth_mul (hG.positive _ (Real.rpow_pos_of_pos he _)) (hG.positive _ (Real.rpow_pos_of_pos he _))]

noncomputable def depthAlong : ℝ →+ ℝ where
  toFun d := depth (G (eNative ^ d))
  map_zero' := by
    have h := depthAlong_add hG 0 0
    simp only [add_zero] at h
    linarith
  map_add' := depthAlong_add hG

theorem depthAlong_apply (d : ℝ) : depthAlong hG d = depth (G (eNative ^ d)) := rfl

theorem depthAlong_directed : Monotone (depthAlong hG) ∨ Antitone (depthAlong hG) := by
  have he := eNative_pos
  have hmono : Monotone (fun d : ℝ => eNative ^ d) :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le one_lt_eNative.le hab
  rcases hG.directed with hm | ha
  · refine Or.inl fun a b hab => ?_
    rw [depthAlong_apply, depthAlong_apply]
    exact (depth_le_iff (hG.positive _ (Real.rpow_pos_of_pos he _))
      (hG.positive _ (Real.rpow_pos_of_pos he _))).mpr
      (hm (Real.rpow_pos_of_pos he a) (Real.rpow_pos_of_pos he b) (hmono hab))
  · refine Or.inr fun a b hab => ?_
    rw [depthAlong_apply, depthAlong_apply]
    exact (depth_le_iff (hG.positive _ (Real.rpow_pos_of_pos he _))
      (hG.positive _ (Real.rpow_pos_of_pos he _))).mpr
      (ha (Real.rpow_pos_of_pos he a) (Real.rpow_pos_of_pos he b) (hmono hab))

/-- **F — the depth of a presentation change is the depth times the depth of the carried closure.** -/
theorem depth_of_the_presentation_change {x : ℝ} (hx : 0 < x) :
    depth (G x) = depth x * depth (G eNative) := by
  have hlin := directed_additive_is_linear (depthAlong hG) (depthAlong_directed hG) (depth x)
  rwa [depthAlong_apply, depthAlong_apply, eNative_rpow_depth hx, Real.rpow_one] at hlin

/-- **F — THE PRESENTATION CHANGE IS `F` OR ITS INVERSE**: `F` when it is monotone, `F⁻¹` when it is
antitone. -/
theorem the_presentation_change_is_F_or_its_inverse {x : ℝ} (hx : 0 < x) :
    (MonotoneOn G (Set.Ioi 0) → G x = F x) ∧ (AntitoneOn G (Set.Ioi 0) → G x = (F x)⁻¹) := by
  have hd := depth_of_the_presentation_change hG hx
  have hr : depth (phi ^ 2) = rungDepth := depth_phi_sq_is_the_rung_depth.1
  refine ⟨fun hm => ?_, fun ha => ?_⟩
  · apply depth_injective (hG.positive x hx) (F_pos hx)
    rw [hd, (the_closure_is_carried_to_the_pair hG).1 hm, hr, depth_F hx, mul_comm]
  · apply depth_injective (hG.positive x hx) (inv_pos.mpr (F_pos hx))
    have hp2 : (0 : ℝ) < phi ^ 2 := by have := one_lt_phi; positivity
    rw [hd, (the_closure_is_carried_to_the_pair hG).2 ha, depth_inv hp2, depth_inv (F_pos hx),
      hr, depth_F hx]
    ring

/-- **F — so the presentation change is `F` or `F⁻¹` on the positive scales.** -/
theorem the_presentation_change_is_F_or_F_inv {x : ℝ} (hx : 0 < x) : G x = F x ∨ G x = (F x)⁻¹ := by
  rcases hG.directed with hm | ha
  · exact Or.inl ((the_presentation_change_is_F_or_its_inverse hG hx).1 hm)
  · exact Or.inr ((the_presentation_change_is_F_or_its_inverse hG hx).2 ha)

end

/-- **F — `F` is a presentation change.** -/
theorem F_is_a_presentation_change : IsPresentationChange F where
  positive x hx := F_pos hx
  mul x y hx hy := by
    rw [F_eq_rpow (mul_pos hx hy), F_eq_rpow hx, F_eq_rpow hy, Real.mul_rpow hx.le hy.le]
  directed := Or.inl fun a ha b hb hab => by
    rw [F_eq_rpow ha, F_eq_rpow hb]
    exact Real.rpow_le_rpow (le_of_lt ha) hab rungDepth_pos.le
  carries_the_closure := by
    rw [F_eNative]; exact stretch_iff_pair.mpr (Or.inl rfl)

/-- **F — and so is `F⁻¹`.** -/
theorem F_inv_is_a_presentation_change : IsPresentationChange (fun x => (F x)⁻¹) where
  positive x hx := inv_pos.mpr (F_pos hx)
  mul x y hx hy := by
    show (F (x * y))⁻¹ = (F x)⁻¹ * (F y)⁻¹
    rw [F_eq_rpow (mul_pos hx hy), F_eq_rpow hx, F_eq_rpow hy, Real.mul_rpow hx.le hy.le, mul_inv]
  directed := Or.inr fun a ha b hb hab => by
    show (F b)⁻¹ ≤ (F a)⁻¹
    rw [F_eq_rpow ha, F_eq_rpow hb]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow (le_of_lt ha) hab rungDepth_pos.le)
  carries_the_closure := by
    show IsALegsGeneratorStretch (F eNative)⁻¹
    rw [F_eNative]
    exact stretch_iff_pair.mpr (Or.inr rfl)

/-! ## §3 — capstone -/

/-- **F (capstone) — the bedrock and the return present one closure.** `eNative > 1` and every positive
scale is the power of `eNative` at its depth; a positive, multiplicative, directed map carrying
`eNative` to a leg's generator stretch agrees with `F` on the positive scales when it is monotone and
with `F⁻¹` when it is antitone; and `F`, `F⁻¹` are such maps. -/
theorem the_bedrock_and_the_return_present_one_closure :
    1 < eNative ∧
    (∀ x : ℝ, 0 < x → eNative ^ depth x = x) ∧
    (∀ G : ℝ → ℝ, IsPresentationChange G → ∀ x : ℝ, 0 < x →
      (MonotoneOn G (Set.Ioi 0) → G x = F x ∧ G x = x ^ rungDepth) ∧
      (AntitoneOn G (Set.Ioi 0) → G x = (F x)⁻¹)) ∧
    IsPresentationChange F ∧ IsPresentationChange (fun x => (F x)⁻¹) :=
  ⟨one_lt_eNative, fun _ hx => eNative_rpow_depth hx,
   fun _ hG _ hx => ⟨fun hm => ⟨(the_presentation_change_is_F_or_its_inverse hG hx).1 hm,
       ((the_presentation_change_is_F_or_its_inverse hG hx).1 hm).trans (F_eq_rpow hx)⟩,
     (the_presentation_change_is_F_or_its_inverse hG hx).2⟩,
   F_is_a_presentation_change, F_inv_is_a_presentation_change⟩

/-! ## Axiom footprint -/

#print axioms one_lt_eNative
#print axioms eNative_rpow_depth
#print axioms stretch_iff_pair
#print axioms the_closure_is_carried_to_the_pair
#print axioms depth_of_the_presentation_change
#print axioms the_presentation_change_is_F_or_its_inverse
#print axioms the_presentation_change_is_F_or_F_inv
#print axioms F_is_a_presentation_change
#print axioms F_inv_is_a_presentation_change
#print axioms the_bedrock_and_the_return_present_one_closure

end RET.Convergence.TheBedrockAndTheReturnPresentOneClosure
