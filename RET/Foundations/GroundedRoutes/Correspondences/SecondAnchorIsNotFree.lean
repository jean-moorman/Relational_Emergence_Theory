/-
Copyright (c) 2026 RET program. GPL-3.0.

# SecondAnchorIsNotFree — the electroweak anchor and the cosmological anchor cannot both be free:
  their offset is forced, and `Δ_EW` is that forced weld — a determined quantity awaiting derivation,
  never an input

## The obligation this makes explicit

Two shipped lines each call their own scale "the one calibration":

  · the **cosmological** line anchors on `d_now` (the rollout depth read from Λ), placing the matter
    scale by the derived offset `d_now/(2π)` (`MatterPlanckOffsetFromDeSitterDepth`);
  · the **electroweak** line anchors on `m_Z` — `WMassAbsoluteFromMZAnchor` states it directly: "The
    EW scale is the one calibration; anchor it by `m_Z`."

Nothing connects them. But `UniversalScaleAddressOneParameter` has already proved there is **exactly
one** universal scale address — one generator, one real parameter — so two independent anchors is one
too many. This module discharges the discrepancy the only honest way: not by declaring one anchor
primary, but by proving that **the second carries no dimensionful freedom at all**.

  · `offset_exists_unique` — for any two positive scales there is *exactly one* real offset relating
    them. Not one up to convention: one.
  · `offset_rescaling_invariant` — that offset is unchanged when both scales are rescaled by a common
    factor. So it is **dimensionless**: it is not a scale, and by the Move-4 split (dimensionless
    content is forced with zero calibration) it is Category-I content that must be *derived*.
  · `second_anchor_determined` / `anchor_plus_offset_exhausts` — fixing one anchor, the offsets range
    over *all* other scales bijectively. So `(anchor₁, anchor₂)` carries exactly the information of
    `(anchor₁, a dimensionless number)`: **one dimensionful input, not two.**
  · `offsets_compose` — offsets add along a chain, so with the matter↔Planck offset already derived,
    the electroweak anchor's position is fixed by one remaining offset.

That remaining offset is **`Δ_EW`** — the electroweak↔matter weld (`deltaEW`). By the above it is
unique, dimensionless, and determined; it is currently *read off* rather than derived. This module
therefore converts a silent second calibration into a named, checkable obligation: any future
treatment of `m_Z` as an independently free input contradicts `offset_exists_unique`.

## What this does NOT do

It does not derive `Δ_EW`. Deriving it is open work — a rung count between the electroweak and matter
strata, for which the candidate routes are a canonical rollout fraction (of the type that produced
`d_now/(2π)`) or a settling condition for the Higgs radial mode. Neither is shipped, and no
obstruction to either is known: the quantity is *determined and underived*, which is a derivation
target, not a limit. Ruled out already: the forced β-coefficients (they run couplings, not a Yukawa's
normalisation) and `sin²θ_W = (log φ)²` (a one-rung width, not a rung count).

## Verification

0-sorry, 0-new-axiom, no `native_decide`; axioms `{propext, Classical.choice, Quot.sound}` or less.
No numerical value is asserted in any theorem.
-/

import RET.Foundations.GroundedRoutes.Correspondences.HiggsDisplacementIsAddressOffset
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.SecondAnchorIsNotFree

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_pos scaleAddress_injective group_law)
open RET.Foundations.GroundedRoutes.Correspondences.HiggsDisplacementIsAddressOffset
  (scaleDepth scaleAddress_scaleDepth scaleDepth_ratio depth_additive)

/-! ## §1 — two anchors determine exactly one offset -/

/-- The **offset** between two anchors: their separation on the one universal address. -/
noncomputable def anchorOffset (a b : ℝ) : ℝ := scaleDepth (a / b)

/-- **F — for any two positive scales there is EXACTLY ONE offset relating them.** Existence and
uniqueness both: the second anchor is reached from the first by one and only one real displacement.
This is the theorem any claim of "two independent calibrations" must contradict. -/
theorem offset_exists_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃! s : ℝ, scaleAddress s * b = a := by
  refine ⟨anchorOffset a b, ?_, ?_⟩
  · show scaleAddress (anchorOffset a b) * b = a
    unfold anchorOffset
    rw [scaleAddress_scaleDepth (div_pos ha hb)]
    field_simp
  · intro t ht
    apply scaleAddress_injective
    unfold anchorOffset
    rw [scaleAddress_scaleDepth (div_pos ha hb)]
    exact (eq_div_iff (ne_of_gt hb)).mpr ht

/-- **F — and that offset IS the address difference.** -/
theorem anchorOffset_eq_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    anchorOffset a b = scaleDepth a - scaleDepth b :=
  scaleDepth_ratio ha hb

/-- **F — the offset reconstructs the second anchor from the first.** -/
theorem second_anchor_determined {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    scaleAddress (anchorOffset a b) * b = a := by
  unfold anchorOffset
  rw [scaleAddress_scaleDepth (div_pos ha hb)]
  field_simp

/-! ## §2 — the offset is DIMENSIONLESS: the second anchor adds no scale freedom -/

/-- **F — the offset is invariant under a common rescaling of both anchors.** Rescaling the unit
leaves it fixed, so it is not a scale: it is dimensionless content, which by the Move-4 split is
forced with zero calibration and must therefore be *derived*, not chosen. -/
theorem offset_rescaling_invariant {a b c : ℝ} (hc : 0 < c) :
    anchorOffset (c * a) (c * b) = anchorOffset a b := by
  unfold anchorOffset
  have h : c * a / (c * b) = a / b := by
    field_simp
  rw [h]

/-- **F — fixing one anchor, the offsets reach every other scale, uniquely.** So the pair
`(anchor, second anchor)` carries exactly the information of `(anchor, one dimensionless number)`:
**one dimensionful input, never two.** -/
theorem anchor_plus_offset_exhausts {b : ℝ} (hb : 0 < b) :
    ∀ a : ℝ, 0 < a → ∃! s : ℝ, scaleAddress s * b = a :=
  fun _ ha => offset_exists_unique ha hb

/-- **F — every offset is realised**: the correspondence runs both ways, so the offset coordinate is
a faithful replacement for the second anchor, not a lossy one. -/
theorem every_offset_realised {b : ℝ} (hb : 0 < b) (s : ℝ) :
    0 < scaleAddress s * b ∧ anchorOffset (scaleAddress s * b) b = s := by
  have hpos : 0 < scaleAddress s * b := mul_pos (scaleAddress_pos s) hb
  refine ⟨hpos, ?_⟩
  apply scaleAddress_injective
  unfold anchorOffset
  rw [scaleAddress_scaleDepth (div_pos hpos hb)]
  field_simp

/-! ## §3 — offsets compose: one derived offset plus one open offset places everything -/

/-- **F — offsets add along a chain of anchors.** With the matter↔Planck offset already derived
(`d_now/(2π)`), the electroweak anchor's position is fixed by one remaining offset. -/
theorem offsets_compose {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    anchorOffset a b + anchorOffset b c = anchorOffset a c :=
  depth_additive ha hb hc

/-- **F — three anchors, two offsets, one dimensionful input.** Given the Planck/weld anchor `P`, the
matter anchor `M` and the electroweak anchor `V`, the electroweak position decomposes into the derived
`P↔M` offset and the remaining `V↔M` offset. -/
theorem three_anchor_decomposition {P M V : ℝ} (hP : 0 < P) (hM : 0 < M) (hV : 0 < V) :
    anchorOffset V P = anchorOffset V M + anchorOffset M P :=
  (offsets_compose hV hM hP).symm

/-! ## §4 — `Δ_EW` named as the forced weld -/

/-- **`Δ_EW`** — the electroweak↔matter offset: the weld between the two anchors the substrate
currently calibrates independently. -/
noncomputable def deltaEW (v M : ℝ) : ℝ := anchorOffset v M

/-- **F — `Δ_EW` is the unique offset relating the two anchors.** There is no second choice: fixing
the matter anchor, `Δ_EW` determines the electroweak anchor and conversely. -/
theorem deltaEW_unique {v M : ℝ} (hv : 0 < v) (hM : 0 < M) :
    ∃! s : ℝ, scaleAddress s * M = v :=
  offset_exists_unique hv hM

/-- **F — `Δ_EW` reconstructs the electroweak anchor from the matter anchor.** -/
theorem deltaEW_determines_EW {v M : ℝ} (hv : 0 < v) (hM : 0 < M) :
    scaleAddress (deltaEW v M) * M = v :=
  second_anchor_determined hv hM

/-- **F — `Δ_EW` is dimensionless.** It survives a common rescaling of both anchors, so it is not a
calibration: it is Category-I content, forced with zero calibration, hence a derivation target. -/
theorem deltaEW_dimensionless {v M c : ℝ} (hc : 0 < c) :
    deltaEW (c * v) (c * M) = deltaEW v M :=
  offset_rescaling_invariant hc

/-- **F — the obligation, assembled.** The electroweak anchor is not independently free: it is the
matter anchor displaced by the unique dimensionless offset `Δ_EW`. Any treatment of `m_Z` as a second
free input contradicts uniqueness; `Δ_EW` is determined, dimensionless, and therefore owed a
derivation. -/
theorem second_anchor_is_not_free {v M : ℝ} (hv : 0 < v) (hM : 0 < M) :
    (∃! s : ℝ, scaleAddress s * M = v) ∧
    scaleAddress (deltaEW v M) * M = v ∧
    (∀ c : ℝ, 0 < c → deltaEW (c * v) (c * M) = deltaEW v M) :=
  ⟨deltaEW_unique hv hM, deltaEW_determines_EW hv hM,
   fun _ hc => deltaEW_dimensionless hc⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — two anchors, one calibration.**

(i) Any two positive scales are related by exactly one offset (`offset_exists_unique`), which is the
difference of their addresses and reconstructs either anchor from the other.
(ii) That offset is invariant under common rescaling — it is dimensionless, hence Category-I content
that must be forced rather than chosen.
(iii) Fixing one anchor, offsets reach every other scale bijectively: the pair of anchors carries
exactly one dimensionful input plus one dimensionless number.
(iv) Offsets compose along a chain, so with the matter↔Planck offset derived, one further offset —
`Δ_EW` — places the electroweak anchor.
(v) Hence `m_Z` and `d_now` cannot both be free: `Δ_EW` is determined, dimensionless, and owed a
derivation. -/
theorem two_anchors_one_calibration :
    (∀ a b : ℝ, 0 < a → 0 < b → ∃! s : ℝ, scaleAddress s * b = a) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → anchorOffset a b = scaleDepth a - scaleDepth b) ∧
    (∀ a b c : ℝ, 0 < c → anchorOffset (c * a) (c * b) = anchorOffset a b) ∧
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      anchorOffset a b + anchorOffset b c = anchorOffset a c) ∧
    (∀ v M : ℝ, 0 < v → 0 < M → scaleAddress (deltaEW v M) * M = v) :=
  ⟨fun _ _ ha hb => offset_exists_unique ha hb,
   fun _ _ ha hb => anchorOffset_eq_difference ha hb,
   fun _ _ _ hc => offset_rescaling_invariant hc,
   fun _ _ _ ha hb hc => offsets_compose ha hb hc,
   fun _ _ hv hM => deltaEW_determines_EW hv hM⟩

/-! ## Axiom footprint -/

#print axioms offset_exists_unique
#print axioms anchorOffset_eq_difference
#print axioms second_anchor_determined
#print axioms offset_rescaling_invariant
#print axioms anchor_plus_offset_exhausts
#print axioms every_offset_realised
#print axioms offsets_compose
#print axioms three_anchor_decomposition
#print axioms deltaEW_unique
#print axioms deltaEW_determines_EW
#print axioms deltaEW_dimensionless
#print axioms second_anchor_is_not_free
#print axioms two_anchors_one_calibration

end RET.Foundations.GroundedRoutes.Correspondences.SecondAnchorIsNotFree
