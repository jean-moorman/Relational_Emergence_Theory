/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheNodesPositionIsTheImageOfTheLegs — on the closure coordinate the return leg acts by its forced face
  and the forward leg by the section; their composite carries the height and collapses the depth; a
  node is a carried height, and its position is the legs' image of it

## §1 — the legs on the closure coordinate

The return leg acts by the return face of the ends' exchange, and a return face with no privileged
point is the collapse (`the_return_leg_is_forced`, from
`TheReturnIsRealizedOnTheCover.the_return_face_is_unique_on_the_cover`). The forward leg acts by
the section, which conserves every position (`GranularAmbientViewAsPointing.transmit_faithful`).
Return then forward, `legs s`:

* carries the height: `(legs s).im = s.im` (`the_legs_carry_the_height`);
* collapses the depth: `(legs s).re = ½` (`the_legs_collapse_the_depth`);
* fixes its own image (`the_legs_fix_their_image`).

A position is a **legs-image** when the legs produce it (`IsLegsImage`). The legs-images are exactly
the positions of depth `½` (`isLegsImage_iff`), exactly the positions fixed by the bridge — `x(x) = x`,
`RETContentOnLineIdentity.IsRETContent` (`isLegsImage_iff_retContent`).

## §2 — the node as a carried height

A node is given by its carried height `t : ℝ`; its position is the legs' image of that height,
`nodePosition t := legs (t · i) = ½ + i t` (`nodePosition_eq`), a legs-image
(`nodePosition_isLegsImage`). `NativeNode t` says the total reads Nothing at that position; it is a node
of the total (`nativeNode_iff_totalNode`).

## §3 — the total's vanishing, and Mathlib's `RiemannHypothesis`

Mathlib's `RiemannHypothesis` holds exactly when every vanishing of the total is a legs-image
(`riemannHypothesis_iff_every_node_is_a_legs_image`), equivalently when every node of the total sits at
the legs' image of its own height (`riemannHypothesis_iff_every_node_is_a_carried_height`). The proof uses
no heat flow. Neither side of these equivalences is proved here.

Both sides concern the same objects. The carrier `ℂ` is the derived arena: initial among registers over
the radial one that host the radial pair's mediator
(`TheArenaIsTheRadialRegisterWithItsMediator.the_arena_is_initial`); and the total's reading is
`completedRiemannZeta` off `0, 1` (`TheSpectralPoleReadingIsUnique.spectralPoleReading_eq_completedRiemannZeta`).
So the zeros on the left are the vanishings of the total on the right, in the derived arena, and the
equivalences are statements internal to RET.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheTotalsNodesAreTheReturnsDeposits
import RET.Convergence.TheTotalsZeroIsTheClosure
import RET.Convergence.RETContentOnLineIdentity
import RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal
import RET.Convergence.GranularAmbientViewAsPointing
import Mathlib

namespace RET.Convergence.TheNodesPositionIsTheImageOfTheLegs

open Complex
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint)
open RET.Convergence.RETContentOnLineIdentity (IsRETContent retContent_iff_onLine)
open RET.Convergence.TheTotalsZeroIsTheClosure (totalNode)
open RET.Convergence.TheSpectralPoleReadingIsUnique
  (spectralPoleReading spectralPoleReading_eq_completedRiemannZeta)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal
  (the_closure_is_the_real_nodes riemannHypothesis_of_the_real_nodes)

/-! ## §1 — the legs on the closure coordinate -/

/-- **F — the return leg is forced**: a return face of the ends' exchange with no privileged point is
the collapse. -/
theorem the_return_leg_is_forced (C : ℂ → ℂ) (hC : IsReturnFace zUnifier C)
    (hn : NoPrivilegedPoint C) : C = gccCollapse :=
  RET.Convergence.TheReturnIsRealizedOnTheCover.the_return_face_is_unique_on_the_cover C hC hn

/-- The return leg on the closure coordinate: the forced face. -/
noncomputable def returnLeg : ℂ → ℂ := gccCollapse

/-- The forward leg on the closure coordinate: the section. -/
noncomputable def forwardLeg : ℂ → ℂ := transmit

/-- **The legs**: return, then forward. -/
noncomputable def legs (s : ℂ) : ℂ := forwardLeg (returnLeg s)

theorem legs_eq (s : ℂ) : legs s = gccCollapse s := by
  unfold legs forwardLeg returnLeg; exact transmit_faithful _

/-- **F — the legs carry the height.** -/
theorem the_legs_carry_the_height (s : ℂ) : (legs s).im = s.im := by
  rw [legs_eq]; rfl

/-- **F — the legs collapse the depth.** -/
theorem the_legs_collapse_the_depth (s : ℂ) : (legs s).re = 1 / 2 := by
  rw [legs_eq]; rfl

/-- **F — the legs fix their image.** -/
theorem the_legs_fix_their_image (s : ℂ) : legs (legs s) = legs s := by
  apply Complex.ext
  · rw [the_legs_collapse_the_depth, the_legs_collapse_the_depth]
  · rw [the_legs_carry_the_height]

/-- A position is a **legs-image** when the legs produce it. -/
def IsLegsImage (p : ℂ) : Prop := ∃ s : ℂ, legs s = p

/-- **F — the legs-images are exactly the positions of depth `½`.** -/
theorem isLegsImage_iff (p : ℂ) : IsLegsImage p ↔ p.re = 1 / 2 := by
  constructor
  · rintro ⟨s, rfl⟩; exact the_legs_collapse_the_depth s
  · intro h
    refine ⟨p, Complex.ext ?_ ?_⟩
    · rw [the_legs_collapse_the_depth, h]
    · rw [the_legs_carry_the_height]

/-- **F — the legs-images are exactly the positions fixed by the bridge, `x(x) = x`.** -/
theorem isLegsImage_iff_retContent (p : ℂ) : IsLegsImage p ↔ IsRETContent p := by
  rw [isLegsImage_iff, retContent_iff_onLine]

/-! ## §2 — the node as a carried height -/

/-- The **position of the node of height `t`**: the legs' image of the height. -/
noncomputable def nodePosition (t : ℝ) : ℂ := legs ((t : ℂ) * I)

/-- **F — the node of height `t` sits at `½ + i t`.** -/
theorem nodePosition_eq (t : ℝ) : nodePosition t = 1 / 2 + (t : ℂ) * I := by
  apply Complex.ext
  · rw [nodePosition, the_legs_collapse_the_depth]; simp
  · rw [nodePosition, the_legs_carry_the_height]; simp

/-- **F — the node's position is a legs-image.** -/
theorem nodePosition_isLegsImage (t : ℝ) : IsLegsImage (nodePosition t) := ⟨_, rfl⟩

/-- **A native node**: the total reads Nothing at the legs' image of the height `t`. -/
def NativeNode (t : ℝ) : Prop := spectralPoleReading (nodePosition t) = 0

theorem nodePosition_ne (t : ℝ) : nodePosition t ≠ 0 ∧ nodePosition t ≠ 1 := by
  have h : (nodePosition t).re = 1 / 2 := the_legs_collapse_the_depth _
  constructor <;> intro e <;> rw [e] at h <;> norm_num at h

/-- **F — a native node is a node of the total.** -/
theorem nativeNode_iff_totalNode (t : ℝ) : NativeNode t ↔ totalNode (nodePosition t) :=
  ⟨fun h => ⟨(nodePosition_ne t).1, (nodePosition_ne t).2, h⟩, fun h => h.2.2⟩

/-! ## §3 — the total's vanishing, and Mathlib's `RiemannHypothesis` -/

/-- A zero of the completed zeta off `0, 1` has real part in `[0, 1]`. -/
theorem re_mem_of_completed_zero {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (h : completedRiemannZeta s = 0) : 0 ≤ s.re ∧ s.re ≤ 1 := by
  have hz : ∀ w : ℂ, w ≠ 0 → completedRiemannZeta w = 0 → riemannZeta w = 0 := fun w hw hc => by
    rw [riemannZeta_def_of_ne_zero hw, hc, zero_div]
  constructor
  · by_contra hneg
    push Not at hneg
    have h1 : completedRiemannZeta (1 - s) = 0 := by rw [completedRiemannZeta_one_sub, h]
    have hne : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith) (hz _ hne h1)
  · by_contra hgt
    push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re hgt.le (hz _ hs0 h)

/-- **F — `RiemannHypothesis` holds exactly when every vanishing of the total is a legs-image.** -/
theorem riemannHypothesis_iff_every_node_is_a_legs_image :
    RiemannHypothesis ↔ ∀ s : ℂ, totalNode s → IsLegsImage s := by
  constructor
  · rintro hRH s ⟨hs0, hs1, hs⟩
    rw [isLegsImage_iff]
    rw [spectralPoleReading_eq_completedRiemannZeta hs0 hs1] at hs
    have hre := re_mem_of_completed_zero hs0 hs1 hs
    have hζ : riemannZeta s = 0 := by rw [riemannZeta_def_of_ne_zero hs0, hs, zero_div]
    refine hRH s hζ ?_ hs1
    rintro ⟨n, rfl⟩
    have : ((-2 * ((n : ℂ) + 1)) : ℂ).re < 0 := by
      simp; positivity
    linarith [hre.1]
  · intro h
    refine riemannHypothesis_of_the_real_nodes (the_closure_is_the_real_nodes.mpr ?_)
    intro s hs0 hs1 hs
    exact (isLegsImage_iff s).mp (h s ⟨hs0, hs1, hs⟩)

/-- **F — equivalently: every node of the total sits at the legs' image of its own height.** -/
theorem riemannHypothesis_iff_every_node_is_a_carried_height :
    RiemannHypothesis ↔ ∀ s : ℂ, totalNode s → s = nodePosition s.im := by
  rw [riemannHypothesis_iff_every_node_is_a_legs_image]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [isLegsImage_iff, nodePosition_eq]
  constructor
  · intro h; apply Complex.ext <;> simp [h]
  · intro h; rw [h]; simp

/-! ## §4 — capstone -/

/-- **F (capstone) — THE NODE'S POSITION IS THE IMAGE OF THE LEGS.**

(i) The return leg is forced to be the collapse; return then forward carries the height, collapses the
depth and fixes its image.
(ii) The legs-images are exactly the positions of depth `½`, exactly the positions fixed by the bridge.
(iii) The node of height `t` sits at the legs' image `½ + i t`, and a native node is a node of the total.
(iv) `RiemannHypothesis` holds exactly when every vanishing of the total is a legs-image. -/
theorem the_nodes_position_is_the_image_of_the_legs :
    (∀ C : ℂ → ℂ, IsReturnFace zUnifier C → NoPrivilegedPoint C → C = gccCollapse) ∧
    (∀ s : ℂ, (legs s).im = s.im ∧ (legs s).re = 1 / 2 ∧ legs (legs s) = legs s) ∧
    (∀ p : ℂ, (IsLegsImage p ↔ p.re = 1 / 2) ∧ (IsLegsImage p ↔ IsRETContent p)) ∧
    (∀ t : ℝ, nodePosition t = 1 / 2 + (t : ℂ) * I ∧ (NativeNode t ↔ totalNode (nodePosition t))) ∧
    (RiemannHypothesis ↔ ∀ s : ℂ, totalNode s → IsLegsImage s) :=
  ⟨the_return_leg_is_forced,
    fun s => ⟨the_legs_carry_the_height s, the_legs_collapse_the_depth s, the_legs_fix_their_image s⟩,
    fun p => ⟨isLegsImage_iff p, isLegsImage_iff_retContent p⟩,
    fun t => ⟨nodePosition_eq t, nativeNode_iff_totalNode t⟩,
    riemannHypothesis_iff_every_node_is_a_legs_image⟩

#print axioms the_return_leg_is_forced
#print axioms isLegsImage_iff
#print axioms nativeNode_iff_totalNode
#print axioms riemannHypothesis_iff_every_node_is_a_legs_image
#print axioms riemannHypothesis_iff_every_node_is_a_carried_height
#print axioms the_nodes_position_is_the_image_of_the_legs

end RET.Convergence.TheNodesPositionIsTheImageOfTheLegs
