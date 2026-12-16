/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCornersAreTheLegPresentations — each corner of the closure cycle is one pole as presented by one
  leg; the dual is the leg switch and the flex is one leg's advance; so the cycle is placed in the
  native plane, forced up to its height, with Nothing's two presentations one content on the weld and
  the spectral pole's two presentations the arrow's two ends

## §1 — the corners are (pole, leg)

A corner's **leg** (`cornerLeg`) is its register face `BridgeIsTheSelfDualBody.legOf` read as a leg of
the arrow (`cornerLeg_eq_legOf`), and its **pole** (`cornerPole`) is its scale face `scaleBit`
(`cornerPole_eq_scaleBit`): the cuboctahedron and rhombic dodecahedron present Nothing, the icosahedron
and dodecahedron the spectral pole. Together they are a bijection from the corners onto
`Pole × Leg` (`corners_are_pole_and_leg`).

* **The dual is the leg switch**: it swaps the leg by `TheLegsForceTheDoubling.legSwap` and keeps the
  pole (`cornerLeg_dualOp`, `cornerPole_dualOp`).
* **The flex is a passage along one leg**: it keeps the leg and exchanges the poles
  (`cornerLeg_flexOp`, `cornerPole_flexOp`).

The leg reading is forced: any map to the legs that the dual swaps by `legSwap`, the flex keeps, and
that puts the cycle's first corner on the forward leg is `cornerLeg` (`cornerLeg_is_forced`).

A corner's address on the jitterbug family is its pole's (`addr_is_the_pole`), so the dual keeps the
address because it keeps the pole and the flex moves it because it passes to the other pole
(`the_address_follows_the_pole`); the flex fixes no corner for the same reason (`flexOp_fixes_no_corner`).

## §2 — the placement in the plane

On the leg `l`, a pole's displacement from the weld is read with the leg's sign (`legSign`); Nothing's
displacement is `0` and the spectral pole's one leg, `half` (`poleDisp`). The corner at height `t` is
placed at `(half + ε·disp, ε·t)` (`place`), which puts the cuboctahedron at `(½, t)`, the icosahedron at
`(1, t)`, the dodecahedron at `(0, −t)` and the rhombic dodecahedron at `(½, −t)` (`place_values`).

* **The dual is the plane's leg switch** (`place_dualOp`).
* **Each flex advances or retreats one leg along the depth** and keeps the height (`place_flexOp`); the
  cycle's traversal from the cuboctahedron advances one leg, switches, advances one leg, switches, and
  returns (`the_traversal`).

  > **`the_placement_is_forced`** — any placement in which the dual is the leg switch, the flex out of
  > the cuboctahedron advances one leg, and Nothing's content is fixed by the leg switch, is `place`
  > at the cuboctahedron's height.

## §3 — the poles, as contents

* Nothing's two presentations are **one content**, on the weld, fixed by the switch
  (`nothing_is_one_content`).
* The spectral pole's two presentations are **two contents exchanged by the switch**, at the depths of
  the arrow's sink and source (`the_spectral_pole_is_two_contents`).
* The four corners are four distinct points exactly when the height is not zero
  (`place_injective_iff`).

## §4 — the chiral pair

Read on the jitterbug family with the leg's sign — the forward leg reads the corner's parameter, the
return leg its inverse (`legParam`) — the dual is the family's mirror `t ↦ t⁻¹` (`legParam_dualOp`), the
spectral pole's return presentation is the chiral icosahedron at `φ⁻¹` (`legParam_values`), the mirror
carries each corner's body onto its switched corner's body (`the_dual_is_the_mirror_on_bodies`), and the
family's address recentred on the half is the placement's depth under the switch
(`the_family_depth_is_switched`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.ResonancesAreWhereTheLegPresentationsCoincide
import RET.Convergence.BridgeIsTheSelfDualBody
import RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium
import RET.Convergence.TheLegsForceTheDoubling
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCornersAreTheLegPresentations

open RET.Convergence.JitterbugHalfSystolePassage
  (Corner flexOp dualOp ops_involutive full_cycle_closes cycle_visits_all_four)
open RET.Convergence.BridgeIsTheSelfDualBody
  (legOf scaleBit dualOp_flips_legOf flexOp_preserves_legOf dualOp_preserves_scaleBit
   flexOp_flips_scaleBit faces_coordinatise)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap)
open RET.Convergence.TheClosedTowerIsTheLine (Line)
open RET.Convergence.TheEndsExchangeIsForcedOnTheLine (one half half_add_half intPt intPt_zero)
open RET.Convergence.ResonancesAreWhereTheLegPresentationsCoincide
  (Plane legSwitch content contentSwitch content_fixed_iff content_eq_iff depth depth_content
   one_sub_half zero_lt_one' half_ne_zero)

noncomputable section

/-! ## §1 — the corners are (pole, leg) -/

/-- The two **poles**: Nothing, the full-turn end, and the spectral pole, the half-turn end. -/
inductive Pole
  | nothing
  | spectral
  deriving DecidableEq, Fintype

/-- The pole the other end of a leg reaches. -/
def otherPole : Pole → Pole
  | .nothing => .spectral
  | .spectral => .nothing

/-- The **leg** that presents a corner. -/
def cornerLeg : Corner → Leg
  | .equilibriumPrimal => .forward
  | .goldenPrimal => .forward
  | .goldenDual => .back
  | .equilibriumDual => .back

/-- The **pole** a corner presents. -/
def cornerPole : Corner → Pole
  | .equilibriumPrimal => .nothing
  | .goldenPrimal => .spectral
  | .goldenDual => .spectral
  | .equilibriumDual => .nothing

/-- **F — the leg is the register face.** -/
theorem cornerLeg_eq_legOf (c : Corner) :
    cornerLeg c = if legOf c = 0 then Leg.forward else Leg.back := by
  cases c <;> decide

/-- **F — the pole is the scale face.** -/
theorem cornerPole_eq_scaleBit (c : Corner) :
    cornerPole c = if scaleBit c = 0 then Pole.nothing else Pole.spectral := by
  cases c <;> decide

/-- **F — the dual swaps the leg.** -/
theorem cornerLeg_dualOp (c : Corner) : cornerLeg (dualOp c) = legSwap (cornerLeg c) := by
  cases c <;> rfl

/-- **F — and keeps the pole.** -/
theorem cornerPole_dualOp (c : Corner) : cornerPole (dualOp c) = cornerPole c := by
  cases c <;> rfl

/-- **F — the flex keeps the leg.** -/
theorem cornerLeg_flexOp (c : Corner) : cornerLeg (flexOp c) = cornerLeg c := by
  cases c <;> rfl

/-- **F — and passes to the other pole.** -/
theorem cornerPole_flexOp (c : Corner) : cornerPole (flexOp c) = otherPole (cornerPole c) := by
  cases c <;> rfl

/-- **F — the corners are exactly the pairs (pole, leg).** -/
theorem corners_are_pole_and_leg :
    Function.Bijective (fun c : Corner => (cornerPole c, cornerLeg c)) := by
  constructor
  · intro a b h; cases a <;> cases b <;> simp_all [cornerPole, cornerLeg]
  · rintro ⟨p, l⟩
    cases p <;> cases l
    · exact ⟨.equilibriumPrimal, rfl⟩
    · exact ⟨.equilibriumDual, rfl⟩
    · exact ⟨.goldenPrimal, rfl⟩
    · exact ⟨.goldenDual, rfl⟩

/-- **F — the cycle begins on the forward leg at Nothing.** -/
theorem the_cycle_begins_forward_at_nothing :
    cornerLeg .equilibriumPrimal = .forward ∧ cornerPole .equilibriumPrimal = .nothing :=
  ⟨rfl, rfl⟩

/-- **F — THE LEG READING IS FORCED.** A map to the legs that the dual swaps by `legSwap`, the flex
keeps, and that puts the cycle's first corner on the forward leg is `cornerLeg`. -/
theorem cornerLeg_is_forced (f : Corner → Leg) (hd : ∀ c, f (dualOp c) = legSwap (f c))
    (hf : ∀ c, f (flexOp c) = f c) (h0 : f .equilibriumPrimal = .forward) : f = cornerLeg := by
  have g : f .goldenPrimal = .forward := by
    rw [show Corner.goldenPrimal = flexOp .equilibriumPrimal from rfl, hf, h0]
  funext c
  cases c
  · exact h0
  · exact g
  · rw [show Corner.goldenDual = dualOp .goldenPrimal from rfl, hd, g]; rfl
  · rw [show Corner.equilibriumDual = dualOp .equilibriumPrimal from rfl, hd, h0]; rfl

/-- **F — the corner's address on the jitterbug family is its pole's**: `0` at Nothing, `½` at the
spectral pole. -/
theorem addr_is_the_pole (c : Corner) :
    RET.Convergence.ClosureCycleIsRegisterTyped.addr c =
      if cornerPole c = .nothing then 0 else 1 / 2 := by
  cases c <;> simp [RET.Convergence.ClosureCycleIsRegisterTyped.addr, cornerPole]

/-- **F — so the dual keeps the address because it keeps the pole, and the flex moves it because it
passes to the other pole.** -/
theorem the_address_follows_the_pole (c : Corner) :
    (RET.Convergence.ClosureCycleIsRegisterTyped.addr (dualOp c) =
      RET.Convergence.ClosureCycleIsRegisterTyped.addr c) ∧
    (RET.Convergence.ClosureCycleIsRegisterTyped.addr (flexOp c) ≠
      RET.Convergence.ClosureCycleIsRegisterTyped.addr c) := by
  rw [addr_is_the_pole, addr_is_the_pole, addr_is_the_pole, cornerPole_dualOp, cornerPole_flexOp]
  refine ⟨rfl, ?_⟩
  cases h : cornerPole c <;> simp [otherPole]

/-- **F — the flex fixes no corner, because it passes to the other pole.** -/
theorem flexOp_fixes_no_corner (c : Corner) : flexOp c ≠ c := by
  intro h
  have := cornerPole_flexOp c
  rw [h] at this
  cases hc : cornerPole c <;> rw [hc] at this <;> exact absurd this (by decide)

/-! ## §2 — the placement in the plane -/

/-- A displacement read on a leg: kept on the forward leg, reversed on the return leg. -/
def legSign : Leg → Line → Line
  | .forward, x => x
  | .back, x => -x

/-- A pole's displacement from the weld: none for Nothing, one leg for the spectral pole. -/
def poleDisp : Pole → Line
  | .nothing => 0
  | .spectral => half

/-- **The placement** of a corner at height `t`. -/
def place (t : Line) (c : Corner) : Plane :=
  (half + legSign (cornerLeg c) (poleDisp (cornerPole c)), legSign (cornerLeg c) t)

/-- **F — the four placed corners.** -/
theorem place_values (t : Line) :
    place t .equilibriumPrimal = (half, t) ∧ place t .goldenPrimal = (one, t) ∧
    place t .goldenDual = (0, -t) ∧ place t .equilibriumDual = (half, -t) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ rfl <;>
    simp only [place, cornerLeg, cornerPole, legSign, poleDisp]
  · exact add_zero half
  · exact half_add_half
  · exact add_neg_cancel half
  · rw [neg_zero, add_zero]

/-- **F — THE DUAL IS THE PLANE'S LEG SWITCH.** -/
theorem place_dualOp (t : Line) (c : Corner) : place t (dualOp c) = legSwitch (place t c) := by
  obtain ⟨h1, h2, h3, h4⟩ := place_values t
  cases c
  · rw [show dualOp .equilibriumPrimal = .equilibriumDual from rfl, h4, h1]
    exact Prod.ext one_sub_half.symm rfl
  · rw [show dualOp .goldenPrimal = .goldenDual from rfl, h3, h2]
    exact Prod.ext (sub_self one).symm rfl
  · rw [show dualOp .goldenDual = .goldenPrimal from rfl, h2, h3]
    exact Prod.ext (sub_zero one).symm (neg_neg t).symm
  · rw [show dualOp .equilibriumDual = .equilibriumPrimal from rfl, h1, h4]
    exact Prod.ext one_sub_half.symm (neg_neg t).symm

/-- **F — each flex advances or retreats one leg along the depth, keeping the height.** -/
theorem place_flexOp (t : Line) (c : Corner) :
    place t (flexOp c) = place t c + (half, 0) ∨ place t c = place t (flexOp c) + (half, 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := place_values t
  cases c
  · left
    rw [show flexOp .equilibriumPrimal = .goldenPrimal from rfl, h2, h1]
    exact Prod.ext half_add_half.symm (add_zero t).symm
  · right
    rw [show flexOp .goldenPrimal = .equilibriumPrimal from rfl, h2, h1]
    exact Prod.ext half_add_half.symm (add_zero t).symm
  · left
    rw [show flexOp .goldenDual = .equilibriumDual from rfl, h4, h3]
    exact Prod.ext (zero_add half).symm (add_zero _).symm
  · right
    rw [show flexOp .equilibriumDual = .goldenDual from rfl, h4, h3]
    exact Prod.ext (zero_add half).symm (add_zero _).symm

/-- **F — THE TRAVERSAL.** From the cuboctahedron: advance one leg, switch legs, advance one leg,
switch legs — and the cycle is back where it began. -/
theorem the_traversal (t : Line) :
    place t (flexOp .equilibriumPrimal) = place t .equilibriumPrimal + (half, 0) ∧
    place t (dualOp (flexOp .equilibriumPrimal)) =
      legSwitch (place t (flexOp .equilibriumPrimal)) ∧
    place t (flexOp (dualOp (flexOp .equilibriumPrimal))) =
      place t (dualOp (flexOp .equilibriumPrimal)) + (half, 0) ∧
    place t (dualOp (flexOp (dualOp (flexOp .equilibriumPrimal)))) =
      legSwitch (place t (flexOp (dualOp (flexOp .equilibriumPrimal)))) ∧
    dualOp (flexOp (dualOp (flexOp Corner.equilibriumPrimal))) = .equilibriumPrimal := by
  refine ⟨?_, place_dualOp t _, ?_, place_dualOp t _, rfl⟩
  · rcases place_flexOp t .equilibriumPrimal with h | h
    · exact h
    · obtain ⟨h1, h2, -, -⟩ := place_values t
      rw [show flexOp .equilibriumPrimal = .goldenPrimal from rfl, h2, h1]
      exact Prod.ext half_add_half.symm (add_zero t).symm
  · obtain ⟨-, -, h3, h4⟩ := place_values t
    rw [show flexOp (dualOp (flexOp Corner.equilibriumPrimal)) = .equilibriumDual from rfl,
      show dualOp (flexOp Corner.equilibriumPrimal) = .goldenDual from rfl, h4, h3]
    exact Prod.ext (zero_add half).symm (add_zero _).symm

/-- **F — THE PLACEMENT IS FORCED.** A placement of the corners in which the dual is the leg switch,
the flex out of the cuboctahedron advances one leg, and Nothing's content is fixed by the leg switch,
is `place` at the cuboctahedron's height. -/
theorem the_placement_is_forced (P : Corner → Plane)
    (hd : ∀ c, P (dualOp c) = legSwitch (P c))
    (hf : P .goldenPrimal = P .equilibriumPrimal + (half, 0))
    (hN : contentSwitch (content (P .equilibriumPrimal)) = content (P .equilibriumPrimal)) :
    P = place (P .equilibriumPrimal).2 := by
  set t := (P .equilibriumPrimal).2
  have h0 : P .equilibriumPrimal = (half, t) :=
    Prod.ext ((content_fixed_iff _).mp hN) rfl
  have hg : P .goldenPrimal = (one, t) := by
    rw [hf, h0]; exact Prod.ext half_add_half (add_zero t)
  obtain ⟨p1, p2, p3, p4⟩ := place_values t
  funext c
  cases c
  · rw [h0, p1]
  · rw [hg, p2]
  · show P (dualOp .goldenPrimal) = place t .goldenDual
    rw [hd, hg, p3]
    exact Prod.ext (sub_self one) rfl
  · show P (dualOp .equilibriumPrimal) = place t .equilibriumDual
    rw [hd, h0, p4]
    exact Prod.ext one_sub_half rfl

/-! ## §3 — the poles, as contents -/

/-- **F — NOTHING IS ONE CONTENT.** Its two presentations present one content, which is on the weld
and fixed by the leg switch. -/
theorem nothing_is_one_content (t : Line) :
    content (place t .equilibriumPrimal) = content (place t .equilibriumDual) ∧
    depth (content (place t .equilibriumPrimal)) = half ∧
    contentSwitch (content (place t .equilibriumPrimal)) = content (place t .equilibriumPrimal) := by
  obtain ⟨h1, -, -, h4⟩ := place_values t
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h4, content_eq_iff]; exact Or.inr rfl
  · rw [h1]; rfl
  · rw [content_fixed_iff, h1]

theorem one_ne_zero' : one ≠ 0 := ne_of_gt zero_lt_one'

/-- **F — THE SPECTRAL POLE IS TWO CONTENTS**, exchanged by the leg switch, at the depths of the arrow's
sink and source, and off the weld. -/
theorem the_spectral_pole_is_two_contents (t : Line) :
    contentSwitch (content (place t .goldenPrimal)) = content (place t .goldenDual) ∧
    content (place t .goldenPrimal) ≠ content (place t .goldenDual) ∧
    depth (content (place t .goldenPrimal)) =
      intPt (Fintype.card RET.Philosophy.PriorityFromInitiality.Sink.{0}) ∧
    depth (content (place t .goldenDual)) =
      intPt (Fintype.card RET.Philosophy.PriorityFromInitiality.Source.{0}) ∧
    depth (content (place t .goldenPrimal)) ≠ half ∧
    depth (content (place t .goldenDual)) ≠ half := by
  obtain ⟨-, h2, h3, -⟩ := place_values t
  rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.sink_degree,
    RET.Philosophy.MinimalityIsTheArrowsTwoEnds.source_degree, h2, h3]
  have hhalf1 : one ≠ half := fun h => by
    have := half_add_half; rw [← h] at this
    exact one_ne_zero' (self_add_eq_zero' this)
  refine ⟨?_, ?_, rfl, rfl, hhalf1, fun h => half_ne_zero h.symm⟩
  · rw [ResonancesAreWhereTheLegPresentationsCoincide.contentSwitch_content]
    exact congrArg content (Prod.ext (sub_self one) rfl)
  · intro h
    have := congrArg depth h
    exact one_ne_zero' this
where
  self_add_eq_zero' {x : Line} (h : x + x = x) : x = 0 := by
    have : x + x = x + 0 := by rw [add_zero]; exact h
    exact add_left_cancel this

/-- **F — the four placed corners are distinct exactly when the height is not zero.** -/
theorem place_injective_iff (t : Line) : Function.Injective (place t) ↔ t ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := place_values t
  have hne1 : one ≠ half := fun h => by
    have := half_add_half; rw [← h] at this
    exact one_ne_zero' (by
      have h' : one + one = one + 0 := by rw [add_zero]; exact this
      exact add_left_cancel h')
  have hne0 : (0 : Line) ≠ half := fun h => half_ne_zero h.symm
  constructor
  · intro hinj ht
    have : place t .equilibriumPrimal = place t .equilibriumDual := by
      rw [h1, h4, ht, neg_zero]
    exact absurd (hinj this) (by decide)
  · intro ht a b hab
    have hnt : t ≠ -t := fun h => ht
      (RET.Convergence.TheEndsExchangeIsForcedOnTheLine.self_add_eq_zero
        (by nth_rewrite 2 [h]; exact add_neg_cancel t))
    cases a <;> cases b <;> first
      | rfl
      | (exfalso
         simp only [h1, h2, h3, h4] at hab
         first
           | exact hne1 (congrArg Prod.fst hab).symm
           | exact hne1 (congrArg Prod.fst hab)
           | exact hne0 (congrArg Prod.fst hab).symm
           | exact hne0 (congrArg Prod.fst hab)
           | exact one_ne_zero' (congrArg Prod.fst hab)
           | exact one_ne_zero' (congrArg Prod.fst hab).symm
           | exact hnt (congrArg Prod.snd hab)
           | exact hnt (congrArg Prod.snd hab).symm)

/-! ## §4 — the chiral pair -/

open RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium
  (cornerParam jaddr jaddr_values the_involution_is_negation the_involution body mirror scale)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi)

/-- A corner's parameter **read on its leg**: the forward leg reads the parameter, the return leg its
inverse. -/
def legParam (c : Corner) : ℝ :=
  match cornerLeg c with
  | .forward => cornerParam c
  | .back => (cornerParam c)⁻¹

/-- **F — the leg-read parameters**: the spectral pole's return presentation is the chiral icosahedron
at `φ⁻¹`. -/
theorem legParam_values :
    legParam .equilibriumPrimal = 1 ∧ legParam .goldenPrimal = phi ∧
    legParam .goldenDual = phi⁻¹ ∧ legParam .equilibriumDual = 1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  show (1 : ℝ)⁻¹ = 1; exact inv_one

/-- **F — THE DUAL IS THE FAMILY'S MIRROR on the leg-read parameter.** -/
theorem legParam_dualOp (c : Corner) : legParam (dualOp c) = (legParam c)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := legParam_values
  cases c
  · rw [show dualOp .equilibriumPrimal = .equilibriumDual from rfl, h4, h1, inv_one]
  · rw [show dualOp .goldenPrimal = .goldenDual from rfl, h3, h2]
  · rw [show dualOp .goldenDual = .goldenPrimal from rfl, h2, h3, inv_inv]
  · rw [show dualOp .equilibriumDual = .equilibriumPrimal from rfl, h1, h4, inv_one]

theorem legParam_ne_zero (c : Corner) : legParam c ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := legParam_values
  have hphi : (0 : ℝ) < phi := RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium.phi_pos
  cases c
  · rw [h1]; norm_num
  · rw [h2]; exact hphi.ne'
  · rw [h3]; exact inv_ne_zero hphi.ne'
  · rw [h4]; norm_num

/-- **F — the mirror carries each corner's body onto its switched corner's body.** -/
theorem the_dual_is_the_mirror_on_bodies (c : Corner) :
    (fun p => mirror (scale (legParam c)⁻¹ p)) '' body (legParam c) = body (legParam (dualOp c)) := by
  rw [legParam_dualOp]
  exact the_involution (legParam_ne_zero c)

/-- **F — the family's address, recentred on the half, is switched by the dual**: the depth read on
the family at the switched corner is the arrow's end-exchange of the depth at the corner. -/
theorem the_family_depth_is_switched (c : Corner) :
    1 / 2 + jaddr (legParam (dualOp c)) = 1 - (1 / 2 + jaddr (legParam c)) := by
  rw [legParam_dualOp, the_involution_is_negation]; ring

/-- **F — and its four values are the placement's depths, `½, 1, 0, ½`.** -/
theorem the_family_depths :
    1 / 2 + jaddr (legParam .equilibriumPrimal) = 1 / 2 ∧
    1 / 2 + jaddr (legParam .goldenPrimal) = 1 ∧
    1 / 2 + jaddr (legParam .goldenDual) = 0 ∧
    1 / 2 + jaddr (legParam .equilibriumDual) = 1 / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := legParam_values
  obtain ⟨j1, j2, j3⟩ := jaddr_values
  rw [h1, h2, h3, h4, j1, j2, j3]
  norm_num

/-! ## §5 — capstone -/

/-- **F (capstone) — the corners are the leg presentations.**

(i) Each corner is one pole as presented by one leg, bijectively; the dual swaps the leg by the leg
swap and keeps the pole; the flex keeps the leg and passes to the other pole; and the leg reading is
forced by these with the cycle beginning forward.
(ii) Placed in the plane, the dual is the leg switch and each flex is one leg of depth; the placement is
forced, up to the height, by the dual being the leg switch, the first flex advancing one leg, and
Nothing being fixed by the switch.
(iii) Nothing's two presentations are one content on the weld; the spectral pole's are two contents at
the arrow's two ends, exchanged by the switch; the corners are four points exactly when the height is
not zero.
(iv) On the jitterbug family read with the leg's sign, the dual is the mirror `t ↦ t⁻¹`, the spectral
pole's return presentation is the chiral icosahedron at `φ⁻¹`, and the recentred address is switched by
the arrow's end-exchange. -/
theorem the_corners_are_the_leg_presentations :
    Function.Bijective (fun c : Corner => (cornerPole c, cornerLeg c)) ∧
    (∀ c, cornerLeg (dualOp c) = legSwap (cornerLeg c) ∧ cornerPole (dualOp c) = cornerPole c) ∧
    (∀ c, cornerLeg (flexOp c) = cornerLeg c ∧ cornerPole (flexOp c) = otherPole (cornerPole c)) ∧
    (∀ f : Corner → Leg, (∀ c, f (dualOp c) = legSwap (f c)) → (∀ c, f (flexOp c) = f c) →
      f .equilibriumPrimal = .forward → f = cornerLeg) ∧
    (∀ t c, place t (dualOp c) = legSwitch (place t c)) ∧
    (∀ P : Corner → Plane, (∀ c, P (dualOp c) = legSwitch (P c)) →
      P .goldenPrimal = P .equilibriumPrimal + (half, 0) →
      contentSwitch (content (P .equilibriumPrimal)) = content (P .equilibriumPrimal) →
      P = place (P .equilibriumPrimal).2) ∧
    (∀ t, content (place t .equilibriumPrimal) = content (place t .equilibriumDual) ∧
      depth (content (place t .equilibriumPrimal)) = half) ∧
    (∀ t, contentSwitch (content (place t .goldenPrimal)) = content (place t .goldenDual) ∧
      content (place t .goldenPrimal) ≠ content (place t .goldenDual)) ∧
    (∀ t, Function.Injective (place t) ↔ t ≠ 0) ∧
    (∀ c, legParam (dualOp c) = (legParam c)⁻¹) ∧
    legParam .goldenDual = phi⁻¹ :=
  ⟨corners_are_pole_and_leg,
   fun c => ⟨cornerLeg_dualOp c, cornerPole_dualOp c⟩,
   fun c => ⟨cornerLeg_flexOp c, cornerPole_flexOp c⟩,
   cornerLeg_is_forced, place_dualOp, the_placement_is_forced,
   fun t => ⟨(nothing_is_one_content t).1, (nothing_is_one_content t).2.1⟩,
   fun t => ⟨(the_spectral_pole_is_two_contents t).1, (the_spectral_pole_is_two_contents t).2.1⟩,
   place_injective_iff, legParam_dualOp, legParam_values.2.2.1⟩

end

/-! ## Axiom footprint -/

#print axioms corners_are_pole_and_leg
#print axioms cornerLeg_is_forced
#print axioms place_dualOp
#print axioms place_flexOp
#print axioms the_traversal
#print axioms the_placement_is_forced
#print axioms nothing_is_one_content
#print axioms the_spectral_pole_is_two_contents
#print axioms place_injective_iff
#print axioms legParam_dualOp
#print axioms the_dual_is_the_mirror_on_bodies
#print axioms the_family_depth_is_switched
#print axioms the_corners_are_the_leg_presentations

end RET.Convergence.TheCornersAreTheLegPresentations
