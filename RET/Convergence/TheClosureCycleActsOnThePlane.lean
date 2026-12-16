/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheClosureCycleActsOnThePlane — the closure cycle read on `ℂ`: each corner is a pole presented by a
  leg; the dual is the leg switch `s ↦ 1 − s`, which reverses the arrow's end on the depth and its
  direction on the height; each flex is one leg of depth; conjugation exchanges a content's two leg
  presentations; and the contents the leg switch fixes are exactly the line `Re = ½`, the
  self-relating ones

## §1 — the corners on `ℂ`

A corner's **leg sign** is `+1` on the forward leg and `−1` on the return leg, read from
`TheCornersAreTheLegPresentations.cornerLeg` (`legSignR`). The corner at height `t` sits at depth
`½ + ε · addr c` and height `ε · t` (`E`), where `addr` is the corner's address on the jitterbug family;
the depths are `½, 1, 0, ½` (`E_values`) and are the family's address of the leg-read parameter,
recentred on the half (`depth_is_the_family_address`).

## §2 — the dual is the leg switch

`planeLegSwitch s = 1 − s` carries the embedded corners as the dual does (`dual_equivariant`). It is
forced: a map that reverses every advance of the plane and carries the cuboctahedron's presentation to
the rhombic dodecahedron's is `1 − s` (`the_leg_switch_is_forced`). It is end reversal after direction
reversal (`the_leg_switch_is_end_after_direction`).

## §3 — each flex is one leg of depth

The flex moves a corner's depth by exactly a half and keeps its height (`flex_is_one_leg`), and the
cycle's traversal closes (`full_cycle_closes`, re-exported).

## §4 — contents, and the line

Conjugation, `s ↦ s̄`, is direction reversal alone: it exchanges a content's two leg presentations. A
point and its conjugate **present one content** (`SamePresented`).

  > **`switch_fixes_the_content_iff`** — the leg switch carries `s` to a presentation of the content of
  > `s` exactly when `Re s = ½`.

That line is the self-relation's (`switch_fixes_the_content_iff_selfRelates`). Nothing's two
presentations, at height `t`, are conjugate points on the line (`nothing_is_one_content`); the spectral
pole's are at depths `1` and `0`, and the leg switch exchanges them (`the_spectral_pole_is_exchanged`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheCornersAreTheLegPresentations
import RET.Convergence.ClosureCycleIsRegisterTyped
import RET.Convergence.RETRiemannClosureNative
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheClosureCycleActsOnThePlane

open Complex
open RET.Convergence.JitterbugHalfSystolePassage (Corner flexOp dualOp full_cycle_closes)
open RET.Convergence.ClosureCycleIsRegisterTyped (addr)
open RET.Convergence.TheCornersAreTheLegPresentations
  (cornerLeg cornerLeg_dualOp legParam the_family_depths)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.RETRiemannClosureNative (SelfRelates selfRelates_iff_onWeld)

/-! ## §1 — the corners on `ℂ` -/

/-- A leg's **sign**: `+1` forward, `−1` return. -/
def legSignR : Leg → ℝ
  | .forward => 1
  | .back => -1

/-- The corner `c` **at height `t`**. -/
noncomputable def E (c : Corner) (t : ℝ) : ℂ :=
  ⟨1 / 2 + legSignR (cornerLeg c) * addr c, legSignR (cornerLeg c) * t⟩

/-- **F — the four corners on `ℂ`.** -/
theorem E_values (t : ℝ) :
    E .equilibriumPrimal t = ⟨1 / 2, t⟩ ∧ E .goldenPrimal t = ⟨1, t⟩ ∧
    E .goldenDual t = ⟨0, -t⟩ ∧ E .equilibriumDual t = ⟨1 / 2, -t⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Complex.ext <;>
    simp [E, legSignR, cornerLeg, addr] <;> norm_num

/-- **F — the depth is the family's address of the leg-read parameter, recentred on the half.** -/
theorem depth_is_the_family_address (c : Corner) (t : ℝ) :
    (E c t).re = 1 / 2 +
      RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium.jaddr (legParam c) := by
  obtain ⟨h1, h2, h3, h4⟩ := E_values t
  obtain ⟨j1, j2, j3, j4⟩ := the_family_depths
  cases c
  · rw [h1, j1]
  · rw [h2, j2]
  · rw [h3, j3]
  · rw [h4, j4]

/-! ## §2 — the dual is the leg switch -/

/-- The **leg switch** on `ℂ`. -/
def planeLegSwitch (s : ℂ) : ℂ := 1 - s

/-- **F — the dual is the leg switch on the embedded corners.** -/
theorem dual_equivariant (c : Corner) (t : ℝ) : E (dualOp c) t = planeLegSwitch (E c t) := by
  obtain ⟨h1, h2, h3, h4⟩ := E_values t
  cases c
  · rw [show dualOp .equilibriumPrimal = .equilibriumDual from rfl, h4, h1]
    apply Complex.ext <;> simp [planeLegSwitch] <;> norm_num
  · rw [show dualOp .goldenPrimal = .goldenDual from rfl, h3, h2]
    apply Complex.ext <;> simp [planeLegSwitch]
  · rw [show dualOp .goldenDual = .goldenPrimal from rfl, h2, h3]
    apply Complex.ext <;> simp [planeLegSwitch]
  · rw [show dualOp .equilibriumDual = .equilibriumPrimal from rfl, h1, h4]
    apply Complex.ext <;> simp [planeLegSwitch] <;> norm_num

/-- **F — THE LEG SWITCH IS FORCED.** A map that reverses every advance of the plane and carries the
cuboctahedron's presentation at some height to the rhombic dodecahedron's is `1 − s`. -/
theorem the_leg_switch_is_forced (F : ℂ → ℂ) (hrev : ∀ s w, F (s + w) = F s - w) (t : ℝ)
    (hc : F (E .equilibriumPrimal t) = E .equilibriumDual t) : F = planeLegSwitch := by
  obtain ⟨h1, -, -, h4⟩ := E_values t
  rw [h1, h4] at hc
  have h0 : F 0 = 1 := by
    have := hrev 0 ⟨1 / 2, t⟩
    rw [zero_add, hc] at this
    have e : F 0 = (⟨1 / 2, -t⟩ : ℂ) + ⟨1 / 2, t⟩ := by rw [this]; ring
    rw [e]; apply Complex.ext <;> simp <;> norm_num
  funext s
  have := hrev 0 s
  rw [zero_add, h0] at this
  exact this

/-- **F — the leg switch is end reversal after direction reversal.** -/
theorem the_leg_switch_is_end_after_direction (s : ℂ) :
    planeLegSwitch s = 1 - (starRingEnd ℂ) ((starRingEnd ℂ) s) ∧
    (planeLegSwitch s).re = 1 - s.re ∧ (planeLegSwitch s).im = -s.im := by
  refine ⟨by simp [planeLegSwitch], by simp [planeLegSwitch], by simp [planeLegSwitch]⟩

/-! ## §3 — each flex is one leg of depth -/

/-- **F — each flex moves the depth by exactly a half and keeps the height.** -/
theorem flex_is_one_leg (c : Corner) (t : ℝ) :
    ((E (flexOp c) t).re - (E c t).re = 1 / 2 ∨ (E (flexOp c) t).re - (E c t).re = -(1 / 2)) ∧
    (E (flexOp c) t).im = (E c t).im := by
  obtain ⟨h1, h2, h3, h4⟩ := E_values t
  cases c
  · rw [show flexOp .equilibriumPrimal = .goldenPrimal from rfl, h2, h1]
    exact ⟨Or.inl (by norm_num), rfl⟩
  · rw [show flexOp .goldenPrimal = .equilibriumPrimal from rfl, h1, h2]
    exact ⟨Or.inr (by norm_num), rfl⟩
  · rw [show flexOp .goldenDual = .equilibriumDual from rfl, h4, h3]
    exact ⟨Or.inl (by norm_num), rfl⟩
  · rw [show flexOp .equilibriumDual = .goldenDual from rfl, h3, h4]
    exact ⟨Or.inr (by norm_num), rfl⟩

/-! ## §4 — contents, and the line -/

/-- A point and its conjugate **present one content**. -/
def SamePresented (s u : ℂ) : Prop := u = s ∨ u = (starRingEnd ℂ) s

/-- **F — THE LEG SWITCH FIXES A CONTENT EXACTLY ON `Re = ½`.** -/
theorem switch_fixes_the_content_iff (s : ℂ) :
    SamePresented s (planeLegSwitch s) ↔ s.re = 1 / 2 := by
  unfold SamePresented planeLegSwitch
  constructor
  · rintro (h | h)
    · have := congrArg Complex.re h; simp at this; linarith
    · have := congrArg Complex.re h; simp at this; linarith
  · intro h
    right
    apply Complex.ext <;> simp <;> linarith

/-- **F — that line is the self-relation's.** -/
theorem switch_fixes_the_content_iff_selfRelates (s : ℂ) :
    SamePresented s (planeLegSwitch s) ↔ SelfRelates s :=
  (switch_fixes_the_content_iff s).trans (selfRelates_iff_onWeld s).symm

/-- **F — Nothing's two presentations are conjugate points on the line.** -/
theorem nothing_is_one_content (t : ℝ) :
    SamePresented (E .equilibriumPrimal t) (E .equilibriumDual t) ∧
    (E .equilibriumPrimal t).re = 1 / 2 := by
  obtain ⟨h1, -, -, h4⟩ := E_values t
  rw [h1, h4]
  refine ⟨Or.inr ?_, rfl⟩
  apply Complex.ext <;> simp

/-- **F — the spectral pole's two presentations are at depths `1` and `0`, exchanged by the switch.** -/
theorem the_spectral_pole_is_exchanged (t : ℝ) :
    (E .goldenPrimal t).re = 1 ∧ (E .goldenDual t).re = 0 ∧
    planeLegSwitch (E .goldenPrimal t) = E .goldenDual t := by
  obtain ⟨-, h2, h3, -⟩ := E_values t
  refine ⟨by rw [h2], by rw [h3], ?_⟩
  rw [← dual_equivariant]; rfl

/-! ## §5 — capstone -/

/-- **F (capstone) — the closure cycle acts on the plane as legs.**

(i) The corners sit at depths `½, 1, 0, ½` — the family's address of the leg-read parameter, recentred —
with heights signed by their leg.
(ii) The dual is the leg switch `s ↦ 1 − s`, forced by reversing every advance and carrying Nothing's
forward presentation to its return one; it is end reversal after direction reversal.
(iii) Each flex is one leg of depth and keeps the height; the traversal closes.
(iv) Conjugation exchanges a content's two leg presentations; the leg switch fixes a content exactly on
`Re = ½`, which is the self-relation; Nothing's presentations are one content there, and the spectral
pole's are exchanged at depths `1` and `0`. -/
theorem the_closure_cycle_acts_on_the_plane :
    (∀ c t, (E c t).re = 1 / 2 +
      RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium.jaddr (legParam c)) ∧
    (∀ c t, E (dualOp c) t = planeLegSwitch (E c t)) ∧
    (∀ F : ℂ → ℂ, (∀ s w, F (s + w) = F s - w) → ∀ t : ℝ,
      F (E .equilibriumPrimal t) = E .equilibriumDual t → F = planeLegSwitch) ∧
    (∀ c t, (E (flexOp c) t).im = (E c t).im) ∧
    (∀ c : Corner, dualOp (flexOp (dualOp (flexOp c))) = c) ∧
    (∀ s : ℂ, SamePresented s (planeLegSwitch s) ↔ s.re = 1 / 2) ∧
    (∀ s : ℂ, SamePresented s (planeLegSwitch s) ↔ SelfRelates s) ∧
    (∀ t : ℝ, SamePresented (E .equilibriumPrimal t) (E .equilibriumDual t)) :=
  ⟨depth_is_the_family_address, dual_equivariant, the_leg_switch_is_forced,
   fun c t => (flex_is_one_leg c t).2, full_cycle_closes, switch_fixes_the_content_iff,
   switch_fixes_the_content_iff_selfRelates, fun t => (nothing_is_one_content t).1⟩

/-! ## Axiom footprint -/

#print axioms E_values
#print axioms depth_is_the_family_address
#print axioms dual_equivariant
#print axioms the_leg_switch_is_forced
#print axioms flex_is_one_leg
#print axioms switch_fixes_the_content_iff
#print axioms switch_fixes_the_content_iff_selfRelates
#print axioms nothing_is_one_content
#print axioms the_spectral_pole_is_exchanged
#print axioms the_closure_cycle_acts_on_the_plane

end RET.Convergence.TheClosureCycleActsOnThePlane
