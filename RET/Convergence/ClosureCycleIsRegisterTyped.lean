/-
Copyright (c) 2026 RET program. GPL-3.0.

# ClosureCycleIsRegisterTyped — the corner address on the jitterbug family: the dual keeps it and the
  flex moves it between its two values; the flex displaces the log-parameter by a half-systole; the
  equilibrium corners carry the ambient address; and every move of the cycle is a swap, never a
  collapse

## What the moves are

Each corner is one pole as presented by one leg: the dual is the leg switch, keeping the pole, and the
flex is a passage along one leg to the other pole (`TheCornersAreTheLegPresentations`, cited by name
since it imports this module; there the address is shown to be the pole's, `addr_is_the_pole`). Read on
`ℂ`, the dual is `s ↦ 1 − s` and each flex is one leg of depth
(`TheClosureCycleActsOnThePlane`). This module proves the address facts those readings use.

**(1) The dual keeps the address and the flex moves it** (`dualOp_preserves_addr`,
`flexOp_moves_addr`, `register_typing`).

**(2) On the two addresses `0` and `½` the flex acts as `a ↦ ½ − a`**
(`flexOp_is_reflection_about_the_quarter`). No corner has address `¼` (`no_corner_at_the_quarter`), so the
flex fixes no corner (`flexOp_fixedPointFree_derived`). `¼` is off the half-integers
(`quarter_is_off_the_presentation_lattice`).

**(3) The equilibrium corners ARE the ambient presentation.** `Equilibrium t` is *by definition* the
coincidence of the radial extent with the connective extent (`equilibrium_is_extent_indistinction`,
`rfl`) — the configuration at which the two registers' extents are not distinguished. That is the
ambient's defining property (GPN-strong: prior to every distinguishing structure), not an analogy to
it; and the substrate already lands it, since the equilibrium parameter is `scaleAddress 0`
(`equilibrium_at_ambient_weld`), whose reflection is the ambient presentation with self-dual value
`1` (`ambient_reflection`). Both `t = 1` corners sit at address `0` (`ambient_corners_at_address_zero`).

**(4) Every move of the cycle is a swap, never a collapse.** An involution that is also idempotent is
the identity (`involution_and_idempotent_is_identity`). The cycle's half-turns are involutions and
fix nothing, so none of them is idempotent (`no_half_turn_is_idempotent`) — they permute and do not
weld, which is `GCCSpectralCollapse`'s distinction proved of the corners. This is the corner-level
statement standing behind `ReturnFaceIsTheSymmetrization.corner_cycle_has_no_returnFace`, and it
settles what the fourth step *is*: the swap, not the GCC's collapse.

0-sorry, axioms `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Convergence.JitterbugHalfSystolePassage
import RET.Convergence.YangMillsGapAsSpacing
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ClosureCycleIsRegisterTyped

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress scaleAddress_injective systole_pos one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (scaleAddress_zero' scaleAddress_half ambient_reflection)
open RET.Convergence.JitterbugHalfSystolePassage
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq outC)

/-! ## §1 — the corner's scale address -/

/-- **The scale address of a corner.** The cycle's two legs sit at the two forced parameters:
`Equilibrium` at `scaleAddress 0 = 1`, `AllEdgesEqual` at `scaleAddress ½ = φ`
(`passage_endpoints`). Duality does not change the parameter, so both members of a leg share it. -/
noncomputable def addr : Corner → ℝ
  | .equilibriumPrimal => 0
  | .goldenPrimal => 1 / 2
  | .goldenDual => 1 / 2
  | .equilibriumDual => 0

/-- The corner's parameter itself, as a point on the one scale ruler. -/
noncomputable def param (c : Corner) : ℝ := scaleAddress (addr c)

/-- **F — the two values the parameter takes are the two forced ones.** -/
theorem param_values :
    param .equilibriumPrimal = 1 ∧ param .goldenPrimal = phi ∧
    param .goldenDual = phi ∧ param .equilibriumDual = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [param, addr] <;>
    first | exact scaleAddress_zero' | exact scaleAddress_half

/-- **F — a corner's address is one of exactly two values.** -/
theorem addr_mem (c : Corner) : addr c = 0 ∨ addr c = 1 / 2 := by
  cases c <;> simp [addr]

/-! ## §2 — the dual PRESERVES the address; the flex MOVES it -/

/-- **F — the dual preserves the address.** -/
theorem dualOp_preserves_addr (c : Corner) : addr (dualOp c) = addr c := by
  cases c <;> rfl

/-- **F — and therefore preserves the parameter.** -/
theorem dualOp_preserves_param (c : Corner) : param (dualOp c) = param c := by
  unfold param; rw [dualOp_preserves_addr]

/-- **F — on the two addresses the flex acts as `a ↦ ½ − a`.** -/
theorem flexOp_is_reflection_about_the_quarter (c : Corner) :
    addr (flexOp c) = 1 / 2 - addr c := by
  cases c <;> norm_num [addr, flexOp]

/-- **F — so the flex moves the address, always.** -/
theorem flexOp_moves_addr (c : Corner) : addr (flexOp c) ≠ addr c := by
  rw [flexOp_is_reflection_about_the_quarter]
  rcases addr_mem c with h | h <;> rw [h] <;> norm_num

/-- **F — and moves the parameter.** -/
theorem flexOp_moves_param (c : Corner) : param (flexOp c) ≠ param c := by
  unfold param
  intro h
  exact flexOp_moves_addr c (scaleAddress_injective h)

/-- **F — the flex moves the address and the dual keeps it.** -/
theorem register_typing (c : Corner) :
    addr (flexOp c) ≠ addr c ∧ addr (dualOp c) = addr c :=
  ⟨flexOp_moves_addr c, dualOp_preserves_addr c⟩

/-- **F (re-exported) — the return scales the depth about `½` by `φ²` and keeps the height.** -/
theorem scaled_versus_preserved (z : ℂ) :
    (outC z).re - 1 / 2 = φsq * (z.re - 1 / 2) ∧ (outC z).im = z.im :=
  ⟨RET.Convergence.YangMillsGapAsSpacing.closure_scales_radial z,
   RET.Convergence.YangMillsGapAsSpacing.closure_preserves_spectral z⟩

/-! ## §3 — the flex fixes no corner -/

/-- **F — the flex keeps a corner's address exactly when that address is `¼`.** -/
theorem flexOp_fixes_addr_iff_quarter (c : Corner) :
    addr (flexOp c) = addr c ↔ addr c = 1 / 4 := by
  rw [flexOp_is_reflection_about_the_quarter]
  constructor <;> intro h <;> linarith

/-- **F — no corner has address `¼`.** -/
theorem no_corner_at_the_quarter (c : Corner) : addr c ≠ 1 / 4 := by
  rcases addr_mem c with h | h <;> rw [h] <;> norm_num

/-- **F — hence the flex fixes no corner.** -/
theorem flexOp_fixedPointFree_derived (c : Corner) : flexOp c ≠ c := by
  intro h
  exact no_corner_at_the_quarter c ((flexOp_fixes_addr_iff_quarter c).mp (by rw [h]))

/-- **F (re-exported) — `¼` is not a half-integer.** -/
theorem quarter_is_off_the_presentation_lattice : ¬ ∃ n : ℤ, (1 / 4 : ℝ) = (n : ℝ) / 2 :=
  RET.Convergence.MutualForcingNoSelfMediation.quarter_off_presentation_lattice

/-! ## §4 — the flex's magnitude is the half-systole -/

/-- **F — the log-parameter of a corner is the systole times its address.** -/
theorem log_param (c : Corner) : Real.log (param c) = systole * addr c := by
  unfold param scaleAddress
  exact Real.log_exp _

/-- **F — the flex displaces the log-parameter by exactly a half-systole, in one direction or the
other**, at every corner. -/
theorem flex_displacement_is_half_systole (c : Corner) :
    Real.log (param (flexOp c)) - Real.log (param c) = systole / 2 ∨
    Real.log (param (flexOp c)) - Real.log (param c) = -(systole / 2) := by
  rw [log_param, log_param, flexOp_is_reflection_about_the_quarter]
  rcases addr_mem c with h | h <;> rw [h]
  · left; ring
  · right; ring

/-! ## §5 — the equilibrium corners ARE the ambient presentation -/

/-- The **radial extent** of the family: the circumradius². -/
noncomputable def radialExtent (t : ℝ) : ℝ := n2 0 1 t

/-- The **connective extent**: the cross distance², the distance between adjacent rectangles. -/
noncomputable def connectiveExtent (t : ℝ) : ℝ := d2 0 1 t t 0 1

/-- **F — the equilibrium IS the indistinction of the two extents.** Not a reading of it: this is
`Equilibrium`'s definition, restated in the register vocabulary. The configuration at which the
radial extent and the connective extent coincide is the one at which no measurement of the
configuration distinguishes them. -/
theorem equilibrium_is_extent_indistinction (t : ℝ) :
    Equilibrium t ↔ radialExtent t = connectiveExtent t := Iff.rfl

/-- **F — and it holds exactly at the ambient address.** `scaleAddress 0 = 1` is the ambient
presentation, whose reflection is self-dual with value `1` (`ambient_reflection`). -/
theorem equilibrium_iff_ambient_address (t : ℝ) : Equilibrium t ↔ t = scaleAddress 0 :=
  passage_endpoints.1 t

/-- **F — both equilibrium corners sit at the ambient address.** The primal one and its dual — the
cycle's two `t = 1` corners — carry address `0`, so the ambient presentation is a property of the
leg, not of one body. -/
theorem ambient_corners_at_address_zero :
    addr .equilibriumPrimal = 0 ∧ addr .equilibriumDual = 0 ∧
    param .equilibriumPrimal = 1 ∧ param .equilibriumDual = 1 :=
  ⟨rfl, rfl, param_values.1, param_values.2.2.2⟩

/-- **F — the ambient reflection at that address, re-exported.** Self-dual value `1`: pre-generative,
no `φ` anywhere in this corner. -/
theorem ambient_presentation (s : ℝ) : scaleAddress s * scaleAddress (-s) = 1 :=
  ambient_reflection s

/-- **F (assembled) — the equilibrium corners are the ambient presentation.** The equilibrium is the
coincidence of the radial and connective extents; it holds exactly at `scaleAddress 0`; both corners
at that parameter carry address `0`; and the reflection about `0` is the ambient one, self-dual with
value `1`. -/
theorem equilibrium_corners_are_the_ambient :
    (∀ t : ℝ, Equilibrium t ↔ radialExtent t = connectiveExtent t) ∧
    (∀ t : ℝ, Equilibrium t ↔ t = scaleAddress 0) ∧
    (addr .equilibriumPrimal = 0 ∧ addr .equilibriumDual = 0) ∧
    (∀ s : ℝ, scaleAddress s * scaleAddress (-s) = 1) :=
  ⟨equilibrium_is_extent_indistinction, equilibrium_iff_ambient_address,
   ⟨rfl, rfl⟩, ambient_reflection⟩

/-! ## §6 — every move of the cycle is a SWAP, never a collapse -/

/-- **F — an involution that is also idempotent is the identity.** The general separation behind
*"a swap only permutes; it does not weld"* (`GCCSpectralCollapse`). -/
theorem involution_and_idempotent_is_identity {X : Type*} {σ : X → X}
    (hinv : ∀ x, σ (σ x) = x) (hidem : ∀ x, σ (σ x) = σ x) (x : X) : σ x = x :=
  (hidem x).symm.trans (hinv x)

/-- **F — so no half-turn of the cycle is idempotent.** Each is an involution and each fixes
nothing, so idempotence would make it the identity, which fixes everything. The cycle's moves
permute; none of them welds. -/
theorem no_half_turn_is_idempotent :
    (¬ ∀ c : Corner, flexOp (flexOp c) = flexOp c) ∧
    (¬ ∀ c : Corner, dualOp (dualOp c) = dualOp c) ∧
    (¬ ∀ c : Corner, twistOp (twistOp c) = twistOp c) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · exact (ops_fixed_point_free Corner.equilibriumPrimal).1
      (involution_and_idempotent_is_identity (fun c => (ops_involutive c).1) h _)
  · exact (ops_fixed_point_free Corner.equilibriumPrimal).2.1
      (involution_and_idempotent_is_identity (fun c => (ops_involutive c).2) h _)
  · exact (ops_fixed_point_free Corner.equilibriumPrimal).2.2
      (involution_and_idempotent_is_identity twist_involutive h _)

/-- **F — what the fourth step IS.** The closing dual is the swap that returns the cycle to its
start — an involution (`ops_involutive`), not an idempotent (`no_half_turn_is_idempotent`). So it
carries the prior back to the posterior without identifying them, which is why the cycle hosts no
return face (`ReturnFaceIsTheSymmetrization.corner_cycle_has_no_returnFace`) and why its weld lies
outside it. -/
theorem the_closing_step_is_a_swap_not_a_collapse :
    (∀ c : Corner, dualOp (dualOp c) = c) ∧
    (¬ ∀ c : Corner, dualOp (dualOp c) = dualOp c) ∧
    dualOp .equilibriumDual = .equilibriumPrimal :=
  ⟨fun c => (ops_involutive c).2, no_half_turn_is_idempotent.2.1, rfl⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the corner address, the ambient corners, and the swaps.**

(i) The dual keeps the address and the flex moves it.
(ii) On the two addresses the flex acts as `a ↦ ½ − a`; no corner has address `¼`, so the flex fixes no
corner.
(iii) Its displacement is exactly a half-systole, at every corner and on either leg.
(iv) The equilibrium is the coincidence of the radial and connective extents, holds exactly at
`scaleAddress 0`, and both corners there carry the ambient address, whose reflection is self-dual
with value `1`.
(v) No half-turn is idempotent: every move of the cycle permutes and none welds. -/
theorem closure_cycle_is_register_typed :
    (∀ c : Corner, addr (dualOp c) = addr c) ∧
    (∀ c : Corner, addr (flexOp c) = 1 / 2 - addr c) ∧
    (∀ c : Corner, addr (flexOp c) ≠ addr c) ∧
    (∀ c : Corner, addr c ≠ 1 / 4) ∧
    (∀ c : Corner, flexOp c ≠ c) ∧
    (∀ t : ℝ, Equilibrium t ↔ radialExtent t = connectiveExtent t) ∧
    (∀ t : ℝ, Equilibrium t ↔ t = scaleAddress 0) ∧
    (¬ ∀ c : Corner, dualOp (dualOp c) = dualOp c) :=
  ⟨dualOp_preserves_addr, flexOp_is_reflection_about_the_quarter, flexOp_moves_addr,
   no_corner_at_the_quarter, flexOp_fixedPointFree_derived,
   equilibrium_is_extent_indistinction, equilibrium_iff_ambient_address,
   no_half_turn_is_idempotent.2.1⟩

/-! ## Axiom footprint -/

#print axioms param_values
#print axioms addr_mem
#print axioms dualOp_preserves_addr
#print axioms dualOp_preserves_param
#print axioms flexOp_is_reflection_about_the_quarter
#print axioms flexOp_moves_addr
#print axioms flexOp_moves_param
#print axioms register_typing
#print axioms scaled_versus_preserved
#print axioms flexOp_fixes_addr_iff_quarter
#print axioms no_corner_at_the_quarter
#print axioms flexOp_fixedPointFree_derived
#print axioms log_param
#print axioms flex_displacement_is_half_systole
#print axioms equilibrium_is_extent_indistinction
#print axioms equilibrium_iff_ambient_address
#print axioms ambient_corners_at_address_zero
#print axioms equilibrium_corners_are_the_ambient
#print axioms involution_and_idempotent_is_identity
#print axioms no_half_turn_is_idempotent
#print axioms the_closing_step_is_a_swap_not_a_collapse
#print axioms closure_cycle_is_register_typed

end RET.Convergence.ClosureCycleIsRegisterTyped
