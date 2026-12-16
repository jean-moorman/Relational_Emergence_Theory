/-
Copyright (c) 2026 RET program. GPL-3.0.

# SigmaTLegsOnTheWeldLine — the granular ambient coupling's legs constructed: the ambient's register
  is the weld line, the section is the faithful transmission, the retraction is the collapse, and
  their round trip is the unique welding object

`TrinaryRegistersAndTheCrossViewLegs` builds the cross-view pair on the scope theorems, but that pair
is not linear (`Int.fract` is not additive), so the welding content of `ReturnIsTheUniqueWeld` does
not reach it. The granular ambient coupling has both legs already shipped with names, and it *is*
linear once measured from the weld — so it is the pair on which the two halves meet.

**The ambient's register is the weld line, and the substrate fixes it from several directions.**
`GCCSpectralCollapse` welds the radial and conserves the isometric (`gccCollapse s = ⟨½, s.im⟩`);
`GranularAmbientViewAsPointing` makes the anchor `⟨½,0⟩` the radial *origin*, so the radial is
displacement *from* the ambient and belongs to the view; `SpinLadderTerminatesAtTwo` gives the
ambient a two-element role-set with the source↔sink reflection fixed exactly at the weld; and the
ambient's own phase is contentful — every winding is attained on its register
(`ambientRegister_is_not_a_point`, §2). Recentred on the weld the register is the pure-isometric axis, and it is exactly the **range of
the welding object** (`ambientRegister_is_the_welds_fixed_locus`) — which is `ReturnClosureLaw`'s
"what returns is what is closed", read as the definition of the carrier rather than as a property of
it.

**It is not a carrier chosen between a discrete and a continuous one.** Asking whether the ambient
end is `ℤ` or `ℝ` puts the discrete/continuous distinction *prior* to the ambient, which Move 4 and
GPN-strong forbid. `CouplingLegsAndAmbientFaces.face_is_orientation` settles it the other way: the
discrete and spectral faces are the ambient's own orientation character, so that distinction is
**carried by** the register — the ℤ/2 alongside the winding — and is not a fork about which carrier
to use. The register below carries the winding; the face-label is the character on it.

**The two legs, both shipped, and what they are.**

  * the **section** — `GranularAmbientViewAsPointing.transmit`, `transmit s = s`, injective,
    conserving both coordinates. Here it is the inclusion of the ambient register into the view's
    (`section_is_the_inclusion`), and it identifies nothing.
  * the **retraction** — `gccCollapse`, which overwrites the radial and conserves the winding. Here
    it is the corestriction of the welding object (`retraction_is_the_collapse`).

They meet the two laws, at different vertices: `section_then_retraction_is_the_identity` at the
ambient, and `retraction_then_section_is_the_collapse` at the view. The first says the coupling loses
nothing across one out-and-back at the ambient; the second says what returns to the view is the
collapse — the radial welded away, the winding conserved. The pair is **not** an isomorphism
(`sigmaT_is_non_degenerate`), so those two statements are genuinely different.

**And the involution it determines is the reflection itself.** `reflect_sigmaTLegs_eq_feRefl`:
`2·(ret ∘ fwd) − id = feRefl`. So `weld_unique` applies on the nose, and the round trip is *the*
welding object of the reflection rather than *a* projection that happens to be idempotent
(`sigmaT_roundTrip_is_the_unique_weld`).

## Scope

0-sorry, no `native_decide`. Derived: the register as the welding object's range and its
characterisation as the pure-isometric axis; the legs as corestriction and inclusion; the two laws;
non-degeneracy; the identification of the determined involution with the reflection; and the
uniqueness. Cited: `transmit_faithful` / `collapse_overwrites_radial` / `anchor_radial_zero`
(`GranularAmbientViewAsPointing`), `gccCollapse` (`GCCSpectralCollapse`), `mem_range_iff_fixed`
(`ReturnClosureLaw`), and the weld machinery (`ReturnIsTheUniqueWeld`,
`CrossViewLegsAreASectionRetraction`). No domain term occurs in any statement; the reading of the two
legs as the two faces of `σ_D` is prose in the neuroscience record, not here.
-/

import RET.Convergence.CrossViewLegsAreASectionRetraction
import RET.Convergence.GranularAmbientViewAsPointing
import RET.Convergence.ReturnClosureLaw
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.SigmaTLegsOnTheWeldLine

open Complex
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GranularAmbientViewAsPointing
  (transmit transmit_faithful transmit_injective radialDisp anchor anchor_radial_zero
   collapse_overwrites_radial)
open RET.Convergence.ReturnIsTheUniqueWeld
  (weld weld_apply weld_idempotent feRefl feRefl_apply feRefl_involutive feRefl_fixed_iff
   weld_feRefl_re weld_feRefl_im gccCollapse_eq_recentred_weld)
open RET.Convergence.CrossViewLegsAreASectionRetraction
  (Legs legsOfIdempotent roundTrip roundTrip_apply roundTrip_legsOfIdempotent reflect reflect_apply
   roundTrip_is_the_unique_weld roundTrip_eq_id_iff_fwd_injective)

/-! ## §1 — the welding object of the recentred reflection, as a linear map -/

/-- The welding object is idempotent as a map equation, which is the form `mem_range_iff_fixed`
takes. -/
theorem weldFeRefl_comp : (weld feRefl) ∘ₗ (weld feRefl) = weld feRefl := by
  ext u
  simpa using weld_idempotent (by norm_num : (2 : ℝ) ≠ 0) feRefl_involutive u

/-- **The welding object fixes exactly the pure-isometric axis.** Recentred on the weld, "radial
welded, isometric conserved" is the statement that the radial coordinate vanishes. -/
theorem weldFeRefl_fixed_iff (u : ℂ) : weld feRefl u = u ↔ u.re = 0 := by
  rw [Complex.ext_iff, weld_feRefl_re, weld_feRefl_im]
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, rfl⟩⟩

/-! ## §2 — the ambient's register -/

/-- **The ambient's register**: the range of the welding object — recentred on the weld, the
pure-isometric axis. By `ReturnClosureLaw.mem_range_iff_fixed` this is also the weld's fixed locus,
so the carrier is "what returns", not a set with a property. -/
noncomputable def ambientRegister : Submodule ℝ ℂ := LinearMap.range (weld feRefl)

/-- The register as a type. -/
abbrev AmbientRegister : Type := ↥ambientRegister

/-- **What returns is what is closed** — the register is the welding object's fixed locus. -/
theorem ambientRegister_is_the_welds_fixed_locus (u : ℂ) :
    u ∈ ambientRegister ↔ weld feRefl u = u :=
  RET.Convergence.ReturnClosureLaw.mem_range_iff_fixed weldFeRefl_comp u

/-- **The register is the pure-isometric axis.** -/
theorem mem_ambientRegister_iff (u : ℂ) : u ∈ ambientRegister ↔ u.re = 0 :=
  (ambientRegister_is_the_welds_fixed_locus u).trans (weldFeRefl_fixed_iff u)

theorem ambientRegister_re_zero (a : AmbientRegister) : (a : ℂ).re = 0 :=
  (mem_ambientRegister_iff _).mp a.2

/-- **The register carries no radial magnitude.** Uncentred, every element sits at the anchor's
radial value, so `radialDisp` vanishes on the whole register — the anchor's property
(`anchor_radial_zero`) holding of the carrier and not only of its origin. -/
theorem ambientRegister_carries_no_radial (a : AmbientRegister) :
    radialDisp ((a : ℂ) + 1 / 2) = 0 := by
  have h : ((a : ℂ) + 1 / 2).re = 0 + 1 / 2 := by
    simp [ambientRegister_re_zero a]
  simp only [radialDisp, h]
  norm_num

/-- **And its isometric coordinate is contentful** — every winding is attained, so the register is
not a point. -/
theorem ambientRegister_is_not_a_point (y : ℝ) : ∃ a : AmbientRegister, (a : ℂ).im = y := by
  refine ⟨⟨⟨0, y⟩, ⟨⟨0, y⟩, ?_⟩⟩, rfl⟩
  exact (weldFeRefl_fixed_iff _).mpr rfl

/-- **The prior/posterior exchange acts trivially on the register.** The role reflection fixes it
pointwise, which is what "the GCC welds prior to posterior" says of the carrier. -/
theorem role_exchange_is_trivial_on_the_register (a : AmbientRegister) :
    feRefl (a : ℂ) = (a : ℂ) :=
  (feRefl_fixed_iff _).mpr (ambientRegister_re_zero a)

/-! ## §3 — the legs -/

/-- **The granular coupling's two legs**, on the view's register and the ambient's. The retraction is
the welding object corestricted to its range; the section is the inclusion. -/
noncomputable def sigmaTLegs : Legs ℝ ℂ AmbientRegister :=
  legsOfIdempotent (weld feRefl) (fun u => weld_idempotent (by norm_num) feRefl_involutive u)

/-- **The section is the inclusion — it identifies nothing.** This is `transmit_faithful`'s content
at the register: what crosses inward crosses undistorted. -/
theorem section_is_the_inclusion (a : AmbientRegister) : (sigmaTLegs.ret a : ℂ) = (a : ℂ) := rfl

/-- **The section is faithful**, as the shipped channel states it. -/
theorem section_is_faithful (a : AmbientRegister) :
    transmit (sigmaTLegs.ret a : ℂ) = (a : ℂ) := transmit_faithful _

/-- **The round trip is the welding object.** -/
theorem sigmaT_roundTrip (u : ℂ) : roundTrip sigmaTLegs u = weld feRefl u :=
  roundTrip_legsOfIdempotent _ _ u

/-- **The retraction is the collapse.** Uncentred, the round trip through the ambient's register is
exactly `gccCollapse` — the radial welded, the winding conserved. -/
theorem retraction_is_the_collapse (s : ℂ) :
    roundTrip sigmaTLegs (s - 1 / 2) + 1 / 2 = gccCollapse s := by
  rw [sigmaT_roundTrip, gccCollapse_eq_recentred_weld]
  ring

/-! ## §4 — the two laws, at their two vertices -/

/-- **At the ambient the coupling is the identity.** Out and back across the coupling returns the
ambient's content exactly: nothing is lost there. -/
theorem section_then_retraction_is_the_identity (a : AmbientRegister) :
    sigmaTLegs.fwd (sigmaTLegs.ret a) = a := sigmaTLegs.closes a

/-- **At the view it is the collapse.** Back and out returns the welded content — the radial
identified away, the winding conserved. So the loss is on the view's side, never the ambient's. -/
theorem retraction_then_section_is_the_collapse (s : ℂ) :
    (sigmaTLegs.ret (sigmaTLegs.fwd (s - 1 / 2)) : ℂ) + 1 / 2 = gccCollapse s :=
  retraction_is_the_collapse s

/-- **The two laws are genuinely different — the pair is not an isomorphism.** Witnessed off the
axis, where the round trip moves the point. -/
theorem sigmaT_is_non_degenerate : ¬ (∀ u : ℂ, roundTrip sigmaTLegs u = u) := by
  intro h
  have h1 := h 1
  rw [sigmaT_roundTrip] at h1
  have : (weld feRefl 1).re = (1 : ℂ).re := by rw [h1]
  rw [weld_feRefl_re, Complex.one_re] at this
  norm_num at this

/-! ## §5 — the determined involution is the reflection, so the round trip is THE weld -/

/-- **The involution the round trip determines is the recentred reflection itself.**
`2·(ret ∘ fwd) − id = feRefl` — so nothing new is introduced by `reflect`, and `weld_unique` applies
on the nose. -/
theorem reflect_sigmaTLegs_eq_feRefl : reflect sigmaTLegs = feRefl := by
  ext u
  rw [reflect_apply, sigmaT_roundTrip, weld_apply]
  module

/-- **The round trip is the unique welding object of the reflection.** Any map that fails to
distinguish the two roles of its input and fixes what already self-relates *is* this round trip —
so the granular coupling's out-and-back is not one projection among the reflection's, it is the
reflection's weld. -/
theorem sigmaT_roundTrip_is_the_unique_weld
    (P : ℂ →ₗ[ℝ] ℂ) (hPσ : ∀ u, P (feRefl u) = P u)
    (hPfix : ∀ u, feRefl u = u → P u = u) :
    P = roundTrip sigmaTLegs := by
  refine roundTrip_is_the_unique_weld (by norm_num) sigmaTLegs P ?_ ?_
  · intro u; rw [reflect_sigmaTLegs_eq_feRefl]; exact hPσ u
  · intro u hu
    rw [reflect_sigmaTLegs_eq_feRefl] at hu
    exact hPfix u hu

/-! ## §6 — capstone -/

/-- **The granular ambient coupling's legs, constructed on the two registers.**

(i) The ambient's register is the welding object's range — recentred on the weld, the pure-isometric
axis: it carries no radial magnitude, its winding is contentful, and the prior/posterior exchange
fixes it pointwise.
(ii) The section is the inclusion and is faithful; the retraction is the collapse.
(iii) The two laws hold at their two vertices — the identity at the ambient, the collapse at the
view — and the pair is not an isomorphism, so they differ.
(iv) The involution the round trip determines is the reflection itself, and the round trip is its
unique welding object. -/
theorem sigmaT_legs_on_the_weld_line :
    (∀ u : ℂ, u ∈ ambientRegister ↔ u.re = 0) ∧
    (∀ a : AmbientRegister, radialDisp ((a : ℂ) + 1 / 2) = 0) ∧
    (∀ y : ℝ, ∃ a : AmbientRegister, (a : ℂ).im = y) ∧
    (∀ a : AmbientRegister, feRefl (a : ℂ) = (a : ℂ)) ∧
    (∀ a : AmbientRegister, sigmaTLegs.fwd (sigmaTLegs.ret a) = a) ∧
    (∀ s : ℂ, (sigmaTLegs.ret (sigmaTLegs.fwd (s - 1 / 2)) : ℂ) + 1 / 2 = gccCollapse s) ∧
    (¬ (∀ u : ℂ, roundTrip sigmaTLegs u = u)) ∧
    (reflect sigmaTLegs = feRefl) :=
  ⟨mem_ambientRegister_iff, ambientRegister_carries_no_radial, ambientRegister_is_not_a_point,
   role_exchange_is_trivial_on_the_register, section_then_retraction_is_the_identity,
   retraction_then_section_is_the_collapse, sigmaT_is_non_degenerate, reflect_sigmaTLegs_eq_feRefl⟩

/-! ## Axiom footprint -/

#print axioms weldFeRefl_comp
#print axioms weldFeRefl_fixed_iff
#print axioms ambientRegister_is_the_welds_fixed_locus
#print axioms mem_ambientRegister_iff
#print axioms ambientRegister_carries_no_radial
#print axioms ambientRegister_is_not_a_point
#print axioms role_exchange_is_trivial_on_the_register
#print axioms section_is_the_inclusion
#print axioms section_is_faithful
#print axioms sigmaT_roundTrip
#print axioms retraction_is_the_collapse
#print axioms section_then_retraction_is_the_identity
#print axioms retraction_then_section_is_the_collapse
#print axioms sigmaT_is_non_degenerate
#print axioms reflect_sigmaTLegs_eq_feRefl
#print axioms sigmaT_roundTrip_is_the_unique_weld
#print axioms sigmaT_legs_on_the_weld_line

end RET.Convergence.SigmaTLegsOnTheWeldLine
