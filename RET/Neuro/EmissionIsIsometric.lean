/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.EmissionIsIsometric — what a level delivers to its ambient is a winding, never a
  magnitude, and it is delivered at three loci rather than one

The coupling between a level and its ambient is `σ`, and it has two faces. The **forward** face is
the faithful section `A → T` (`GranularAmbientViewAsPointing.transmit_faithful : transmit s = s` —
the ambient presents itself undistorted, with no transduction and no gain). The **mirror** face is
the collapse leg `T → A` (`CA0MirrorGraph.sigma_mirror_points_into_ambient`) — the level's own
pointing into the ambient. One coupling, and the two faces meet on one locus
(`MirrorFaceReconciliation.forward_meets_mirror`).

So there is no separate output channel to attach: what a level delivers to what contains it is the
mirror face of the coupling by which it is presented. The question this module answers is *what*
crosses that face, and the answer is fixed by the shipped definition
`GCCSpectralCollapse.gccCollapse s = ⟨½, s.im⟩`:

  > **the collapse is constant in the radial register and injective in the isometric one**
  > (`radial_content_not_emitted`, `isometric_content_is_emitted`).

**The two registers cross in two different modes, and neither is a loss.** The collapse is the
*symmetrization* `½(id + σ)` of the coupling's own involution
(`MirrorFaceReconciliation.reconcile_FE_eq_gccCollapse`) — an average of a content with its own
source↔sink reflection. An average destroys nothing. So:

  * **isometric — carried as difference.** Distinct windings have distinct images and the winding
    is recovered exactly (`collapse_recovers_winding`, `isometric_content_is_emitted`). This is the
    register that crosses *discriminably*.
  * **radial — carried as identification.** Every magnitude is welded to `½`
    (`collapse_identifies_all_radial`), which is not a null value but the source = sink locus
    `RETRiemannClosureNative.RET_riemann_closure` puts all self-relational content on. The magnitude
    crosses as the level's *registration with its ambient*, not as a value the ambient could tell
    apart — and the ambient is prior to the very distinction that would be needed to tell it apart
    (GPN-strong).

**The retracted reading, named so it is not repeated.** "No radial content crosses" / "the coupling
destroys the magnitude" is the collapse-as-erasure error that `WeldIsCarryNotErasure` and
`METHODOLOGY.md` §8 already retract elsewhere in this tree: destruction needs an external sink,
which GPN-strong forbids. `re = ½` is a weld, and `½ ≠ 0` — Nothing is not empty.

**What survives as a constraint on the actuator.** `no_readout_separates_magnitudes` is a theorem
and means exactly what it says: no function of what crosses can *distinguish* two magnitudes at one
winding. A construction whose output is a discriminable rate, force or amplitude is therefore
mistyped — not because the magnitude was annihilated, but because discrimination is not what that
register carries across. That the winding is available to emit is separately shipped:
`WaveCycleClosure.winding_survives_weld` proves the isometric coordinate advances by exactly one
pitch per cycle for *every* element regardless of the weld, so it accumulates monotonically and is
never reset, while the radial register is bounded by the modulus (`weld_bounded`).

**The direction is isometric too**, so a *signed* winding is type-legal where a signed magnitude
would not be: `OrientationBinaryAndSystoleDoubling.halfTurn_eq_orient` makes the orientation
character `(−1)^k` and the phase circle's half-turn one character on the two faces
(`emission_sign_is_the_half_turn`).

**And it attaches at three loci, not one.** There are exactly three σ edges — one per trinary view —
and their mirror faces all point into the ambient (`emission_loci_are_three`). Asking which view is
*the* output asks for a privileged element of a forced cardinality, which Principle 3's corollary
bars in the same way it bars asking which channel a unit carries.

## What is proved (0-sorry, no `native_decide`)

  * `collapse_identifies_all_radial` — the collapse is constant in the radial register;
  * `radial_content_not_emitted` — equal windings force equal images, whatever the magnitudes;
  * `isometric_content_is_emitted` / `collapse_recovers_winding` — injective on the winding, and
    the winding is recovered exactly;
  * `emission_is_a_function_of_winding_alone` — the two together;
  * `emission_sign_is_the_half_turn` — the direction is the orientation character;
  * `emission_loci_are_three` — three σ mirror edges, all into the ambient.

No domain reading is asserted: every statement is about the shipped collapse and the shipped
coupling graph.
-/

import RET.Convergence.GCCSpectralCollapse
import RET.Convergence.CA0MirrorGraph
import RET.Convergence.OrientationBinaryAndSystoleDoubling
import Mathlib.Tactic

namespace RET.Neuro.EmissionIsIsometric

open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_re gccCollapse_im)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (orient halfTurn halfTurn_eq_orient)

/-! ## §1 — the radial register crosses as identification, not as difference -/

/-- **REAL — the collapse identifies every radial value.** Its real part is `½` whatever went in:
the magnitude is welded to the source = sink locus rather than carried as a value the far side
could discriminate. `½` is the weld, not a null. -/
theorem collapse_identifies_all_radial (z w : ℂ) : (gccCollapse z).re = (gccCollapse w).re := by
  rw [gccCollapse_re, gccCollapse_re]

/-- **REAL — the radial register is emitted as a weld, not as a difference.** Two contents with the
same winding have the *same* image regardless of their magnitudes, so a readout on the far side
cannot depend on a magnitude: the magnitudes were identified — welded to the ambient's own locus —
before it looked. (Name retained for its many citations; "not emitted" is to be read as "not emitted
*discriminably*", never as destroyed.) -/
theorem radial_content_not_emitted (z w : ℂ) (h : z.im = w.im) : gccCollapse z = gccCollapse w := by
  apply Complex.ext
  · exact collapse_identifies_all_radial z w
  · rw [gccCollapse_im, gccCollapse_im, h]

/-! ## §2 — the isometric register crosses, and crosses faithfully -/

/-- **REAL — the winding is recovered exactly.** The collapse is the identity on the isometric
register, so nothing of the winding is lost or rescaled in transit. -/
theorem collapse_recovers_winding (z : ℂ) : (gccCollapse z).im = z.im := gccCollapse_im z

/-- **REAL — the collapse separates distinct windings.** Contents differing in winding have
different images, so the isometric register is the one that carries content across. -/
theorem isometric_content_is_emitted (z w : ℂ) (h : z.im ≠ w.im) : gccCollapse z ≠ gccCollapse w := by
  intro hc
  exact h (by rw [← gccCollapse_im z, ← gccCollapse_im w, hc])

/-- **REAL — what is emitted is a function of the winding alone, and a faithful one.** Equal
windings give equal images and distinct windings give distinct images: the emitted content is
exactly the winding, no more and no less. -/
theorem emission_is_a_function_of_winding_alone (z w : ℂ) :
    (z.im = w.im ↔ gccCollapse z = gccCollapse w) := by
  constructor
  · exact radial_content_not_emitted z w
  · intro h
    rw [← gccCollapse_im z, ← gccCollapse_im w, h]

/-- **REAL — no readout separates two magnitudes.** For any two magnitudes at one winding the
images coincide, so no function of the emitted content can tell them apart. This is the constraint:
an actuator reading a rate, a force or an amplitude asks the coupling for a discrimination it does
not carry — the magnitude crossed as a weld to the ambient, which is prior to that distinction. -/
theorem no_readout_separates_magnitudes (f : ℂ → ℝ) (a b y : ℝ) :
    f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩) := by
  rw [radial_content_not_emitted ⟨a, y⟩ ⟨b, y⟩ rfl]

/-! ## §3 — the direction is isometric, so a SIGNED winding is type-legal -/

/-- **REAL — the emission's sign is the phase circle's half-turn.** `halfTurn_eq_orient` makes the
orientation character `(−1)^k` and the half-turn one character on the two faces, so a direction is
isometric content. A signed winding is therefore emissible where a signed magnitude is not. -/
theorem emission_sign_is_the_half_turn (k : ℕ) : halfTurn k = (orient k : ℂ) :=
  halfTurn_eq_orient k

/-! ## §4 — three loci, not one -/

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)

/-- **REAL (re-exported) — the emission attaches at three loci, one per trinary view.** All three σ
mirror edges point into the ambient. There is no privileged output view, for the same reason there
is no privileged channel within a forced cardinality. -/
theorem emission_loci_are_three :
    mirrorEndpoints .sigma_D = (Vertex.D, Vertex.A) ∧
    mirrorEndpoints .sigma_B = (Vertex.B, Vertex.A) ∧
    mirrorEndpoints .sigma_S = (Vertex.S, Vertex.A) :=
  RET.Convergence.CA0MirrorGraph.sigma_mirror_points_into_ambient

/-! ## §5 — capstone -/

/-- **REAL (assembled) — emission is isometric, faithful, signed by the orientation character, and
sited at three loci.**
(i) The collapse identifies every radial value at the weld `½`, so no readout on the far side can
separate two magnitudes at one winding — the magnitude crosses as registration, not as difference.
(ii) It is the identity on the isometric register and separates distinct windings, so the emitted
content is exactly the winding.
(iii) The direction is the orientation character, which `halfTurn_eq_orient` makes isometric — so a
signed winding is emissible where a signed magnitude is not.
(iv) Three σ mirror edges point into the ambient, one per view. -/
theorem emission_is_isometric :
    (∀ z w : ℂ, (gccCollapse z).re = (gccCollapse w).re) ∧
    (∀ z w : ℂ, (z.im = w.im ↔ gccCollapse z = gccCollapse w)) ∧
    (∀ z : ℂ, (gccCollapse z).im = z.im) ∧
    (∀ (f : ℂ → ℝ) (a b y : ℝ), f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩)) ∧
    (∀ k : ℕ, halfTurn k = (orient k : ℂ)) ∧
    (mirrorEndpoints .sigma_D = (Vertex.D, Vertex.A) ∧
      mirrorEndpoints .sigma_B = (Vertex.B, Vertex.A) ∧
      mirrorEndpoints .sigma_S = (Vertex.S, Vertex.A)) :=
  ⟨collapse_identifies_all_radial, emission_is_a_function_of_winding_alone,
   collapse_recovers_winding, no_readout_separates_magnitudes,
   emission_sign_is_the_half_turn, emission_loci_are_three⟩

/-! ## Axiom footprint -/

#print axioms collapse_identifies_all_radial
#print axioms radial_content_not_emitted
#print axioms collapse_recovers_winding
#print axioms isometric_content_is_emitted
#print axioms emission_is_a_function_of_winding_alone
#print axioms no_readout_separates_magnitudes
#print axioms emission_sign_is_the_half_turn
#print axioms emission_loci_are_three
#print axioms emission_is_isometric

end RET.Neuro.EmissionIsIsometric
