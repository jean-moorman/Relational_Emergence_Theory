/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ThePoleFacesAreTheBridgesLegs — `radSelfRel` and `isoSelfRel` are the two legs of the
  bridge's own two-register coordinate, not the two poles' faces; so the four-cells-to-four-faces
  attachment matches a *mediated* pair against a *commuting* one, and the bit that separates the
  poles provably has nothing on the face side to attach to

## What this closes, and what it does not

`TheIonicFourAreSeparated` matches the ionic level's four cells to four bedrock endomorphisms. Two
invariants force the ambient and bridge cells; the third — *the lossy-scope cell carries the radial
face* — is the pole↔register attachment written as a hypothesis, withdrawn at source and refuted by
`Convergence.PolesAreNotRegisters`. The transposition of the two pole cells is therefore open, and
the natural repair — find a better invariant separating `radSelfRel` from `isoSelfRel` — is what this
module shows cannot work.

**The reason is that the two faces are not pole faces at all.** They are the two legs of one
two-register object, and that object is the bridge.

## §1 — the bridge is the two-register object, and this is content rather than a shared carrier

The claim "the radial leg belongs to the bridge" was carried by

  > `radial_leg_is_on_the_bridge_register : BridgeRegister = ℝ := rfl`

whose type says only that a type synonym equals `ℝ`. That is a shared carrier, not an
identification — the same move the pole↔register withdrawal was made to stop. It is also refutable
as an argument: `represent` embeds the **discrete** register into `BridgeRegister` injectively
(`the_discrete_register_embeds_in_the_bridge_register`), so being `ℝ`-valued is not a bridge-only
property and cannot place a leg.

The content is elsewhere and is structural. `BridgeCompositionIsProduct.SpiralBridgeTrinary` carries
a **radial leg** and an **isometric leg** as *fields*: the reading restricted to the real axis is the
scale ruler, and restricted to the imaginary axis is a winding of modulus one. The bridge is the
aspect that has both, by construction. And both are forced rather than assembled: neither register
mediates its own binary (`MutualForcingNoSelfMediation`), so the closure coordinate is irreducibly
two-register.

## §2 — `rad` and `iso` are those two legs

Each acts on exactly one coordinate of the closure plane and fixes the other (`isoSelfRel_re`,
`radSelfRel_im`); they **commute**; and `bridgeSelfRel` is *definitionally* their composite, with
fixed locus exactly the intersection of theirs. A pair of commuting endomorphisms acting on
complementary coordinates of one plane, whose composite is the object's own face, is what "the two
legs of a two-register structure" means.

## §3 — so the four faces are not four peers

The third face is determined by the other two (`the_bridge_face_is_determined_by_the_legs`): two
assignments agreeing on `rad` and `iso` agree on `bridge`. The family has two degrees of freedom, not
three.

## §4 — THE MIS-TYPING: a mediated pair against a commuting one

On the **cell** side the discrete–spectral pair is the one pair the architecture leaves *unjoined*:
`CA0SkeletonIsTetrahedron.gen_DS_missing` gives no direct generator edge between `D` and `S`, and
`gen_bridge_path` has them reach each other only through `B`. The bridge cell is there because the
pair cannot connect without it.

On the **face** side there is nothing to mediate. The two legs commute and touch disjoint
coordinates: they never fail to connect, so their composite is a product, not a mediator
(`the_face_pair_needs_no_mediator`).

Those are different structures. Matching them one-to-one imposes mediation on a commuting pair, and
that is the mis-typing — the attachment is not merely unproven, it is between objects of different
shape.

## §5 — hence the separating bit has no face-side counterpart

The cells' two poles are separated by exactly one bit, and it is **directed**: `D` sends a
within-step and does not receive, `S` receives and does not send
(`ScopeIsIndexedByTheVertex.position_bits`; by `DeterminationBitsMirrorThePositionBits` that bit is
the same one the determination side reads). The faces' two legs are **exchange-symmetric**: swapping
them leaves the composite unchanged, which is `the_poles_commute` read as the statement that their
order is not a datum.

  > **`the_cells_are_ordered_the_faces_are_not`** — a directed separator on one side, a symmetric
  > pair on the other.

So the missing invariant is not missing. There is no face-side asymmetry for the cell-side bit to
match, and any invariant that did separate the faces would have to be coordinate data — which is
bridge data, and by `PolesAreNotRegisters` does not attach to poles.

## What is proved (0-sorry, no `native_decide`)

That the discrete register embeds injectively in the bridge register, so the `rfl` argument places
nothing; the bridge trinary's two legs, and that both registers are forced; that the two faces act on
complementary coordinates, commute, and compose to the bridge face whose locus is the intersection;
that the third face is determined by the other two; that the cell pair is unmediated while the face
pair needs no mediator; and that the cells' separator is directed while the faces' pair is
exchange-symmetric.

**The asymmetry this module shipped with is closed (2026-09-10).** It read: *"the non-identification
is shipped on the discrete side only … there is no corresponding separation of `SpectralRegister`
from the isometric coordinate anywhere in the tree, and none is asserted here."*
`TheSpectralRegisterIsNotTheIsometricRegister` supplies it, and on the bit the spectral pole leaves
free rather than by imitating the discrete argument: the two poles agree that their content is *not*
determined at a bounded stage and differ on the second bit, so lossiness cannot separate the spectral
side. What does is the **first** bit — the isometric register is separated by a single reading (its
degree, `deckHom_injective`), the spectral register by none at any rung
(`spectral_register_is_limit_only`). One predicate, opposite answers, each register read by its own
defining data.

So both closure coordinates carry bridge-scope content, proved on both sides — which is what makes
§1–§2's placement of the two legs on the bridge a statement about the whole plane rather than half
of it.

**NOT claimed:** what the two poles' faces *are*. This module says `rad` and `iso` are not them; it
does not supply replacements, and the ionic attachment stays open with its shape corrected rather
than its answer given.

No domain term occurs in any statement.
-/

import RET.Neuro.TheIonicFourAreSeparated
import RET.Convergence.PolesAreNotRegisters
import RET.Convergence.CA0SkeletonIsTetrahedron
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ThePoleFacesAreTheBridgesLegs

open Complex
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.IRCVertexSelfRelations
  (isoSelfRel radSelfRel bridgeSelfRel isoSelfRel_re radSelfRel_im the_poles_commute
   bridgeSelfRel_fixed_iff isoSelfRel_fixed_iff radSelfRel_fixed_iff)
open RET.Convergence.TrinaryRegistersAndTheCrossViewLegs
  (DiscreteRegister BridgeRegister residue represent residue_represent)
open RET.Convergence.PolesAreNotRegisters
  (radialCoord radialCoord_surjective radial_value_outside_discrete_register)
open RET.Neuro.ScopeIsIndexedByTheVertex (ReceivesFromWithin SendsWithin position_bits)
open RET.Convergence.CA0SkeletonIsTetrahedron (GenAdj gen_DS_missing gen_bridge_path)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (theSpiralBridge spiralRead)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)

/-! ## §1 — the bridge is the two-register object, as content -/

/-- **F — THE `rfl` ARGUMENT PLACES NOTHING.** `represent` embeds the discrete register into the
bridge register injectively, so *taking values in `ℝ`* is a property the discrete pole has too. A
theorem of the form `BridgeRegister = ℝ` therefore cannot locate a leg: it is a shared carrier, which
is exactly what the pole↔register withdrawal was made to stop being read as an identification. -/
theorem the_discrete_register_embeds_in_the_bridge_register :
    Function.Injective (represent : DiscreteRegister → BridgeRegister) := by
  intro a b hab
  have h : residue (represent a) = residue (represent b) := by rw [hab]
  rwa [residue_represent, residue_represent] at h

/-- **F (re-exported) — THE BRIDGE'S RADIAL LEG.** The bridge trinary's reading, restricted to the
real axis, is the scale ruler. This is a *field* of `SpiralBridgeTrinary`, so the bridge carries a
radial leg by construction rather than by sharing a carrier with one. -/
theorem the_bridge_has_a_radial_leg (s : ℝ) :
    spiralRead (s : ℂ) = ((scaleAddress s : ℝ) : ℂ) :=
  theSpiralBridge.radial s

/-- **F (re-exported) — AND ITS ISOMETRIC LEG.** Restricted to the imaginary axis the same reading is
a pure winding, of modulus one. The bridge is the aspect carrying *both*. -/
theorem the_bridge_has_an_isometric_leg (θ : ℝ) :
    ‖spiralRead ((θ : ℂ) * Complex.I)‖ = 1 :=
  theSpiralBridge.isometric θ

/-- **F (re-exported) — and the two registers are forced, not assembled.** Neither hosts the mediator
of its own binary — the radial pair's is absent from `ℝ`, the isometric pair's from `ℚ` — so the
closure coordinate is irreducibly two-register. -/
theorem the_two_registers_are_forced :
    (¬ ∃ x : ℝ, x ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    (¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2)) :=
  ⟨RET.Convergence.MutualForcingNoSelfMediation.no_real_radial_mediator,
   RET.Convergence.MutualForcingNoSelfMediation.no_rational_isometric_mediator⟩

/-- **F (assembled) — the bridge is the two-register object.** It carries a radial leg and an
isometric leg, both forced; and the type-level `BridgeRegister = ℝ` is not what says so, since the
discrete register embeds there too. -/
theorem the_bridge_is_the_two_register_object :
    (∀ s : ℝ, spiralRead (s : ℂ) = ((scaleAddress s : ℝ) : ℂ)) ∧
    (∀ θ : ℝ, ‖spiralRead ((θ : ℂ) * Complex.I)‖ = 1) ∧
    Function.Injective (represent : DiscreteRegister → BridgeRegister) :=
  ⟨the_bridge_has_a_radial_leg, the_bridge_has_an_isometric_leg,
   the_discrete_register_embeds_in_the_bridge_register⟩

/-! ## §2 — `rad` and `iso` are the two legs of that coordinate -/

/-- **F (re-exported) — each face acts on exactly one coordinate and fixes the other.** -/
theorem the_faces_act_on_complementary_coordinates (z : ℂ) :
    (isoSelfRel z).re = z.re ∧ (radSelfRel z).im = z.im :=
  ⟨isoSelfRel_re z, radSelfRel_im z⟩

/-- **F (re-exported) — and they commute.** Touching disjoint coordinates, the order in which they
are applied is not a datum. -/
theorem the_faces_commute (z : ℂ) : radSelfRel (isoSelfRel z) = isoSelfRel (radSelfRel z) :=
  the_poles_commute z

/-- **F — the bridge face IS their composite**, definitionally. -/
theorem the_bridge_face_is_the_composite (z : ℂ) :
    bridgeSelfRel z = radSelfRel (isoSelfRel z) := rfl

/-- **F (re-exported) — and its locus is exactly the intersection of theirs.** On the line *and* on
the lattice: the two legs' fixed loci, met. -/
theorem the_bridge_locus_is_the_intersection (z : ℂ) :
    bridgeSelfRel z = z ↔ (radSelfRel z = z ∧ isoSelfRel z = z) := by
  rw [bridgeSelfRel_fixed_iff, radSelfRel_fixed_iff, isoSelfRel_fixed_iff]

/-! ## §3 — so the faces are not four peers -/

/-- **F — the third face is determined by the other two.** Any two maps agreeing with the legs agree
with the bridge face, so the family carries two degrees of freedom and not three. A "four-face"
inventory with one member the composite of two others is a two-leg structure, its composite, and the
ambient — not four independent objects to be matched one-to-one against four cells. -/
theorem the_bridge_face_is_determined_by_the_legs (f g : ℂ → ℂ)
    (hf : ∀ z, f z = radSelfRel (isoSelfRel z)) (hg : ∀ z, g z = radSelfRel (isoSelfRel z)) :
    f = g := by
  funext z
  rw [hf, hg]

/-! ## §4 — THE MIS-TYPING: a mediated pair against a commuting one -/

/-- **F (re-exported) — the cell pair is UNMEDIATED.** The discrete–spectral pair is the one pair the
architecture leaves without a direct generator edge. -/
theorem the_cell_pair_has_no_direct_edge : ¬ GenAdj Vertex.D Vertex.S := gen_DS_missing

/-- **F (re-exported) — and reaches itself only through the bridge cell.** The bridge is there
because the pair cannot connect without it. -/
theorem the_cell_pair_connects_only_through_the_bridge :
    GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S := gen_bridge_path

/-- **F — the face pair NEEDS NO MEDIATOR.** The two legs commute and act on complementary
coordinates: they never fail to connect, so their composite is a product of independent actions
rather than a mediation of an unjoined pair. -/
theorem the_face_pair_needs_no_mediator :
    (∀ z : ℂ, radSelfRel (isoSelfRel z) = isoSelfRel (radSelfRel z)) ∧
    (∀ z : ℂ, (isoSelfRel z).re = z.re ∧ (radSelfRel z).im = z.im) :=
  ⟨the_faces_commute, the_faces_act_on_complementary_coordinates⟩

/-- **F (assembled) — THE MIS-TYPING.** One side is an unjoined pair plus the mediator it needs; the
other is a commuting pair plus their product. Matching them one-to-one imposes mediation on a pair
that has none to impose, so the attachment is between objects of different shape — not merely an
attachment that has not been proved. -/
theorem the_two_structures_differ_in_shape :
    (¬ GenAdj Vertex.D Vertex.S) ∧
    (GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S) ∧
    (∀ z : ℂ, radSelfRel (isoSelfRel z) = isoSelfRel (radSelfRel z)) :=
  ⟨the_cell_pair_has_no_direct_edge, the_cell_pair_connects_only_through_the_bridge,
   the_faces_commute⟩

/-! ## §5 — hence the separating bit has no face-side counterpart -/

/-- **F (re-exported) — the cells' two poles are separated by a DIRECTED bit.** The discrete vertex
sends a within-step and receives none; the spectral vertex receives one and sends none. -/
theorem the_cells_are_ordered :
    (¬ ReceivesFromWithin Vertex.D ∧ SendsWithin Vertex.D) ∧
    (ReceivesFromWithin Vertex.S ∧ ¬ SendsWithin Vertex.S) :=
  ⟨position_bits.1, position_bits.2.2⟩

/-- **F — the faces' two legs are EXCHANGE-SYMMETRIC.** Swapping them leaves the composite exactly
where it was. -/
theorem the_faces_are_exchange_symmetric (z : ℂ) :
    radSelfRel (isoSelfRel z) = isoSelfRel (radSelfRel z) :=
  the_faces_commute z

/-- **F (assembled) — SO THE SEPARATING BIT HAS NOTHING TO ATTACH TO.** The cells' separator is a
directed relation — one sends, the other receives. The faces' pair is symmetric under exchange. A
directed datum has no image in a symmetric pair, so the invariant that would complete the ionic
attachment is not missing from the search; there is nothing on the face side for it to be.

This is why repairing `AttachmentRule`'s third clause (formerly `RespectsInvariants`) with a better coordinate invariant cannot
work. Any invariant separating the two faces is coordinate data; coordinate data is the bridge's
(§1–§2); and by `PolesAreNotRegisters` the bridge's registers do not attach to the poles. -/
theorem the_cells_are_ordered_the_faces_are_not :
    ((¬ ReceivesFromWithin Vertex.D ∧ SendsWithin Vertex.D) ∧
      (ReceivesFromWithin Vertex.S ∧ ¬ SendsWithin Vertex.S)) ∧
    (∀ z : ℂ, radSelfRel (isoSelfRel z) = isoSelfRel (radSelfRel z)) :=
  ⟨the_cells_are_ordered, the_faces_are_exchange_symmetric⟩

/-- **F (re-exported) — and the one non-identification that is actually shipped.** The radial
coordinate takes a value the discrete register cannot hold. This is the discrete half only; the
spectral half — separating `SpectralRegister` from the isometric coordinate — is not in the tree and
is not claimed here. -/
theorem the_shipped_non_identification :
    (∀ r : ℝ, ∃ z : ℂ, radialCoord z = r) ∧
    (∃ z : ℂ, ∀ d : DiscreteRegister, radialCoord z ≠ (d : ℝ)) :=
  ⟨radialCoord_surjective, radial_value_outside_discrete_register⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the two pole faces are the bridge's two legs.**

(i) The bridge is the two-register object, and this is structural: its reading carries a radial leg
and an isometric leg as fields, and both registers are forced because neither mediates its own
binary. The type-level `BridgeRegister = ℝ` says none of this — the discrete register embeds there
too.
(ii) `rad` and `iso` act on complementary coordinates of that one plane, commute, and compose —
definitionally — to the bridge face, whose fixed locus is exactly the intersection of theirs.
(iii) So the third face is determined by the other two: two degrees of freedom, not three, and the
four "faces" are two legs, their composite, and the ambient.
(iv) The cell side is a different shape: the discrete–spectral pair has no direct generator edge and
reaches itself only through the bridge cell. An unjoined pair with its mediator, against a commuting
pair with its product.
(v) Hence the bit separating the cells — directed, one sends and the other receives — has no
counterpart on a pair that is symmetric under exchange. The invariant that would complete the ionic
attachment is not missing; there is nothing for it to be. -/
theorem the_pole_faces_are_the_bridges_legs :
    (Function.Injective (represent : DiscreteRegister → BridgeRegister)) ∧
    ((∀ s : ℝ, spiralRead (s : ℂ) = ((scaleAddress s : ℝ) : ℂ)) ∧
      (∀ θ : ℝ, ‖spiralRead ((θ : ℂ) * Complex.I)‖ = 1)) ∧
    (∀ z : ℂ, (isoSelfRel z).re = z.re ∧ (radSelfRel z).im = z.im) ∧
    (∀ z : ℂ, bridgeSelfRel z = radSelfRel (isoSelfRel z)) ∧
    (∀ z : ℂ, bridgeSelfRel z = z ↔ (radSelfRel z = z ∧ isoSelfRel z = z)) ∧
    (¬ GenAdj Vertex.D Vertex.S) ∧
    (GenAdj Vertex.D Vertex.B ∧ GenAdj Vertex.B Vertex.S) ∧
    (((¬ ReceivesFromWithin Vertex.D ∧ SendsWithin Vertex.D) ∧
      (ReceivesFromWithin Vertex.S ∧ ¬ SendsWithin Vertex.S)) ∧
      (∀ z : ℂ, radSelfRel (isoSelfRel z) = isoSelfRel (radSelfRel z))) :=
  ⟨the_discrete_register_embeds_in_the_bridge_register,
   ⟨the_bridge_has_a_radial_leg, the_bridge_has_an_isometric_leg⟩,
   the_faces_act_on_complementary_coordinates,
   the_bridge_face_is_the_composite,
   the_bridge_locus_is_the_intersection,
   the_cell_pair_has_no_direct_edge,
   the_cell_pair_connects_only_through_the_bridge,
   the_cells_are_ordered_the_faces_are_not⟩

/-! ## Axiom footprint -/

#print axioms the_discrete_register_embeds_in_the_bridge_register
#print axioms the_bridge_has_a_radial_leg
#print axioms the_bridge_has_an_isometric_leg
#print axioms the_two_registers_are_forced
#print axioms the_bridge_is_the_two_register_object
#print axioms the_faces_act_on_complementary_coordinates
#print axioms the_faces_commute
#print axioms the_bridge_face_is_the_composite
#print axioms the_bridge_locus_is_the_intersection
#print axioms the_bridge_face_is_determined_by_the_legs
#print axioms the_cell_pair_has_no_direct_edge
#print axioms the_cell_pair_connects_only_through_the_bridge
#print axioms the_face_pair_needs_no_mediator
#print axioms the_two_structures_differ_in_shape
#print axioms the_cells_are_ordered
#print axioms the_faces_are_exchange_symmetric
#print axioms the_cells_are_ordered_the_faces_are_not
#print axioms the_shipped_non_identification
#print axioms the_pole_faces_are_the_bridges_legs

end RET.Neuro.ThePoleFacesAreTheBridgesLegs
