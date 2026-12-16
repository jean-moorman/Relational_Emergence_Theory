/-
Copyright (c) 2026 RET program. GPL-3.0.

# The pair carrier's weld is exact coincidence coarsened by exactly one deck generator — and that
  generator is the passage's own forward step

## ⚠ The filename and namespace are legacy

This module was first written to attribute an identification to **position III** of the coupling
passage, on the argument that the granular carry conveys the radial register and so leaves the
isometric free for an identification. **That argument is withdrawn.** `transmit_faithful` proves the
carry is `transmit s = s` — the *identity map*. It conveys **both** registers, so it eliminates
neither, and no register typing follows from it.

The mathematics below never depended on that argument and stands unchanged. It is a result about the
**pair carrier**, not about any position of the passage. The filename and namespace are retained only
because renaming would mean deleting a Lean file; nothing in the module now claims what they say.

## What is here

Two conditions on a pair, one strictly coarser than the other:

  * **exact coincidence** — `P.hi = P.lo`, the fixed locus of the endpoint exchange
    (`ReturnFaceIsTheSymmetrization.Weld swapEnds`), retracted by `midPair`;
  * **the weld** — `Welded P`, which `PairedSpiralTension.welded_iff_deck` computes as
    `∃ n : ℤ, tension P = n · (pitch · i)`: the two sides coincide **up to a whole number of
    windings**.

The first implies the second (`exact_coincidence_is_welded`) and the converse fails
(`welded_is_strictly_coarser`). The witness separating them is not arbitrary: it is the pair whose
tension is the deck generator itself (`the_coarsening_is_one_deck_generator`).

**And that generator is the passage's own step.** `TheReturnRetractsToTheWeld.forward_step_is_purely_isometric`
proves a forward step advances the winding by exactly `pitch · i` and nothing real. So the amount by
which the weld is coarser than exact coincidence is precisely one forward step of the passage
(`the_coarsening_is_the_step`) — and the step moves no radial content, which is consistent with the
weld being radially exact (`weld_forces_radial_agreement`).

*Two senses of "generator", kept apart (2026-09-03).* Throughout this module "generator" means the
**deck lattice's** group generator `pitch · i` — the amount one forward step adds. It does **not**
mean the generative coupling: `OnlyTheCascadeGenerates` decides that uniquely onto the integration
cascade, whose leg is the **return**, and the forward step is an isometry and so generates nothing.
The two senses collided in the module this one used to cite, which is why that module was
re-founded; nothing in this file depends on the collision, and the theorems below are facts about
the forward leg under their own names.

## Honest scope

F (0-sorry, no `native_decide`, this module): that `Welded` is the deck condition and is radially
exact; that exact coincidence implies it and not conversely, with the deck generator as the separating
witness; that the separating tension is the generator; that a forward step of the passage is that same
generator and moves no radial content; and the two conditions assembled on one carrier.

**Not claimed**: that either condition is the identification at any particular position of the
passage. The register-elimination argument that once supported such an attribution is withdrawn, and
nothing has replaced it here.
-/

import RET.Neuro.SynapseIsTheMediator
import RET.Convergence.TheReturnRetractsToTheWeld
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.PositionThreeIdentifiesOnTheDeck

open RET.Neuro.PairedSpiralTension
  (Pair tension Welded welded_iff_deck weld_forces_radial_agreement)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch deckGen_ne_zero)
open RET.Convergence.ReturnFaceIsTheSymmetrization (Weld)
open RET.Neuro.ReturnFaceDecidedAtEveryLevel (swapEnds midPair)
open RET.Neuro.SynapseIsTheMediator (the_weld_is_where_the_sides_coincide)

/-! ## §1 — the two conditions on a pair -/

/-- **F (re-exported) — exact coincidence is the endpoint exchange's fixed locus.** -/
theorem exact_coincidence_is_the_exchange_locus (P : Pair) :
    P ∈ Weld swapEnds ↔ P.hi = P.lo :=
  the_weld_is_where_the_sides_coincide P

/-- **F (re-exported) — `Welded` IS the deck condition.** The two sides coincide up to a whole number
of windings — coincidence up to a turn, not coincidence. -/
theorem welded_is_coincidence_up_to_winding (P : Pair) :
    Welded P ↔ ∃ n : ℤ, tension P = (n : ℂ) * ((pitch : ℂ) * Complex.I) :=
  welded_iff_deck P

/-- **F (re-exported) — and it is RADIALLY EXACT.** A deck point is purely isometric, so at a weld
the two radial parts agree exactly: the coarsening is confined to the isometric register. -/
theorem welded_is_radially_exact (P : Pair) (h : Welded P) : P.hi.re = P.lo.re :=
  weld_forces_radial_agreement P h

/-! ## §2 — one condition is strictly coarser than the other -/

/-- **F — exact coincidence is welded.** The finer condition refines the coarser. -/
theorem exact_coincidence_is_welded (P : Pair) (h : P.hi = P.lo) : Welded P := by
  refine (welded_is_coincidence_up_to_winding P).mpr ⟨0, ?_⟩
  show P.hi - P.lo = _
  rw [h]; ring

/-- The pair separating the two conditions: its two sides differ by exactly one winding. -/
noncomputable def oneWindingApart : Pair := ⟨(pitch : ℂ) * Complex.I, 0⟩

/-- **F — its tension IS the deck generator.** -/
theorem oneWindingApart_tension : tension oneWindingApart = (pitch : ℂ) * Complex.I := by
  show (pitch : ℂ) * Complex.I - 0 = _
  ring

/-- **F — it is welded.** -/
theorem oneWindingApart_welded : Welded oneWindingApart := by
  refine (welded_is_coincidence_up_to_winding oneWindingApart).mpr ⟨1, ?_⟩
  rw [oneWindingApart_tension]; push_cast; ring

/-- **F — and its two sides are NOT coincident.** -/
theorem oneWindingApart_not_coincident : oneWindingApart.hi ≠ oneWindingApart.lo := by
  show (pitch : ℂ) * Complex.I ≠ 0
  exact deckGen_ne_zero

/-- **F — SO THE WELD IS STRICTLY COARSER THAN EXACT COINCIDENCE.** -/
theorem welded_is_strictly_coarser :
    (∀ P : Pair, P.hi = P.lo → Welded P) ∧ (∃ P : Pair, Welded P ∧ P.hi ≠ P.lo) :=
  ⟨exact_coincidence_is_welded,
   ⟨oneWindingApart, oneWindingApart_welded, oneWindingApart_not_coincident⟩⟩

/-- **F — and the coarsening is EXACTLY ONE DECK GENERATOR.** The witness separating the two
conditions is the pair whose tension is the generator itself — not some arbitrary welded
non-coincident pair, but the one at distance one. -/
theorem the_coarsening_is_one_deck_generator :
    tension oneWindingApart = (pitch : ℂ) * Complex.I ∧
    Welded oneWindingApart ∧ oneWindingApart.hi ≠ oneWindingApart.lo :=
  ⟨oneWindingApart_tension, oneWindingApart_welded, oneWindingApart_not_coincident⟩

/-! ## §3 — that generator is the passage's own forward step -/

/-- **F (re-exported) — A FORWARD STEP OF THE PASSAGE ADVANCES THE WINDING BY EXACTLY ONE DECK
GENERATOR.** -/
theorem a_forward_step_is_one_deck_generator {α : Type}
    (L : RET.Convergence.SevenCouplingTower.TowerLevel)
    (x : RET.Convergence.GPNStrongReturnFlow.GenC α) :
    RET.Convergence.TheDeckIsTheDegreeSpectrum.winding
        (RET.Convergence.GPNStrongReturnFlow.GenC.fwd L x) -
      RET.Convergence.TheDeckIsTheDegreeSpectrum.winding x
      = (pitch : ℂ) * Complex.I :=
  RET.Convergence.TheReturnRetractsToTheWeld.forward_step_is_purely_isometric L x

/-- **F (re-exported) — and the step moves no radial content.** Consistent with the weld's own radial
exactness: the coarsening and the step are confined to the same register. -/
theorem a_forward_step_moves_no_radial {α : Type}
    (L : RET.Convergence.SevenCouplingTower.TowerLevel)
    (x : RET.Convergence.GPNStrongReturnFlow.GenC α) :
    (RET.Convergence.TheDeckIsTheDegreeSpectrum.winding
        (RET.Convergence.GPNStrongReturnFlow.GenC.fwd L x)).re
      = (RET.Convergence.TheDeckIsTheDegreeSpectrum.winding x).re :=
  RET.Convergence.TheReturnRetractsToTheWeld.forward_step_preserves_radial L x

/-- **F — THE COARSENING IS THE STEP.** The tension separating the weld from exact coincidence is the
same `pitch · i` that one forward step of the passage adds. -/
theorem the_coarsening_is_the_step {α : Type}
    (L : RET.Convergence.SevenCouplingTower.TowerLevel)
    (x : RET.Convergence.GPNStrongReturnFlow.GenC α) :
    tension oneWindingApart =
      RET.Convergence.TheDeckIsTheDegreeSpectrum.winding
          (RET.Convergence.GPNStrongReturnFlow.GenC.fwd L x) -
        RET.Convergence.TheDeckIsTheDegreeSpectrum.winding x := by
  rw [oneWindingApart_tension, a_forward_step_is_one_deck_generator L x]

/-! ## §4 — assembled -/

/-- **F (assembled) — TWO CONDITIONS, ONE CARRIER, ONE GENERATOR APART.**

Exact coincidence says the two sides are one. The weld says they are one *modulo the deck*. The first
implies the second and not conversely; the separating witness is the deck generator; and that
generator is what one forward step of the passage adds. The same carrier `Pair` supports both, and
the passage's own step is the distance between them. -/
theorem the_two_conditions_on_one_carrier :
    (∀ P : Pair, P ∈ Weld swapEnds ↔ P.hi = P.lo) ∧
    (∀ P : Pair, Welded P ↔ ∃ n : ℤ, tension P = (n : ℂ) * ((pitch : ℂ) * Complex.I)) ∧
    (∀ P : Pair, P.hi = P.lo → Welded P) ∧
    (∃ P : Pair, Welded P ∧ P.hi ≠ P.lo) ∧
    (tension oneWindingApart = (pitch : ℂ) * Complex.I) :=
  ⟨exact_coincidence_is_the_exchange_locus, welded_is_coincidence_up_to_winding,
   exact_coincidence_is_welded,
   ⟨oneWindingApart, oneWindingApart_welded, oneWindingApart_not_coincident⟩,
   oneWindingApart_tension⟩

/-- **F (capstone) — the weld is exact coincidence coarsened by one deck generator.**

(i) `Welded` is the deck condition — the two sides coincide up to a whole number of windings — and it
is radially exact, so the coarsening is confined to the isometric register.
(ii) Exact coincidence implies it; the converse fails; and the separating witness is the pair whose
tension is the deck generator itself.
(iii) That generator is the passage's own forward step, which advances the winding by `pitch · i` and
moves nothing radial. -/
theorem the_weld_is_coincidence_coarsened_by_one_generator :
    (∀ P : Pair, Welded P ↔ ∃ n : ℤ, tension P = (n : ℂ) * ((pitch : ℂ) * Complex.I)) ∧
    (∀ P : Pair, Welded P → P.hi.re = P.lo.re) ∧
    (∀ P : Pair, P.hi = P.lo → Welded P) ∧
    (∃ P : Pair, Welded P ∧ P.hi ≠ P.lo) ∧
    (tension oneWindingApart = (pitch : ℂ) * Complex.I) ∧
    (∀ (α : Type) (L : RET.Convergence.SevenCouplingTower.TowerLevel)
       (x : RET.Convergence.GPNStrongReturnFlow.GenC α),
      RET.Convergence.TheDeckIsTheDegreeSpectrum.winding
          (RET.Convergence.GPNStrongReturnFlow.GenC.fwd L x) -
        RET.Convergence.TheDeckIsTheDegreeSpectrum.winding x
        = (pitch : ℂ) * Complex.I) :=
  ⟨welded_is_coincidence_up_to_winding, welded_is_radially_exact, exact_coincidence_is_welded,
   ⟨oneWindingApart, oneWindingApart_welded, oneWindingApart_not_coincident⟩,
   oneWindingApart_tension,
   fun α L x => a_forward_step_is_one_deck_generator L x⟩

/-! ## Axiom footprint -/

#print axioms exact_coincidence_is_the_exchange_locus
#print axioms welded_is_coincidence_up_to_winding
#print axioms welded_is_radially_exact
#print axioms exact_coincidence_is_welded
#print axioms oneWindingApart_tension
#print axioms oneWindingApart_welded
#print axioms oneWindingApart_not_coincident
#print axioms welded_is_strictly_coarser
#print axioms the_coarsening_is_one_deck_generator
#print axioms a_forward_step_is_one_deck_generator
#print axioms a_forward_step_moves_no_radial
#print axioms the_coarsening_is_the_step
#print axioms the_two_conditions_on_one_carrier
#print axioms the_weld_is_coincidence_coarsened_by_one_generator

end RET.Neuro.PositionThreeIdentifiesOnTheDeck
