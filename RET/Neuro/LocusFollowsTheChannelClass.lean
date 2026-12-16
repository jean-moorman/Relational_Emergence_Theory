/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.LocusFollowsTheChannelClass — where a modulation acts is not assigned; it is forced by
  the channel's axis class, and unlike the channel itself it is invariant under change of frame

The unit's compartments are the trinary (`MODEL.md` §5: basal = discrete, shaft = bridge, apical
tuft = spectral), and every forced cardinality-3 carries an implicit ambient fourth — at the unit,
its coupling to its own ambient, whose mirror face is the **emission**. That gives four loci, and
what each admits is settled by shipped theorems rather than by modelling choice:

  * **basal** — `ReturnLegConfinement.fires_forces_return_leg`: the departing leg admits no control
    at all. It is untargetable; nothing the circuit does can act there.
  * **apical** — the return leg, the only leg circuit context can act on.
  * **emission** — isometric-only (`EmissionIsIsometric`), and
    `SlowWeldCycleIsForced.emission_is_available_on_both_halves` with `winding_survives_weld` make
    the winding advance regardless — so a modulation there provably cannot *prevent* a closure. It
    can only alter what crosses.

## What this module adds

The **assignment** of a modulation to a locus is not free. It is a function of the axis class:

  * **axis-free** (`imZero`: the identity and the centre) carries no channel, so there is nothing to
    address a compartment *with*. It acts on the unit as such — the volumetric locus.
  * **coordinate** axes are orientation-free (`coordinate_axes_are_orientation_free`: vanishing real
    part, so no reinforcing / non-reinforcing distinction exists there at all) and their elements are
    conjugate to their own inverses (`conj_class_eq_iff` at order 4, so there is no sense to be born
    with). Acting purely isometrically with no orientation content is acting at the isometric-only
    locus — the emission.
  * **body-diagonal** axes are sense-bearing and channel-specific — the apical locus.

`locus_partition` gives the counts `2 / 6 / 16`, and `locus_classes_exhaust` that nothing else occurs.

## The theorem that makes the locus a TYPE

`locus_determined_by_order`: the locus is a function of the element's order alone (orders 1,2 →
volumetric; 4 → emission; 3,6 → apical). `SenseIsATypeNotAState.conjugation_preserves_order` makes
the order invariant under change of frame, so

  > **`locus_is_frame_invariant` — conjugation never moves a modulation's locus.**

This is the sharp contrast with the channel. `conjugation_moves_the_channel` is why `OPEN.md` §7
lists "which channel does a unit carry" as a question with no answer: the axis is a *frame*, and a
frame moves under what the unit receives. The locus does not. So **which compartment a modulation
acts at is type-level content a unit is born with and cannot acquire or lose**, while which channel
it carries is not.

Read in the domain: inhibitory classes are conventionally distinguished by their target compartment,
and this says that criterion is the frame-independent one — where the channel-based criterion is not.
No domain term occurs in any statement.

## Honest scope

F (0-sorry, no `native_decide`, this module): the locus map; the partition and its counts; the three
class characterisations; that the locus is a function of the order; and frame-invariance under
conjugation. All `decide` over the constructed group.

CITED, not re-derived: `fires_forces_return_leg` (basal untargetable) and
`emission_is_available_on_both_halves` — these bear on what each locus *admits*, which this module
does not restate. IDENTIFIED, in this docstring only: that these four loci are the unit's
compartments plus its emission coupling. The 3+1 reading at the unit is not itself a theorem here.
-/

import RET.Neuro.ChannelOrientationDoublets
import RET.Neuro.SenseIsATypeNotAState
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.LocusFollowsTheChannelClass

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.TwoTAxisCount (imZero canonAxis axial coordAxes)
open RET.Neuro.ChannelOrientationDoublets (diagAxes)
open RET.Neuro.MirrorClassInvolution (conjBy)

/-! ## §1 — the loci, and the map onto them -/

/-- The loci a modulation can be addressed to. `basal` is absent by construction: the departing leg
admits no control at all (`ReturnLegConfinement.fires_forces_return_leg`), so it is not a possible
value of an assignment map. -/
inductive Locus
  | volumetric
  | emission
  | apical
  deriving DecidableEq, Repr

/-- **The assignment, forced by the axis class.** Not a choice: each branch is the class whose
shipped characterisation makes that locus the only one it can act at (see the module docstring). -/
def locusOf (q : HQ) : Locus :=
  if imZero q then Locus.volumetric
  else if canonAxis q ∈ coordAxes then Locus.emission
  else Locus.apical

/-! ## §2 — the partition -/

/-- **F — the three classes partition the repertoire `2 / 6 / 16`.** -/
theorem locus_partition :
    (units.filter (fun q => locusOf q = Locus.volumetric)).length = 2 ∧
    (units.filter (fun q => locusOf q = Locus.emission)).length = 6 ∧
    (units.filter (fun q => locusOf q = Locus.apical)).length = 16 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — and they exhaust**: every element of the repertoire has a locus, and the three are the
only ones that occur. -/
theorem locus_classes_exhaust :
    ∀ q ∈ units, locusOf q = Locus.volumetric ∨ locusOf q = Locus.emission
      ∨ locusOf q = Locus.apical := by
  decide

/-! ## §3 — what each class is -/

/-- **F — the volumetric locus is exactly the axis-free part**: the identity and the centre, which
carry no channel and so have nothing to address a compartment with. -/
theorem volumetric_iff_axis_free :
    ∀ q ∈ units, (locusOf q = Locus.volumetric ↔ imZero q = true) := by decide

/-- **F — the emission locus is exactly the coordinate axes.** -/
theorem emission_iff_coordinate :
    ∀ q ∈ axial, (locusOf q = Locus.emission ↔ canonAxis q ∈ coordAxes) := by decide

/-- **F — and the emission locus is orientation-FREE**: every element assigned there has vanishing
real part, so on those channels no reinforcing / non-reinforcing distinction can be drawn at all.
This is the group-side form of "no intrinsic sign". -/
theorem emission_is_orientation_free :
    ∀ q ∈ units, locusOf q = Locus.emission → q.a = 0 := by decide

/-- **F — the apical locus is exactly the body-diagonal, sense-bearing part.** -/
theorem apical_iff_diagonal :
    ∀ q ∈ axial, (locusOf q = Locus.apical ↔ canonAxis q ∈ diagAxes) := by decide

/-! ## §4 — the locus is a function of the ORDER, hence a type -/

/-- **F — the locus is determined by the order alone.** Orders `1, 2` are axis-free; order `4` is
coordinate; orders `3, 6` are body-diagonal. Nothing finer than the order is consulted. -/
theorem locus_determined_by_order :
    ∀ q ∈ units, ∀ r ∈ units, order q = order r → locusOf q = locusOf r := by decide

/-- **F — the order fixes the locus explicitly.** -/
theorem locus_of_each_order :
    ∀ q ∈ units,
      ((order q = 1 ∨ order q = 2) → locusOf q = Locus.volumetric) ∧
      (order q = 4 → locusOf q = Locus.emission) ∧
      ((order q = 3 ∨ order q = 6) → locusOf q = Locus.apical) := by
  decide

/-- **F (capstone of the section) — CONJUGATION NEVER MOVES THE LOCUS.** A change of frame is a
conjugation; `conjugation_preserves_order` makes the order invariant under it, and the locus is a
function of the order. So the locus is type-level: a modulation cannot acquire or lose the
compartment it acts at.

Contrast `SenseIsATypeNotAState.conjugation_moves_the_channel` — the *axis* does move, which is why
"which channel does a unit carry" has no frame-independent answer. Which compartment it acts at
does. -/
theorem locus_is_frame_invariant :
    ∀ q ∈ units, ∀ h ∈ units, locusOf (conjBy h q) = locusOf q := by decide

/-! ## §5 — capstone -/

/-- **F (capstone) — the locus follows the channel class, and is frame-invariant.**
(i) The map is total and its three classes partition the repertoire `2 / 6 / 16`.
(ii) Volumetric is exactly the axis-free part; emission exactly the coordinate axes, which are
orientation-free; apical exactly the body-diagonal part.
(iii) The locus is a function of the order alone, and conjugation preserves the order — so unlike
the channel, the locus never moves under a change of frame. -/
theorem locus_follows_the_channel_class :
    ((units.filter (fun q => locusOf q = Locus.volumetric)).length = 2 ∧
      (units.filter (fun q => locusOf q = Locus.emission)).length = 6 ∧
      (units.filter (fun q => locusOf q = Locus.apical)).length = 16) ∧
    (∀ q ∈ units, locusOf q = Locus.volumetric ∨ locusOf q = Locus.emission
      ∨ locusOf q = Locus.apical) ∧
    (∀ q ∈ units, locusOf q = Locus.emission → q.a = 0) ∧
    (∀ q ∈ units, ∀ r ∈ units, order q = order r → locusOf q = locusOf r) ∧
    (∀ q ∈ units, ∀ h ∈ units, locusOf (conjBy h q) = locusOf q) :=
  ⟨locus_partition, locus_classes_exhaust, emission_is_orientation_free,
   locus_determined_by_order, locus_is_frame_invariant⟩

/-! ## Axiom footprint -/

#print axioms locus_partition
#print axioms locus_classes_exhaust
#print axioms volumetric_iff_axis_free
#print axioms emission_iff_coordinate
#print axioms emission_is_orientation_free
#print axioms apical_iff_diagonal
#print axioms locus_determined_by_order
#print axioms locus_of_each_order
#print axioms locus_is_frame_invariant
#print axioms locus_follows_the_channel_class

end RET.Neuro.LocusFollowsTheChannelClass
