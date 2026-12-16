/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheCarrierIsBothRegisters — no map acting on one register welds anything, the contact
  welds everything, and the contact is neither: "radial or isometric" is not a question with an
  answer

## The malformed question

Asked of the contact's carrier: *is it the closure counts or the deck phases?* That is a
menu-selection (Principle 3: *"a fork between realizations — 'A or B' — is itself a
menu-selection; when both are realizations of one forced structure, the resolution is a both/and
multi-view synthesis, not a pick"*), and here the substrate refutes it outright rather than leaving
it to taste.

**They are not two candidate carriers. They are the two components of one.** A `Pair`'s members are
closure coordinates in `ℂ`, and `TheGateAndTheContactAreOneObject` splits a `Pair` into four real
registers — `diffRadial, diffIso, meanRadial, meanIso` — which `pair_recovered_from_the_four` proves
are *coordinates*: a pair is recovered from them, so nothing is left over. The counts are the real
part and the deck phases the imaginary part of the **same** coordinate. Asking which one the contact
acts on asks which half of a complex number it acts on, when `the_contact_on_all_four` gives its
multiplier on all four as `(0, 0, 1, 1)`.

## And the refutation is a theorem, not an argument

`ConnectionIsAPair.both_conjuncts_are_necessary` already shows neither conjunct alone closes a link,
with two shipped witnesses. This module strengthens that from *witnesses* to a statement about
**every** single-register map:

  > **`radial_only_cannot_weld`** — any `C` leaving both members' isometric parts alone fails to weld
  > `isometricOnlyPair`, whose winding gap is half a pitch and which `C` cannot touch.
  > **`isometric_only_cannot_weld`** — any `C` leaving both members' radial parts alone fails to weld
  > `radialOnlyPair`, whose radial coordinates differ by one and which `C` cannot touch.

Neither is about a particular map. Whatever a one-register contact were, it would fail — because the
register it does not act on carries a conjunct the weld requires, and no amount of acting on the
other register reaches it.

Against that: **`the_contact_welds : ∀ P, Welded (midPair P)`**. So the contact welds every pair, and
nothing acting on one register welds even one. The carrier is therefore two-register by elimination
over the whole space of alternatives, not by preference.

And the contact is neither of the two horns (`the_contact_is_neither_single_register`): it moves the
radial part of `⟨1,0⟩` and the isometric part of `⟨i,0⟩`. The fork's two options are both refuted and
the object that works is outside both.

## Why the fork looked plausible anyway

The two registers *are* genuinely different in behaviour, and the difference is derived:

  * **isometric — accumulates, and is never reset.** `WaveCycleClosure.winding_survives_weld` :
    `((cycle m S)^[n] d i).im = (d i).im + n · pitch`, for **every** element regardless of the weld.
    It grows without bound.
  * **radial — bounded by the modulus.** `WaveCycleClosure.weld_bounded` :
    `(weldRadial m z).re < m`. From inside one level it presents as a reset
    (`WeldIsCarryNotErasure.residue_lt`), while the content ascends as the carry.

One unbounded and accumulating, one bounded and wrapping. That asymmetry is real, and it is exactly
what makes them look like different *kinds* of thing and so invites a choice between them. It is not
a reason to pick one: it is the reason **neither alone is the carrier**, since a weld is a conjunction
of one condition per register (`weld_is_both_registers`) — *"the count of conditions is the count of
registers; there is no third and there is no fewer."*

## Honest scope

F (0-sorry, no `native_decide`, this module): the two single-register classes of map; that no member
of either welds its opposing witness; that the contact welds every pair; that the contact is in
neither class; and the assembled elimination.

NOT claimed: anything about which simulator array holds which register. The fork this refutes arose
from an implementation storing the two components in unrelated arrays with no complex structure
joining them; that is a fact about a data layout, not about RET, and no theorem below mentions it.

NOT claimed: any domain content. No domain term occurs in any statement.
-/

import RET.Neuro.TheGateAndTheContactAreOneObject
import RET.Neuro.ConnectionIsAPair
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheCarrierIsBothRegisters

open Complex
open RET.Neuro.PairedSpiralTension
  (Pair tension Welded weld_is_both_registers weld_forces_radial_agreement weld_forces_integer_deck)
open RET.Neuro.ReturnFaceDecidedAtEveryLevel (swapEnds midPair)
open RET.Neuro.TwoRegisterBlockade (radialOnlyPair isometricOnlyPair radial_only isometric_only)
open RET.Neuro.TheGateAndTheContactAreOneObject (the_contact_welds)

/-! ## §1 — the two single-register classes -/

/-- A map **acts only on the radial register** when it leaves both members' isometric coordinates
exactly as it found them. -/
def ActsOnlyOnRadial (C : Pair → Pair) : Prop :=
  ∀ P : Pair, (C P).hi.im = P.hi.im ∧ (C P).lo.im = P.lo.im

/-- A map **acts only on the isometric register** when it leaves both members' radial coordinates
exactly as it found them. -/
def ActsOnlyOnIsometric (C : Pair → Pair) : Prop :=
  ∀ P : Pair, (C P).hi.re = P.hi.re ∧ (C P).lo.re = P.lo.re

/-! ## §2 — neither class welds -/

/-- **F — NO RADIAL-ONLY MAP WELDS.** Whatever `C` does to the radial register, it leaves the
isometric coordinates of `isometricOnlyPair` untouched — and that pair's winding gap is half a pitch,
off the deck. So the weld's isometric conjunct still fails after `C` has acted, and it fails for
*every* such `C`: this is a statement about the class, not about a witness. -/
theorem radial_only_cannot_weld (C : Pair → Pair) (h : ActsOnlyOnRadial C) :
    ¬ Welded (C isometricOnlyPair) := by
  intro hw
  obtain ⟨n, hn⟩ := weld_forces_integer_deck _ hw
  obtain ⟨h1, h2⟩ := h isometricOnlyPair
  rw [h1, h2] at hn
  exact isometric_only.1 ⟨n, hn⟩

/-- **F — AND NO ISOMETRIC-ONLY MAP WELDS.** Dually: `C` leaves the radial coordinates of
`radialOnlyPair` untouched, and those differ by one, so the weld's radial conjunct still fails. -/
theorem isometric_only_cannot_weld (C : Pair → Pair) (h : ActsOnlyOnIsometric C) :
    ¬ Welded (C radialOnlyPair) := by
  intro hw
  have hre := weld_forces_radial_agreement _ hw
  obtain ⟨h1, h2⟩ := h radialOnlyPair
  rw [h1, h2] at hre
  simp [radialOnlyPair] at hre

/-- **F (assembled) — a single-register map fails on the pair its register cannot reach.** Each
class has a pair it provably cannot weld, and the pair is the one blocked in the *other* register. -/
theorem no_single_register_map_welds :
    (∀ C : Pair → Pair, ActsOnlyOnRadial C → ¬ Welded (C isometricOnlyPair)) ∧
    (∀ C : Pair → Pair, ActsOnlyOnIsometric C → ¬ Welded (C radialOnlyPair)) :=
  ⟨radial_only_cannot_weld, isometric_only_cannot_weld⟩

/-! ## §3 — the contact welds everything, and is in neither class -/

/-- **F (re-exported) — the contact welds every pair.** -/
theorem the_contact_welds_everything (P : Pair) : Welded (midPair P) := the_contact_welds P

/-- **F — the contact moves the isometric register**, so it does not act only on the radial. -/
theorem contact_is_not_radial_only : ¬ ActsOnlyOnRadial midPair := by
  intro h
  have h1 := (h ⟨Complex.I, 0⟩).1
  show False
  have : ((Complex.I + 0) / 2).im = (Complex.I : ℂ).im := h1
  simp at this

/-- **F — and it moves the radial register**, so it does not act only on the isometric. -/
theorem contact_is_not_isometric_only : ¬ ActsOnlyOnIsometric midPair := by
  intro h
  have h1 := (h ⟨1, 0⟩).1
  show False
  have : (((1 : ℂ) + 0) / 2).re = (1 : ℂ).re := h1
  norm_num at this

/-- **F — THE CONTACT IS IN NEITHER CLASS.** The fork's two options are both refuted, and the object
that actually welds is outside both of them. -/
theorem the_contact_is_neither_single_register :
    ¬ ActsOnlyOnRadial midPair ∧ ¬ ActsOnlyOnIsometric midPair :=
  ⟨contact_is_not_radial_only, contact_is_not_isometric_only⟩

/-! ## §4 — the elimination -/

/-- **F (capstone) — the carrier is both registers, by elimination over the alternatives.**

(i) No map acting only on the radial register welds `isometricOnlyPair`, and no map acting only on
the isometric register welds `radialOnlyPair` — quantified over **every** such map, not exhibited on
a witness.
(ii) The contact welds **every** pair.
(iii) The contact lies in neither class.

So "radial or isometric" is not a question with an answer: both horns are refuted, and the object
that welds is outside both. The counts and the deck phases are the real and imaginary parts of one
closure coordinate, and `pair_recovered_from_the_four` makes the four registers coordinates rather
than candidates — there is nothing left over for a choice to be about. -/
theorem the_carrier_is_both_registers :
    (∀ C : Pair → Pair, ActsOnlyOnRadial C → ¬ Welded (C isometricOnlyPair)) ∧
    (∀ C : Pair → Pair, ActsOnlyOnIsometric C → ¬ Welded (C radialOnlyPair)) ∧
    (∀ P : Pair, Welded (midPair P)) ∧
    (¬ ActsOnlyOnRadial midPair ∧ ¬ ActsOnlyOnIsometric midPair) :=
  ⟨radial_only_cannot_weld, isometric_only_cannot_weld,
   the_contact_welds_everything, the_contact_is_neither_single_register⟩

/-! ## Axiom footprint -/

#print axioms radial_only_cannot_weld
#print axioms isometric_only_cannot_weld
#print axioms no_single_register_map_welds
#print axioms the_contact_welds_everything
#print axioms contact_is_not_radial_only
#print axioms contact_is_not_isometric_only
#print axioms the_contact_is_neither_single_register
#print axioms the_carrier_is_both_registers

end RET.Neuro.TheCarrierIsBothRegisters
