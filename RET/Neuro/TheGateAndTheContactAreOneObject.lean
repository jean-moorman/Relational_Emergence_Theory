/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheGateAndTheContactAreOneObject — a pair carries FOUR registers, the contact's
  multiplier on them is `(0, 0, 1, 1)`, and the weld condition reads exactly the two it annihilates:
  the gate and the contact are one object, complementary and exhaustive

## What this builds, and what it replaces

`TheContactIsTheCollapseFace` proves the contact's multiplier pair is `(0, 1)` on `(tension, mean)`
and `gccCollapse`'s is `(0, 1)` on `(radial, isometric)`, and records as its residual *"that the
Pair's `(tension, mean)` split IS the `(radial, isometric)` register split"*.

That residual is not built here, and not because it is hard. **The two splits are decompositions of
different objects and cannot coincide:** `tension` and `mean` are each `ℂ`-valued, so a `Pair` is
four real registers under *two orthogonal splits* — endpointwise (`hi`/`lo` → difference/average)
and componentwise (each `ℂ` → radial/isometric). Asking which one the other *is* asks a pair of
transverse coordinates to be the same coordinate.

They do not identify. They **compose**, and the composite is what this module derives:

```
              radial            isometric
difference    diffRadial        diffIso        ← the weld condition reads these two
mean          meanRadial        meanIso        ← the contact conveys these two
```

## The three results

**1. The four are a faithful coordinate system** (`pair_recovered_from_the_four`). Two pairs agreeing
on all four are equal, because `hi = mean + tension/2` and `lo = mean − tension/2`. So this is a
change of coordinates on `Pair`, not four readings taken off it, and *nothing is left over* — which
is what makes the complementarity below exhaustive rather than merely true.

**2. The contact's multiplier on all four is `(0, 0, 1, 1)`** (`the_contact_on_all_four`). It
annihilates the difference in **both** registers and conveys the mean in **both**. This is the
composite of the two `(0,1)` statements, and it is strictly more than either.

**3. THE WELD — the gate reads exactly what the contact destroys.** `weld_is_both_registers` gives
the weld's two conjuncts as radial agreement and an integer deck gap, which are conditions on
`diffRadial` and `diffIso` and on nothing else (`weld_is_the_difference_registers`,
`the_gate_reads_only_the_difference`). Those are precisely the two the contact zeroes. Hence

  > **`the_contact_welds`** — `Welded (midPair P)` for *every* `P`.

The gate tests whether a pair is weldable; the contact is the act that welds it. They are not two
mechanisms that happen to agree — they are the two halves of one four-register split, one reading the
difference and the other destroying it, with the mean untouched by both.

## Two consequences that bite

**The difference register is anchor-free; the mean carries the registration.** The weld offset
cancels in a difference (`diffRadial_is_anchor_free`: `diffRadial P = radialDisp P.hi − radialDisp
P.lo`) and does not cancel in an average (`meanRadial_carries_the_anchor`). So the gate cannot see
where the weld sits and the conveyed content can — which is why the gate is a *relation* between two
sides and the mean is what crosses.

**No one-sided update is the contact.** The contact moves *both* sides whenever the tension is
non-zero (`the_contact_moves_both_sides`), and no map fixing one side equals it
(`no_one_sided_update_is_the_contact`). An update that advances only the receiving side is therefore
not this object, whatever else it is — `the_contact_does_not_distinguish_the_sides` is a theorem, not
a symmetry that has to be added by a second mechanism.

## Honest scope

F (0-sorry, no `native_decide`, this module): the four registers; their faithfulness as coordinates;
the anchor's cancellation in the difference and its survival in the mean; the contact's multiplier on
all four; that the weld condition is a condition on the two difference registers alone; that the
contact welds every pair; the independence of the four (four witnesses, each moving one coordinate);
that the contact moves both sides; and the refutation of one-sided update.

NOT claimed: that `(tension, mean)` **is** `(radial, isometric)`. The module's position is that the
question is malformed — the splits are transverse — and it derives the composite instead. Nothing
below asserts either split is the other.

NOT claimed: any domain content. No domain term occurs in any statement.
-/

import RET.Neuro.TheContactIsTheCollapseFace
import RET.Convergence.GranularAmbientViewAsPointing
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheGateAndTheContactAreOneObject

open Complex
open RET.Neuro.PairedSpiralTension (Pair tension Welded welded_iff_deck weld_is_both_registers)
open RET.Neuro.ReturnFaceDecidedAtEveryLevel (swapEnds midPair)
open RET.Neuro.TheContactIsTheCollapseFace
  (mean midPair_annihilates_the_tension midPair_conveys_the_mean the_contact_keeps_exactly_the_mean)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp)

/-! ## §1 — the four registers: two splits, transverse -/

/-- The **difference register, radially**: the gap between the two sides' radial coordinates. -/
def diffRadial (P : Pair) : ℝ := (tension P).re

/-- The **difference register, isometrically**: the gap between the two sides' windings. -/
def diffIso (P : Pair) : ℝ := (tension P).im

/-- The **mean register, radially**. -/
noncomputable def meanRadial (P : Pair) : ℝ := (mean P).re

/-- The **mean register, isometrically**. -/
noncomputable def meanIso (P : Pair) : ℝ := (mean P).im

theorem diffRadial_eq (P : Pair) : diffRadial P = P.hi.re - P.lo.re := rfl

theorem diffIso_eq (P : Pair) : diffIso P = P.hi.im - P.lo.im := rfl

/-- The mean's components, on the reals. Complex division by `2` is not componentwise by
definitional unfolding — it goes through the inverse — so the two `mean` registers need this step
where the two `tension` ones do not. -/
theorem meanRadial_eq (P : Pair) : meanRadial P = (P.hi.re + P.lo.re) / 2 := by
  show ((P.hi + P.lo) / 2).re = (P.hi.re + P.lo.re) / 2
  simp [Complex.div_ofNat_re]

theorem meanIso_eq (P : Pair) : meanIso P = (P.hi.im + P.lo.im) / 2 := by
  show ((P.hi + P.lo) / 2).im = (P.hi.im + P.lo.im) / 2
  simp [Complex.div_ofNat_im]

/-! ## §2 — the four are a faithful coordinate system -/

/-- **F — each side is recovered from the mean and the tension.** -/
theorem hi_from_mean_and_tension (P : Pair) : P.hi = mean P + tension P / 2 := by
  unfold mean tension; ring

/-- **F — and the other likewise.** -/
theorem lo_from_mean_and_tension (P : Pair) : P.lo = mean P - tension P / 2 := by
  unfold mean tension; ring

/-- **F — a pair is determined by its tension and its mean.** -/
theorem pair_eq_of_tension_and_mean {P Q : Pair}
    (ht : tension P = tension Q) (hm : mean P = mean Q) : P = Q := by
  cases P with
  | mk phi plo =>
    cases Q with
    | mk qhi qlo =>
      have h1 : (⟨phi, plo⟩ : Pair).hi = (⟨qhi, qlo⟩ : Pair).hi := by
        rw [hi_from_mean_and_tension, hi_from_mean_and_tension, ht, hm]
      have h2 : (⟨phi, plo⟩ : Pair).lo = (⟨qhi, qlo⟩ : Pair).lo := by
        rw [lo_from_mean_and_tension, lo_from_mean_and_tension, ht, hm]
      simp only [Pair.mk.injEq]
      exact ⟨h1, h2⟩

/-- **F — THE FOUR ARE COORDINATES.** Two pairs agreeing on all four registers are equal, so the
split is a change of coordinates on `Pair` and not four readings taken off it. This is what makes the
complementarity of §5 *exhaustive*: there is no fifth thing for the contact to have left over. -/
theorem pair_recovered_from_the_four (P Q : Pair) :
    P = Q ↔ (diffRadial P = diffRadial Q ∧ diffIso P = diffIso Q ∧
             meanRadial P = meanRadial Q ∧ meanIso P = meanIso Q) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨hdr, hdi, hmr, hmi⟩
    exact pair_eq_of_tension_and_mean (Complex.ext hdr hdi) (Complex.ext hmr hmi)

/-! ## §3 — the anchor cancels in the difference and survives in the mean -/

/-- **F — the difference register is ANCHOR-FREE.** The weld offset `½` that `radialDisp` subtracts
cancels in a difference, so the gap between two radial coordinates does not depend on where the weld
sits. This is why the gate is a relation between two sides rather than a reading of either. -/
theorem diffRadial_is_anchor_free (P : Pair) :
    diffRadial P = radialDisp P.hi - radialDisp P.lo := by
  show P.hi.re - P.lo.re = (P.hi.re - 1 / 2) - (P.lo.re - 1 / 2)
  ring

/-- **F — and the mean register CARRIES the anchor.** Averaging the two radial displacements does
not cancel the offset: the mean knows where the weld is. So the register the contact conveys is the
one carrying the registration, and the register it destroys is the one that does not. -/
theorem meanRadial_carries_the_anchor (P : Pair) :
    (radialDisp P.hi + radialDisp P.lo) / 2 = meanRadial P - 1 / 2 := by
  rw [meanRadial_eq]
  show ((P.hi.re - 1 / 2) + (P.lo.re - 1 / 2)) / 2 = (P.hi.re + P.lo.re) / 2 - 1 / 2
  ring

/-! ## §4 — the contact's multiplier on all four: `(0, 0, 1, 1)` -/

/-- **F — the contact annihilates the difference, radially.** -/
theorem contact_zeroes_diffRadial (P : Pair) : diffRadial (midPair P) = 0 * diffRadial P := by
  show (tension (midPair P)).re = 0 * diffRadial P
  rw [midPair_annihilates_the_tension]
  simp

/-- **F — and isometrically.** The gap goes to zero in *both* registers, which neither `(0,1)`
statement alone says. -/
theorem contact_zeroes_diffIso (P : Pair) : diffIso (midPair P) = 0 * diffIso P := by
  show (tension (midPair P)).im = 0 * diffIso P
  rw [midPair_annihilates_the_tension]
  simp

/-- **F — the contact conveys the mean, radially.** -/
theorem contact_conveys_meanRadial (P : Pair) : meanRadial (midPair P) = 1 * meanRadial P := by
  show (mean (midPair P)).re = 1 * meanRadial P
  rw [midPair_conveys_the_mean]
  simp [meanRadial]

/-- **F — and isometrically.** -/
theorem contact_conveys_meanIso (P : Pair) : meanIso (midPair P) = 1 * meanIso P := by
  show (mean (midPair P)).im = 1 * meanIso P
  rw [midPair_conveys_the_mean]
  simp [meanIso]

/-- **F — THE COMPOSITE. The contact's multiplier on the four registers is `(0, 0, 1, 1)`.**
Zero on the difference in both registers, one on the mean in both. This is the composite of the two
`(0,1)` statements across the two transverse splits, and it is strictly stronger than either. -/
theorem the_contact_on_all_four (P : Pair) :
    diffRadial (midPair P) = 0 * diffRadial P ∧
    diffIso (midPair P) = 0 * diffIso P ∧
    meanRadial (midPair P) = 1 * meanRadial P ∧
    meanIso (midPair P) = 1 * meanIso P :=
  ⟨contact_zeroes_diffRadial P, contact_zeroes_diffIso P,
   contact_conveys_meanRadial P, contact_conveys_meanIso P⟩

/-! ## §5 — THE WELD: the gate reads exactly the two registers the contact annihilates -/

/-- **F — the weld condition is a condition on the two DIFFERENCE registers.** Radial agreement is
`diffRadial = 0` and the deck condition is `diffIso` an integer multiple of the pitch; neither
mentions the mean. This is `weld_is_both_registers`, stated in the four-register coordinates. -/
theorem weld_is_the_difference_registers (P : Pair) (h : Welded P) :
    diffRadial P = 0 ∧
    ∃ n : ℤ, diffIso P =
      (n : ℝ) * RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch := by
  obtain ⟨hr, hi⟩ := weld_is_both_registers P h
  refine ⟨?_, hi⟩
  show P.hi.re - P.lo.re = 0
  rw [hr]; ring

/-- **F — and the gate cannot see the mean at all.** Two pairs agreeing on both difference registers
are welded together or not at all, whatever their means. So the weld condition is a function of
exactly `(diffRadial, diffIso)`. -/
theorem the_gate_reads_only_the_difference (P Q : Pair)
    (hr : diffRadial P = diffRadial Q) (hi : diffIso P = diffIso Q) :
    Welded P ↔ Welded Q := by
  have ht : tension P = tension Q := Complex.ext hr hi
  rw [welded_iff_deck, welded_iff_deck, ht]

/-- **F — THE CONTACT WELDS EVERY PAIR.** Its tension is zero, and zero is on the deck at `n = 0`.
So the contact does not merely *satisfy* the weld condition on favourable inputs — it *achieves* the
weld on every input whatsoever. The gate tests weldability; the contact is the act that welds. -/
theorem the_contact_welds (P : Pair) : Welded (midPair P) := by
  rw [welded_iff_deck]
  refine ⟨0, ?_⟩
  rw [midPair_annihilates_the_tension]
  simp

/-- **F (assembled) — THE GATE AND THE CONTACT ARE ONE OBJECT.**

(i) The four registers are coordinates: nothing is left over.
(ii) The weld condition is a function of the two difference registers alone.
(iii) The contact annihilates exactly those two, and conveys exactly the other two.
(iv) Hence the contact welds every pair.

Complementary and exhaustive: one half of the split is what the gate reads, the other half is what
survives contact, and there is no third part of a pair for either to have missed. -/
theorem the_gate_and_the_contact_are_one_object :
    (∀ P Q : Pair, P = Q ↔ (diffRadial P = diffRadial Q ∧ diffIso P = diffIso Q ∧
        meanRadial P = meanRadial Q ∧ meanIso P = meanIso Q)) ∧
    (∀ P Q : Pair, diffRadial P = diffRadial Q → diffIso P = diffIso Q → (Welded P ↔ Welded Q)) ∧
    (∀ P : Pair, diffRadial (midPair P) = 0 * diffRadial P ∧
        diffIso (midPair P) = 0 * diffIso P ∧
        meanRadial (midPair P) = 1 * meanRadial P ∧
        meanIso (midPair P) = 1 * meanIso P) ∧
    (∀ P : Pair, Welded (midPair P)) :=
  ⟨pair_recovered_from_the_four, the_gate_reads_only_the_difference,
   the_contact_on_all_four, the_contact_welds⟩

/-! ## §6 — the four are independent, so the split is genuinely four-dimensional -/

/-- **F — a pair moving only the radial difference.** -/
theorem witness_diffRadial :
    diffRadial ⟨1, -1⟩ = 2 ∧ diffIso ⟨1, -1⟩ = 0 ∧
    meanRadial ⟨1, -1⟩ = 0 ∧ meanIso ⟨1, -1⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [diffRadial_eq, diffIso_eq, meanRadial_eq, meanIso_eq]

/-- **F — a pair moving only the isometric difference.** -/
theorem witness_diffIso :
    diffRadial ⟨Complex.I, -Complex.I⟩ = 0 ∧ diffIso ⟨Complex.I, -Complex.I⟩ = 2 ∧
    meanRadial ⟨Complex.I, -Complex.I⟩ = 0 ∧ meanIso ⟨Complex.I, -Complex.I⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [diffRadial_eq, diffIso_eq, meanRadial_eq, meanIso_eq]

/-- **F — a pair moving only the radial mean.** -/
theorem witness_meanRadial :
    diffRadial ⟨1, 1⟩ = 0 ∧ diffIso ⟨1, 1⟩ = 0 ∧
    meanRadial ⟨1, 1⟩ = 1 ∧ meanIso ⟨1, 1⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [diffRadial_eq, diffIso_eq, meanRadial_eq, meanIso_eq]

/-- **F — a pair moving only the isometric mean.** -/
theorem witness_meanIso :
    diffRadial ⟨Complex.I, Complex.I⟩ = 0 ∧ diffIso ⟨Complex.I, Complex.I⟩ = 0 ∧
    meanRadial ⟨Complex.I, Complex.I⟩ = 0 ∧ meanIso ⟨Complex.I, Complex.I⟩ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [diffRadial_eq, diffIso_eq, meanRadial_eq, meanIso_eq]

/-- **F — so the split is genuinely four-dimensional.** Each register is moved by a pair that leaves
the other three at zero: the coordinates are independent, and the `(0,0,1,1)` multiplier is a
statement about four separable things rather than two restated twice. -/
theorem the_four_are_independent :
    (diffRadial ⟨1, -1⟩ = 2 ∧ diffIso ⟨1, -1⟩ = 0) ∧
    (diffRadial ⟨Complex.I, -Complex.I⟩ = 0 ∧ diffIso ⟨Complex.I, -Complex.I⟩ = 2) ∧
    (meanRadial ⟨1, 1⟩ = 1 ∧ meanIso ⟨1, 1⟩ = 0) ∧
    (meanRadial ⟨Complex.I, Complex.I⟩ = 0 ∧ meanIso ⟨Complex.I, Complex.I⟩ = 1) :=
  ⟨⟨witness_diffRadial.1, witness_diffRadial.2.1⟩,
   ⟨witness_diffIso.1, witness_diffIso.2.1⟩,
   ⟨witness_meanRadial.2.2.1, witness_meanRadial.2.2.2⟩,
   ⟨witness_meanIso.2.2.1, witness_meanIso.2.2.2⟩⟩

/-! ## §7 — the contact moves BOTH sides, so no one-sided update is it -/

/-- **F — the contact moves both sides whenever there is a gap to close.** If the tension is
non-zero, neither side survives contact unchanged. -/
theorem the_contact_moves_both_sides (P : Pair) (h : tension P ≠ 0) :
    (midPair P).hi ≠ P.hi ∧ (midPair P).lo ≠ P.lo := by
  constructor
  · intro hc
    apply h
    have : (P.hi + P.lo) / 2 = P.hi := hc
    show P.hi - P.lo = 0
    linear_combination (-2 : ℂ) * this
  · intro hc
    apply h
    have : (P.hi + P.lo) / 2 = P.lo := hc
    show P.hi - P.lo = 0
    linear_combination (2 : ℂ) * this

/-- **F — AND NO ONE-SIDED UPDATE IS THE CONTACT.** There is a pair no map fixing the first side can
send where the contact sends it. An update that advances only the receiving side is therefore not
this object — the symmetry is a theorem about the contact, not a second mechanism to be added
alongside it. -/
theorem no_one_sided_update_is_the_contact :
    ∃ P : Pair, ∀ x : ℂ, midPair P ≠ ⟨P.hi, x⟩ := by
  refine ⟨⟨1, 0⟩, fun x hc => ?_⟩
  have h1 : ((1 : ℂ) + 0) / 2 = 1 := congrArg Pair.hi hc
  norm_num at h1

/-- **F (re-exported) — and what survives is exactly the mean.** Two pairs have the same contact iff
they have the same mean, so the conveyed content is neither more nor less than the two mean
registers. -/
theorem the_contact_keeps_the_mean_exactly (P Q : Pair) :
    midPair P = midPair Q ↔ mean P = mean Q :=
  the_contact_keeps_exactly_the_mean P Q

/-! ## §8 — capstone -/

/-- **F (capstone) — the gate and the contact are one object, on four registers.**

(i) A `Pair` carries **four** real registers under two transverse splits — endpointwise into
difference and mean, componentwise into radial and isometric. They do not identify; they compose.
(ii) The four are coordinates: a pair is recovered from them, so nothing is left over.
(iii) The weld offset cancels in the difference and survives in the mean: the gate is anchor-free,
the conveyed content carries the registration.
(iv) The contact's multiplier on the four is `(0, 0, 1, 1)` — the difference annihilated in both
registers, the mean conveyed in both.
(v) The weld condition is a function of the two difference registers alone, and those are exactly the
two the contact annihilates. Hence the contact welds **every** pair: the gate tests weldability and
the contact performs the weld.
(vi) The four registers are independent, and the contact moves **both** sides — so no one-sided
update is this object. -/
theorem the_gate_and_the_contact_are_one_object_capstone :
    (∀ P Q : Pair, P = Q ↔ (diffRadial P = diffRadial Q ∧ diffIso P = diffIso Q ∧
        meanRadial P = meanRadial Q ∧ meanIso P = meanIso Q)) ∧
    (∀ P : Pair, diffRadial P = radialDisp P.hi - radialDisp P.lo) ∧
    (∀ P : Pair, (radialDisp P.hi + radialDisp P.lo) / 2 = meanRadial P - 1 / 2) ∧
    (∀ P : Pair, diffRadial (midPair P) = 0 * diffRadial P ∧
        diffIso (midPair P) = 0 * diffIso P ∧
        meanRadial (midPair P) = 1 * meanRadial P ∧
        meanIso (midPair P) = 1 * meanIso P) ∧
    (∀ P Q : Pair, diffRadial P = diffRadial Q → diffIso P = diffIso Q → (Welded P ↔ Welded Q)) ∧
    (∀ P : Pair, Welded (midPair P)) ∧
    (∀ P : Pair, tension P ≠ 0 → (midPair P).hi ≠ P.hi ∧ (midPair P).lo ≠ P.lo) ∧
    (∃ P : Pair, ∀ x : ℂ, midPair P ≠ ⟨P.hi, x⟩) :=
  ⟨pair_recovered_from_the_four, diffRadial_is_anchor_free, meanRadial_carries_the_anchor,
   the_contact_on_all_four, the_gate_reads_only_the_difference, the_contact_welds,
   the_contact_moves_both_sides, no_one_sided_update_is_the_contact⟩

/-! ## Axiom footprint -/

#print axioms hi_from_mean_and_tension
#print axioms lo_from_mean_and_tension
#print axioms pair_eq_of_tension_and_mean
#print axioms pair_recovered_from_the_four
#print axioms diffRadial_is_anchor_free
#print axioms meanRadial_carries_the_anchor
#print axioms contact_zeroes_diffRadial
#print axioms contact_zeroes_diffIso
#print axioms contact_conveys_meanRadial
#print axioms contact_conveys_meanIso
#print axioms the_contact_on_all_four
#print axioms weld_is_the_difference_registers
#print axioms the_gate_reads_only_the_difference
#print axioms the_contact_welds
#print axioms the_gate_and_the_contact_are_one_object
#print axioms the_four_are_independent
#print axioms the_contact_moves_both_sides
#print axioms no_one_sided_update_is_the_contact
#print axioms the_gate_and_the_contact_are_one_object_capstone

end RET.Neuro.TheGateAndTheContactAreOneObject
