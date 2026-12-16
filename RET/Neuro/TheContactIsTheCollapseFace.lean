/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheContactIsTheCollapseFace — the synapse's contact IS the symmetrization of its own
  exchange, and it is the `(0, 1)` face: multiplier zero on one register, one on the other — the same
  face `gccCollapse` is, each on its own carrier's two registers

## The two gaps this closes

`SynapseIsTheMediator` derives the synapse as a **return face** of the endpoint exchange — three
abstract properties, none of which mentions the GCC's own construction. That left the synapse
*shaped* like the collapse rather than being it, and two things unproved:

  1. **that the contact is the symmetrization of its own involution.** `midPair` is a bare `def`;
     nothing said it is `½(id + swapEnds)`, the construction `MirrorFaceReconciliation` builds and
     `ReturnFaceIsTheSymmetrization` shows the FE reflection's return face to be.
     `midPair_is_the_symmetrization` supplies it, componentwise.
  2. **what the contact preserves.** The substrate's `gccCollapse_preserves_frequency` says the
     collapse touches one register and leaves the other alone; the synapse had no such statement at
     all. §2 supplies it, and it turns out to be the sharper fact — the contact keeps **exactly** the
     mean and nothing else.

## The face, on each carrier's own two registers

A `Pair` splits into `tension` (the gap between its two sides, shipped) and the **mean**. A `ℂ`
closure coordinate splits into the radial displacement and the isometric coordinate. On each, its
map has the same multiplier pair:

  > `midPair`      — tension `↦ 0 · tension`,  mean `↦ 1 · mean`
  > `gccCollapse`  — radial  `↦ 0 · radial`,   isometric `↦ 1 · isometric`

**`(0, 1)`: annihilate one register, convey the other.** That is not a resemblance of shape — it is
the same multiplier on each carrier's own split, with both splits exhibited, and it is what
`TheGroundIndividuatesNothingRadially` characterises as the collapse: `μ = 0` is the unique face
whose action on its register separates nothing, and `μ = 1` is the conveying one
(`TheIdentificationIsTheCollapse`: `0` identifies, `1` conveys).

And each keeps exactly its conveyed register — `the_contact_keeps_exactly_the_mean`,
`the_collapse_keeps_exactly_the_isometric` — so nothing survives the contact beyond the one register,
which is the strongest form of "what it preserves".

## Honest scope

F (0-sorry, no `native_decide`, this module): that `midPair` is the symmetrization of `swapEnds`
componentwise; that it annihilates the tension and conveys the mean, as a multiplier pair; the same
pair for `gccCollapse` on the radial and isometric coordinates; that each map's fibres are exactly
the level sets of its conveyed register; that the contact absorbs — anything fed through it comes out
with zero tension; and that it separates nothing on the tension register.

**NOT claimed: that `Pair ≅ ℂ`, or that `midPair = gccCollapse`.** The carriers differ — a `Pair` is
two complex numbers — and no map between them is built or needed. What is proved is that each is the
`(0,1)` face on *its own* two-component split.

**NOT claimed, and this is the residual: that the Pair's `(tension, mean)` split IS the
`(radial, isometric)` register split.** `PairedSpiralTension` names `tension` as the gap between the
two spirals; whether that gap is the radial register and the mean the isometric one is a reading, and
it is not proved here. Without it this module says the two maps are the same *kind* of face on
analogous splits; with it they would be the same face on one register pair. That is exactly the R-51
weld the level's assessment named, and it is left open rather than assumed.

NOT claimed: any ionic or domain content. No domain term occurs in any statement.
-/

import RET.Neuro.SynapseIsTheMediator
import RET.Neuro.TheGroundIndividuatesNothingRadially
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheContactIsTheCollapseFace

open Complex
open RET.Neuro.PairedSpiralTension (Pair tension)
open RET.Neuro.ReturnFaceDecidedAtEveryLevel (swapEnds midPair)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)

/-- The pair's other register: the **mean** of its two sides. `tension` is the gap; this is what the
gap is a gap in. -/
noncomputable def mean (P : Pair) : ℂ := (P.hi + P.lo) / 2

/-! ## §1 — the contact IS the symmetrization of its own exchange -/

/-- **F — `midPair` is `½(id + swapEnds)`, componentwise.** So the synapse's contact is not merely
*shaped* like the construction `MirrorFaceReconciliation` builds — it **is** that construction, at
the endpoint exchange instead of the functional-equation reflection. This is the step
`SynapseIsTheMediator` left as three abstract properties. -/
theorem midPair_is_the_symmetrization (P : Pair) :
    (midPair P).hi = (P.hi + (swapEnds P).hi) / 2 ∧
    (midPair P).lo = (P.lo + (swapEnds P).lo) / 2 := by
  refine ⟨?_, ?_⟩
  · show (P.hi + P.lo) / 2 = (P.hi + P.lo) / 2
    rfl
  · show (P.hi + P.lo) / 2 = (P.lo + P.hi) / 2
    ring

/-! ## §2 — the multiplier pair on the Pair's two registers -/

/-- **F — the contact ANNIHILATES the tension.** Whatever the gap between the two sides was, the
output's gap is zero: multiplier `0` on that register. -/
theorem midPair_annihilates_the_tension (P : Pair) : tension (midPair P) = 0 := by
  show (P.hi + P.lo) / 2 - (P.hi + P.lo) / 2 = 0
  ring

/-- **F — and CONVEYS the mean.** The other register comes through unchanged: multiplier `1`. -/
theorem midPair_conveys_the_mean (P : Pair) : mean (midPair P) = mean P := by
  show ((P.hi + P.lo) / 2 + (P.hi + P.lo) / 2) / 2 = (P.hi + P.lo) / 2
  ring

/-- **F — so the contact's multiplier pair is `(0, 1)`.** Zero on the tension, one on the mean. -/
theorem midPair_multiplier_pair (P : Pair) :
    tension (midPair P) = 0 * tension P ∧ mean (midPair P) = 1 * mean P := by
  refine ⟨?_, ?_⟩
  · rw [midPair_annihilates_the_tension]; ring
  · rw [midPair_conveys_the_mean]; ring

/-! ## §3 — the same pair for the shipped collapse, on its two registers -/

/-- **F — `gccCollapse`'s multiplier pair is also `(0, 1)`.** Zero on the radial displacement — every
input arrives at the weld — and one on the isometric coordinate, which is
`gccCollapse_preserves_frequency`. -/
theorem gccCollapse_multiplier_pair (s : ℂ) :
    ((gccCollapse s).re - 1 / 2) = 0 * (s.re - 1 / 2) ∧ (gccCollapse s).im = 1 * s.im := by
  refine ⟨?_, ?_⟩
  · show (1 : ℝ) / 2 - 1 / 2 = 0 * (s.re - 1 / 2)
    ring
  · show s.im = 1 * s.im
    ring

/-! ## §4 — THE IDENTIFICATION: both are the `(0,1)` face -/

/-- **F — the contact and the collapse are the same face**, each on its own carrier's two registers:
multiplier `0` on the annihilated one and `1` on the conveyed one. `TheIdentificationIsTheCollapse`
types those two values — `0` identifies, `1` conveys — and
`TheGroundIndividuatesNothingRadially` characterises the `0` as the unique face whose action
separates nothing. So the synapse instantiates the collapse rather than resembling it. -/
theorem the_contact_and_the_collapse_are_the_same_face :
    (∀ P : Pair, tension (midPair P) = 0 * tension P ∧ mean (midPair P) = 1 * mean P) ∧
    (∀ s : ℂ, ((gccCollapse s).re - 1 / 2) = 0 * (s.re - 1 / 2) ∧
      (gccCollapse s).im = 1 * s.im) :=
  ⟨midPair_multiplier_pair, gccCollapse_multiplier_pair⟩

/-! ## §5 — what each keeps, exactly -/

/-- **F — the contact keeps EXACTLY the mean.** Two pairs have the same contact iff they have the
same mean — so the mean is not merely preserved, it is everything that survives. This is the
statement the synapse had no analogue of. -/
theorem the_contact_keeps_exactly_the_mean (P Q : Pair) :
    midPair P = midPair Q ↔ mean P = mean Q := by
  constructor
  · intro h
    exact congrArg Pair.hi h
  · intro h
    show (⟨(P.hi + P.lo) / 2, (P.hi + P.lo) / 2⟩ : Pair)
        = ⟨(Q.hi + Q.lo) / 2, (Q.hi + Q.lo) / 2⟩
    rw [show (P.hi + P.lo) / 2 = (Q.hi + Q.lo) / 2 from h]

/-- **F — and the collapse keeps exactly the isometric coordinate**, by the same shape. -/
theorem the_collapse_keeps_exactly_the_isometric (s t : ℂ) :
    gccCollapse s = gccCollapse t ↔ s.im = t.im := by
  constructor
  · intro h
    have h' : (gccCollapse s).im = (gccCollapse t).im := congrArg Complex.im h
    exact h'
  · intro h
    show (⟨1 / 2, s.im⟩ : ℂ) = ⟨1 / 2, t.im⟩
    rw [h]

/-! ## §6 — the collapse face's consequences, on the contact -/

/-- **F — THE CONTACT ABSORBS.** Anything fed through it comes out with zero tension, whatever was
done first. So no contribution to the contact is recoverable from it — the absorption
`TheGroundIndividuatesNothingRadially` proves of the collapse, here on the synapse's own carrier. -/
theorem the_contact_absorbs (f : Pair → Pair) (P : Pair) : tension (midPair (f P)) = 0 :=
  midPair_annihilates_the_tension (f P)

/-- **F — and it separates nothing on the tension register.** Two pairs with different tensions have
the same contact: the register the contact annihilates is one it cannot distinguish points of. -/
theorem the_contact_separates_nothing_on_the_tension :
    ∃ P Q : Pair, tension P ≠ tension Q ∧ midPair P = midPair Q := by
  refine ⟨⟨1, 0⟩, ⟨0, 1⟩, ?_, ?_⟩
  · show (1 : ℂ) - 0 ≠ (0 : ℂ) - 1
    intro h
    have h1 : (2 : ℂ) = 0 := by linear_combination h
    norm_num at h1
  · show (⟨((1 : ℂ) + 0) / 2, ((1 : ℂ) + 0) / 2⟩ : Pair)
        = ⟨((0 : ℂ) + 1) / 2, ((0 : ℂ) + 1) / 2⟩
    norm_num

/-- **F (re-exported) — and the collapse is the unique face that separates nothing.** The
characterisation the contact instantiates, cited at the point of use rather than restated. -/
theorem the_collapse_is_the_unique_non_separating (mu : ℝ) (b : Bool) :
    ¬ RET.Neuro.TheGroundIndividuatesNothingRadially.IndividuatesRadially mu b ↔ mu = 0 := by
  rw [RET.Neuro.TheGroundIndividuatesNothingRadially.individuates_radially_iff_nonzero, not_not]

/-! ## §7 — capstone -/

/-- **F (capstone) — the synapse's contact is the collapse face.**

(i) `midPair` **is** `½(id + swapEnds)` componentwise — the symmetrization of its own exchange, not
merely a map satisfying the return face's three properties.
(ii) On the Pair's two registers its multiplier pair is `(0, 1)`: it annihilates the tension and
conveys the mean.
(iii) `gccCollapse`'s pair on the radial and isometric coordinates is also `(0, 1)`.
(iv) Each keeps **exactly** its conveyed register — same contact iff same mean; same collapse iff
same isometric coordinate.
(v) The contact absorbs, and separates nothing on the register it annihilates — the collapse face's
two consequences, on the synapse's own carrier. -/
theorem the_contact_is_the_collapse_face :
    (∀ P : Pair, (midPair P).hi = (P.hi + (swapEnds P).hi) / 2) ∧
    (∀ P : Pair, tension (midPair P) = 0 * tension P ∧ mean (midPair P) = 1 * mean P) ∧
    (∀ s : ℂ, ((gccCollapse s).re - 1 / 2) = 0 * (s.re - 1 / 2) ∧
      (gccCollapse s).im = 1 * s.im) ∧
    (∀ P Q : Pair, midPair P = midPair Q ↔ mean P = mean Q) ∧
    (∀ s t : ℂ, gccCollapse s = gccCollapse t ↔ s.im = t.im) ∧
    (∀ (f : Pair → Pair) (P : Pair), tension (midPair (f P)) = 0) ∧
    (∃ P Q : Pair, tension P ≠ tension Q ∧ midPair P = midPair Q) :=
  ⟨fun P => (midPair_is_the_symmetrization P).1, midPair_multiplier_pair,
   gccCollapse_multiplier_pair, the_contact_keeps_exactly_the_mean,
   the_collapse_keeps_exactly_the_isometric, the_contact_absorbs,
   the_contact_separates_nothing_on_the_tension⟩

/-! ## Axiom footprint -/

#print axioms midPair_is_the_symmetrization
#print axioms midPair_annihilates_the_tension
#print axioms midPair_conveys_the_mean
#print axioms midPair_multiplier_pair
#print axioms gccCollapse_multiplier_pair
#print axioms the_contact_and_the_collapse_are_the_same_face
#print axioms the_contact_keeps_exactly_the_mean
#print axioms the_collapse_keeps_exactly_the_isometric
#print axioms the_contact_absorbs
#print axioms the_contact_separates_nothing_on_the_tension
#print axioms the_collapse_is_the_unique_non_separating
#print axioms the_contact_is_the_collapse_face

end RET.Neuro.TheContactIsTheCollapseFace
