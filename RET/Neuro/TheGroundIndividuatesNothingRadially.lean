/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheGroundIndividuatesNothingRadially — the collapse is the unique face whose radial
  action separates nothing; it absorbs; and it is no composite of faces that do separate

## What this restates, and why it had to move

The bedrock's one previously-derived species-side result ran on a **locus**: `viewsOf IRC_A = ∅`, the
ambient locus individuates no view, so *its occupant cannot be an individuated species*.
`RadialLengthIsNotACouplingDatum` shows radial data is never a locus's — Integration's two shipped
faces sit at two different addresses — so that argument lost its subject. It did not lose its
content.

Restated on faces it needs **no occupant at all**, which is the point: the old form had to speak of
a thing filling a slot, and that was the malformed notion. The new form is a statement about what a
face does.

## The content

A face **individuates radially** when its radial action separates — two inputs at different radial
positions come out at different radial positions (`IndividuatesRadially`). Then:

  · `individuates_radially_iff_nonzero` — a face individuates radially **exactly** when its
    multiplier is non-zero. So among the admitted multipliers there is exactly one that does not:
    the collapse, `μ = 0` (`the_ground_is_the_unique_non_individuating`).
  · `collapse_re` — and it does not merely fail to separate, it is *constant*: every input arrives at
    the weld. Nothing radial about the output records anything about the input.
  · `face_comp_multiplier` — composing faces multiplies their multipliers, so
    `collapse_absorbs`: anything composed with the collapse **is** the collapse. Whatever feeds it,
    the result is the same.
  · `collapse_is_no_composite_of_individuating` — and it is not built out of separating faces
    either, since a product of non-zero reals is non-zero.

Together: **the ground admits no radial individuation of what reaches it.** That is the face-level
form of "individuates nothing," and it is what the locus argument was reaching for.

## Why the radial register is the right scope, and the caveat

A conductance is a magnitude-changer, and magnitude is the radial register **by exclusion**: there
are exactly two registers (`BridgeIsTheSelfDualBody.no_second_binary`), and what a synapse delivers
is isometric only, "never a magnitude" (`EmissionIsIsometric`), with the modulation group
norm-constant (`unit_normSq_four`). So a radial statement is the one that bears on conductance.

The caveat, stated rather than smoothed: the collapse does **not** fail to individuate
isometrically. There are two collapse faces — `face 0 false`, which is the shipped `gccCollapse` and
is isometrically faithful, and `face 0 true`, which is `ambientFace` and additionally rounds onto the
lattice (`isometric_collapse_is_a_separate_matter`). The non-individuation proved here is radial and
is claimed as radial.

## Honest scope

F (0-sorry, no `native_decide`, this module): that the collapse is radially constant; that radial
individuation is exactly non-vanishing multiplier; the uniqueness of the non-individuating face among
admitted multipliers; that composing faces multiplies multipliers; absorption; that the collapse is
no composite of individuating faces; and the isometric caveat.

**NOT claimed: that anything "occupies" this face.** The whole point of the restatement is that no
occupant is needed. Where measurement finds a non-individuated restoring ground, that is where the
shadow falls; the name denotes the bundle and the bundle is proved here. No species is named, and no
step from this to a species is taken.

NOT claimed: any ionic or domain content. No domain term occurs in any statement.
-/

import RET.Neuro.OneFaceQuantisesAndAmplifies
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheGroundIndividuatesNothingRadially

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch)
open RET.Neuro.GeneratedFacesAreSeparatedByTwoColumns
  (face face_re face_im isoPart isoPart_false isoPart_true
   the_other_two_are_identity_and_collapse)

/-! ## §1 — the collapse is radially constant -/

/-- **F — every input arrives at the weld.** The collapse's radial output does not depend on its
radial input at all. -/
theorem collapse_re (b : Bool) (z : ℂ) : (face 0 b z).re = 1 / 2 := by
  rw [face_re]; ring

/-- **F — so it is constant, not merely non-injective.** Any two inputs come out at the same radial
position, whatever they were. -/
theorem collapse_is_radially_constant (b : Bool) (z w : ℂ) :
    (face 0 b z).re = (face 0 b w).re := by
  rw [collapse_re, collapse_re]

/-! ## §2 — radial individuation is exactly a non-vanishing multiplier -/

/-- A face **individuates radially** when its radial action separates: inputs that come out at the
same radial position went in at the same radial position. -/
def IndividuatesRadially (mu : ℝ) (b : Bool) : Prop :=
  ∀ z w : ℂ, (face mu b z).re = (face mu b w).re → z.re = w.re

/-- **F — a face individuates radially exactly when its multiplier is non-zero.** Nothing else about
the face enters: not its leg, not its reading, not its address. -/
theorem individuates_radially_iff_nonzero (mu : ℝ) (b : Bool) :
    IndividuatesRadially mu b ↔ mu ≠ 0 := by
  constructor
  · intro h hmu
    subst hmu
    have hz := h ⟨0, 0⟩ ⟨1, 0⟩ (collapse_is_radially_constant b _ _)
    norm_num at hz
  · intro hmu z w hre
    rw [face_re, face_re] at hre
    have hmul : mu * (z.re - 1 / 2) = mu * (w.re - 1 / 2) := by linarith
    have := mul_left_cancel₀ hmu hmul
    linarith

/-- **F — THE UNIQUENESS. Among the admitted multipliers exactly one fails to individuate**, and it
is the collapse. The conveying multiplier and the generative one both separate; only the identifying
one does not. -/
theorem the_ground_is_the_unique_non_individuating (g : ℝ) (hg : g ≠ 0) (mu : ℝ) (b : Bool)
    (hmu : mu = 0 ∨ mu = 1 ∨ mu = g) :
    ¬ IndividuatesRadially mu b ↔ mu = 0 := by
  rw [individuates_radially_iff_nonzero, not_not]

/-! ## §3 — it absorbs, and is no composite of faces that separate -/

/-- **F — composing faces multiplies their multipliers.** So the radial register composes as a
product, which is what makes the next two statements arithmetic rather than case analysis. -/
theorem face_comp_multiplier (mu1 mu2 : ℝ) (b : Bool) (z : ℂ) :
    (face mu1 b (face mu2 b z)).re - 1 / 2 = (mu1 * mu2) * (z.re - 1 / 2) := by
  rw [face_re, face_re]; ring

/-- **F — THE COLLAPSE ABSORBS.** Whatever is composed with it, on either side, the result is the
collapse: every input still arrives at the weld. So the ground is indifferent to what reaches it,
and no contribution to it is recoverable from it. -/
theorem collapse_absorbs (mu : ℝ) (b : Bool) (z : ℂ) :
    (face 0 b (face mu b z)).re = 1 / 2 ∧ (face mu b (face 0 b z)).re - 1 / 2 = 0 := by
  refine ⟨collapse_re b _, ?_⟩
  rw [face_comp_multiplier]
  ring

/-- **F — and it is no composite of faces that do individuate.** A product of non-zero multipliers
is non-zero, so the collapse cannot be assembled from separating faces: it is not a resultant of
individuated parts. -/
theorem collapse_is_no_composite_of_individuating (mu1 mu2 : ℝ)
    (h1 : mu1 ≠ 0) (h2 : mu2 ≠ 0) : mu1 * mu2 ≠ 0 := mul_ne_zero h1 h2

/-! ## §4 — the caveat: the non-individuation is radial -/

/-- **F — the two collapse faces differ isometrically.** `face 0 false` is the shipped `gccCollapse`,
isometrically faithful; `face 0 true` additionally rounds onto the lattice. So the collapse's failure
to individuate is a fact about the radial register and is claimed as one. -/
theorem isometric_collapse_is_a_separate_matter (z : ℂ) :
    (face 0 false z).im = z.im ∧
    (face 0 true z).im = pitch * (round (z.im / pitch) : ℝ) := by
  constructor
  · rw [face_im, isoPart_false]
  · rw [face_im, isoPart_true]

/-- **F (re-exported) — and `face 0 false` IS the shipped collapse.** So the face called the ground
here is the substrate's own `gccCollapse`, not a new object. -/
theorem the_ground_is_the_shipped_collapse :
    ∀ z : ℂ, face 0 false z = RET.Convergence.GCCSpectralCollapse.gccCollapse z :=
  the_other_two_are_identity_and_collapse.2

/-! ## §5 — capstone -/

/-- **F (capstone) — the ground individuates nothing radially, uniquely, and absorbs.**

(i) The collapse is radially **constant** — every input arrives at the weld, so its output records
nothing about its input.
(ii) A face individuates radially exactly when its multiplier is non-zero, so among the admitted
multipliers exactly one fails to: the collapse.
(iii) Composing faces multiplies multipliers, so the collapse **absorbs** — whatever reaches it, the
result is the collapse, and no contribution is recoverable from it.
(iv) It is nonetheless no composite of individuating faces, since a product of non-zero multipliers
is non-zero.
(v) The claim is radial and is scoped as radial: the two collapse faces differ isometrically, and
the one with the faithful isometric leg is the shipped `gccCollapse`.

No occupant appears anywhere in this, which is the whole difference from the locus form. -/
theorem the_ground_individuates_nothing_radially :
    (∀ (b : Bool) (z w : ℂ), (face 0 b z).re = (face 0 b w).re) ∧
    (∀ (mu : ℝ) (b : Bool), IndividuatesRadially mu b ↔ mu ≠ 0) ∧
    (∀ (g : ℝ), g ≠ 0 → ∀ (mu : ℝ) (b : Bool), (mu = 0 ∨ mu = 1 ∨ mu = g) →
      (¬ IndividuatesRadially mu b ↔ mu = 0)) ∧
    (∀ (mu1 mu2 : ℝ) (b : Bool) (z : ℂ),
      (face mu1 b (face mu2 b z)).re - 1 / 2 = (mu1 * mu2) * (z.re - 1 / 2)) ∧
    (∀ (mu1 mu2 : ℝ), mu1 ≠ 0 → mu2 ≠ 0 → mu1 * mu2 ≠ 0) ∧
    (∀ z : ℂ, (face 0 false z).im = z.im) :=
  ⟨collapse_is_radially_constant, individuates_radially_iff_nonzero,
   fun g hg mu b hmu => the_ground_is_the_unique_non_individuating g hg mu b hmu,
   face_comp_multiplier, collapse_is_no_composite_of_individuating,
   fun z => (isometric_collapse_is_a_separate_matter z).1⟩

/-! ## Axiom footprint -/

#print axioms collapse_re
#print axioms collapse_is_radially_constant
#print axioms individuates_radially_iff_nonzero
#print axioms the_ground_is_the_unique_non_individuating
#print axioms face_comp_multiplier
#print axioms collapse_absorbs
#print axioms collapse_is_no_composite_of_individuating
#print axioms isometric_collapse_is_a_separate_matter
#print axioms the_ground_is_the_shipped_collapse
#print axioms the_ground_individuates_nothing_radially

end RET.Neuro.TheGroundIndividuatesNothingRadially
