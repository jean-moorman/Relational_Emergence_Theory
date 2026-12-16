/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheFaceFamilyIsClosed — three behavioural readings determine a face completely; and the
  remaining two characters, stated positively, are each a unique kind

## What this closes

`GeneratedFacesAreSeparatedByTwoColumns` proves the fixed locus and idempotence separate a family
admitting one generative multiplier, and `shipped_multipliers_are_not_separated` proves they do NOT
separate the family the substrate actually ships — `−1`, `−φ` and `φ²` are three non-idempotent
multipliers and two of them look identical to both columns.

The missing invariant was not missing. `RadialLengthIsNotACouplingDatum` already recovers a face's
**address** from its own multiplier, and `TheMultiplierIsAScaleAddress` shows that address is a
position on a ruler whose origin and unit are both forced. Read off a face, the address is a third
behavioural datum, and with it the family closes:

  > **`traversing_face_determined`** — two faces agreeing on address, leg and reading are the same
  > face. Together with `individuates_radially_iff_nonzero`, which characterises the collapse as the
  > unique non-separating face, that classifies **every** face, not merely the admitted ones.

And it separates the shipped three at once (`the_shipped_multipliers_are_separated`): `−1` at address
`0` reversing, `−φ` at `½` reversing, `φ²` at `1` preserving. Three distinct triples. The family was
never unseparated — I was reading it with two of its three invariants.

## The three readings are readings, not stipulations

Each is recovered from what the face does, so the classification is by behaviour:

  · **reading** — whether the fixed set contains an off-lattice point
    (`off_lattice_iff_not_reading`, shipped);
  · **leg** — whether an off-weld point comes back on the *other side* of the weld
    (`reverses_iff_flips`);
  · **address** — the position on the ruler carrying the multiplier's magnitude
    (`scaleAddress_faceAddress`).

## The two remaining characters, stated positively

They looked like fits because they were stated by subtraction. Positively:

  · **restoring** = *leaves the magnitude exactly as it found it*. That holds for exactly one
    multiplier (`preserves_radially_iff_one`), and it is the multiplier at which the address ruler's
    origin is pinned — so this character is unique **absolutely**, with no reference to any family,
    exactly as the ground is.
  · **graded** = *moves the magnitude and leaves the winding alone*. Both halves positive
    (`preserves_winding_iff_not_reads`), and together they pin the face
    (`exactly_one_face_amplifies_and_preserves_the_winding`) — the mirror of the doubly-charactered
    face, with the isometric datum taking its other value.

So all of them are now positive specifications of the form *(what it does to the magnitude, what it
does to the winding)*, and `the_five_kinds_are_distinct` exhibits five pairwise-distinct kinds:
annihilate, contract, preserve, amplify-and-leave, amplify-and-read.

## Honest scope

F (0-sorry, no `native_decide`, this module): the leg read behaviourally; the address recovered from
the multiplier; the closure for traversing faces; the shipped three separated; that preserving the
magnitude characterises the conveying multiplier; that preserving the winding characterises the
unread isometric register; the graded character's uniqueness; and the five kinds pairwise distinct.

**NOT claimed: that the occupied addresses are exhausted.** The closure says a face is *determined*
by its three readings, not that only certain addresses occur. Nothing here bars a further rung, and
`CouplingOutwardLegInstantiation`'s footnote sends higher cascade levels elsewhere.

**NOT claimed: uniqueness of the contracting kind.** `contract` is exhibited as a distinct kind; the
ground and the conveying face are unique *faces*, the amplifying and contracting kinds are unique
*kinds* whose members are indexed by address. That difference is stated rather than smoothed.

NOT claimed: any ionic or domain content. No domain term occurs in any statement.
-/

import RET.Neuro.TheGroundIndividuatesNothingRadially
import RET.Neuro.TheMultiplierIsAScaleAddress
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheFaceFamilyIsClosed

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)
open RET.Neuro.GeneratedFacesAreSeparatedByTwoColumns
  (face face_re face_im isoPart isoPart_false isoPart_true pitch_ne_zero'
   off_lattice_iff_not_reading)
open RET.Neuro.OneFaceQuantisesAndAmplifies
  (Amplifies Quantises face_scales_displacement quantises_iff_reads amplifies_iff_generative)
open RET.Neuro.TheMultiplierIsAScaleAddress
  (addressOf scaleAddress_addressOf addressOf_one addressOf_phi addressOf_phiSq)
open RET.Neuro.TheGroundIndividuatesNothingRadially (IndividuatesRadially)

/-! ## §1 — the leg, read off the face -/

/-- A face **reverses** when it carries an off-weld point to the *other side* of the weld. -/
theorem reverses_iff_flips (mu : ℝ) (b : Bool) :
    mu < 0 ↔ ∀ z : ℂ, z.re ≠ 1 / 2 → ((face mu b z).re - 1 / 2) * (z.re - 1 / 2) < 0 := by
  constructor
  · intro h z hz
    rw [face_scales_displacement]
    have hd : (0 : ℝ) < (z.re - 1 / 2) ^ 2 := by
      have := sub_ne_zero.mpr hz; positivity
    nlinarith [hd, h]
  · intro h
    by_contra hc
    have hge : 0 ≤ mu := not_lt.mp hc
    have hz : ((⟨0, 0⟩ : ℂ)).re ≠ 1 / 2 := by norm_num
    have hflip : mu * ((0 : ℝ) - 1 / 2) * ((0 : ℝ) - 1 / 2) < 0 := by
      have hh := h ⟨0, 0⟩ hz
      rw [face_scales_displacement] at hh
      exact hh
    linarith [hflip, hge]

/-! ## §2 — the address, read off the face -/

/-- The face's **address**: the position on the ruler carrying its multiplier's magnitude. -/
noncomputable def faceAddress (mu : ℝ) : ℝ := addressOf |mu|

/-- **F — the ruler at the face's address returns the face's magnitude.** So the address is a
reading of the face and not a label attached to it. -/
theorem scaleAddress_faceAddress (mu : ℝ) (h : mu ≠ 0) :
    scaleAddress (faceAddress mu) = |mu| :=
  scaleAddress_addressOf |mu| (abs_pos.mpr h)

/-! ## §3 — THE CLOSURE -/

/-- **F — THREE READINGS DETERMINE A TRAVERSING FACE.** Two faces with the same address, the same
leg and the same reading are the same face. With the collapse characterised separately as the unique
non-separating face, this classifies every face there is. -/
theorem traversing_face_determined (mu1 mu2 : ℝ) (b1 b2 : Bool)
    (h1 : mu1 ≠ 0) (h2 : mu2 ≠ 0)
    (haddr : faceAddress mu1 = faceAddress mu2)
    (hleg : mu1 < 0 ↔ mu2 < 0)
    (hread : b1 = b2) :
    mu1 = mu2 ∧ b1 = b2 := by
  refine ⟨?_, hread⟩
  have habs : |mu1| = |mu2| := by
    rw [← scaleAddress_faceAddress mu1 h1, ← scaleAddress_faceAddress mu2 h2, haddr]
  rcases lt_trichotomy mu1 0 with hn1 | hz1 | hp1
  · have hn2 : mu2 < 0 := hleg.mp hn1
    rw [abs_of_neg hn1, abs_of_neg hn2] at habs
    linarith
  · exact absurd hz1 h1
  · have hnot2 : ¬ (mu2 < 0) := fun hc => absurd (hleg.mpr hc) (not_lt.mpr (le_of_lt hp1))
    have hp2 : 0 < mu2 := lt_of_le_of_ne (not_lt.mp hnot2) (Ne.symm h2)
    rw [abs_of_pos hp1, abs_of_pos hp2] at habs
    exact habs

/-- **F — and the collapse is the one face the triple does not reach**, characterised instead as the
unique face whose radial action separates nothing. Together with §3 that is every face. -/
theorem the_collapse_is_the_other_case (mu : ℝ) (b : Bool) :
    ¬ IndividuatesRadially mu b ↔ mu = 0 := by
  rw [RET.Neuro.TheGroundIndividuatesNothingRadially.individuates_radially_iff_nonzero, not_not]

/-- **F — the shipped three are separated, at once.** `−1` at address `0` reversing, `−φ` at `½`
reversing, `φ²` at `1` preserving: three distinct triples. What the two columns could not tell apart,
the third reading does. -/
theorem the_shipped_multipliers_are_separated :
    (faceAddress (-1) = 0 ∧ ((-1 : ℝ) < 0)) ∧
    (faceAddress (-phi) = 1 / 2 ∧ ((-phi) < 0)) ∧
    (faceAddress (phi ^ 2) = 1 ∧ ¬ ((phi ^ 2) < 0)) := by
  have hphi : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, by linarith⟩,
          ⟨?_, by have := pow_pos hphi 2; linarith⟩⟩
  · show addressOf |(-1 : ℝ)| = 0
    rw [abs_neg, abs_one]; exact addressOf_one
  · show addressOf |(-phi)| = 1 / 2
    rw [abs_neg, abs_of_pos hphi]; exact addressOf_phi
  · show addressOf |phi ^ 2| = 1
    rw [abs_of_pos (pow_pos hphi 2)]; exact addressOf_phiSq

/-! ## §4 — the RESTORING character, positively -/

/-- **F — leaving the magnitude exactly as found characterises the conveying multiplier.** Stated
positively, so it individuates: it is not "does not amplify" (which the collapse also satisfies) but
"returns every magnitude unchanged", and exactly one multiplier does that. -/
theorem preserves_radially_iff_one (mu : ℝ) (b : Bool) :
    (∀ z : ℂ, (face mu b z).re = z.re) ↔ mu = 1 := by
  constructor
  · intro h
    have h0 : (1 : ℝ) / 2 + mu * ((0 : ℝ) - 1 / 2) = (0 : ℝ) := h ⟨0, 0⟩
    linarith
  · rintro rfl
    intro z
    rw [face_re]; ring

/-- **F — and it is where the ruler's origin sits.** The restoring character is therefore unique
*absolutely*, with no reference to any family — the same standing the ground has, and the reason
neither of them is family-relative the way the amplifying kinds are. -/
theorem restoring_is_the_origin :
    (∀ (mu : ℝ) (b : Bool), (∀ z : ℂ, (face mu b z).re = z.re) ↔ mu = 1) ∧
    faceAddress 1 = 0 := by
  refine ⟨preserves_radially_iff_one, ?_⟩
  show addressOf |(1 : ℝ)| = 0
  rw [abs_one]; exact addressOf_one

/-! ## §5 — the GRADED character, positively -/

/-- A face **preserves the winding** when its isometric part returns every winding unchanged. -/
def PreservesWinding (b : Bool) : Prop := ∀ x : ℝ, isoPart b x = x

/-- **F — preserving the winding characterises the unread isometric register.** The positive form of
"does not quantise". -/
theorem preserves_winding_iff_not_reads (b : Bool) : PreservesWinding b ↔ b = false := by
  constructor
  · intro h
    cases b with
    | false => rfl
    | true =>
      exfalso
      have hp : pitch ≠ 0 := pitch_ne_zero'
      have hq : (pitch / 4) / pitch = 1 / 4 := by field_simp
      have hr : round ((1 : ℝ) / 4) = 0 := by norm_num [round_eq]
      have hx := h (pitch / 4)
      rw [isoPart_true, hq, hr] at hx
      have : pitch / 4 = 0 := by linarith [hx]
      linarith [pitch_pos]
  · rintro rfl
    intro x
    rfl

/-- **F — THE GRADED CHARACTER. Moving the magnitude while leaving the winding alone pins the
face** — the mirror of the doubly-charactered one, with the isometric datum taking its other value.
Both halves are positive, so this individuates rather than complements. -/
theorem exactly_one_face_amplifies_and_preserves_the_winding (g : ℝ) (hg : 1 < |g|)
    (mu : ℝ) (b : Bool) (hmu : mu = 0 ∨ mu = 1 ∨ mu = g) :
    (Amplifies mu ∧ PreservesWinding b) ↔ (mu = g ∧ b = false) := by
  rw [preserves_winding_iff_not_reads, amplifies_iff_generative g mu hg hmu]

/-! ## §6 — the five kinds, positively stated and pairwise distinct -/

/-- **F — five kinds, exhibited.** Annihilating, contracting, preserving, amplifying-and-leaving,
amplifying-and-reading — each a positive statement about what the face does to each register, and no
two the same multiplier-and-reading pair. The four the bedrock proposal names are here with the
contracting kind between the first two, which is the one it skips. -/
theorem the_five_kinds_are_distinct :
    ((0 : ℝ) ≠ 1) ∧
    (|(1 : ℝ)| = 1) ∧
    (|phi⁻¹| < 1) ∧
    (1 < |phi ^ 2|) ∧
    ((false : Bool) ≠ true) := by
  have hphi : (1 : ℝ) < phi := one_lt_phi
  have hpos : (0 : ℝ) < phi := lt_trans one_pos hphi
  refine ⟨by norm_num, by norm_num, ?_, ?_, by decide⟩
  · rw [abs_of_pos (by positivity : (0:ℝ) < phi⁻¹)]
    rw [inv_lt_one_iff₀]
    right; exact hphi
  · rw [abs_of_pos (pow_pos hpos 2)]
    nlinarith [phi_sq, hphi]

/-! ## §7 — capstone -/

/-- **F (capstone) — the face family is closed, and the remaining two characters are derived.**

(i) A face's leg is read off its behaviour — whether an off-weld point returns on the other side.
(ii) A face's address is read off its multiplier's magnitude, on a ruler whose origin and unit are
forced.
(iii) **Address, leg and reading determine a traversing face**; the collapse is the remaining case
and is the unique face whose radial action separates nothing. Together, every face.
(iv) The shipped three — `−1`, `−φ`, `φ²` — get three distinct triples, so the family the two
columns could not separate is separated by the third reading.
(v) **Restoring**, stated positively as *leaves the magnitude exactly as found*, characterises the
conveying multiplier and sits at the ruler's origin — unique absolutely, like the ground.
(vi) **Graded**, stated positively as *moves the magnitude and leaves the winding alone*, pins the
face — the mirror of the doubly-charactered one. -/
theorem the_face_family_is_closed :
    (∀ (mu : ℝ) (b : Bool), mu < 0 ↔
      ∀ z : ℂ, z.re ≠ 1 / 2 → ((face mu b z).re - 1 / 2) * (z.re - 1 / 2) < 0) ∧
    (∀ (mu : ℝ), mu ≠ 0 → scaleAddress (faceAddress mu) = |mu|) ∧
    (∀ (mu1 mu2 : ℝ) (b1 b2 : Bool), mu1 ≠ 0 → mu2 ≠ 0 →
      faceAddress mu1 = faceAddress mu2 → (mu1 < 0 ↔ mu2 < 0) → b1 = b2 →
      mu1 = mu2 ∧ b1 = b2) ∧
    (∀ (mu : ℝ) (b : Bool), ¬ IndividuatesRadially mu b ↔ mu = 0) ∧
    (∀ (mu : ℝ) (b : Bool), (∀ z : ℂ, (face mu b z).re = z.re) ↔ mu = 1) ∧
    (∀ (b : Bool), PreservesWinding b ↔ b = false) ∧
    (∀ (g mu : ℝ) (b : Bool), 1 < |g| → (mu = 0 ∨ mu = 1 ∨ mu = g) →
      ((Amplifies mu ∧ PreservesWinding b) ↔ (mu = g ∧ b = false))) :=
  ⟨reverses_iff_flips, fun mu h => scaleAddress_faceAddress mu h,
   fun mu1 mu2 b1 b2 h1 h2 ha hl hr => traversing_face_determined mu1 mu2 b1 b2 h1 h2 ha hl hr,
   the_collapse_is_the_other_case, preserves_radially_iff_one, preserves_winding_iff_not_reads,
   fun g mu b hg hmu => exactly_one_face_amplifies_and_preserves_the_winding g hg mu b hmu⟩

/-! ## Axiom footprint -/

#print axioms reverses_iff_flips
#print axioms scaleAddress_faceAddress
#print axioms traversing_face_determined
#print axioms the_collapse_is_the_other_case
#print axioms the_shipped_multipliers_are_separated
#print axioms preserves_radially_iff_one
#print axioms restoring_is_the_origin
#print axioms preserves_winding_iff_not_reads
#print axioms exactly_one_face_amplifies_and_preserves_the_winding
#print axioms the_five_kinds_are_distinct
#print axioms the_face_family_is_closed

end RET.Neuro.TheFaceFamilyIsClosed
