/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.OneFaceQuantisesAndAmplifies — quantising is the isometric register's doing and
  amplifying is the radial register's; there are exactly two registers; so exactly one generated
  face does both, and it is the composite

## What this settles

The strongest argument in the bedrock's species proposal is the one about the doubly-charactered
event: it is **all-or-none** (its admissible values are separated, nothing lies between two of them)
*and* **self-amplifying** (it builds on itself). Those look jointly impossible, because the first is
a lattice and the second needs a multiplier above one, and no single register offers both — the
isometric register is an isometry and the radial register is a continuum.

That argument was previously stated about a *locus*. `RadialLengthIsNotACouplingDatum` shows radial
data is never a locus's, so the argument needed re-siting. It re-sites cleanly, and it gets shorter:
it was always an argument about **faces**, and on the face family it is a uniqueness theorem with no
locus, no vertex and no graph anywhere in it.

## The two properties, stated behaviourally

Neither is read off a parameter. Both are what the face *does*:

  · **quantises** — every output's isometric coordinate lands on the deck lattice
    (`Quantises`), so the admissible values are separated with nothing between two of them;
  · **amplifies** — every off-weld point is carried strictly further from the weld
    (`amplifies_iff_grows`), which is what building on itself means.

`face_scales_displacement` is what makes the second a property of the multiplier: a face scales the
radial displacement by exactly `μ`, so growth is `1 < |μ|` and nothing else.

## The theorem

`quantises_iff_reads`: a face quantises exactly when the isometric register is read.
`amplifies_iff_generative`: among admitted multipliers, a face amplifies exactly at the generative
one. Hence

  > **`exactly_one_face_quantises_and_amplifies`** — a generated face is both all-or-none and
  > self-amplifying **iff** it is the composite: generative multiplier *and* isometric register
  > read.

The uniqueness is not a count over a table. Each register contributes one datum, the two properties
pin one datum each, and there are exactly two registers
(`BridgeIsTheSelfDualBody.no_second_binary`) — so both properties together pin the face completely.
Having both is possible only by having both registers non-trivially, and that is one face.

## Honest scope

F (0-sorry, no `native_decide`, this module): that a face scales the radial displacement by its
multiplier; that amplification is exactly `1 < |μ|`, stated as strict growth off the weld; that
quantisation is exactly the isometric register being read; and the uniqueness of the face with both.

NOT claimed: that the admitted multipliers are exhausted, or that the generative one is `φ²` — the
theorem takes an arbitrary generative `g` with `1 < |g|`, exactly as `two_columns_suffice_general`
does, so no arena and no minimality is used.

NOT claimed: any attachment of this face to a locus, a vertex, or a coupling — those are barred
(`RadialLengthIsNotACouplingDatum`), and nothing below attempts one.

NOT claimed: any ionic or domain content. No domain term occurs in any statement.
-/

import RET.Neuro.GeneratedFacesAreSeparatedByTwoColumns
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.OneFaceQuantisesAndAmplifies

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.GeneratedFacesAreSeparatedByTwoColumns
  (face face_re face_im isoPart isoPart_false isoPart_true pitch_ne_zero')

/-! ## §1 — a face scales the radial displacement by its multiplier -/

/-- **F — the radial displacement is scaled by `μ`, exactly.** This is what makes amplification a
property of the multiplier and of nothing else. -/
theorem face_scales_displacement (mu : ℝ) (b : Bool) (z : ℂ) :
    (face mu b z).re - 1 / 2 = mu * (z.re - 1 / 2) := by
  rw [face_re]; ring

/-! ## §2 — amplifying: carried strictly further from the weld -/

/-- A face **amplifies** when its multiplier exceeds one in magnitude — equivalently (§2) when it
carries every off-weld point strictly further out. -/
def Amplifies (mu : ℝ) : Prop := 1 < |mu|

/-- **F — amplification IS strict growth off the weld.** So the definition above is behavioural, not
a reading of a parameter: `1 < |μ|` holds exactly when every point off the weld is carried strictly
further from it. -/
theorem amplifies_iff_grows (mu : ℝ) (b : Bool) :
    Amplifies mu ↔ ∀ z : ℂ, z.re ≠ 1 / 2 → |z.re - 1 / 2| < |(face mu b z).re - 1 / 2| := by
  constructor
  · intro h z hz
    unfold Amplifies at h
    have hd : (0 : ℝ) < |z.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hz)
    rw [face_scales_displacement, abs_mul]
    have key : 0 < (|mu| - 1) * |z.re - 1 / 2| := mul_pos (sub_pos.mpr h) hd
    nlinarith [key]
  · intro h
    by_contra hc
    unfold Amplifies at hc
    have hle : |mu| ≤ 1 := not_lt.mp hc
    have hz : ((0 : ℂ)).re ≠ 1 / 2 := by norm_num
    have hgrow := h 0 hz
    rw [face_scales_displacement, abs_mul] at hgrow
    have hd : (0 : ℝ) < |((0 : ℂ)).re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hz)
    have key : |mu| * |((0 : ℂ)).re - 1 / 2| ≤ 1 * |((0 : ℂ)).re - 1 / 2| :=
      mul_le_mul_of_nonneg_right hle (le_of_lt hd)
    linarith [hgrow, key]

/-- **F — among admitted multipliers, amplification picks out the generative one.** The identifying
multiplier `0` and the conveying multiplier `1` both fail it, by their own magnitudes. -/
theorem amplifies_iff_generative (g mu : ℝ) (hg : 1 < |g|)
    (hmu : mu = 0 ∨ mu = 1 ∨ mu = g) : Amplifies mu ↔ mu = g := by
  constructor
  · intro h
    rcases hmu with rfl | rfl | rfl
    · exfalso; unfold Amplifies at h; rw [abs_zero] at h; linarith
    · exfalso; unfold Amplifies at h; rw [abs_one] at h; linarith
    · rfl
  · rintro rfl; exact hg

/-! ## §3 — quantising: every output on the deck lattice -/

/-- A face **quantises** when every output's isometric coordinate lies on the deck lattice — the
admissible values are separated, with nothing between two of them. -/
def Quantises (mu : ℝ) (b : Bool) : Prop :=
  ∀ z : ℂ, ∃ n : ℤ, (face mu b z).im = (n : ℝ) * pitch

/-- **F — quantisation IS the isometric register being read.** If the register is not read the
output's isometric coordinate is the input's, and a quarter-pitch input is off the lattice. -/
theorem quantises_iff_reads (mu : ℝ) (b : Bool) : Quantises mu b ↔ b = true := by
  constructor
  · intro h
    cases b with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨n, hn⟩ := h ⟨0, pitch / 4⟩
      rw [face_im, isoPart_false] at hn
      have h4 : pitch / 4 = (n : ℝ) * pitch := hn
      have hz : (4 * (n : ℝ) - 1) * pitch = 0 := by linarith
      rcases mul_eq_zero.mp hz with h1 | h2
      · have hn' : (4 * n - 1 : ℤ) = 0 := by exact_mod_cast h1
        omega
      · exact pitch_ne_zero' h2
  · rintro rfl
    intro z
    exact ⟨round (z.im / pitch), by rw [face_im, isoPart_true]; ring⟩

/-! ## §4 — exactly one face does both -/

/-- **F — THE UNIQUENESS. A generated face is all-or-none AND self-amplifying exactly when it is the
composite** — generative multiplier and isometric register read.

Neither property is a choice: quantising is the isometric register's doing and amplifying is the
radial register's, each pins its own register's datum, and there are exactly two registers. So the
two properties together pin the face, and the face they pin is the one that is non-trivial in both
registers at once. -/
theorem exactly_one_face_quantises_and_amplifies (g : ℝ) (hg : 1 < |g|)
    (mu : ℝ) (b : Bool) (hmu : mu = 0 ∨ mu = 1 ∨ mu = g) :
    (Quantises mu b ∧ Amplifies mu) ↔ (mu = g ∧ b = true) := by
  rw [quantises_iff_reads, amplifies_iff_generative g mu hg hmu]
  exact and_comm

/-- **F — and neither property alone suffices.** The generative face that does not read the
isometric register amplifies without quantising, and the conveying face that reads it quantises
without amplifying. So both registers are genuinely required and neither property is redundant. -/
theorem neither_property_alone (g : ℝ) (hg : 1 < |g|) :
    (Amplifies g ∧ ¬ Quantises g false) ∧
    (Quantises 1 true ∧ ¬ Amplifies 1) := by
  refine ⟨⟨hg, ?_⟩, ⟨(quantises_iff_reads 1 true).mpr rfl, ?_⟩⟩
  · rw [quantises_iff_reads]; simp
  · unfold Amplifies; rw [abs_one]; norm_num

/-! ## §5 — capstone -/

/-- **F (capstone) — one face quantises and amplifies, and it is the composite.**

(i) A face scales the radial displacement by exactly its multiplier, so amplification is `1 < |μ|`
and is equivalent to carrying every off-weld point strictly further out.
(ii) Among admitted multipliers, amplification holds exactly at the generative one — the identifying
and conveying multipliers fail it by their magnitudes.
(iii) Quantisation — every output on the deck lattice — holds exactly when the isometric register is
read.
(iv) Hence a generated face is both exactly when it is generative *and* reads: **one face**, the
composite of the two registers' non-trivial actions.
(v) Neither property alone suffices, so both registers are required.

No locus, no vertex and no coupling occurs anywhere in this, and the generative multiplier is an
arbitrary `g` with `1 < |g|` — no minimality and no arena is used. -/
theorem one_face_quantises_and_amplifies :
    (∀ (mu : ℝ) (b : Bool) (z : ℂ), (face mu b z).re - 1 / 2 = mu * (z.re - 1 / 2)) ∧
    (∀ (mu : ℝ) (b : Bool), Amplifies mu ↔
      ∀ z : ℂ, z.re ≠ 1 / 2 → |z.re - 1 / 2| < |(face mu b z).re - 1 / 2|) ∧
    (∀ (mu : ℝ) (b : Bool), Quantises mu b ↔ b = true) ∧
    (∀ (g mu : ℝ) (b : Bool), 1 < |g| → (mu = 0 ∨ mu = 1 ∨ mu = g) →
      ((Quantises mu b ∧ Amplifies mu) ↔ (mu = g ∧ b = true))) :=
  ⟨face_scales_displacement, amplifies_iff_grows, quantises_iff_reads,
   fun g mu b hg hmu => exactly_one_face_quantises_and_amplifies g hg mu b hmu⟩

/-! ## Axiom footprint -/

#print axioms face_scales_displacement
#print axioms amplifies_iff_grows
#print axioms amplifies_iff_generative
#print axioms quantises_iff_reads
#print axioms exactly_one_face_quantises_and_amplifies
#print axioms neither_property_alone
#print axioms one_face_quantises_and_amplifies

end RET.Neuro.OneFaceQuantisesAndAmplifies
