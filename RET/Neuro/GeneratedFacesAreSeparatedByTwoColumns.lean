/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.GeneratedFacesAreSeparatedByTwoColumns — the fixed locus and idempotence separate a face
  family EXACTLY WHEN it admits at most one generative multiplier; with two it provably fails; and
  the substrate ships three, so its own face family is NOT separated by these two columns

## What is being closed, and what is being refuted

`IdempotenceSeparatesAmbientFromBridge` shows neither column can be dropped: each is the sole
separator of one pair. That is **necessity**. Sufficiency — whether the two columns exhaust the
distinctions — is settled here, in both directions, and the negative direction is the load-bearing
one:

  · **sufficiency holds** for any family admitting `{0, 1, g}` with a single generative `g`
    (`two_columns_suffice_general`) — the value of `g` is never used, only its non-idempotence;
  · **it fails with two** generative multipliers (`two_generative_multipliers_are_not_separated`);
  · and **the substrate ships three** — `−1`, `−φ`, `φ²` (`CouplingOutwardLegInstantiation`) — so
    `shipped_multipliers_are_not_separated` instantiates the failure on the shipped faces
    themselves. The two columns do **not** close the substrate's face family.

## The generated family

There are exactly two registers (`BridgeIsTheSelfDualBody.no_second_binary`), acting on disjoint
coordinates. A face is therefore a radial displacement multiplier together with an isometric
reading, and nothing else:

  > `face μ b z = ⟨½ + μ·(z.re − ½), isoPart b z.im⟩`

with `isoPart false` the identity and `isoPart true` the rounding onto the deck lattice `pitch·ℤ`.
The radial parameter is a multiplier because that is what a radial action is
(`InternalSelfRelationClosure.internalSelfRel_scales_radial`); the isometric parameter is binary
because the isometric register carries one binary and no more.

**An idempotent face's multiplier is `0` or `1`** —
`TheIdentificationIsTheCollapse.idempotent_displacement_multiplier`, with `0` identifying and `1`
conveying. A non-idempotent one generates. On a family admitting one generative multiplier the
parameters are `μ ∈ {0, 1, g}` and `b ∈ {false, true}`: **six faces**, of which `face 1 false` is
the identity and `face 0 false` is `gccCollapse` (`the_other_two_are_identity_and_collapse`), and
four are the endomorphisms `IRCVertexSelfRelations` builds (`the_four_loci_are_faces`).

**Those four are four endomorphisms, not four loci.** A locus is a vertex of the coupling graph and
a face is a map on `ℂ`; comparing a count of one against a count of the other is the cardinality
match R-51 forbids. Nothing here selects four faces out of six, and no `Vertex → Face` map is
built — see the honest scope.

## Sufficiency, its price, and why the substrate does not pay it

`two_columns_suffice_general`: agreement on the fixed locus and on idempotence forces `μ₁ = μ₂` and
`b₁ = b₂`. Three recoveries, each one line of the fixed-set characterisation:

  · `b` is read off whether the fixed set contains an off-lattice point (`off_lattice_iff_not_reading`);
  · `μ = 1` is read off whether it contains an off-line point (`off_line_iff_multiplier_one`);
  · `μ ∈ {0,1}` is read off idempotence (`face_idempotent_iff`).

Those determine `μ` **only because at most one admitted multiplier lies outside `{0,1}`**. The value
`φ²` is not used — only uniqueness is, which is Principle XI (two rates with nothing to choose
between them is a menu). So the separation costs no arena; `two_columns_suffice` at `g = φ²` is a
corollary, and `GenerativeRateMinimality` is needed only to *name* the rate, never to separate.

**And the substrate does not pay that price.** `CouplingOutwardLegInstantiation` ships `zUnifier`
acting by `−1` — the outward leg the IRC, GCC, Phase and CrossView types share — `internalSelfRel
(−φ)` by `−φ`, and `internalSelfRel (φ²)` by `φ²`. Three non-idempotent multipliers, so by the
sharpness theorem the shipped faces are not separated by these two columns
(`shipped_multipliers_are_not_separated`). Separating them needs a further invariant; the two
parameters `CouplingOutwardLegInstantiation` actually uses are the **leg** and the **radial
length**, and welding those to the columns is not attempted here.

## Honest scope

F (0-sorry, no `native_decide`, this module): the generated family and its coordinates; the fixed-set
characterisation for every `μ` and `b`; the idempotence criterion `μ² = μ`; the three recovery
lemmas; sufficiency on the admitted multipliers; the sharpness witness showing sufficiency fails with
two generative multipliers; that the four bedrock faces are members of the family; and that the
remaining two are the identity and the collapse.

**Where the admitted set comes from, and that the substrate exceeds it.** The single-generative
hypothesis enters explicitly, never as a definition, so every theorem states its own dependence; and
`shipped_multipliers_are_not_separated` records that the substrate's own faces violate it. Nothing
here should be read as closing the shipped face family.

**NOT claimed, and refuted rather than left open:**

· that the two columns separate the substrate's faces — they do not
  (`shipped_multipliers_are_not_separated`);
· that a vertex carries *a* face — `CouplingOutwardLegInstantiation` gives the IntrinsicRecursive
  type an outward leg at `μ = −1` and a downward leg at `μ = 1`, so one coupling demonstrably
  carries faces of different multiplier, exactly as
  `CouplingLegsAndAmbientFaces` shows orientation belongs to a leg and never to a coupling. No
  `Vertex → Face` map is built here, and the question "which face does a locus carry" is not
  well-posed in the form it was asked;
· that determination-under-iteration recovers the assignment — §7b refutes it
  (`determination_matching_route_fails`).

NOT claimed: any ionic or domain content. No domain term occurs in any statement.
-/

import RET.Neuro.IdempotenceSeparatesAmbientFromBridge
import RET.Convergence.GenerativeRateMinimality
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.GeneratedFacesAreSeparatedByTwoColumns

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.TheIdentificationIsTheCollapse (phiSq_is_not_idempotent)
open RET.Neuro.IRCVertexSelfRelations
open RET.Neuro.IdempotenceSeparatesAmbientFromBridge (bridgeSelfRel_re bridgeSelfRel_im)

theorem pitch_ne_zero' : pitch ≠ 0 := ne_of_gt pitch_pos

/-! ## §1 — the generated family -/

/-- The **isometric reading**: either the register is read — rounding onto the deck lattice — or it
is not. One binary, because the isometric register carries one. -/
noncomputable def isoPart (b : Bool) (x : ℝ) : ℝ :=
  match b with
  | false => x
  | true => pitch * (round (x / pitch) : ℝ)

@[simp] theorem isoPart_false (x : ℝ) : isoPart false x = x := rfl
@[simp] theorem isoPart_true (x : ℝ) :
    isoPart true x = pitch * (round (x / pitch) : ℝ) := rfl

/-- **A face**: a radial displacement multiplier and an isometric reading. The two registers act on
disjoint coordinates, so this is every face there is. -/
noncomputable def face (mu : ℝ) (b : Bool) (z : ℂ) : ℂ :=
  ⟨1 / 2 + mu * (z.re - 1 / 2), isoPart b z.im⟩

@[simp] theorem face_re (mu : ℝ) (b : Bool) (z : ℂ) :
    (face mu b z).re = 1 / 2 + mu * (z.re - 1 / 2) := rfl

@[simp] theorem face_im (mu : ℝ) (b : Bool) (z : ℂ) :
    (face mu b z).im = isoPart b z.im := rfl

/-- **F — the isometric reading is idempotent.** Rounding a lattice point returns it. -/
theorem isoPart_idem (b : Bool) (x : ℝ) : isoPart b (isoPart b x) = isoPart b x := by
  cases b with
  | false => rfl
  | true =>
    rw [isoPart_true, isoPart_true]
    have h : (pitch * ((round (x / pitch) : ℤ) : ℝ)) / pitch = ((round (x / pitch) : ℤ) : ℝ) := by
      field_simp [pitch_ne_zero']
    rw [h, round_intCast]

/-! ## §2 — the fixed set of a face, for every parameter -/

/-- **F — the fixed-set characterisation.** A face fixes `z` exactly when the radial condition
`(μ − 1)(z.re − ½) = 0` holds and, if the isometric register is read, `z` sits on the lattice.
Stated for **every** multiplier and both readings, so nothing below is special to the four. -/
theorem face_fixed_iff (mu : ℝ) (b : Bool) (z : ℂ) :
    face mu b z = z ↔
      ((mu = 1 ∨ z.re = 1 / 2) ∧ (b = false ∨ ∃ n : ℤ, z.im = (n : ℝ) * pitch)) := by
  rw [Complex.ext_iff, face_re, face_im]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩
    · have h : (mu - 1) * (z.re - 1 / 2) = 0 := by nlinarith [hre]
      rcases mul_eq_zero.mp h with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · cases b with
      | false => exact Or.inl rfl
      | true =>
        rw [isoPart_true] at him
        exact Or.inr ⟨round (z.im / pitch), by linarith [him]⟩
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩
    · rcases hre with h | h
      · rw [h]; ring
      · rw [h]; ring
    · cases b with
      | false => rfl
      | true =>
        rcases him with h | ⟨n, hn⟩
        · exact absurd h (by decide)
        · rw [isoPart_true, hn]
          have hdiv : (n : ℝ) * pitch / pitch = (n : ℝ) := by field_simp [pitch_ne_zero']
          rw [hdiv, round_intCast]
          ring

/-! ## §3 — idempotence is exactly `μ² = μ` -/

/-- **F — a face is idempotent exactly when its multiplier is.** The isometric half is always
idempotent, so the whole criterion sits in the radial multiplier — which is the shipped
`idempotent_displacement_multiplier` dichotomy, recovered on the generated family. -/
theorem face_idempotent_iff (mu : ℝ) (b : Bool) :
    (∀ z : ℂ, face mu b (face mu b z) = face mu b z) ↔ mu * mu = mu := by
  constructor
  · intro h
    have h0 : 1 / 2 + mu * (1 / 2 + mu * ((0 : ℝ) - 1 / 2) - 1 / 2)
            = 1 / 2 + mu * ((0 : ℝ) - 1 / 2) :=
      congrArg Complex.re (h ⟨0, 0⟩)
    nlinarith [h0]
  · intro h z
    apply Complex.ext
    · show 1 / 2 + mu * (1 / 2 + mu * (z.re - 1 / 2) - 1 / 2) = 1 / 2 + mu * (z.re - 1 / 2)
      linear_combination (z.re - 1 / 2) * h
    · show isoPart b (isoPart b z.im) = isoPart b z.im
      exact isoPart_idem b z.im

/-! ## §4 — the three recoveries -/

/-- **F — the reading is recovered from the fixed set.** A face's fixed set contains a point off the
lattice exactly when the isometric register is not read. -/
theorem off_lattice_iff_not_reading (mu : ℝ) (b : Bool) :
    (∃ z : ℂ, face mu b z = z ∧ ¬ ∃ n : ℤ, z.im = (n : ℝ) * pitch) ↔ b = false := by
  constructor
  · rintro ⟨z, hz, hoff⟩
    rcases ((face_fixed_iff mu b z).mp hz).2 with h | h
    · exact h
    · exact absurd h hoff
  · intro hb
    refine ⟨⟨1 / 2, pitch / 2⟩, (face_fixed_iff mu b _).mpr ⟨Or.inr rfl, Or.inl hb⟩, ?_⟩
    rintro ⟨n, hn⟩
    have hn' : pitch / 2 = (n : ℝ) * pitch := hn
    have h2 : (2 * (n : ℝ) - 1) * pitch = 0 := by linarith [hn']
    have hne : (2 * (n : ℝ) - 1) = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h pitch_ne_zero'
    have : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast hne
    omega

/-- **F — and the conveying multiplier is recovered from the fixed set.** A face's fixed set
contains a point off the weld line exactly when its multiplier is `1`. -/
theorem off_line_iff_multiplier_one (mu : ℝ) (b : Bool) :
    (∃ z : ℂ, face mu b z = z ∧ z.re ≠ 1 / 2) ↔ mu = 1 := by
  constructor
  · rintro ⟨z, hz, hoff⟩
    rcases ((face_fixed_iff mu b z).mp hz).1 with h | h
    · exact h
    · exact absurd h hoff
  · intro hmu
    refine ⟨⟨0, 0⟩, (face_fixed_iff mu b _).mpr ⟨Or.inl hmu, Or.inr ⟨0, by norm_num⟩⟩, ?_⟩
    norm_num

/-! ## §5 — SUFFICIENCY -/

/-- **F — THE TWO COLUMNS SUFFICE.** Among admitted multipliers, two faces agreeing on their fixed
set and on idempotence are the same face — same multiplier, same reading. So the two columns exhaust
the distinctions the generated family carries: nothing is left over for a third column to see.

The hypothesis `μ ∈ {0, 1, φ²}` is the shipped content — `{0,1}` the idempotent dichotomy, `φ²` the
minimal generative rate — and §6 shows it is exactly what the theorem needs. -/
theorem two_columns_suffice_general
    (g : ℝ) (hg : ¬ (g * g = g))
    (mu1 mu2 : ℝ) (b1 b2 : Bool)
    (h1 : mu1 = 0 ∨ mu1 = 1 ∨ mu1 = g)
    (h2 : mu2 = 0 ∨ mu2 = 1 ∨ mu2 = g)
    (hfix : ∀ z : ℂ, face mu1 b1 z = z ↔ face mu2 b2 z = z)
    (hidem : (∀ z : ℂ, face mu1 b1 (face mu1 b1 z) = face mu1 b1 z)
              ↔ (∀ z : ℂ, face mu2 b2 (face mu2 b2 z) = face mu2 b2 z)) :
    mu1 = mu2 ∧ b1 = b2 := by
  -- the reading, from the off-lattice recovery
  have hb : b1 = b2 := by
    have hiff : (∃ z : ℂ, face mu1 b1 z = z ∧ ¬ ∃ n : ℤ, z.im = (n : ℝ) * pitch)
        ↔ (∃ z : ℂ, face mu2 b2 z = z ∧ ¬ ∃ n : ℤ, z.im = (n : ℝ) * pitch) := by
      constructor
      · rintro ⟨z, hz, hoff⟩; exact ⟨z, (hfix z).mp hz, hoff⟩
      · rintro ⟨z, hz, hoff⟩; exact ⟨z, (hfix z).mpr hz, hoff⟩
    rw [off_lattice_iff_not_reading, off_lattice_iff_not_reading] at hiff
    cases b1 <;> cases b2 <;> simp_all
  -- whether the multiplier is 1, from the off-line recovery
  have hone : mu1 = 1 ↔ mu2 = 1 := by
    have hiff : (∃ z : ℂ, face mu1 b1 z = z ∧ z.re ≠ 1 / 2)
        ↔ (∃ z : ℂ, face mu2 b2 z = z ∧ z.re ≠ 1 / 2) := by
      constructor
      · rintro ⟨z, hz, hoff⟩; exact ⟨z, (hfix z).mp hz, hoff⟩
      · rintro ⟨z, hz, hoff⟩; exact ⟨z, (hfix z).mpr hz, hoff⟩
    rwa [off_line_iff_multiplier_one, off_line_iff_multiplier_one] at hiff
  -- whether the multiplier is idempotent
  have hsq : mu1 * mu1 = mu1 ↔ mu2 * mu2 = mu2 := by
    rw [← face_idempotent_iff mu1 b1, ← face_idempotent_iff mu2 b2]; exact hidem
  refine ⟨?_, hb⟩
  have hg1 : g ≠ 1 := by intro h; rw [h] at hg; exact hg (by norm_num)
  rcases h1 with rfl | rfl | rfl
  · -- mu1 = 0 : idempotent, and not the conveying multiplier
    rcases h2 with rfl | rfl | rfl
    · rfl
    · exact absurd (hone.mpr rfl) (by norm_num)
    · exact absurd (hsq.mp (by norm_num)) hg
  · -- mu1 = 1
    rcases h2 with rfl | rfl | rfl
    · exact absurd (hone.mp rfl) (by norm_num)
    · rfl
    · exact absurd (hone.mp rfl) hg1
  · -- mu1 = g : not idempotent
    rcases h2 with rfl | rfl | rfl
    · exact absurd (hsq.mpr (by norm_num)) hg
    · exact absurd (hone.mpr rfl) hg1
    · rfl

/-- **F — `φ²` is a generative multiplier**, i.e. not idempotent: it is neither `0` nor `1`. -/
theorem phiSq_not_idempotent_mul : ¬ (phi ^ 2 * phi ^ 2 = phi ^ 2) := by
  intro hc
  have h : phi ^ 2 * (phi ^ 2 - 1) = 0 := by nlinarith [hc]
  rcases mul_eq_zero.mp h with h1 | h2
  · exact phiSq_is_not_idempotent.1 h1
  · exact phiSq_is_not_idempotent.2 (by linarith)

/-- **F — sufficiency at the shipped generative rate.** The corollary of the general theorem at
`g = φ²`. Note that the general theorem, not this one, is what the closure rests on: the value of
the generative multiplier is not used, only its uniqueness. -/
theorem two_columns_suffice
    (mu1 mu2 : ℝ) (b1 b2 : Bool)
    (h1 : mu1 = 0 ∨ mu1 = 1 ∨ mu1 = phi ^ 2)
    (h2 : mu2 = 0 ∨ mu2 = 1 ∨ mu2 = phi ^ 2)
    (hfix : ∀ z : ℂ, face mu1 b1 z = z ↔ face mu2 b2 z = z)
    (hidem : (∀ z : ℂ, face mu1 b1 (face mu1 b1 z) = face mu1 b1 z)
              ↔ (∀ z : ℂ, face mu2 b2 (face mu2 b2 z) = face mu2 b2 z)) :
    mu1 = mu2 ∧ b1 = b2 :=
  two_columns_suffice_general (phi ^ 2) phiSq_not_idempotent_mul mu1 mu2 b1 b2 h1 h2 hfix hidem

/-! ## §6 — SHARPNESS: with two generative multipliers it fails -/

/-- **F — two distinct generative multipliers are NOT separated by the two columns.** Their faces
have the same fixed set (the weld line, since neither multiplier is `1`), the same idempotence
(neither is idempotent), and are different maps. So sufficiency is not a property of the columns —
it is exactly the uniqueness of the generative multiplier, and without that uniqueness no further
column would help. -/
theorem two_generative_multipliers_are_not_separated :
    (∀ z : ℂ, face 2 false z = z ↔ face 3 false z = z) ∧
    ((∀ z : ℂ, face 2 false (face 2 false z) = face 2 false z)
      ↔ (∀ z : ℂ, face 3 false (face 3 false z) = face 3 false z)) ∧
    face (2 : ℝ) false ≠ face (3 : ℝ) false := by
  have hne2 : ¬ ((2 : ℝ) = 1) := by norm_num
  have hne3 : ¬ ((3 : ℝ) = 1) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rw [face_fixed_iff, face_fixed_iff]
    constructor
    · rintro ⟨hre, -⟩
      refine ⟨?_, Or.inl rfl⟩
      rcases hre with h | h
      · exact absurd h hne2
      · exact Or.inr h
    · rintro ⟨hre, -⟩
      refine ⟨?_, Or.inl rfl⟩
      rcases hre with h | h
      · exact absurd h hne3
      · exact Or.inr h
  · rw [face_idempotent_iff, face_idempotent_iff]
    constructor <;> intro h <;> norm_num at h
  · intro h
    have h0 : 1 / 2 + (2 : ℝ) * ((0 : ℝ) - 1 / 2) = 1 / 2 + (3 : ℝ) * ((0 : ℝ) - 1 / 2) :=
      congrArg (fun f => (f (⟨0, 0⟩ : ℂ)).re) h
    norm_num at h0

/-- **F — AND THE SHIPPED SUBSTRATE EXCEEDS THE ADMITTED SET, so its faces are NOT separated.**
This is not a hypothetical. `CouplingOutwardLegInstantiation` ships `zUnifier` acting on the radial
displacement by `−1` — the outward leg the IntrinsicRecursive, GlobalCollapsed, Phase and CrossView
types **share** — alongside `internalSelfRel φ²` acting by `φ²`, the generative rate. Both are
non-idempotent and neither is `1`, so their faces have the same fixed set and the same idempotence,
and they are different maps.

So `two_columns_suffice` is scoped to a sub-family, and the family the substrate actually carries
(multipliers `−1`, `−φ`, `φ²` non-idempotent, plus `0` and `1`) is **not** closed by the two
columns. The sharpness theorem above was written to catch exactly this, and it catches it here. -/
theorem shipped_multipliers_are_not_separated :
    ¬ ((-1 : ℝ) * (-1) = -1) ∧
    ¬ (phi ^ 2 * phi ^ 2 = phi ^ 2) ∧
    (∀ z : ℂ, face (-1) false z = z ↔ face (phi ^ 2) false z = z) ∧
    face (-1 : ℝ) false ≠ face (phi ^ 2) false := by
  have hm1 : ¬ ((-1 : ℝ) = 1) := by norm_num
  have hm2 : ¬ (phi ^ 2 = 1) := phiSq_is_not_idempotent.2
  refine ⟨by norm_num, phiSq_not_idempotent_mul, ?_, ?_⟩
  · intro z
    rw [face_fixed_iff, face_fixed_iff]
    constructor
    · rintro ⟨hre, -⟩
      refine ⟨?_, Or.inl rfl⟩
      rcases hre with h | h
      · exact absurd h hm1
      · exact Or.inr h
    · rintro ⟨hre, -⟩
      refine ⟨?_, Or.inl rfl⟩
      rcases hre with h | h
      · exact absurd h hm2
      · exact Or.inr h
  · intro h
    have h0 : 1 / 2 + (-1 : ℝ) * ((0 : ℝ) - 1 / 2)
            = 1 / 2 + phi ^ 2 * ((0 : ℝ) - 1 / 2) :=
      congrArg (fun f => (f (⟨0, 0⟩ : ℂ)).re) h
    nlinarith [h0, phi_sq, one_lt_phi]

/-! ## §7 — the family, identified: the four loci and the two degenerate faces -/

/-- **F — the four bedrock faces are members of the generated family**, at the four parameter pairs
`(1, read)`, `(φ², unread)`, `(φ², read)`, `(0, read)`. -/
theorem the_four_loci_are_faces :
    (∀ z : ℂ, isoSelfRel z = face 1 true z) ∧
    (∀ z : ℂ, radSelfRel z = face (phi ^ 2) false z) ∧
    (∀ z : ℂ, bridgeSelfRel z = face (phi ^ 2) true z) ∧
    (∀ z : ℂ, ambientFace z = face 0 true z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    apply Complex.ext
    · show z.re = 1 / 2 + 1 * (z.re - 1 / 2)
      ring
    · rfl
  · intro z
    apply Complex.ext
    · rfl
    · rfl
  · intro z
    apply Complex.ext
    · rw [bridgeSelfRel_re, face_re]
    · rfl
  · intro z
    apply Complex.ext
    · rw [ambientFace_re]
      show (1 : ℝ) / 2 = 1 / 2 + 0 * (z.re - 1 / 2)
      ring
    · rfl

/-- **F — and the remaining two members are the identity and the collapse.** The family of six
closes on itself: four bedrock loci plus the two degenerate faces the substrate already carries. -/
theorem the_other_two_are_identity_and_collapse :
    (∀ z : ℂ, face 1 false z = z) ∧ (∀ z : ℂ, face 0 false z = gccCollapse z) := by
  constructor
  · intro z
    apply Complex.ext
    · show 1 / 2 + 1 * (z.re - 1 / 2) = z.re
      ring
    · rfl
  · intro z
    apply Complex.ext
    · rw [RET.Convergence.GCCSpectralCollapse.gccCollapse_re]
      show 1 / 2 + 0 * (z.re - 1 / 2) = 1 / 2
      ring
    · rfl

/-! ## §7b — the obvious route to the vertex↦face assignment, REFUTED

The faces are separated (§5). Which face a *vertex* carries is a different question, and the
tempting route is to match a vertex's determination bits — `ScopeIsIndexedByTheVertex`'s
(bounded stage?, whole family?) — against how a face behaves under iteration: the discrete pole's
reading gains nothing on repetition, the spectral pole's is reached only by the whole.

**That route does not work, and the obstruction is one theorem.** The spectral pole's face is
**injective**: `radSelfRel` scales the radial coordinate by a nonzero multiplier and leaves the
isometric one alone, so a single application already separates every pair of points. A face that
determines at one application carries the *finite-exact* bit-pair — the bridge's — not the
limit-only pair the spectral pole carries. So determination-under-iteration assigns the spectral
pole's face to the bridge's bits, and the matching is refuted rather than merely unfinished.

The discrete pole's face behaves as expected (`isoSelfRel` is not injective), which is what makes
the failure specific to the spectral leg rather than a defect of the whole idea. -/

/-- **F — the spectral pole's face is injective.** Its multiplier is nonzero, so the radial
coordinate is recovered, and the isometric one is untouched. -/
theorem radSelfRel_injective : Function.Injective radSelfRel := by
  intro z w h
  have hre : 1 / 2 + phi ^ 2 * (z.re - 1 / 2) = 1 / 2 + phi ^ 2 * (w.re - 1 / 2) :=
    congrArg Complex.re h
  have him : z.im = w.im := by
    have h' := congrArg Complex.im h
    rwa [radSelfRel_im, radSelfRel_im] at h'
  apply Complex.ext
  · have hmul : phi ^ 2 * (z.re - 1 / 2) = phi ^ 2 * (w.re - 1 / 2) := by linarith
    have := mul_left_cancel₀ phiSq_is_not_idempotent.1 hmul
    linarith
  · exact him

/-- **F — the discrete pole's face is not injective.** Rounding collapses a quarter-pitch onto the
lattice point below it. -/
theorem isoSelfRel_not_injective : ¬ Function.Injective isoSelfRel := by
  intro hinj
  have hp : pitch ≠ 0 := pitch_ne_zero'
  have hq : (pitch / 4) / pitch = 1 / 4 := by field_simp
  have hr : round ((1 : ℝ) / 4) = 0 := by norm_num [round_eq]
  have heq : isoSelfRel ⟨0, pitch / 4⟩ = isoSelfRel ⟨0, 0⟩ := by
    apply Complex.ext
    · rfl
    · show pitch * ((round ((pitch / 4) / pitch) : ℤ) : ℝ)
          = pitch * ((round (((0 : ℝ)) / pitch) : ℤ) : ℝ)
      rw [hq, hr, zero_div, round_zero]
  have h4 : pitch / 4 = 0 := congrArg Complex.im (hinj heq)
  have := pitch_pos
  linarith

/-- **F (assembled) — the determination-matching route to the assignment is refuted.** The spectral
pole's face determines at a single application while its vertex's scope is limit-only, so the two
classifications do not correspond under iteration. Any derivation of the vertex↦face assignment must
use something other than determination-under-iteration. -/
theorem determination_matching_route_fails :
    Function.Injective radSelfRel ∧ ¬ Function.Injective isoSelfRel :=
  ⟨radSelfRel_injective, isoSelfRel_not_injective⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — the generated faces are separated by the two columns, and the separation is the
generative rate's uniqueness.**

(i) Two registers acting on disjoint coordinates give exactly one shape of face: a radial multiplier
and an isometric reading.
(ii) A face's fixed set is characterised for every parameter, and its idempotence is exactly
`μ² = μ`.
(iii) From the fixed set alone one recovers the reading and whether the multiplier is `1`; from
idempotence one recovers whether it lies in `{0,1}`.
(iv) **Sufficiency**: on the admitted multipliers `{0, 1, φ²}` those three recoveries determine the
face completely — agreement on both columns forces equality.
(v) **Sharpness**: with two generative multipliers it fails, by faces with the same fixed set, the
same idempotence, and different values. So sufficiency *is* the uniqueness of the generative rate.
(vi) The family has six members: the four bedrock loci, the identity, and the collapse. -/
theorem generated_faces_are_separated_by_two_columns :
    (∀ (mu : ℝ) (b : Bool) (z : ℂ), face mu b z = z ↔
      ((mu = 1 ∨ z.re = 1 / 2) ∧ (b = false ∨ ∃ n : ℤ, z.im = (n : ℝ) * pitch))) ∧
    (∀ (mu : ℝ) (b : Bool),
      (∀ z : ℂ, face mu b (face mu b z) = face mu b z) ↔ mu * mu = mu) ∧
    (∀ (g : ℝ), ¬ (g * g = g) → ∀ (mu1 mu2 : ℝ) (b1 b2 : Bool),
      (mu1 = 0 ∨ mu1 = 1 ∨ mu1 = g) → (mu2 = 0 ∨ mu2 = 1 ∨ mu2 = g) →
      (∀ z : ℂ, face mu1 b1 z = z ↔ face mu2 b2 z = z) →
      ((∀ z : ℂ, face mu1 b1 (face mu1 b1 z) = face mu1 b1 z)
        ↔ (∀ z : ℂ, face mu2 b2 (face mu2 b2 z) = face mu2 b2 z)) →
      mu1 = mu2 ∧ b1 = b2) ∧
    (face (2 : ℝ) false ≠ face (3 : ℝ) false) ∧
    (Function.Injective radSelfRel ∧ ¬ Function.Injective isoSelfRel) ∧
    ((∀ z : ℂ, isoSelfRel z = face 1 true z) ∧
      (∀ z : ℂ, radSelfRel z = face (phi ^ 2) false z) ∧
      (∀ z : ℂ, bridgeSelfRel z = face (phi ^ 2) true z) ∧
      (∀ z : ℂ, ambientFace z = face 0 true z)) ∧
    ((∀ z : ℂ, face 1 false z = z) ∧ (∀ z : ℂ, face 0 false z = gccCollapse z)) :=
  ⟨face_fixed_iff, face_idempotent_iff,
   fun g hg mu1 mu2 b1 b2 h1 h2 hfix hidem =>
     two_columns_suffice_general g hg mu1 mu2 b1 b2 h1 h2 hfix hidem,
   two_generative_multipliers_are_not_separated.2.2,
   determination_matching_route_fails,
   the_four_loci_are_faces, the_other_two_are_identity_and_collapse⟩

/-! ## Axiom footprint -/

#print axioms isoPart_idem
#print axioms face_fixed_iff
#print axioms face_idempotent_iff
#print axioms off_lattice_iff_not_reading
#print axioms off_line_iff_multiplier_one
#print axioms two_columns_suffice_general
#print axioms phiSq_not_idempotent_mul
#print axioms two_columns_suffice
#print axioms radSelfRel_injective
#print axioms isoSelfRel_not_injective
#print axioms determination_matching_route_fails
#print axioms two_generative_multipliers_are_not_separated
#print axioms shipped_multipliers_are_not_separated
#print axioms the_four_loci_are_faces
#print axioms the_other_two_are_identity_and_collapse
#print axioms generated_faces_are_separated_by_two_columns

end RET.Neuro.GeneratedFacesAreSeparatedByTwoColumns
