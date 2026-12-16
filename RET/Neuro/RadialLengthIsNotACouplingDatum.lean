/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.RadialLengthIsNotACouplingDatum — a radial length is the face's own multiplier read
  logarithmically, not independent data; and no length can be a coupling's, because the shipped
  Integration faces sit at two different ones

## The question, and why it dissolves

`CouplingOutwardLegInstantiation`'s §2 is headed *"Only two radial lengths occur"* and says every
coupling in the substrate sits at `ℓ = 0` or `ℓ = log φ`. That sentence is not a theorem there: its
declarations either quantify over an arbitrary `ℓ : ℝ` or evaluate at those two points, and **no
`Coupling → ℝ` exists anywhere**, so the sentence is not even statable as written.

Pushing on it gives two answers, and both are negative.

**First: the length is not independent data.** `outwardAt ℓ = −e^ℓ` and `downwardAt ℓ = e^{2ℓ}` are
invertible in `ℓ`, so a face's length is recovered from its own multiplier — `log (−μ)` on the
outward leg, `(log μ)/2` on the downward one (`outwardAt_outwardLength`,
`downwardAt_downwardLength`). There is nothing to define: the multiplier already carries the length,
and `TheIdentificationIsTheCollapse` §4 has already established that a multiplier types a **face**.

**Second: no length can be a coupling's, and the substrate's own table shows it.** Integration's two
shipped faces are `F₀ = outwardAt 0`, multiplier `−1` (`integration_broadband_is_outward`), and
`internalSelfRel φ²`, multiplier `φ²` (`integration_downward`). No single `ℓ` yields both
(`no_length_serves_both_of_integrations_faces`): the second forces `ℓ = log φ` and the first forces
`ℓ = 0`. This is the same coupling `CouplingLegsAndAmbientFaces` opens with — *"one coupling, two
opposite orientations"* — and it is fatal to a coupling-level length for the same reason it was fatal
to a coupling-level orientation.

So "a coupling's radial length" is not underived. It is ill-formed, exactly as *a coupling's
orientation* and *a coupling's multiplier* are, and by the same argument.

## What survives, and it is the better question

Since length is `log|μ|` up to the leg, *which lengths occur* is *which multipliers occur*, and the
quantization question becomes: why are the multiplier magnitudes powers of `φ`? Half of that is
already shipped and needs no attachment: `outwardAt_sq` proves the outward leg is a **square root**
of the downward one at every length, so magnitudes close under square root and the step from a
downward `φ²` is exactly `φ` — one **half-systole**, since `systole = 2 log φ`
(`the_step_is_half_a_systole`).

That is the content the census was reaching for, and it is a statement about generation rather than
exhaustion: the step is half a systole because the outward leg halves the exponent, not because
someone counted two entries in a table.

## Honest scope

F (0-sorry, no `native_decide`, this module): the two length-recovery inversions; that no single
length serves Integration's two shipped faces; that the outward leg squares to the downward one at
every length; and that the step between the two occupied lengths is half a systole.

NOT claimed: that the multiplier magnitudes are *exhausted* by `{1, φ, φ²}`. Nothing here bars a
further rung, and `CouplingOutwardLegInstantiation`'s own footnote points at
`SalemSystoleMinimalityTemplate` for cascade levels above `φ`. What is shown is that the step is a
half-systole, not that there are two of them.

NOT claimed: any ionic or domain content. No domain term occurs in any statement.
-/

import RET.Convergence.CouplingOutwardLegInstantiation
import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.RadialLengthIsNotACouplingDatum

open Complex
open RET.Convergence.CouplingOutwardLegInstantiation
  (outwardAt downwardAt outwardAt_eq downwardAt_eq outwardAt_sq outwardAt_zero downwardAt_zero)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (systole)

theorem phi_pos' : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi

/-! ## §1 — the length is recovered from the face's own multiplier -/

/-- The length of an **outward** face with multiplier `μ < 0`. -/
noncomputable def outwardLength (mu : ℝ) : ℝ := Real.log (-mu)

/-- **F — the outward leg's length is `log (−μ)`.** So the length is not a further datum: it is the
face's own multiplier, read logarithmically. -/
theorem outwardAt_outwardLength (mu : ℝ) (h : mu < 0) :
    outwardAt (outwardLength mu) = ((mu : ℝ) : ℂ) := by
  rw [outwardAt_eq, outwardLength, Real.exp_log (by linarith)]
  push_cast
  ring

/-- The length of a **downward** face with multiplier `μ > 0`. -/
noncomputable def downwardLength (mu : ℝ) : ℝ := Real.log mu / 2

/-- **F — the downward leg's length is `(log μ)/2`**, the factor of two being the leg's own doubling
of the exponent. -/
theorem downwardAt_downwardLength (mu : ℝ) (h : 0 < mu) :
    downwardAt (downwardLength mu) = ((mu : ℝ) : ℂ) := by
  rw [downwardAt_eq, downwardLength, show 2 * (Real.log mu / 2) = Real.log mu by ring,
    Real.exp_log h]

/-- **F (assembled) — a length is derived from the face, on both legs.** Nothing independent is being
assigned when a face is given a length. -/
theorem length_is_recovered_from_the_multiplier :
    (∀ mu : ℝ, mu < 0 → outwardAt (outwardLength mu) = ((mu : ℝ) : ℂ)) ∧
    (∀ mu : ℝ, 0 < mu → downwardAt (downwardLength mu) = ((mu : ℝ) : ℂ)) :=
  ⟨outwardAt_outwardLength, downwardAt_downwardLength⟩

/-! ## §2 — NO length is a coupling's: Integration's two faces sit at two -/

/-- **F — THE OBSTRUCTION. No single length yields both of Integration's shipped faces.** Its
broadband carrier is `outwardAt 0` with multiplier `−1`, and its downward leg is `internalSelfRel φ²`
with multiplier `φ²`. The downward requirement forces `ℓ = log φ` and the outward requirement forces
`ℓ = 0`, and those differ.

So a length cannot be a property of a coupling. This is `CouplingLegsAndAmbientFaces`' founding
observation — *one coupling, two opposite orientations* — carried from the sign to the magnitude. -/
theorem no_length_serves_both_of_integrations_faces :
    ¬ ∃ l : ℝ, outwardAt l = -1 ∧ downwardAt l = ((phi ^ 2 : ℝ) : ℂ) := by
  rintro ⟨l, hout, hdown⟩
  rw [outwardAt_eq] at hout
  have hc : ((Real.exp l : ℝ) : ℂ) = 1 := by
    have h := congrArg (fun z : ℂ => -z) hout
    simpa using h
  have ho : Real.exp l = 1 := by exact_mod_cast hc
  rw [downwardAt_eq] at hdown
  have hd : Real.exp (2 * l) = phi ^ 2 := by exact_mod_cast hdown
  have hone : Real.exp (2 * l) = 1 := by
    rw [two_mul, Real.exp_add, ho]; ring
  rw [hone] at hd
  have hgt : 1 < phi ^ 2 := by nlinarith [phi_sq, one_lt_phi]
  linarith [hd, hgt]

/-- **F — and the two faces are genuinely both Integration's**, re-exported so the obstruction is
read against the shipped table rather than against a reconstruction. -/
theorem integrations_two_faces :
    RET.Convergence.F0BroadbandNonIdempotent.F0 1 = outwardAt 0 ∧
    RET.Convergence.CouplingOutwardLegInstantiation.ActsOnDisp
      (RET.Convergence.InternalSelfRelationClosure.internalSelfRel (Real.goldenRatio ^ 2))
      (Real.goldenRatio ^ 2) :=
  ⟨RET.Convergence.CouplingOutwardLegInstantiation.integration_broadband_is_outward,
   RET.Convergence.CouplingOutwardLegInstantiation.integration_downward⟩

/-! ## §3 — what survives: the step is half a systole, because the outward leg is a square root -/

/-- **F (re-exported) — the outward leg squares to the downward one, at EVERY length.** This is the
halving: an outward face is a square root of a downward face, so multiplier magnitudes close under
square root. -/
theorem outward_is_a_square_root (l : ℝ) : (outwardAt l) ^ 2 = downwardAt l := outwardAt_sq l

/-- **F — `log φ` is half a systole.** `systole = 2 log φ` by definition, so the gap between the two
occupied lengths is exactly `systole / 2`. -/
theorem log_phi_is_half_systole : Real.log phi = systole / 2 := by
  rw [show systole = 2 * Real.log phi from rfl]
  ring

/-- **F — the two occupied lengths, and the step between them.** The lower is the identity length and
the upper is a half-systole above it; the outward leg there is `−φ` and the downward `φ²`. -/
theorem the_step_is_half_a_systole :
    outwardAt 0 = -1 ∧ downwardAt 0 = 1 ∧
    Real.log phi = systole / 2 ∧
    outwardAt (Real.log phi) = -((phi : ℝ) : ℂ) ∧
    downwardAt (Real.log phi) = ((phi ^ 2 : ℝ) : ℂ) := by
  refine ⟨outwardAt_zero, downwardAt_zero, log_phi_is_half_systole, ?_, ?_⟩
  · rw [outwardAt_eq, Real.exp_log phi_pos']
  · rw [downwardAt_eq,
      show (2 : ℝ) * Real.log phi = Real.log (phi ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (pow_pos phi_pos' 2)]

/-! ## §4 — capstone -/

/-- **F (capstone) — a radial length is a face's datum, never a coupling's.**

(i) The two legs are invertible in the length, so a face's length is its own multiplier read
logarithmically — `log(−μ)` outward, `(log μ)/2` downward. Nothing independent is assigned.
(ii) No single length yields both of Integration's shipped faces: the downward one forces
`ℓ = log φ` and the broadband carrier forces `ℓ = 0`. So `Coupling → ℝ` cannot exist, and the
question "a coupling's radial length" is ill-formed rather than open.
(iii) What survives is the quantization, and it needs no attachment: the outward leg squares to the
downward one at every length, so the step from a downward `φ²` is `φ` — one half-systole. -/
theorem radial_length_is_not_a_coupling_datum :
    (∀ mu : ℝ, mu < 0 → outwardAt (outwardLength mu) = ((mu : ℝ) : ℂ)) ∧
    (∀ mu : ℝ, 0 < mu → downwardAt (downwardLength mu) = ((mu : ℝ) : ℂ)) ∧
    (¬ ∃ l : ℝ, outwardAt l = -1 ∧ downwardAt l = ((phi ^ 2 : ℝ) : ℂ)) ∧
    (∀ l : ℝ, (outwardAt l) ^ 2 = downwardAt l) ∧
    (Real.log phi = systole / 2) :=
  ⟨outwardAt_outwardLength, downwardAt_downwardLength,
   no_length_serves_both_of_integrations_faces, outward_is_a_square_root,
   log_phi_is_half_systole⟩

/-! ## Axiom footprint -/

#print axioms outwardAt_outwardLength
#print axioms downwardAt_downwardLength
#print axioms length_is_recovered_from_the_multiplier
#print axioms no_length_serves_both_of_integrations_faces
#print axioms integrations_two_faces
#print axioms outward_is_a_square_root
#print axioms log_phi_is_half_systole
#print axioms the_step_is_half_a_systole
#print axioms radial_length_is_not_a_coupling_datum

end RET.Neuro.RadialLengthIsNotACouplingDatum
