/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheMultiplierIsAScaleAddress — a face's multiplier magnitude IS a position on the scale
  ruler, in a coordinate whose origin and unit are both forced; and the outward leg halves that
  position, so the step is a half-systole by generation rather than by census

## Step 2, and why its obvious form is empty

`returnMultiplier` takes a bare `l : ℝ`, and the standing intuition is that a length is a position
on the cascade. Stated as *"every length can be written as an address"* that is **empty**: `s ↦ systole · s` is a bijection of `ℝ`, so it is a
change of units and constrains nothing.

The content is that the coordinate is **determinate** — that neither end of it is free:

  · **the origin is pinned by the conveying multiplier.** A face conveys when its displacement
    multiplier is `1` (`TheIdentificationIsTheCollapse`: `0` identifies, `1` conveys), and
    `addressOf_eq_zero_iff` shows a positive magnitude has address `0` **exactly** when it is `1`.
    So the zero of the length axis is not chosen: it is where the face that does nothing radially
    sits, and no other magnitude sits there.
  · **the unit is pinned by the closure quantum.** `scaleAddress 1 = φ²` — one unit of address is one
    full closure — and `φ` is forced three independent ways (`GoldenThreeRouteConvergence`).

With both ends fixed, `scaleAddress_addressOf` says a positive magnitude **is** its own scale
address: `scaleAddress (addressOf m) = m`. Not "can be coordinatised as" — is.

## Step 3: the step is a half-systole, by generation

`CouplingOutwardLegInstantiation.outwardAt_sq` proves the outward leg squares to the downward one at
every length. In magnitudes that is `e^ℓ` against `e^{2ℓ}`, so in addresses the outward leg sits at
**half** the downward leg's position (`outward_address_is_half_the_downward`). The halving is the
whole quantization, and it needs no attachment to a coupling.

Running it from the closure quantum: the downward magnitude `φ²` is at address `1`
(`addressOf_phiSq`), so its outward partner `φ` is at address `½` (`addressOf_phi`) — which is
exactly the generation weld presentation, `scaleAddress ½ = φ`, one **half-systole** above the
ambient presentation `scaleAddress 0 = 1`. That reproduces `passage_is_half_systole`'s step from the
leg structure rather than from a table.

So the three magnitudes the substrate instantiates sit at addresses `0`, `½`, `1`
(`the_occurring_addresses`), and the reason the spacing is a half-systole is that the outward leg
halves the address.

## Honest scope

F (0-sorry, no `native_decide`, this module): that a positive magnitude is its own scale address;
that address `0` characterises the conveying magnitude `1` and nothing else; the three scale-ruler
values `1, φ, φ²` at `0, ½, 1`; that the outward leg's address is half the downward leg's, at every
length; and the two legs' magnitudes.

**NOT claimed — and this is the same caveat `RadialLengthIsNotACouplingDatum` carries.** That the
occurring addresses are *exhausted* by `{0, ½, 1}`. Nothing here bars a further rung, and
`CouplingOutwardLegInstantiation`'s own footnote sends cascade levels above `φ` to
`SalemSystoleMinimalityTemplate`. What is shown is **generation** — the step is a half-systole
because the outward leg halves the exponent — not a census.

**NOT claimed:** that a *coupling* has a length or an address. `RadialLengthIsNotACouplingDatum`
proves it cannot, since Integration's two shipped faces sit at two different lengths. Everything
below is about magnitudes and faces.

NOT claimed: any ionic or domain content. No domain term occurs in any statement.
-/

import RET.Neuro.RadialLengthIsNotACouplingDatum
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheMultiplierIsAScaleAddress

open RET.Convergence.CouplingOutwardLegInstantiation
  (outwardAt downwardAt outwardAt_eq downwardAt_eq outwardAt_sq)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole systole_pos scaleAddress)
open RET.Neuro.RadialLengthIsNotACouplingDatum (phi_pos')

theorem systole_ne_zero : systole ≠ 0 := ne_of_gt systole_pos

theorem log_phi_ne_zero : Real.log phi ≠ 0 := ne_of_gt (Real.log_pos one_lt_phi)

/-! ## §1 — a positive magnitude IS a scale address -/

/-- The **address** of a positive magnitude: its position on the scale ruler. -/
noncomputable def addressOf (m : ℝ) : ℝ := Real.log m / systole

/-- **F — a positive magnitude is its own scale address.** `scaleAddress (addressOf m) = m`: the
ruler evaluated at the magnitude's address returns the magnitude. Not a reparameterisation — the
shipped `scaleAddress` is the map, and `addressOf` is its inverse on the positives. -/
theorem scaleAddress_addressOf (m : ℝ) (hm : 0 < m) : scaleAddress (addressOf m) = m := by
  have hs : systole ≠ 0 := systole_ne_zero
  have h : systole * (Real.log m / systole) = Real.log m := by field_simp
  show Real.exp (systole * (Real.log m / systole)) = m
  rw [h, Real.exp_log hm]

/-! ## §2 — the origin is pinned by the conveying multiplier -/

theorem scaleAddress_zero' : scaleAddress 0 = 1 := by
  show Real.exp (systole * 0) = 1
  simp

theorem addressOf_one : addressOf 1 = 0 := by
  unfold addressOf
  rw [Real.log_one]
  simp

/-- **F — THE ORIGIN IS NOT FREE.** A positive magnitude has address `0` exactly when it is `1` —
the conveying multiplier, the face that leaves the radial displacement untouched. So the zero of the
length axis is where the conveying face sits, and no other magnitude sits there. -/
theorem addressOf_eq_zero_iff (m : ℝ) (hm : 0 < m) : addressOf m = 0 ↔ m = 1 := by
  constructor
  · intro h
    have hm' := scaleAddress_addressOf m hm
    rw [h, scaleAddress_zero'] at hm'
    exact hm'.symm
  · rintro rfl
    exact addressOf_one

/-! ## §3 — the unit is pinned by the closure quantum -/

theorem scaleAddress_half : scaleAddress (1 / 2) = phi := by
  show Real.exp (systole * (1 / 2)) = phi
  rw [show systole * (1 / 2) = Real.log phi by
        rw [show systole = 2 * Real.log phi from rfl]; ring]
  exact Real.exp_log phi_pos'

/-- **F — one unit of address is one full closure.** -/
theorem scaleAddress_one : scaleAddress 1 = phi ^ 2 := by
  show Real.exp (systole * 1) = phi ^ 2
  rw [mul_one, show systole = 2 * Real.log phi from rfl,
    show (2 : ℝ) * Real.log phi = Real.log (phi ^ 2) by rw [Real.log_pow]; push_cast; ring]
  exact Real.exp_log (pow_pos phi_pos' 2)

theorem addressOf_phi : addressOf phi = 1 / 2 := by
  unfold addressOf
  rw [show systole = 2 * Real.log phi from rfl]
  have h := log_phi_ne_zero
  field_simp

theorem addressOf_phiSq : addressOf (phi ^ 2) = 1 := by
  unfold addressOf
  rw [Real.log_pow, show systole = 2 * Real.log phi from rfl]
  have h := log_phi_ne_zero
  push_cast
  field_simp

/-! ## §4 — the two legs' magnitudes, and the halving -/

/-- **F — the outward leg's magnitude is `e^ℓ`** (its value is that magnitude, reversed). -/
theorem outward_magnitude (l : ℝ) : outwardAt l = -((Real.exp l : ℝ) : ℂ) := outwardAt_eq l

/-- **F — the downward leg's magnitude is `e^{2ℓ}`**, the square of the outward one. -/
theorem downward_magnitude (l : ℝ) : downwardAt l = ((Real.exp (2 * l) : ℝ) : ℂ) := downwardAt_eq l

/-- **F (re-exported) — the outward leg squares to the downward one, at every length.** -/
theorem outward_squares_to_downward (l : ℝ) : (outwardAt l) ^ 2 = downwardAt l := outwardAt_sq l

/-- **F — THE QUANTIZATION STEP. The outward leg sits at half the downward leg's address.** In
magnitudes the outward leg is a square root of the downward one, and a square root halves an
address. This is the whole of the half-systole spacing, and nothing about a coupling enters. -/
theorem outward_address_is_half_the_downward (l : ℝ) :
    addressOf (Real.exp l) = addressOf (Real.exp (2 * l)) / 2 := by
  unfold addressOf
  rw [Real.log_exp, Real.log_exp]
  have hs : systole ≠ 0 := systole_ne_zero
  field_simp

/-! ## §5 — running it from the closure quantum -/

/-- **F — the three instantiated magnitudes sit at addresses `0`, `½`, `1`.** The conveying
magnitude at the origin; the downward magnitude one full closure up; and its outward
partner exactly half way — which is the generation weld presentation. -/
theorem the_occurring_addresses :
    (addressOf 1 = 0 ∧ scaleAddress 0 = 1) ∧
    (addressOf phi = 1 / 2 ∧ scaleAddress (1 / 2) = phi) ∧
    (addressOf (phi ^ 2) = 1 ∧ scaleAddress 1 = phi ^ 2) :=
  ⟨⟨addressOf_one, scaleAddress_zero'⟩,
   ⟨addressOf_phi, scaleAddress_half⟩,
   ⟨addressOf_phiSq, scaleAddress_one⟩⟩

/-- **F — and the step between the ambient presentation and the generation presentation is half a
systole**, recovered here from the leg structure: the downward magnitude is one closure
up, its outward partner is at half that, and half of one closure is `systole / 2`. -/
theorem the_step_is_half_a_systole :
    addressOf (phi ^ 2) = 1 ∧
    addressOf phi = addressOf (phi ^ 2) / 2 ∧
    Real.log phi = systole / 2 := by
  refine ⟨addressOf_phiSq, ?_, ?_⟩
  · rw [addressOf_phi, addressOf_phiSq]
  · rw [show systole = 2 * Real.log phi from rfl]; ring

/-! ## §6 — capstone -/

/-- **F (capstone) — the multiplier is a scale address, in a determinate coordinate, and the outward
leg halves it.**

(i) A positive magnitude **is** its own scale address: `scaleAddress (addressOf m) = m`.
(ii) The coordinate's origin is not free — address `0` characterises the conveying magnitude `1`
exactly, so the zero of the length axis is where the face that does nothing radially sits.
(iii) Its unit is not free either — one unit of address is one full closure, `scaleAddress 1 = φ²`.
(iv) The outward leg is a square root of the downward one at every length, so it sits at **half** its
address. That halving is the quantization, and no coupling enters it.
(v) Run from the closure quantum: `φ²` at address `1`, its outward partner `φ` at `½` — the
generation weld presentation, one half-systole above the ambient presentation `1` at `0`. -/
theorem the_multiplier_is_a_scale_address :
    (∀ m : ℝ, 0 < m → scaleAddress (addressOf m) = m) ∧
    (∀ m : ℝ, 0 < m → (addressOf m = 0 ↔ m = 1)) ∧
    (scaleAddress 1 = phi ^ 2) ∧
    (∀ l : ℝ, (outwardAt l) ^ 2 = downwardAt l) ∧
    (∀ l : ℝ, addressOf (Real.exp l) = addressOf (Real.exp (2 * l)) / 2) ∧
    (addressOf 1 = 0 ∧ addressOf phi = 1 / 2 ∧ addressOf (phi ^ 2) = 1) ∧
    (Real.log phi = systole / 2) :=
  ⟨scaleAddress_addressOf, addressOf_eq_zero_iff, scaleAddress_one,
   outward_squares_to_downward, outward_address_is_half_the_downward,
   ⟨addressOf_one, addressOf_phi, addressOf_phiSq⟩,
   the_step_is_half_a_systole.2.2⟩

/-! ## Axiom footprint -/

#print axioms scaleAddress_addressOf
#print axioms addressOf_one
#print axioms addressOf_eq_zero_iff
#print axioms scaleAddress_zero'
#print axioms scaleAddress_half
#print axioms scaleAddress_one
#print axioms addressOf_phi
#print axioms addressOf_phiSq
#print axioms outward_magnitude
#print axioms downward_magnitude
#print axioms outward_squares_to_downward
#print axioms outward_address_is_half_the_downward
#print axioms the_occurring_addresses
#print axioms the_step_is_half_a_systole
#print axioms the_multiplier_is_a_scale_address

end RET.Neuro.TheMultiplierIsAScaleAddress
