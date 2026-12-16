/-
Copyright (c) 2026 RET program. GPL-3.0.

# CokernelCircleSpectrumObstruction — the cokernel identification on `L²(U(1))` over-constrains the
  zeros onto the lattice `½ + 2πiℤ`. The compact circle is the wrong base for the spectral
  identification; the right one has a CONTINUOUS scaling spectrum.

This is the honest result of *attempting* `SpectralIdentificationOnCokernel` (`RHCreationSlotCokernel`)
rather than relabelling it. The attempt does not stall on an "RH-grade wall" — it *computes* an
obstruction, and the obstruction is a structural bug in the choice of space, not in RET.

## What is actually proved (0-sorry)

`rotV t` is translation by `t` on `PCircle = AddCircle (1:ℝ) = ℝ/ℤ`, the *compact* circle. The circle
has period `1`, so **`rotV 1 = id`** (`rotV_one_eq_self`). Therefore any genuine `L²` rotation eigenmode
`ξ ≠ 0` with `rotV t ξ = e^{itλ} ξ (∀t)` is forced, at `t = 1`, to satisfy `e^{iλ} = 1`, i.e.
**`λ ∈ 2πℤ`** (`rotV_eigen_freq_quantized`). The rotation's spectrum on the compact circle is the
discrete lattice `2πℤ` — the Fourier frequencies — and *nothing else*.

Consequently `SpectralIdentificationOnCokernel` (every ζ-zero `ρ` is a genuine creation-slot rotation
eigenmode with `ρ − ½ = iλ`) **forces every zero onto the lattice `ρ ∈ ½ + 2πiℤ`**
(`cokernel_identification_forces_lattice`).

## Why this settles it (and where the construction must go)

The ζ-zeros are NOT on `½ + 2πiℤ`: the first nontrivial zero sits at height `γ₁ ≈ 14.1347`, and
`14.1347 ∉ 2πℤ ≈ {0, 6.283, 12.566, 18.850, …}` (nor is any subsequent height a multiple of `2π`).
So the identification is **false on `L²(U(1))`** — not hard, false — because the compact circle's
rotation spectrum is rigidly arithmetic (`2πℤ`) while the zeros' heights are not.

This is exactly the Selberg/Connes lesson read correctly. Selberg's eigenfunctions are genuine `L²`
modes because his surface is *compact* and the spectral parameters happen to land where the Selberg-zeta
zeros are. Here the base is compact but the operator whose spectrum must host the zeros is the rotation,
whose compact-circle spectrum `2πℤ` cannot be the zeros. The fix is not "more positivity": it is a base
with a **continuous** scaling/rotation spectrum `= ℝ`, so that real heights `γ` are attainable — RET
already ships exactly such an object, the generative scaling flow on `CoupledGNS = L²(ℝ)`
(`CoupledCrossedProductGNS.scalingFlow`, translation on the non-compact line, no period collapse). There
the zeros are the **absorption** spectrum (generalized eigenfunctions of a continuous spectrum), and the
genuine, non-circular theorem is the analog of Selberg's compactness: the cokernel of the prime transfer
converts the absorption into *genuine point spectrum at the zeros*. That conversion — not assumed here,
not walled here — is where the archimedean place must do its work.

The reality-from-unitarity engine (`rh_from_cokernel_identification`) is correct and survives the move:
it never used the circle, only that the flow is unitary. What this module shows is precisely *which*
input was on the wrong object, so the next construction starts on the right base.

## REAL vs RESIDUAL

REAL (0-sorry): `rotV_one_eq_self` (period-1 collapse `rotV 1 = id`); `rotV_eigen_freq_quantized`
(any genuine `L²` rotation eigenmode has `λ ∈ 2πℤ`); `cokernel_identification_forces_lattice` (the
identification on `L²(U(1))` forces every zero onto `½ + 2πiℤ`). RESIDUAL (prose, numerically grounded):
that the zeros are off this lattice — hence the identification must be built on a continuous-spectrum
base (`CoupledGNS`), where it is the absorption→point-spectrum conversion (open, buildable, not walled).
-/

import RET.Convergence.RHCreationSlotCokernel
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CokernelCircleSpectrumObstruction

open MeasureTheory
open RET.Convergence.RHCrossedProductCovariance
open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.RHCreationSlotCokernel

/-! ## §1 — The period-1 collapse: `rotV 1 = id` -/

/-- The rotation by the full period `1` is the identity on `PhaseCircle = ℝ/ℤ`. -/
theorem rotateR_one_eq_id : rotateR (1 : ℝ) = id := by
  funext x
  simp [rotateR, AddCircle.coe_period]

/-- **REAL — the period-1 collapse.** On the compact circle, the rotation flow returns to the identity
after one period: `rotV 1 = id`. This is what discretizes the rotation spectrum to `2πℤ`. -/
theorem rotV_one_eq_self (ξ : PL2) : rotV (1 : ℝ) ξ = ξ := by
  apply Lp.ext
  have hc := rotV_coeFn (1 : ℝ) ξ
  filter_upwards [hc] with x hx
  rw [hx, Function.comp_apply, rotateR_one_eq_id, id_eq]

/-! ## §2 — The rotation spectrum on `L²(U(1))` is the lattice `2πℤ` -/

/-- **REAL — circle eigen-frequencies are quantized.** Any genuine `L²` rotation eigenmode `ξ ≠ 0`,
`rotV t ξ = e^{itλ} ξ` for all `t`, has frequency `λ ∈ 2πℤ`. The compact circle's rotation spectrum is
the discrete Fourier lattice — there is no genuine eigenmode at a non-`2πℤ` frequency. -/
theorem rotV_eigen_freq_quantized (ξ : PL2) (lam : ℂ) (hξ : ξ ≠ 0)
    (heig : ∀ t : ℝ, rotV t ξ = Complex.exp ((t : ℂ) * Complex.I * lam) • ξ) :
    ∃ n : ℤ, lam = 2 * (Real.pi : ℂ) * (n : ℂ) := by
  -- Evaluate the eigen-equation at the full period `t = 1`, where `rotV 1 = id`.
  have h1 := heig 1
  rw [rotV_one_eq_self] at h1
  have hcast : ((1 : ℝ) : ℂ) = 1 := by norm_num
  rw [hcast, one_mul] at h1
  -- `h1 : ξ = exp (I * lam) • ξ`, and `ξ ≠ 0`, so the scalar is `1`.
  have hc : Complex.exp (Complex.I * lam) = 1 := by
    by_contra hne
    have hz : (Complex.exp (Complex.I * lam) - 1) • ξ = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp hz with h | h
    · exact hne (sub_eq_zero.mp h)
    · exact hξ h
  -- `exp (I·lam) = 1 ⟹ I·lam = n·(2πI) ⟹ lam = 2πn`.
  rw [Complex.exp_eq_one_iff] at hc
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, ?_⟩
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [hn]; ring

/-! ## §3 — The identification on `L²(U(1))` forces the zeros onto the lattice `½ + 2πiℤ` -/

/-- **REAL — the over-constraint.** If `SpectralIdentificationOnCokernel` held on the compact-circle GNS,
every completed-ζ zero would lie on the discrete lattice `½ + 2πiℤ`. Since the zeros are not on this
lattice (the first height `≈ 14.1347 ∉ 2πℤ`), the identification is false on `L²(U(1))` — the compact
circle is the wrong base. The genuine construction belongs on a continuous-spectrum base
(`CoupledGNS = L²(ℝ)`), where the zeros are the absorption spectrum. -/
theorem cokernel_identification_forces_lattice
    (h : SpectralIdentificationOnCokernel) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 →
      ∃ n : ℤ, ρ = (1 / 2 : ℂ) + 2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I := by
  intro ρ hρ
  obtain ⟨p, hp, ξ, lam, hmem, hξ, heig, hcoord⟩ := h ρ hρ
  obtain ⟨n, hn⟩ := rotV_eigen_freq_quantized ξ lam hξ heig
  refine ⟨n, ?_⟩
  rw [sub_eq_iff_eq_add] at hcoord
  rw [hcoord, hn]; ring

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `rotateR_one_eq_id` / `rotV_one_eq_self` (period-1 collapse on the compact
   circle); `rotV_eigen_freq_quantized` (genuine `L²` rotation eigenmodes have `λ ∈ 2πℤ`);
   `cokernel_identification_forces_lattice` (`SpectralIdentificationOnCokernel` on `L²(U(1))` forces
   every zero onto `½ + 2πiℤ`).

2. **What this settles.** Attempting `SpectralIdentificationOnCokernel` on the shipped space does not hit
   an RH-grade wall — it computes an over-constraint to the lattice `½ + 2πiℤ`. The zeros are off that
   lattice (first height `≈ 14.1347 ∉ 2πℤ`), so the identification is FALSE on `L²(U(1))`: the compact
   circle's rotation spectrum is the rigid arithmetic lattice `2πℤ`, which cannot be the zeros' heights.

3. **Where the construction goes.** The fix is a base with a CONTINUOUS scaling spectrum `= ℝ`, so real
   heights are attainable — RET's `CoupledCrossedProductGNS.scalingFlow` on `L²(ℝ)` (no period collapse).
   There the zeros are the absorption spectrum, and the genuine non-circular theorem is the
   absorption→genuine-point-spectrum conversion on the cokernel of the prime transfer (the analog of
   Selberg's compactness; the archimedean place is the candidate mechanism). The reality-from-unitarity
   step `rh_from_cokernel_identification` never used the circle and survives the move.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms rotV_one_eq_self

#print axioms rotV_eigen_freq_quantized

#print axioms cokernel_identification_forces_lattice

end RET.Convergence.CokernelCircleSpectrumObstruction
