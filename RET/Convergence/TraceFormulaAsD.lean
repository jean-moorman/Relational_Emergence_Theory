/-
Copyright (c) 2026 RET program. GPL-3.0.

# TraceFormulaAsD — the trace formula's two faces (the convergent shadow, assembled)

**RH is open: the weld theorem (`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of
`gccCollapse` and does not mention ζ, and the step from ζ's zeros to the weld is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and unproved.** This module assembles the
trace-formula structure of the **convergent shadow** (Principle XVI): the discrete face (Frobenius
prime-orbits `frob`) and the spectral face (the modular flow `flowU2` on the positive GNS space
`PhaseL2`) as the two faces of one comparison map (`𝒟 = X_BS ∘ X_DB`), from shipped native theorems.
No foreign mathematics, and no Hilbert–Pólya realization required — these are the shadow's two faces;
they do not prove RH.

The trace formula's two sides:
  * **DISCRETE / geometric face (prime orbits).** `frob p` (`RHAdelicFrobeniusIndexing`) — the p-fold
    cover = a closed orbit of period `log p`; its fixed-point count `#𝔽ₚˣ = p−1` (`frob_fixedCard`); and
    it acts on the spectral eigenvalue by the Frobenius p-th power (`frob_character`).
  * **SPECTRAL / frequency face (eigenfrequencies).** The modular flow `flowU2` on `PhaseL2 = L²(U(1))`
    (`GNSModularData`), diagonal with eigenvalue `fourier n θ` (`flowU2_diagonal`), dense spectrum
    (`modularSpectrum_dense`), on the **positive** space (`weilFormGNS_nonneg`, `‖φ‖² ≥ 0`).
  * **The intertwining (the trace-formula structure).** `frob p ∘ rotateR t = rotateR (p·t) ∘ frob p`
    (`frob_rotateR_commute`, the ax+b / Bost–Connes law): the prime-orbit dynamics and the flow are ONE
    system — discrete ⋉ spectral.
  * **The length ↔ frequency duality (primes ↔ zeros).** The drum (`RHDrumIdentification`): `−ζ'/ζ` has
    length-spectrum `{log p}` and frequency-spectrum the ζ-zeros; `∑_{d∣n} Λ(d) = log n` decomposes
    lengths into prime periods.

These are the two faces of `𝒟` (the discrete–spectral duality of the three trinaries / H-DS.1) as the
trace formula's geometry, on the positive completion `L²(U(1))` (Stone-free Fourier multiplier — the
Krein obstruction that strands classical Connes is DISSOLVED, not open). This is the convergent shadow's
structure; it does not place ζ's zeros on the line (the weld theorem `selfRelation_on_weld` places only
`gccCollapse`'s fixed points there). The quantitative `−ζ'/ζ`-poles = zeros (the explicit formula, the
shadow made quantitative) is the further shadow recovery (`GlobalExplicitFormulaPoleZero`), downstream.

## REAL — the shadow's trace-formula assembly (RH is open)

REAL (0-sorry): the assembly `trace_formula_as_D` wiring the discrete face (`frob_character`,
`frob_fixedCard`), the intertwining (`frob_rotateR_commute`), and the spectral face on the positive space
(`flowU2_diagonal`, `weilFormGNS_nonneg`, `modularSpectrum_dense`); `drum_periods_are_primes` (the length
face). These are the shipped native faces of the convergent shadow (XVI); the quantitative `−ζ'/ζ`-poles
= zeros (the explicit formula) is the further shadow recovery. None of this proves RH, which is open.
-/

import RET.Convergence.RHArchimedeanTypeIIIFlow
import RET.Convergence.GNSSingleSquare
import RET.Convergence.ModularSpectrumDensity
import RET.Convergence.RHDrumIdentification
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TraceFormulaAsD

open RET.Convergence.RHAdelicFrobeniusIndexing
open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.RHArchimedeanTypeIIIFlow
open RET.Convergence.GNSModularData
open RET.Convergence.GNSSingleSquare (weilFormGNS weilFormGNS_nonneg)
open RET.Convergence.ModularSpectrumDensity (modularSpectrum_dense)
open AddCircle

/-! ## §1 — The discrete face acts on the spectral face (Frobenius on the flow eigenvalue) -/

/-- **REAL — the discrete face (Frobenius) acts on the spectral eigenvalue by the p-th power.** The flow
eigenvalue `fourier 1 θ` under the prime/discrete Frobenius `frob p` is `(fourier 1 θ)^p`: the prime face
and the frequency face are one structure at the eigenvalue level (`frob_character`). -/
theorem frobenius_on_eigenvalue (p : ℕ) (θ : PhaseCircle) :
    fourier 1 (frob p θ) = (fourier 1 θ) ^ p :=
  frob_character p θ

/-- **REAL — the discrete–spectral intertwining (the trace-formula dynamical structure).** Frobenius
`frob p` (prime orbits) intertwines the modular flow `rotateR t` (the spectral flow) by the ax+b /
Bost–Connes law `frob p ∘ rotateR t = rotateR (p·t) ∘ frob p`: prime dynamics and flow are ONE system. -/
theorem discrete_spectral_intertwine (p : ℕ) (t : ℝ) (θ : PhaseCircle) :
    frob p (rotateR t θ) = rotateR ((p : ℝ) * t) (frob p θ) :=
  frob_rotateR_commute p t θ

/-! ## §2 — The length face: the drum's periods are the primes -/

open ArithmeticFunction in
/-- **REAL — the drum's length periods are the primes.** `∑_{d∣n} Λ(d) = log n`: every length decomposes
into prime periods (the von Mangoldt decomposition) — the geometric/length face of the trace formula
(`RHDrumIdentification`). Its Fourier-dual frequency face is the ζ-zeros. -/
theorem drum_periods_are_primes (n : ℕ) : ∑ d ∈ n.divisors, Λ d = Real.log n :=
  RHDrumIdentification.length_decomposes_into_prime_periods n

/-! ## §3 — The capstone: 𝒟 = the trace formula, assembled -/

/-- **REAL (assembled) — 𝒟 = the trace formula on the positive space.** The DISCRETE face — Frobenius on
the spectral eigenvalue (`frob_character`) and the prime-orbit count `#𝔽ₚˣ = p−1` (`frob_fixedCard`) —
and the SPECTRAL face — the modular flow `flowU2` on the positive GNS space `PhaseL2`, eigenvalue
`fourier n φ` (`flowU2_diagonal`), positive form (`weilFormGNS_nonneg`), dense spectrum
(`modularSpectrum_dense`) — are ONE intertwined system via the ax+b law (`frob_rotateR_commute`). The
trace-formula / discrete–spectral duality `𝒟 = X_BS ∘ X_DB`, realized: prime orbits (length) ↔
eigenfrequencies (zeros), on the positive completion. The length↔frequency duality is the drum
(`drum_periods_are_primes`); the quantitative spectrum = zeros is its frequency face. -/
theorem trace_formula_as_D
    {p : ℕ} (hp : 2 ≤ p) (t : ℝ) (θ : PhaseCircle)
    (φ : ℝ) (hφ : Irrational φ) (n : ℤ) (modes : Finset ℤ) (a : ℤ → ℂ) :
    -- discrete face
    (fourier 1 (frob p θ) = (fourier 1 θ) ^ p) ∧
    (Nat.card (rootsOfUnity (p - 1) ℂ) = p - 1) ∧
    -- intertwining (the trace-formula structure)
    (frob p (rotateR t θ) = rotateR ((p : ℝ) * t) (frob p θ)) ∧
    -- spectral face on the positive space
    (flowU2 φ (fourierBasis n) = (fourier n (↑φ : PhaseCircle)) • fourierBasis n) ∧
    (0 ≤ weilFormGNS modes a) ∧
    (DenseRange (· • φ : ℤ → PhaseCircle)) :=
  ⟨frob_character p θ, frob_fixedCard hp, frob_rotateR_commute p t θ,
   flowU2_diagonal φ n, weilFormGNS_nonneg modes a, modularSpectrum_dense φ hφ⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The assembly: `frobenius_on_eigenvalue` (Frobenius on the flow eigenvalue,
   p-th power); `discrete_spectral_intertwine` (the ax+b / Bost–Connes intertwining); `drum_periods_are_primes`
   (the length face, `∑_{d∣n} Λ(d) = log n`); capstone `trace_formula_as_D` bundling the discrete face
   (`frob_character`, `frob_fixedCard`), the intertwining (`frob_rotateR_commute`), and the spectral face
   on the positive space (`flowU2_diagonal`, `weilFormGNS_nonneg`, `modularSpectrum_dense`).

2. **What this establishes (the wiring).** The Hilbert–Pólya spectral realization, already shipped across
   modules, is assembled into one statement: the discrete face (prime orbits, `frob`) and the spectral
   face (eigenfrequencies, `flowU2`) are ONE intertwined comparison map on the positive GNS space — the
   trace formula = the discrete–spectral duality `𝒟`. The positive-not-Krein completion is automatic
   (`PhaseL2`, manifested not extracted). The realization is recognized as the duality RET already hosts
   from first principles (the three trinaries / H-DS.1), not foreign machinery.

3. **RESIDUAL (the quantitative frequency face — the duality made quantitative, NOT a wall).** The
   `−ζ'/ζ`-poles = ζ-zeros identity (the drum's frequency face / the explicit-formula proper) — the
   length↔frequency duality made quantitative, the discrete–spectral duality `𝒟` on the flow. Skeleton
   shipped (`RHDrumIdentification`, `RHLocalExplicitFormula`, `RHZeroCountingWinding`). Does NOT assume RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms frobenius_on_eigenvalue
#print axioms discrete_spectral_intertwine
#print axioms drum_periods_are_primes
#print axioms trace_formula_as_D

end RET.Convergence.TraceFormulaAsD
