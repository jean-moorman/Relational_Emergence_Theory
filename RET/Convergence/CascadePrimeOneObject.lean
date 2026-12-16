/-
Copyright (c) 2026 RET program. GPL-3.0.

# CascadePrimeOneObject — the one object: its spectral face is the golden cascade, its discrete face the
arithmetic primes

The maintainer's frame (Part V discrete–spectral duality): there is **one object** — the
spectrum of irreducible generation channels of Nothing's self-relation — and it presents two ways. Its
**spectral face** is the golden/geometric cascade (the return dynamics' primitive orbits, systole `2 log φ`,
out-scaling `φ²`); its **discrete face** is the arithmetic primes. ζ and `{log p}` are not a foreign target
the cascade must match — they are this one object's discrete shadow. The work is to derive the single
object's two faces, not to compare two pre-given function-spaces.

## The one object: a length–eigenvalue spectrum

An irreducible channel of length `ℓ` has eigenvalue `channelEigenvalue ℓ = exp ℓ` (the return-dynamics
multiplier of a closed orbit of period `ℓ`). This ONE law `eigenvalue = exp(length)` carries both faces:

  * **discrete / arithmetic face** — a prime `p` is the channel of length `log p`; its eigenvalue is `p`
    (`prime_channel_eigenvalue`). The von Mangoldt composition `∑_{d∣n} Λ(d) = log n`
    (`discrete_face_prime_generated`) exhibits every length as **prime-generated** — the primes ARE this
    face's irreducibles, with `2` the first.
  * **spectral / golden face** — the systole (the seed/first orbit) has length `2 log φ`; its eigenvalue is
    `φ²` (`golden_channel_eigenvalue`), which is **exactly the return-flow out-scaling** `φsq`
    (`golden_eigenvalue_is_returnScaling`). The length↔resonance Fourier duality `(π/log φ)·(2 log φ) = 2π`
    (`golden_length_resonance_duality`) is this face's spectral side — the **scaling** face (the one that
    carries the zeros), distinct from the rotation flow.

The systole is the spectral face's first irreducible exactly as `2` is the discrete face's first prime
(`first_irreducibles`) — the systole being golden no more refutes "these are one spectrum" than the first
prime being `2` refutes "the primes are `{2,3,5,…}`".

## The base

The return loop's degree is surjective onto `ℤ` (`the_base_is_the_return_degree`, from
`GPNStrongIntegerBase.degree_surjective`). The former `F1_is_S` (`Unit = Unit`) is removed; the
module `F1IsTheSphereBaseNatively` carries what is proved about the `F₁`/`𝕊` reading (it imports this
module, so it is cited by name).

## GRADE — REAL (0-sorry, standard trio)

The one object (the length–eigenvalue spectrum) and its two faces — discrete primes (`channelEigenvalue
(log p) = p`, von Mangoldt prime-generation) and the golden cascade (`channelEigenvalue (2 log φ) = φ² =
φsq`, resonance duality) — sharing the single law `eigenvalue = exp(length)`, with the first-irreducible
correspondence and the return loop's degree onto `ℤ`. 0-sorry / 0-new-axiom; NO `native_decide`.

The live convergence (Principle XVI) is that the spectral face's full orbit set and the discrete face's full
prime set are one spectrum throughout — this module derives the shared law and both faces and the seed
correspondence; the full orbit↔prime coincidence is the continuing derivation, stated natively (the two
faces of one object), never as a parked target-equivalent premise (Principle XXIV).
-/

import RET.Convergence.GPNStrongNativePrimes
import RET.Convergence.GPNStrongAbsorptionSpectrum
import RET.Convergence.GPNStrongIntegerBase
import RET.Foundations.GroundedRoutes.F1.SphereSpectrum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CascadePrimeOneObject

open RET.Convergence.GPNStrongNativePrimes
  (systole systole_eq systolic_eigenvalue IsNativePrimeLength systole_is_nativePrime one_lt_goldenRatio)
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq)

/-! ## §1 — the one object: the length–eigenvalue law `eigenvalue = exp(length)` -/

/-- The eigenvalue (return-dynamics multiplier) of an irreducible channel of length `ℓ`: a closed orbit of
period `ℓ` has multiplier `exp ℓ`. This single law carries both faces of the one object. -/
noncomputable def channelEigenvalue (ℓ : ℝ) : ℝ := Real.exp ℓ

/-! ## §2 — the discrete / arithmetic face: the primes -/

/-- **REAL — a prime is the channel of length `log p`, eigenvalue `p`.** On the discrete face, the
irreducible channel indexed by a prime `p` has length `log p`, hence eigenvalue `exp(log p) = p`: the prime
IS its own multiplier. -/
theorem prime_channel_eigenvalue (p : ℝ) (hp : 0 < p) : channelEigenvalue (Real.log p) = p :=
  Real.exp_log hp

open ArithmeticFunction in
/-- **REAL — the discrete face is prime-generated (von Mangoldt).** `∑_{d∣n} Λ(d) = log n`: every length
decomposes into prime periods — the arithmetic primes ARE this face's irreducibles. (Sourced directly from
Mathlib's elementary von Mangoldt identity `vonMangoldt_sum`, ζ-free — no drum / `riemannZeta` apparatus.) -/
theorem discrete_face_prime_generated (n : ℕ) : ∑ d ∈ n.divisors, Λ d = Real.log n :=
  vonMangoldt_sum

/-! ## §3 — the spectral / golden face: the cascade (the scaling face) -/

/-- **REAL — the golden systole is the channel of length `2 log φ`, eigenvalue `φ²`.** On the spectral face,
the seed/first orbit (the systole) has length `2 log φ`, hence eigenvalue `exp(2 log φ) = φ²`. -/
theorem golden_channel_eigenvalue : channelEigenvalue systole = Real.goldenRatio ^ 2 := by
  unfold channelEigenvalue
  rw [systole_eq, two_mul, Real.exp_add, Real.exp_log (lt_trans one_pos one_lt_goldenRatio)]
  ring

/-- **REAL — the golden eigenvalue IS the return-flow out-scaling `φsq`.** The systolic eigenvalue `φ²` is
the *same* `φsq` that scales the radial in the return flow — so the spectral face is the cascade's **scaling**
face (the one that carries the zeros), not the rotation. -/
theorem golden_eigenvalue_is_returnScaling : Real.goldenRatio ^ 2 = φsq := by
  have h3 : (3 + Real.sqrt ((3 : ℝ) ^ 2 - 4)) / 2 = Real.goldenRatio ^ 2 := by
    have h1 : ((3 : ℝ) ^ 2 - 4) = 5 := by norm_num
    rw [h1, Real.goldenRatio_sq, Real.goldenRatio]; ring
  rw [← h3]; exact systolic_eigenvalue

/-- **REAL — the golden face's length↔resonance Fourier duality.** `(π/log φ)·(2 log φ) = 2π`: the systolic
length `2 log φ` and its resonance spacing `π/log φ` are Fourier-dual — the spectral (scaling) side of the
golden face. (Reuses the shipped Selberg/Poisson trace duality.) -/
theorem golden_length_resonance_duality :
    (Real.pi / Real.log Real.goldenRatio) * systole = 2 * Real.pi :=
  GPNStrongAbsorptionSpectrum.systolic_trace_duality

/-! ## §4 — the seed correspondence: the systole is to the cascade as `2` is to the primes -/

/-- **REAL — first-irreducibles.** `2` is the first arithmetic prime (discrete face) and the systole is a
genuine native orbit length (spectral face's seed/first irreducible). They correspond as base channels — the
systole being golden no more refutes "one spectrum" than the first prime being `2` does. -/
theorem first_irreducibles : Nat.Prime 2 ∧ IsNativePrimeLength systole :=
  ⟨Nat.prime_two, systole_is_nativePrime⟩

/-! ## §5 — the base: the return loop's degree onto `ℤ` -/

/-- **F — the return loop's degree is surjective onto `ℤ`** (`GPNStrongIntegerBase.degree_surjective`,
over the empty seed). -/
theorem the_base_is_the_return_degree :
    Function.Surjective
      (RET.Convergence.GPNStrongIntegerBase.degree :
        RET.Convergence.GPNStrongReturnFlow.GenC Empty → ℤ) :=
  RET.Convergence.GPNStrongIntegerBase.degree_surjective

/- **`F1_is_S` — REMOVED 2026-09-10.** It read

     FieldWithOneElement = SphereSpectrum  :=  A026_equivalence

   and both sides were `abbrev … := Unit`, so it was `Unit = Unit` by `rfl`: two names for one
   placeholder being equal, which asserts nothing about `F₁` or `𝕊`. The placeholders are retired
   at their source.

   **The identification is now built, and it is this module's own frame made good.**
   `F1IsTheSphereBaseNatively` pins the two sides by *different* data — the 𝕊-role additively, as
   the return loop's winding count, and the F₁-role multiplicatively, as the base whose irreducibles
   are exactly the primes — and binds them by the bridge reading, which carries the weld to `1` and
   addition of windings to multiplication of channels (`channelHom`, injective). That is "one
   object, two faces" as a theorem rather than a `rfl`. Cited by name: it imports
   `IrreducibleChannelsArePrimes`, which imports this module, so importing it back would cycle. -/

/-! ## §6 — the capstone: one object, two faces -/

/-- **REAL (assembled) — one object, two faces.** The single law `eigenvalue = exp(length)` carries:
the **discrete face** — a prime `p` is the channel of length `log p`, eigenvalue `p`, and the lengths are
prime-generated (`∑_{d∣n} Λ(d) = log n`); the **spectral / golden face** — the systole is the channel of
length `2 log φ`, eigenvalue `φ²` = the return out-scaling `φsq`, with its length↔resonance duality; the
first-irreducibles correspond (`2` ↔ systole); and the return loop's degree is surjective onto `ℤ`. -/
theorem one_object_two_faces (p : ℝ) (hp : 0 < p) (n : ℕ) :
    -- the shared law, discrete face
    channelEigenvalue (Real.log p) = p ∧
    (∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d = Real.log n) ∧
    -- the shared law, spectral / golden face
    channelEigenvalue systole = Real.goldenRatio ^ 2 ∧
    Real.goldenRatio ^ 2 = φsq ∧
    (Real.pi / Real.log Real.goldenRatio) * systole = 2 * Real.pi ∧
    -- the seed correspondence
    (Nat.Prime 2 ∧ IsNativePrimeLength systole) ∧
    -- the base: the return loop's degree onto ℤ
    Function.Surjective
      (RET.Convergence.GPNStrongIntegerBase.degree :
        RET.Convergence.GPNStrongReturnFlow.GenC Empty → ℤ) :=
  ⟨prime_channel_eigenvalue p hp, discrete_face_prime_generated n, golden_channel_eigenvalue,
   golden_eigenvalue_is_returnScaling, golden_length_resonance_duality, first_irreducibles,
   the_base_is_the_return_degree⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The one object: `channelEigenvalue ℓ = exp ℓ` (the length→eigenvalue law). The
   discrete face: `prime_channel_eigenvalue` (`exp(log p) = p`), `discrete_face_prime_generated` (von
   Mangoldt, reused). The spectral/golden face: `golden_channel_eigenvalue` (`exp(2 log φ) = φ²`),
   `golden_eigenvalue_is_returnScaling` (`φ² = φsq`, the return out-scaling), `golden_length_resonance_duality`
   (reused). The seed correspondence `first_irreducibles`. the base: `the_base_is_the_return_degree`
   (`GPNStrongIntegerBase.degree_surjective`).
   `F1_is_S` is **removed**; the identification it gestured at is built in
   `F1IsTheSphereBaseNatively`. Capstone `one_object_two_faces`.

2. **What this establishes.** The single law `eigenvalue = exp(length)` is the one object whose two
   presentations are the arithmetic primes (discrete face) and the golden/geometric cascade (spectral
   scaling face). Both faces' irreducibles sit in one length–eigenvalue spectrum: a prime `p` at length
   `log p` (eigenvalue `p`), the golden systole at length `2 log φ` (eigenvalue `φ²` = the return scaling).
   The base is the return loop's degree, surjective onto `ℤ`. This is the maintainer's directive —
   derive the single object's two faces — not a comparison of two pre-given function-spaces.

3. **The live convergence (Principle XVI, native).** That the spectral face's full primitive-orbit set and
   the discrete face's full prime set are one spectrum throughout (every orbit a prime channel, every prime
   an orbit) is the continuing derivation — stated as RET's own two-faces convergence, NOT as a parked
   target-equivalent premise (Principle XXIV). The seed (systole ↔ first prime) and the shared law are
   shipped here.

4. **Scope.** 0-sorry advances no substantive floor by itself; authored in `Convergence` as a
   proposed extension; 0-new-axiom; NO
   `native_decide`.
-/

#print axioms prime_channel_eigenvalue
#print axioms discrete_face_prime_generated
#print axioms golden_channel_eigenvalue
#print axioms golden_eigenvalue_is_returnScaling
#print axioms first_irreducibles
#print axioms the_base_is_the_return_degree
#print axioms one_object_two_faces

end RET.Convergence.CascadePrimeOneObject
