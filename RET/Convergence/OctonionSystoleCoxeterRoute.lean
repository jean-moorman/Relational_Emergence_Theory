/-
Copyright (c) 2026 RET program. GPL-3.0.

# OctonionSystoleCoxeterRoute

The depth-3 (octonion / `E8`) systole via the LINEAR-LATTICE route — generalizing
`GenerativeRateMinimality.eigenvalue_ge_phiSq` from the `SL₂(ℤ)` case to the
`E8`-host, with NO trace formula on the non-associative octonion algebra.

## The reframe (linear algebra all the way, not orbit counting)

A Selberg/Ruelle orbit count on the octonion host is blocked: non-associativity
kills the cyclic trace and conjugacy classes, and there is no group (only a Moufang
loop). RET sidesteps this entirely. The forced host lattice is `E8` (= the lattice
of integral octonions, from the Cayley–Dickson cascade); over-extended to the
Lorentzian `E10 = E8^{++}` to admit a hyperbolic (Salem) Coxeter element. Its
**systole is the spectral radius of the Coxeter element acting LINEARLY on the root
lattice** — and that Coxeter element's characteristic polynomial is **Lehmer's
polynomial** (McMullen 2002):
  `L(x) = x¹⁰ + x⁹ − x⁷ − x⁶ − x⁵ − x⁴ − x³ + x + 1`.
Reflections act linearly on the lattice in `ℝ⁸`; the trace there is perfectly
cyclic; the non-associativity is frozen into the lattice GEOMETRY and never
invoked. The systole is read off the linear char poly — exactly as `c₀ = 2 log φ`
was the minimal `SL₂(ℤ)` spectral radius (`eigenvalue_ge_phiSq`), one rank down.

## What is REAL here (0-sorry, linear algebra)

  · `lehmer_reciprocal` — `L` is reciprocal/palindromic (the Salem `λ ↔ 1/λ`
    pairing — the depth-3 analog of the `x² − cx + 1` reciprocal structure).
  · `lehmer_root_in_Ioo` — `L` has a real root `λ ∈ (1,2)` (IVT: `L(1) = −1 < 0`,
    `L(2) = 1291 > 0`): a genuine hyperbolic spectral radius `> 1`. The systole
    `c₂ = 2 log λ` exists and is positive.
  · `octonion_systole_hyperbolic` — the root has trace `λ + 1/λ > 2`
    (`SalemSystoleMinimalityTemplate`) and entropy `2 log λ > 0`: it is a hyperbolic
    Salem systole, fitting the SAME minimality template as `φ²`.

## The residual (honest — "hard but ordinary")

What is NOT proven: that this Coxeter Salem is the MINIMAL one (McMullen 2002, a
deep linear-algebra theorem) and the ABSOLUTE minimum over all Salem numbers
(Lehmer's conjecture — OPEN). RET needs only the cascade's determinate value (the
`E8`-host Coxeter spectral radius, computed here as a root of `L`), not the global
Lehmer minimum. The computation is forced + linear; the minimality is the residual.
NOT claimed: a named physical constant, or the running rate `ρ_k → ρ_{k+1}`.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import RET.Convergence.SalemSystoleMinimalityTemplate

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.OctonionSystoleCoxeterRoute

open RET.Convergence.SalemSystoleMinimalityTemplate

/-! ## §1 — Lehmer's polynomial (the E10 Coxeter characteristic polynomial) -/

/-- **Lehmer's polynomial** as a real function — the characteristic polynomial of
the `E10 = E8^{++}` Coxeter element (McMullen). Its largest root is the depth-3
(octonion-host) systole's spectral radius. -/
def lehmer (x : ℝ) : ℝ :=
  x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1

theorem lehmer_one : lehmer 1 = -1 := by unfold lehmer; norm_num

theorem lehmer_two : lehmer 2 = 1291 := by unfold lehmer; norm_num

theorem continuous_lehmer : Continuous lehmer := by unfold lehmer; fun_prop

/-- **REAL.** Lehmer's polynomial is RECIPROCAL / palindromic: `x¹⁰·L(1/x) = L(x)`.
So its roots pair `λ ↔ 1/λ` — the Salem structure (one root `> 1`, its reciprocal
`< 1`), the depth-3 analog of the `x² − cx + 1` reciprocal pairing. -/
theorem lehmer_reciprocal (x : ℝ) (hx : x ≠ 0) :
    x ^ 10 * lehmer (1 / x) = lehmer x := by
  unfold lehmer
  field_simp
  ring

/-! ## §2 — The systole spectral radius `λ > 1` exists (IVT, linear) -/

/-- **REAL.** Lehmer's polynomial has a real root `λ ∈ (1,2)` — via the
intermediate value theorem on `[1,2]` (`L(1) = −1 < 0`, `L(2) = 1291 > 0`). This is
the Coxeter spectral radius (the systole's `ρ`), `> 1` (hyperbolic), obtained by
linear algebra (the char poly), with NO trace formula. -/
theorem lehmer_root_in_Ioo : ∃ lam : ℝ, 1 < lam ∧ lam < 2 ∧ lehmer lam = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (lehmer 1) (lehmer 2) := by
    rw [lehmer_one, lehmer_two]; constructor <;> norm_num
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
      continuous_lehmer.continuousOn hmem
  refine ⟨lam, ?_, ?_, hlam_eq⟩
  · rcases lt_or_eq_of_le hlam_mem.1 with h | h
    · exact h
    · rw [← h, lehmer_one] at hlam_eq; norm_num at hlam_eq
  · rcases lt_or_eq_of_le hlam_mem.2 with h | h
    · exact h
    · rw [h, lehmer_two] at hlam_eq; norm_num at hlam_eq

/-! ## §3 — The systole is a hyperbolic Salem systole (template applies) -/

/-- **REAL.** The depth-3 systole is hyperbolic and positive: the Coxeter spectral
radius `λ > 1` has trace `λ + 1/λ > 2` (the `SalemSystoleMinimalityTemplate`
hyperbolicity criterion) and entropy `c₂ = 2 log λ > 0`. So the `E8`-host systole
fits the SAME minimality template as the depth-0 `φ²` — one rank up, via the
Coxeter char poly rather than the integer trace. -/
theorem octonion_systole_hyperbolic :
    ∃ lam : ℝ, 1 < lam ∧ lehmer lam = 0 ∧ 2 < lam + 1 / lam ∧ 0 < 2 * Real.log lam := by
  obtain ⟨lam, h1, _, h0⟩ := lehmer_root_in_Ioo
  refine ⟨lam, h1, h0, trace_gt_two_of_gt_one lam h1, ?_⟩
  have : 0 < Real.log lam := Real.log_pos h1
  linarith

/-! ## §4 — The Coxeter-route systole, assembled -/

/-- **REAL (assembled) — the depth-3 systole via the linear-lattice route.** The
octonion/`E8`-host systole is the largest root `λ` of the `E10` Coxeter element's
characteristic polynomial (Lehmer's polynomial `L`): `L` is reciprocal (Salem),
`λ ∈ (1,2)` exists (`> 1`, hyperbolic), and the systole `c₂ = 2 log λ > 0`. All
linear algebra (char poly + IVT + reciprocity), no trace formula on the
non-associative algebra — generalizing `eigenvalue_ge_phiSq` (the `SL₂(ℤ)`/`φ²`
case) to the `E8`-host. MINIMALITY (this is the smallest such) is the residual
(McMullen / Lehmer's conjecture), needed only for the global claim, not for the
cascade's determinate value. -/
theorem coxeter_systole_route :
    (∀ x : ℝ, x ≠ 0 → x ^ 10 * lehmer (1 / x) = lehmer x) ∧
    (∃ lam : ℝ, 1 < lam ∧ lehmer lam = 0 ∧ 0 < 2 * Real.log lam) := by
  refine ⟨lehmer_reciprocal, ?_⟩
  obtain ⟨lam, h1, hL, _, hc⟩ := octonion_systole_hyperbolic
  exact ⟨lam, h1, hL, hc⟩

/-! ## R-α verification

1. **§1–§4 REAL (0-sorry), linear algebra.** Lehmer's polynomial `L` (the `E10`
   Coxeter char poly) is reciprocal (`lehmer_reciprocal`, the Salem `λ↔1/λ`
   pairing); it has a root `λ ∈ (1,2)` by IVT (`lehmer_root_in_Ioo`, the spectral
   radius `> 1`); the systole `c₂ = 2 log λ > 0` is hyperbolic with trace `> 2`,
   fitting the `SalemSystoleMinimalityTemplate` (`octonion_systole_hyperbolic`).
   All via the char poly on the LINEAR root lattice — no trace formula, no
   cyclic-trace / conjugacy machinery on the non-associative octonion algebra.

2. **The generalization.** `eigenvalue_ge_phiSq` was the depth-0 `SL₂(ℤ)` systole
   (degree-2 reciprocal, `φ²`, minimal trace 3). This is the depth-3 `E8`/`E10`
   systole (degree-10 reciprocal `L`, Lehmer's root). Both are Coxeter/Salem
   spectral radii read off a characteristic polynomial — the linear-lattice route
   the reframe-first gate prescribes (refuse the octonionic trace formula; compute
   the Coxeter spectral radius of the forced lattice).

3. **The residual (honest).** That `L`'s root is the MINIMAL Coxeter Salem
   (McMullen 2002) and the ABSOLUTE minimum (Lehmer's conjecture) is NOT proven —
   it is the hard-but-ordinary residual. RET needs only the cascade's determinate
   value (this Coxeter spectral radius), not the global minimum. NOT claimed: a
   named physical constant; the running rate `ρ_k→ρ_{k+1}`. The identification
   `L = E10` Coxeter char poly is McMullen-cited (a verifiable linear-algebra fact
   about the forced lattice), not an external assumption.

-/

#print axioms lehmer_root_in_Ioo
#print axioms coxeter_systole_route

end RET.Convergence.OctonionSystoleCoxeterRoute
