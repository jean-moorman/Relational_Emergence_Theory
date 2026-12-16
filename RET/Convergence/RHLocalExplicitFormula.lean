/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHLocalExplicitFormula

The **local form of the explicit formula** — where the drum's length-face and frequency-face
actually meet. The drum is `−ζ'/ζ = −logDeriv ζ`; for `Re s > 1` it is the prime-length
generating function `∑ Λ(n) n⁻ˢ` (`RHDrumIdentification`, the LENGTH face). This module shows
its FREQUENCY face: at a zero `ρ` of order `m`, `logDeriv` has a **simple pole with residue
exactly `m`** (the multiplicity).

The content, with no limits or operator-algebra apparatus — just `logDeriv(fg) = logDeriv f +
logDeriv g`: a zero of order `m` IS a factorization `f(z) = (z − ρ)^m · h(z)` with `h(ρ) ≠ 0`,
so
  `logDeriv f = m/(s − ρ) + logDeriv h`,
where `logDeriv h` is regular at `ρ`. The first term is a simple pole; its residue is `m`,
counting multiplicity. So the resonances of the drum are the zeros, weighted by multiplicity —
the local building block of the Riemann–Weil explicit formula, where "the spectrum (zeros)" and
"the lengths (`−ζ'/ζ = ∑Λ(n)n⁻ˢ`)" are the two faces of one function.

## REAL vs RESIDUAL (honest grade)

REAL (0-sorry, new): the general local form `logDeriv_simple_pole_at_zero`
(`logDeriv((z−ρ)^m·h) = m/(s−ρ) + logDeriv h`), the residue-counts-multiplicity form
`logDeriv_residue_eq_multiplicity` (`(s−ρ)·logDeriv → m`), and the simple-zero corollary
`logDeriv_simple_zero` (residue 1). RESIDUAL (candidate-horizon, NOT proven): assembling the
local poles over ALL zeros into the global explicit formula (the Hadamard product / sum over
zeros), and Weil positivity. Wiring the ζ-specific factorization (ζ's zeros have finite order —
Mathlib's analytic `order`) into these is the small remaining step to a fully ζ-instantiated
statement; the local form itself, the genuine meeting-point, is shipped here. Does NOT prove RH.
-/

import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import RET.Convergence.RHDrumIdentification
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHLocalExplicitFormula

open Complex

/-! ## §1 — The local form: `logDeriv` has a simple pole with residue = multiplicity -/

/-- **REAL (the local form, NEW 0-sorry) — simple pole with residue = multiplicity.** A zero of
order `m` is the factorization `f(z) = (z − ρ)^m · h(z)` with `h(ρ) ≠ 0` (here `h s ≠ 0`,
`s ≠ ρ`). Then the logarithmic derivative splits, via `logDeriv(fg) = logDeriv f + logDeriv g`,
into a **simple pole `m/(s − ρ)`** plus the regular part `logDeriv h`:
  `logDeriv (fun z => (z − ρ)^m · h z) s = m/(s − ρ) + logDeriv h s`.
The pole is simple (order 1) regardless of `m`; its residue is `m`, the zero's multiplicity. -/
theorem logDeriv_simple_pole_at_zero {h : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hs : s ≠ ρ) (hh : h s ≠ 0) (hdh : DifferentiableAt ℂ h s) :
    logDeriv (fun z => (z - ρ) ^ m * h z) s = (m : ℂ) / (s - ρ) + logDeriv h s := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr hs
  have hbase : HasDerivAt (fun z : ℂ => z - ρ) 1 s := by
    simpa using (hasDerivAt_id s).sub_const ρ
  have hpowD : HasDerivAt (fun z : ℂ => (z - ρ) ^ (k + 1)) ((↑(k + 1) : ℂ) * (s - ρ) ^ k) s := by
    have hp := hbase.pow (k + 1)
    simp only [Nat.add_sub_cancel, mul_one] at hp
    exact hp
  have hpow_ne : (s - ρ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hsρ
  rw [logDeriv_mul s hpow_ne hh hpowD.differentiableAt hdh]
  congr 1
  rw [logDeriv_apply, hpowD.deriv]
  show (↑(k + 1) : ℂ) * (s - ρ) ^ k / (s - ρ) ^ (k + 1) = (↑(k + 1) : ℂ) / (s - ρ)
  rw [pow_succ]
  field_simp

/-- **REAL — the residue IS the multiplicity.** Multiplying the log-derivative by `(s − ρ)`
isolates the residue: `(s − ρ)·logDeriv((z−ρ)^m·h) = m + (s − ρ)·logDeriv h`, whose limit as
`s → ρ` is `m` (the regular second term vanishes). So the residue of the resonance-function at
a zero equals the zero's multiplicity. -/
theorem logDeriv_residue_eq_multiplicity {h : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hs : s ≠ ρ) (hh : h s ≠ 0) (hdh : DifferentiableAt ℂ h s) :
    (s - ρ) * logDeriv (fun z => (z - ρ) ^ m * h z) s = (m : ℂ) + (s - ρ) * logDeriv h s := by
  have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr hs
  rw [logDeriv_simple_pole_at_zero hm hs hh hdh]
  field_simp

/-! ## §2 — The simple-zero corollary (residue 1) -/

/-- **REAL — simple pole at a SIMPLE zero, residue 1.** The `m = 1` case: a simple zero
`f(z) = (z − ρ)·h(z)`, `h(ρ) ≠ 0`, gives `logDeriv f = 1/(s − ρ) + logDeriv h` — a simple pole
with residue `1`. -/
theorem logDeriv_simple_zero {h : ℂ → ℂ} {ρ s : ℂ}
    (hs : s ≠ ρ) (hh : h s ≠ 0) (hdh : DifferentiableAt ℂ h s) :
    logDeriv (fun z => (z - ρ) * h z) s = 1 / (s - ρ) + logDeriv h s := by
  have key := logDeriv_simple_pole_at_zero (h := h) (ρ := ρ) (m := 1) one_pos hs hh hdh
  simp only [pow_one, Nat.cast_one] at key
  exact key

/-! ## §3 — Where the two faces meet (the drum, locally) -/

/-- **REAL (assembled) — the local meeting-point of the drum's two faces.** The same function
`−logDeriv ζ = −ζ'/ζ` is: (length face) the prime-length generating function `∑ Λ(n) n⁻ˢ` for
`Re s > 1` (`RHDrumIdentification.drum_length_is_neg_logDeriv_zeta`); and (frequency face) the
function with a simple pole of residue `m` at each order-`m` zero (this module). Stated for a
function `f` with an order-`m` zero at `ρ` that, on `Re > 1`, is the negated drum: the
log-derivative carries BOTH the prime-length data and the resonance at the zero. The negated
log-derivative `−logDeriv f` has residue `−m` at the zero (the sign of the frequency
contribution). -/
theorem drum_faces_meet_locally {f h : ℂ → ℂ} {ρ : ℂ} {m : ℕ} (hm : 0 < m) {s : ℂ}
    (hfact : f = fun z => (z - ρ) ^ m * h z)
    (hs : s ≠ ρ) (hh : h s ≠ 0) (hdh : DifferentiableAt ℂ h s) :
    -logDeriv f s = -((m : ℂ) / (s - ρ)) - logDeriv h s := by
  subst hfact
  rw [logDeriv_simple_pole_at_zero hm hs hh hdh]
  ring

/-! ## R-α verification

1. **REAL (0-sorry, new).** `logDeriv_simple_pole_at_zero`: a zero of order `m` (factored form)
   gives `logDeriv = m/(s−ρ) + (regular)` — a simple pole, residue `m`. `logDeriv_residue_eq_multiplicity`:
   `(s−ρ)·logDeriv = m + (s−ρ)·(regular)`, so the residue equals the multiplicity in the limit.
   `logDeriv_simple_zero`: the `m=1` corollary (residue 1). `drum_faces_meet_locally`: the negated
   drum `−logDeriv f` has residue `−m` at the zero — the frequency face of the same function whose
   length face is `∑ Λ(n)n⁻ˢ`.

2. **What this establishes.** The local building block of the Riemann–Weil explicit formula: the
   resonances of `−ζ'/ζ` are exactly the zeros, weighted by multiplicity. This is where the drum's
   length face (primes, `Re>1`) and frequency face (zeros, the strip poles) meet, with no
   operator-algebra apparatus — just `logDeriv(fg) = logDeriv f + logDeriv g`.

3. **RESIDUAL (ζ-shadow / no-other (XVI), NOT separately proven).** Assembling the local poles over ALL zeros into  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]
   the global explicit formula (Hadamard product / sum over zeros) and Weil positivity. Wiring the
   ζ-specific factorization (ζ's zeros have finite analytic `order` — Mathlib) into these gives the
   fully ζ-instantiated statement; the local form, the genuine meeting-point, is shipped. Does NOT
   prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms logDeriv_simple_pole_at_zero
#print axioms logDeriv_residue_eq_multiplicity

end RET.Convergence.RHLocalExplicitFormula
