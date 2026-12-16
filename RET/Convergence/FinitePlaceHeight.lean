/-
Copyright (c) 2026 RET program. GPL-3.0.

# FinitePlaceHeight — the finite-place leg of the height (Frobenius local intersection multiplicities)

**The finite-place local heights are non-negative: each is `(log p)·mₚ` with `mₚ` the local intersection
multiplicity at `p` = the Frobenius fixed-point count `#𝔽ₚˣ = p−1` (`frob_fixedCard`) — a cardinality
`≥ 0` — and `log p ≥ 0`. The finite local intersections (point counts) are well-signed, native via RET's
`frob`. CRUCIAL HONEST CAVEAT: in the Weil-positivity quadratic form the prime terms enter
SUBTRACTIVELY, so this non-negativity is the magnitude being SUBTRACTED — the residual is precisely that
the archimedean positive part dominates it.**

The prior rung (`ArchimedeanGreenPositivity`) shipped the archimedean leg (the Green's kernel is positive,
Bochner). This module ships the finite-place leg: the local intersection multiplicities at the finite
places are point counts `≥ 0` (the Lefschetz/Frobenius fixed-point counts `Γ·Δ` at `p`, = `p−1` for
`𝔾ₘ`, `frob_fixedCard`), so the finite-place contribution `∑ₚ (log p)·mₚ` is `≥ 0`.

## The sign caveat (so this is not mis-read as "helping" positivity)

The Weil explicit formula reads, schematically, `(zeros) = (archimedean) − ∑ₚ (log p)·(counts)`. The
finite/prime terms enter with a **minus**. So the finite-place non-negativity shipped here is the size of
the quantity being SUBTRACTED — it does NOT by itself push toward positivity; on the contrary it is the
obstruction the archimedean positive part must overcome **place-by-place**. But the place-by-place
"domination" is NOT the heart of RH — it is an extraction artifact of splitting the Weil form into
per-place legs. In the global single-self-relation frame `W = ‖φ‖²` the local dissipation cancels in
`∏_v |x|_v = 1` and positivity is automatic, with domination a corollary
(`WeilDominationDissolved`); the genuine residual is the GLOBAL self-closure
(`RHGlobalSelfClosureProductFormula`), not a single-place dominance miracle. This module ships the
well-signedness of the finite leg (non-negative cardinalities), one local factor of that global form.

## REAL vs RESIDUAL

REAL (0-sorry): `finitePairing_nonneg` (finite local heights from non-negative multiplicities + `log p ≥ 0`
⟹ `≥ 0`); `frobeniusLocalMult` + `frobeniusLocalMult_eq_fixedCard` (the local multiplicity = the Frobenius
fixed-point count `#𝔽ₚˣ = p−1`, native via `frob_fixedCard`); `finitePairing_frobenius_nonneg` (the
finite-place pairing from Frobenius counts is `≥ 0`). RESIDUAL: the GLOBAL self-closure
(`RHGlobalSelfClosureProductFormula`) — the zero modes returning on the adelic flow whose modulus is the
identity by `∏_v |x|_v = 1`; the per-place "domination" is a corollary of the global single-square form
(`WeilDominationDissolved`), not the terminal heart. Does NOT close RH; this finite leg is one local factor.
-/

import RET.Convergence.ArchimedeanGreenPositivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.FinitePlaceHeight

open RET.Convergence.RHAdelicFrobeniusIndexing

/-! ## §1 — The finite-place pairing and its non-negativity -/

/-- The finite-place contribution to the height pairing: `∑ₚ (log p)·mₚ`, `mₚ` the local intersection
multiplicity at the prime `p` (a point count). -/
noncomputable def finitePairing (primes : Finset ℕ) (m : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primes, Real.log p * m p

/-- **REAL — the finite local heights are non-negative.** With local multiplicities `mₚ ≥ 0` (point
counts) and primes `p ≥ 1` (so `log p ≥ 0`), the finite-place pairing is `≥ 0`. (Sign caveat: in the
Weil form this is the quantity being subtracted — see module header.) -/
theorem finitePairing_nonneg (primes : Finset ℕ) (m : ℕ → ℝ)
    (hm : ∀ p ∈ primes, 0 ≤ m p) (hp : ∀ p ∈ primes, 1 ≤ p) :
    0 ≤ finitePairing primes m := by
  apply Finset.sum_nonneg
  intro p hpm
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp p hpm)) (hm p hpm)

/-! ## §2 — The local multiplicity = the Frobenius fixed-point count (native via `frob`) -/

/-- The finite local intersection multiplicity at `p`: the Frobenius fixed-point count `#𝔽ₚˣ = p − 1`
(the Lefschetz number `Γ·Δ` at `p`). A cardinality. -/
def frobeniusLocalMult (p : ℕ) : ℕ := p - 1

/-- **REAL — the local multiplicity IS the Frobenius fixed-point count.** `frobeniusLocalMult p =
#𝔽ₚˣ = Nat.card (rootsOfUnity (p−1) ℂ)` (`frob_fixedCard`): the finite local intersection is the
`x(x)=x` fixed-point count of `frob p`, native. -/
theorem frobeniusLocalMult_eq_fixedCard {p : ℕ} (hp : 2 ≤ p) :
    frobeniusLocalMult p = Nat.card (rootsOfUnity (p - 1) ℂ) := by
  rw [frobeniusLocalMult, frob_fixedCard hp]

/-- **REAL — the finite-place pairing from Frobenius fixed-point counts is non-negative.** Instantiated
with the Lefschetz/Frobenius local multiplicities (cardinalities `≥ 0`, `Nat.cast_nonneg`): the
finite-place height pairing is `≥ 0`. The finite local intersections (point counts) are well-signed,
native via `frob`. (Sign caveat: subtractive in the Weil form — see header.) -/
theorem finitePairing_frobenius_nonneg (primes : Finset ℕ) (hp : ∀ p ∈ primes, 1 ≤ p) :
    0 ≤ finitePairing primes (fun p => (frobeniusLocalMult p : ℝ)) :=
  finitePairing_nonneg primes _ (fun p _ => Nat.cast_nonneg _) hp

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `finitePairing` (the finite-place height `∑ₚ (log p)·mₚ`) +
   `finitePairing_nonneg` (non-negative for `mₚ ≥ 0`, `p ≥ 1`); `frobeniusLocalMult` +
   `frobeniusLocalMult_eq_fixedCard` (the local multiplicity = the Frobenius fixed-point count
   `#𝔽ₚˣ = p − 1`, native via `frob_fixedCard`); `finitePairing_frobenius_nonneg` (the finite-place
   pairing from these counts is `≥ 0`, via `Nat.cast_nonneg`).

2. **What this establishes (the finite leg, well-signed).** The finite-place local heights are
   non-negative intersection multiplicities — the Lefschetz/Frobenius fixed-point counts `Γ·Δ` at each
   `p` (`x(x)=x` at exponent `p`, native via RET's `frob`). The finite half of the height pairing is a
   sum of `(log p)·(count)`, all non-negative.

3. **RESIDUAL (the global Weil assembly — the genuine heart, sign caveat binding).** The Weil-positivity
   form has the prime terms entering SUBTRACTIVELY (`(zeros) = (archimedean) − ∑ₚ (log p)·counts`), so
   the finite leg's non-negativity is the magnitude being subtracted — NOT a step toward positivity. The
   residual is the **domination**: the archimedean positive part (`ArchimedeanGreenPositivity`) dominates
   the subtractive finite leg (this module). That domination is the genuine remaining mathematics of Weil
   positivity / RH. Does NOT close RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms finitePairing_nonneg
#print axioms frobeniusLocalMult_eq_fixedCard
#print axioms finitePairing_frobenius_nonneg

end RET.Convergence.FinitePlaceHeight
