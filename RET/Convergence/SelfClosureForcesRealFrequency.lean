/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.SelfClosureForcesRealFrequency — a self-closure has a real frequency.

The native forcing behind R4.a, stated without the global-isometry crutch. A
**self-closure** is a configuration whose modular orbit *returns to itself* at some
real period `T`: `e^{iTλ} • ψ = ψ` (`ψ ≠ 0`). This is `x(x) = x` for the orbit —
the Hopf twist closing on itself. Closure forces the frequency `λ` to be **real**:
a complex frequency spirals (`|e^{iTλ}| = e^{−T·Im λ} ≠ 1`) and can never return,
so it is not a self-closure at all.

This is the RET-native content the isometry framing obscured. Reality of the
frequency is not imposed by a positive metric on top of the dynamics; it is
*constitutive of closing*. The zeros, as the self-closures of the Hopf-twist /
prime configurations, therefore carry real frequencies — they are on the phase
circle because closing and being-on-the-phase-circle are one act. An "off-line
zero" would be a self-closure that fails to close — a contradiction in terms.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.SelfClosureForcesRealFrequency

open Complex

/-! ## §1 — A returning orbit has a real frequency -/

/-- **REAL — closure forces real frequency.** If a configuration `ψ ≠ 0` is a
modular eigenmode of frequency `λ` (`e^{itλ}` acting), and its orbit **closes** —
returns to itself at some real period `T ≠ 0`, `e^{iTλ} • ψ = ψ` — then `λ` is
real (`Im λ = 0`). No isometry, no positive metric is assumed: closing IS the
reality. A complex frequency would spiral (`|e^{iTλ}| = e^{−T·Im λ} ≠ 1`) and
never return. -/
theorem closure_forces_real_frequency
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (lam : ℂ) (T : ℝ) (hT : T ≠ 0) (ψ : H) (hψ : ψ ≠ 0)
    (hclose : Complex.exp ((T : ℂ) * Complex.I * lam) • ψ = ψ) :
    lam.im = 0 := by
  -- the eigenvalue is exactly 1 (a returning eigenmode, ψ ≠ 0)
  have hc : Complex.exp ((T : ℂ) * Complex.I * lam) = 1 := by
    have hsub : (Complex.exp ((T : ℂ) * Complex.I * lam) - 1) • ψ = 0 := by
      rw [sub_smul, one_smul, hclose, sub_self]
    rcases smul_eq_zero.mp hsub with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hψ
  -- e^z = 1 ⟹ Re z = 0; and Re((T)·i·λ) = −T·Im λ
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hc
  have hre0 : ((T : ℂ) * Complex.I * lam).re = 0 := by
    rw [hn]; simp [Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
  have hreT : ((T : ℂ) * Complex.I * lam).re = -(T * lam.im) := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [hreT] at hre0
  have hTim : T * lam.im = 0 := by linarith
  rcases mul_eq_zero.mp hTim with h | h
  · exact absurd h hT
  · exact h

/-- **REAL — the zero of a self-closure is on the critical line.** A zero `ρ`
whose mode self-closes (returns at a real period `T ≠ 0`), with strip coordinate
`ρ − 1/2 = iλ`, lies on the critical line `Re ρ = 1/2`. The closure gives `λ` real
(`closure_forces_real_frequency`); the strip coordinate then puts `ρ` on the line.
The reality is the act of closing, not an imposed metric. -/
theorem self_closing_zero_on_critical_line
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ lam : ℂ) (hcoord : ρ - (1 / 2 : ℂ) = Complex.I * lam)
    (T : ℝ) (hT : T ≠ 0) (ψ : H) (hψ : ψ ≠ 0)
    (hclose : Complex.exp ((T : ℂ) * Complex.I * lam) • ψ = ψ) :
    ρ.re = 1 / 2 := by
  have hlam : lam.im = 0 := closure_forces_real_frequency lam T hT ψ hψ hclose
  have hρeq : ρ = Complex.I * lam + (1 / 2 : ℂ) := by rw [← hcoord]; ring
  rw [hρeq, Complex.add_re]
  have hz : (Complex.I * lam).re = 0 := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im, hlam]
  rw [hz, zero_add]; norm_num

/-! ## §R-alpha — R-α verification subsection

1. **REAL (0-sorry).** `closure_forces_real_frequency`: a returning eigenmode
   (`e^{iTλ}•ψ = ψ`, `ψ ≠ 0`, `T ≠ 0`) forces `Im λ = 0` — via `smul_eq_zero`
   (the eigenvalue is `1`) + `Complex.exp_eq_one_iff` (so `Re((T)iλ) = 0`) + the
   re-computation `Re((T)iλ) = −T·Im λ`. `self_closing_zero_on_critical_line`:
   the strip coordinate then gives `Re ρ = 1/2`.

2. **What this captures (the native forcing).** Reality of the frequency is the
   act of closing, NOT a positive metric imposed on top. The earlier
   `UnitarityForcesCriticalLine` used global isometry `‖e^{itλ}‖ = 1 ∀t`; this uses
   only the single closure `e^{iTλ}•ψ = ψ` at the orbit's own period — weaker and
   more native (`x(x)=x` for the orbit). A complex frequency spirals and cannot
   return, so it is not a self-closure: there is no off-line self-closure.

3. **What remains (named).** That each ζ-zero IS a self-closure — that its mode
   returns at its orbit period — is the identification of the zeros with the
   self-relational closing configurations (`ζ` = the dynamical zeta of the
   prime/Hopf-twist flow). This is where the dynamics being non-dissipative
   (closing, not spiralling) enters; named here, derived elsewhere.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `smul_eq_zero`,
   `Complex.exp_eq_one_iff`, `Complex.mul_re`, `norm_num`. `#print axioms` below.
-/

#print axioms closure_forces_real_frequency

#print axioms self_closing_zero_on_critical_line

end RET.Convergence.SelfClosureForcesRealFrequency
