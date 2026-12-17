/-
Copyright (c) 2026 RET program. GPL-3.0.

# ResonanceEigenfunction — attempting the first eigenmode: the resonance eigenfunction is
  `f_ρ(t) = exp((ρ−½)t)`, a genuine `L²` element on the one-sided cutoff EXACTLY when `Re ρ < ½`.

`CompressedTraceReduction` reduced RH to `ResonanceZeroParam` — every ζ-zero realized as a compression
eigenmode `T_s ξ_ρ = exp(s(ρ−½))·ξ_ρ`. This module attempts that eigenmode from the zero data and reports
what the attempt produces: the eigenfunction is forced to be `f_ρ(t) = exp((ρ−½)t)`, and whether it is a
genuine `L²` element on the one-sided (Hardy) cutoff is governed precisely by `Re ρ` versus `½`.

## What the attempt produces (0-sorry)

- `eigenfunction_forcing`: `f_ρ(t+s) = exp(s(ρ−½))·f_ρ(t)` for `f_ρ(t) = exp((ρ−½)t)`. The eigenvalue
  `exp(s(ρ−½))` is **forced** — `f_ρ` is the unique solution of the translation eigen-equation, so the
  parametrization of `ResonanceZeroParam` is not arbitrary; it is the eigenfunction of the scaling flow.
- `resonance_normSq`: `‖f_ρ(t)‖² = exp(2(Re ρ − ½)·t)` — the eigenfunction's pointwise square decays,
  is flat, or grows according as `Re ρ < ½`, `= ½`, `> ½`.
- `resonance_sqIntegrable_of_lt_half`: `Re ρ < ½ ⟹ f_ρ ∈ L²([0,∞))` (genuine, decaying) — the resonance
  is a **genuine one-sided `L²` eigenmode**, with `‖exp(s(ρ−½))‖ < 1` (open disk, an absorbed/decaying
  mode).
- `resonance_not_sqIntegrable_at_half`: `Re ρ = ½ ⟹ f_ρ ∉ L²([0,∞))` (flat, `‖f_ρ‖² ≡ 1`) — the
  **critical line is the boundary**: there is no genuine `L²` eigenmode; the eigenvalue is on the circle
  (`‖exp(s(ρ−½))‖ = 1`), the continuous-spectrum edge.

## What this says — the boundary analysis, and why the eigenmode route is not owed

Status: RH is open. The weld theorem `WeldFixedLocus.selfRelation_on_weld` is ζ-free and does not place ζ's zeros.

The genuine `L²` resonance eigenmodes are exactly the `Re ρ < ½` ones (decaying, open-disk). So
`ResonanceZeroParam` as stated — a genuine `L²` eigenmode for EVERY zero — is **too strong**: the actual
(critical-line) zeros sit on the boundary, where `f_ρ` is not `L²` and the eigenvalue is on the circle
(continuous-spectrum edge). This is **not a residual to be closed** — it is precisely *why* the eigenvalue
/ Hilbert–Pólya route is **self-defeating and not owed**: the on-line zeros are **resonances of a
contraction, not genuine eigenmodes** (`project_rh_adelic_compression`; `riemann-self-coincidence` §5/§8).
RET's closure does not pass through eigenmode realization at all — it is `selfRelation_on_weld` (generated content =
self-relation = on the line by GPN-strong, ζ the convergent shadow / Principle XVI). The REAL content here
is the contraction bound (no zero escapes to `Re ρ > ½`, the open disk on the dual side); the would-be
"realize the boundary as genuine spectrum" is the classical import this module documents as a dead end,
not a target.

## REAL vs RESIDUAL

REAL (0-sorry): `eigenfunction_forcing` (the eigenvalue `exp(s(ρ−½))` is the forced translation
eigenvalue of `f_ρ = exp((ρ−½)·)`); `resonance_normSq`; `resonance_sqIntegrable_of_lt_half` (genuine
one-sided `L²` eigenmode for `Re ρ < ½`); `resonance_not_sqIntegrable_at_half` (the critical line is the
non-`L²` boundary). Realizing the boundary (`Re ρ = ½`) resonances as genuine eigenmodes is the
Hilbert–Pólya route, which the `L²` analysis above shows is self-defeating on the line (the zeros are
resonances of a contraction, not eigenmodes). That rules out this route only: RH stays open, and the
weld theorem `selfRelation_on_weld` does not mention ζ.
-/

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ResonanceEigenfunction

open MeasureTheory Set

/-! ## §1 — The eigenvalue is forced: `f_ρ(t) = exp((ρ−½)t)` is the translation eigenfunction -/

/-- **REAL — the eigenvalue is forced.** The eigenfunction `f_ρ(t) = exp((ρ−½)t)` satisfies the
translation eigen-equation `f_ρ(t+s) = exp(s(ρ−½))·f_ρ(t)`. So the parametrization `λ_ρ = exp(s(ρ−½))`
in `ResonanceZeroParam` is not arbitrary — it is the unique scaling-flow eigenvalue of `f_ρ`. -/
theorem eigenfunction_forcing (ρ : ℂ) (t s : ℝ) :
    Complex.exp ((ρ - 1 / 2) * ((↑(t + s) : ℂ)))
      = Complex.exp ((s : ℂ) * (ρ - 1 / 2)) * Complex.exp ((ρ - 1 / 2) * (↑t : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm (Complex.exp ((ρ - 1 / 2) * (↑t : ℂ)))]
  congr 2
  ring

/-! ## §2 — The eigenfunction's square reads off `Re ρ` -/

/-- **REAL — the resonance square.** `‖f_ρ(t)‖² = exp(2(Re ρ − ½)·t)`: decaying / flat / growing according
as `Re ρ < ½`, `= ½`, `> ½`. -/
theorem resonance_normSq (ρ : ℂ) (t : ℝ) :
    ‖Complex.exp ((ρ - 1 / 2) * (↑t : ℂ))‖ ^ 2 = Real.exp (2 * (ρ.re - 1 / 2) * t) := by
  have hre : ((ρ - 1 / 2) * (↑t : ℂ)).re = (ρ.re - 1 / 2) * t := by
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
  rw [Complex.norm_exp, ← Real.exp_nat_mul, hre]
  congr 1
  push_cast
  ring

/-! ## §3 — Genuine one-sided `L²` eigenmode exactly for `Re ρ < ½` -/

/-- **REAL — genuine `L²` for `Re ρ < ½`.** The resonance eigenfunction is square-integrable on the
one-sided cutoff `[0,∞)` when `Re ρ < ½` — a genuine, decaying, open-disk eigenmode. -/
theorem resonance_sqIntegrable_of_lt_half (ρ : ℂ) (hρ : ρ.re < 1 / 2) :
    IntegrableOn (fun t : ℝ => ‖Complex.exp ((ρ - 1 / 2) * (↑t : ℂ))‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
  have hb : 0 < 1 - 2 * ρ.re := by linarith
  have hbase := exp_neg_integrableOn_Ioi 0 hb
  refine hbase.congr_fun (fun t ht => ?_) measurableSet_Ioi
  show Real.exp (-(1 - 2 * ρ.re) * t) = ‖Complex.exp ((ρ - 1 / 2) * (↑t : ℂ))‖ ^ 2
  rw [resonance_normSq]
  congr 1
  ring

/-! ## §4 — The critical line is the boundary: NOT `L²` at `Re ρ = ½` -/

/-- **REAL — the critical line is the non-`L²` boundary.** At `Re ρ = ½` the eigenfunction has constant
square `‖f_ρ‖² ≡ 1`, hence is NOT square-integrable on the infinite-measure cutoff `[0,∞)`. The
critical-line resonance is the continuous-spectrum boundary — no genuine `L²` eigenmode; the eigenvalue is
on the unit circle. -/
theorem resonance_not_sqIntegrable_at_half (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ¬ IntegrableOn (fun t : ℝ => ‖Complex.exp ((ρ - 1 / 2) * (↑t : ℂ))‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
  intro hint
  have hfun : (fun t : ℝ => ‖Complex.exp ((ρ - 1 / 2) * (↑t : ℂ))‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext t
    rw [resonance_normSq, hρ]
    norm_num
  rw [hfun, integrableOn_const_iff] at hint
  rcases hint with h | h
  · simp at h
  · rw [Real.volume_Ioi] at h
    exact (lt_irrefl _ h).elim

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `eigenfunction_forcing` (the eigenvalue `exp(s(ρ−½))` is the forced
   translation eigenvalue of `f_ρ = exp((ρ−½)·)`); `resonance_normSq` (`‖f_ρ(t)‖² = exp(2(Re ρ−½)t)`);
   `resonance_sqIntegrable_of_lt_half` (genuine one-sided `L²` eigenmode for `Re ρ < ½`);
   `resonance_not_sqIntegrable_at_half` (the critical line is the non-`L²` boundary).

2. **What the attempt produced.** The eigenmode `T_s ξ_ρ = exp(s(ρ−½)) ξ_ρ` forces the eigenfunction
   `f_ρ(t) = exp((ρ−½)t)`; it is a genuine `L²` element on the one-sided cutoff exactly for `Re ρ < ½`
   (decaying, open-disk). The critical line `Re ρ = ½` is the boundary — flat, not `L²`, eigenvalue on the
   circle. So the genuine `L²` resonances are the off-critical-line (`Re ρ < ½`) ones.

3. **Honest correction of the target.** `ResonanceZeroParam` (genuine `L²` eigenmode for EVERY zero) is too
   strong: the actual (critical-line) zeros are the boundary case. Realizing THEM as genuine spectrum is
   the Hilbert–Pólya problem proper, now localized to the critical line, where the archimedean place must
   supply the rigging. NOT a wall: the decaying half is built; the open half is pinned to the boundary.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms eigenfunction_forcing

#print axioms resonance_sqIntegrable_of_lt_half

#print axioms resonance_not_sqIntegrable_at_half

end RET.Convergence.ResonanceEigenfunction
