/-
Copyright (c) 2026 RET program. GPL-3.0.

# AutoCatalyticRateFromReturn — the rate `c · exp (k d)`: positive, non-decreasing for `k ≥ 0`, constant at
  `k = 0`; times a positive strictly increasing factor and scaled by a positive coefficient, it is
  strictly increasing along a non-decreasing depth

`deepeningRate c k d = c · exp (k d)` is positive for `c > 0` (`deepeningRate_pos`), non-decreasing in `d`
for `k ≥ 0` (`deepeningRate_monotone`), and constant at `k = 0` (`deepeningRate_selfsimilar`). Along a
non-decreasing depth `dtraj`, times a positive strictly increasing `g`, the scaled reading
`cc · (rate · g)` with `cc > 0` is strictly increasing (`scaled_rate_times_factor_strictMono`, from Mathlib's
`Monotone.mul_strictMono`). The factor `g` is a hypothesis; `ThawingFromAutoCatalyticDepth` reads the
rate against the ladder's own per-rung advance, which is the same at every rung.

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace RET.Convergence.AutoCatalyticRateFromReturn

open Real

/-- The rate `c · exp (k d)`. -/
noncomputable def deepeningRate (c k d : ℝ) : ℝ := c * Real.exp (k * d)

/-- **F — positive for `c > 0`.** -/
theorem deepeningRate_pos {c : ℝ} (hc : 0 < c) (k d : ℝ) : 0 < deepeningRate c k d :=
  mul_pos hc (Real.exp_pos _)

/-- **F — non-decreasing in `d` for `k ≥ 0`.** -/
theorem deepeningRate_monotone {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    Monotone (deepeningRate c k) := by
  intro x y hxy
  unfold deepeningRate
  have hexp : Real.exp (k * x) ≤ Real.exp (k * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hk)
  exact mul_le_mul_of_nonneg_left hexp hc.le

/-- **F — constant at `k = 0`.** -/
theorem deepeningRate_selfsimilar (c d : ℝ) : deepeningRate c 0 d = c := by
  unfold deepeningRate; simp

/-- **F — along a non-decreasing depth, times a positive strictly increasing factor, the reading scaled by a
positive coefficient is strictly increasing.** -/
theorem scaled_rate_times_factor_strictMono {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    {dtraj : ℝ → ℝ} (hd : Monotone dtraj)
    {g : ℝ → ℝ} (hg : StrictMono g) (hgpos : ∀ x, 0 < g x)
    {cc : ℝ} (hcc : 0 < cc) :
    StrictMono (fun L => cc * (deepeningRate c k (dtraj L) * g L)) := by
  have hf : Monotone (fun L => deepeningRate c k (dtraj L)) := (deepeningRate_monotone hc hk).comp hd
  have h := (hf.mul_strictMono hg (fun x => deepeningRate_pos hc k (dtraj x))
    (fun x => (hgpos x).le)).const_mul hcc
  exact fun x y hxy => h hxy

#print axioms deepeningRate_monotone
#print axioms deepeningRate_selfsimilar
#print axioms scaled_rate_times_factor_strictMono

end RET.Convergence.AutoCatalyticRateFromReturn
