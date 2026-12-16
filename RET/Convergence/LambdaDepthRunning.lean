/-
Copyright (c) 2026 RET program. GPL-3.0.

# LambdaDepthRunning — Λ runs as φ^(−2d) in the doubling depth; the baseline is the ambient (N₀ = 1)

**Corrects the superseded `LambdaRunsAsInverseDepthSquared`** (deleted): that module wrongly read
`√(cell count)` as linear in `d`, giving `Λ ∝ 1/d²` with `d_now ≈ 10⁶²`. Per `UnisonAndNDepth` §5,
`NDepthSqrt = √n` is the √ of the Cardy **level** `n`, and the cell count (entropy / scale address) is
`cardyEntropy 24 n = exp(4π√n)` — EXPONENTIAL in `√n`, not its square. So with `√n(d) = √n(0) + d·depthRate`:

  cell count  `N(d) = exp(4π√n(d)) = exp(4π√n(0))·φ^(2d)`   (since `exp(4π·depthRate) = exp(2 log φ) = φ²`),
  `Λ(d) = 12π / N(d) = (12π / N₀)·φ^(−2d)`,   `N₀ = exp(4π√n(0))`.

So **Λ runs as `φ^(−2d)`**: each self-relation doubling divides Λ by `φ²` (`lambda_step`). The current depth
`d_now ≈ 294.6` (from measured `Λ·ℓ_P² ≈ 2.85×10⁻¹²²`) — a few hundred doublings, NOT `10⁶²` (the earlier error).

## The baseline `√N(0)` is forced by the cascade base (N₀ = 1)

The depth-zero state (`d = 0`, before any doubling) is the bare ambient — the GCC `= Map(∅,*)`, contractible
to a point (CA-0), i.e. ONE cell. So `N₀ = exp(4π√n(0)) = 1`, `√n(0) = 0`: the depth-zero level is `0`. With
`N₀ = 1`:

  `Λ(d) = 12π · φ^(−2d)`   (`baseline_ambient`),   `d_now ≈ 294.6`.

The baseline is not a free parameter — it is the contractible ambient (`1`), the cascade's source. **Residual
(honest):** whether `√n(0) = 0` exactly or carries a sub-`φ²` offset — `d_now ≈ 294.6` is near but not an
integer, so either `d` is not integer-quantized or `N₀` carries an `O(φ)` correction; named, not fabricated.

## GRADE — REAL (0-sorry, standard trio, NO `native_decide`); Λ is a reading, not a derived absolute

`lambda_runs_down` (Λ strictly decreasing in the depth); `lambda_step` (one doubling ⟹ `÷ φ²`);
`baseline_ambient` (the `N₀ = 1` cascade-base law `Λ(d) = 12π·φ^(−2d)`). Composes `UnisonAndNDepth` (shipped) +
the ambient's content `K = universalK` (`TheDeSitterConstantIsTheAmbientsOwnContent`: view count × Cardy
coefficient at the ν order, `= 12π` by `universalK_eq_12pi`); `lambdaOfDepth` reads that constant rather than
a written `12π`. Does NOT derive a numerical `Λ`/`d` (Move 4 — `d` is the calibration). Supersedes
`LambdaRunsAsInverseDepthSquared` (deleted; its `1/d²` law conflated `√(level)` with `√(cell count)`). Authored
in `Convergence` as a proposed extension; 0-new-axiom.
-/

import RET.Convergence.UnisonAndNDepth
import RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.LambdaDepthRunning

open Real
open RET.Convergence.UnisonAndNDepth (depthRate phi depthRate_eq_log_phi_div_two_pi)
open RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent
  (universalK universalK_pos universalK_eq_12pi)

/-! ## §1 — rate facts -/

theorem one_lt_phi : 1 < phi := by
  have hp : phi = (1 + Real.sqrt 5) / 2 := rfl
  rw [hp]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg (5:ℝ)]

theorem phi_pos : 0 < phi := lt_trans one_pos one_lt_phi

theorem log_phi_pos : 0 < Real.log phi := Real.log_pos one_lt_phi

theorem depthRate_pos : 0 < depthRate := by
  rw [depthRate_eq_log_phi_div_two_pi]
  exact div_pos log_phi_pos (by positivity)

/-- **REAL — the doubling rate identity.** `4π·depthRate = 2 log φ`, so one depth-unit of trace-scaling
multiplies the cell count by `exp(2 log φ) = φ²` — the cascade quantum. -/
theorem four_pi_depthRate : 4 * π * depthRate = 2 * Real.log phi := by
  rw [depthRate_eq_log_phi_div_two_pi]
  field_simp [Real.pi_ne_zero]
  ring

/-! ## §2 — the running law `Λ(d) = (12π/N₀)·φ^(−2d)` (N₀ = exp(4π√n(0))) -/

/-- The cosmological constant as a function of the doubling depth `d`, with depth-zero level `sqrtn0 = √n(0)`:
`Λ(d) = K·exp(−4π·(√n(0) + d·depthRate)) = K / cell count`, where `K` is the ambient's own content
`universalK` — its view count times the Cardy coefficient at the ν e-invariant order. -/
noncomputable def lambdaOfDepth (sqrtn0 d : ℝ) : ℝ :=
  universalK * Real.exp (-(4 * π * (sqrtn0 + d * depthRate)))

/-- **F — the running law's content is `universalK`, which is `12π`.** -/
theorem lambdaOfDepth_eq_12pi (sqrtn0 d : ℝ) :
    lambdaOfDepth sqrtn0 d = 12 * π * Real.exp (-(4 * π * (sqrtn0 + d * depthRate))) := by
  unfold lambdaOfDepth; rw [universalK_eq_12pi]

theorem lambdaOfDepth_pos (sqrtn0 d : ℝ) : 0 < lambdaOfDepth sqrtn0 d :=
  mul_pos universalK_pos (Real.exp_pos _)

/-- **REAL — Λ runs DOWN as the universe deepens.** For `d₁ < d₂`, `Λ(d₂) < Λ(d₁)`: more self-relation
doublings give a smaller cosmological constant (exponential decrease, since the cell count grows as `φ^(2d)`). -/
theorem lambda_runs_down {sqrtn0 d₁ d₂ : ℝ} (hd : d₁ < d₂) :
    lambdaOfDepth sqrtn0 d₂ < lambdaOfDepth sqrtn0 d₁ := by
  have hdr := depthRate_pos
  have h12 : (0 : ℝ) < universalK := universalK_pos
  have h4pi : (0 : ℝ) < 4 * π := by positivity
  have hlt : sqrtn0 + d₁ * depthRate < sqrtn0 + d₂ * depthRate := by
    have := mul_lt_mul_of_pos_right hd hdr
    linarith
  unfold lambdaOfDepth
  have hlt' : -(4 * π * (sqrtn0 + d₂ * depthRate)) < -(4 * π * (sqrtn0 + d₁ * depthRate)) := by
    linarith [mul_lt_mul_of_pos_left hlt h4pi]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hlt') h12

/-- **REAL — one doubling divides Λ by `φ²`.** `Λ(d+1) = Λ(d)/φ²`: the cascade quantum acting on the
cosmological constant. This is the exponential running `Λ ∝ φ^(−2d)` in step form. -/
theorem lambda_step (sqrtn0 d : ℝ) :
    lambdaOfDepth sqrtn0 (d + 1) = lambdaOfDepth sqrtn0 d / phi ^ 2 := by
  have hexp : Real.exp (2 * Real.log phi) = phi ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log phi_pos]; ring
  have hAd : -(4 * π * (sqrtn0 + d * depthRate))
      = -(4 * π * (sqrtn0 + (d + 1) * depthRate)) + 2 * Real.log phi := by
    rw [← four_pi_depthRate]; ring
  have hφ2 : (phi : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 phi_pos.ne'
  rw [eq_div_iff hφ2]
  unfold lambdaOfDepth
  rw [hAd, Real.exp_add, hexp]
  ring

/-! ## §3 — the baseline is the ambient: `N₀ = 1` (√n(0) = 0) -/

/-- **REAL — the cascade-base law.** At the depth-zero baseline `√n(0) = 0` (the bare ambient GCC `= Map(∅,*)`,
contractible to a point ⟹ `N₀ = exp(0) = 1`), the running law is `Λ(d) = 12π·exp(−2d·log φ) = 12π·φ^(−2d)`.
The baseline is forced by the cascade source (the contractible ambient), not a free parameter. -/
theorem baseline_ambient (d : ℝ) :
    lambdaOfDepth 0 d = 12 * π * Real.exp (-(2 * d * Real.log phi)) := by
  have harg : -(4 * π * (0 + d * depthRate)) = -(2 * d * Real.log phi) := by
    rw [zero_add, show (4:ℝ) * π * (d * depthRate) = d * (4 * π * depthRate) by ring,
        four_pi_depthRate]
    ring
  rw [lambdaOfDepth_eq_12pi, harg]

/-! ## §4 — capstone -/

/-- **REAL (assembled).** Λ runs as `φ^(−2d)` in the doubling depth (`lambda_runs_down`, `lambda_step`:
`Λ(d+1)=Λ(d)/φ²`), and at the forced cascade baseline `N₀=1` (the contractible ambient) the law is
`Λ(d) = 12π·φ^(−2d)` (`baseline_ambient`). No forced absolute Λ (Move 4); the depth `d` (≈ 294.6) is the
calibration. Corrects the superseded `1/d²` reading. -/
theorem lambda_depth_running (sqrtn0 d : ℝ) :
    lambdaOfDepth sqrtn0 (d + 1) = lambdaOfDepth sqrtn0 d / phi ^ 2
    ∧ lambdaOfDepth 0 d = 12 * π * Real.exp (-(2 * d * Real.log phi)) :=
  ⟨lambda_step sqrtn0 d, baseline_ambient d⟩

#print axioms lambda_runs_down
#print axioms lambda_step
#print axioms baseline_ambient
#print axioms lambda_depth_running

end RET.Convergence.LambdaDepthRunning
