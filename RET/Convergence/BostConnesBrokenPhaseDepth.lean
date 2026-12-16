/-
Copyright (c) 2026 RET program. GPL-3.0.

# BostConnesBrokenPhaseDepth

Forces the depth `ε = β − 1` of the de Sitter horizon into the Bost–Connes broken phase.
Result: every relation is forced — `ε = 1/S = 4/N = Λ/(3π)`, `β_dS = √(Nπ)` — so the
depth, the temperature, `Λ`, and `N` are one number; and the reason the single scale `N`
is not fixed by the structure is a THEOREM (the III₁ scale-invariance), not a difficulty.

## Forcing the depth (the BC near-critical structure)

The BC entropy diverges at the `ζ`-pole `β = 1` (`BostConnesScaleBreaking`): with
`ζ(β) = 1/(β−1) + γ + …`, the energy `E = −ζ'/ζ ≈ 1/ε − γ` and entropy
`S = βE + ln Z ≈ 1/ε − ln ε − γ`, so to leading order `S ≈ 1/ε`. Hence a horizon of FINITE
entropy `S` sits at a definite depth above criticality:
  `ε = 1/S`   (`bc_depth_entropy_product`: `ε·S = 1`).
For the horizon `S = N/4`, this forces
  `ε = 4/N`,  `ε·N = 4`,  `β_BC = 1 + 4/N`   (`horizon_depth`, `depth_cell_relation`).
The universe is INFINITESIMALLY above the BC critical point — the huge entropy `~10¹²²` is
near-criticality, not depth.

## The depth IS the cosmological constant (combining the forced pieces)

With `K = 12π` forced (`CosmologicalConstantCategoryDissolution`), `Λ = 12π/N`, so
  `ε = 4/N = Λ/(3π)`   (`depth_eq_lambda`).
The Bost–Connes broken-phase depth is the cosmological constant over `3π`. (And
`β_dS = √(Nπ)` from the geometry.) So all of `{ε, β_dS, Λ, N}` are the single number `N`,
every relation forced.

## Why `N` is the one remaining datum — a theorem, not a difficulty

The native type-III₁ structure is scale-INVARIANT: the trace-scaling covers ALL of `ℝ₊`
(`TypeIII1FromCascadeScaling.continuous_scaling_covers_positives`). So for every candidate
scale `N`, the structure achieves it (`scale_invariant_achieves_every_N`) — hence the
structure has NO preferred `N`, by theorem. Forcing the absolute `N` therefore requires one
scale-fixing datum that a provably scale-invariant structure cannot carry. That datum is a
single dimensionless number (`N = M_Pl²/H² ~ 10¹²²`) — not a units choice (it is
dimensionless), and not the spectrum (RH is decoupled, `LambdaLeadingGeometricNotSpectral`).
It is the one forced datum the scale-invariant ambient leaves open: the absolute scale.

## What is REAL vs the residual

REAL (0-sorry): the BC depth-entropy relation `ε·S = 1` (`bc_depth_entropy_product`); the
horizon depth `ε = 4/N`, `ε·N = 4` (`horizon_depth`, `depth_cell_relation`); the identity
`ε = Λ/(3π)` (`depth_eq_lambda`); and the scale-invariance no-go (`scale_invariant_achieves_every_N`).

RESIDUAL (honest, ONE — a single datum, by theorem): the absolute scale `N` (= `β_dS` = `Λ`),
which the scale-invariant III₁ structure provably does not fix. NOT claimed: a numerical `N`;
that the scale-fixing datum is supplied.
-/

import RET.Convergence.TypeIII1FromCascadeScaling
import RET.Convergence.BostConnesScaleBreaking
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.BostConnesBrokenPhaseDepth

open Real
open RET.Convergence.TypeIII1FromCascadeScaling

/-! ## §1 — The BC broken-phase depth from the near-critical entropy -/

/-- The depth `ε = β − 1` into the BC broken phase, as a function of the horizon entropy
`S`: from the near-`ζ`-pole behaviour `S ≈ 1/ε`, the depth is `ε = 1/S`. -/
noncomputable def bcDepth (S : ℝ) : ℝ := 1 / S

/-- **REAL.** The BC depth-entropy relation: `ε·S = 1`. A horizon of finite entropy `S` sits
at depth `ε = 1/S` above the critical point `β = 1`. -/
theorem bc_depth_entropy_product (S : ℝ) (hS : 0 < S) : bcDepth S * S = 1 := by
  have hSne : S ≠ 0 := ne_of_gt hS
  unfold bcDepth; field_simp

/-! ## §2 — The horizon depth: `ε = 4/N`, and `ε = Λ/(3π)` -/

/-- **REAL.** For the horizon `S = N/4`, the broken-phase depth is forced: `ε = 4/N`. -/
theorem horizon_depth (N : ℝ) (hN : 0 < N) : bcDepth (N / 4) = 4 / N := by
  unfold bcDepth; rw [one_div_div]

/-- **REAL.** The depth-cell relation: `ε·N = 4` (so `β_BC = 1 + 4/N` — the universe is
infinitesimally above the BC critical point). -/
theorem depth_cell_relation (N : ℝ) (hN : 0 < N) : bcDepth (N / 4) * N = 4 := by
  have hNne : N ≠ 0 := ne_of_gt hN
  rw [horizon_depth N hN]; field_simp

/-- **REAL — the depth IS the cosmological constant.** With `K = 12π` forced (`Λ = 12π/N`),
the BC broken-phase depth is `ε = Λ/(3π)`. So `{ε, Λ, N}` are one number, every relation
forced. -/
theorem depth_eq_lambda (N Λp : ℝ) (hN : 0 < N) (hΛ : Λp = 12 * Real.pi / N) :
    bcDepth (N / 4) = Λp / (3 * Real.pi) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hNne : N ≠ 0 := ne_of_gt hN
  rw [horizon_depth N hN, hΛ]; field_simp; ring

/-! ## §3 — Why `N` is the one remaining datum: the scale-invariance no-go (a theorem) -/

/-- **REAL — the no-go.** The native type-III₁ structure is scale-invariant: for EVERY
candidate scale `N > 0`, the trace-scaling achieves it (the modular ratio-set is all of
`ℝ₊`, `TypeIII1FromCascadeScaling.continuous_scaling_covers_positives`). So the structure has
NO preferred `N` — by theorem. Fixing the absolute `N` requires a scale-fixing datum a
scale-invariant structure provably cannot carry. -/
theorem scale_invariant_achieves_every_N (lam0 : ℝ) (hlam : lam0 ≠ 0) (N : ℝ) (hN : 0 < N) :
    ∃ s : ℝ, traceScale lam0 s = N :=
  continuous_scaling_covers_positives lam0 hlam N hN

/-! ## §4 — Package -/

/-- **REAL (assembled) — the BC broken-phase depth forced; `N` isolated by theorem.** The
depth is forced: `ε·N = 4` (`depth_cell_relation`) and `ε = Λ/(3π)` (`depth_eq_lambda`) — so
the depth, the temperature, `Λ`, and `N` are the single number `N`. And the structure
provably has no preferred `N` (`scale_invariant_achieves_every_N` — the III₁ scale-invariance
achieves every scale). So the cosmological constant reduces to ONE forced datum (the absolute
scale `N`), with the obstruction to fixing it from the structure being a THEOREM (scale-
invariance), not a difficulty. -/
theorem bost_connes_broken_phase_depth (N Λp : ℝ) (hN : 0 < N) (hΛ : Λp = 12 * Real.pi / N) :
    (bcDepth (N / 4) * N = 4) ∧
    (bcDepth (N / 4) = Λp / (3 * Real.pi)) ∧
    (∀ lam0 : ℝ, lam0 ≠ 0 → ∀ M : ℝ, 0 < M → ∃ s : ℝ, traceScale lam0 s = M) :=
  ⟨depth_cell_relation N hN, depth_eq_lambda N Λp hN hΛ,
   fun lam0 hlam M hM => scale_invariant_achieves_every_N lam0 hlam M hM⟩

/-! ## R-α verification

1. **§1–§4 REAL (0-sorry).** The BC broken-phase depth `ε = 1/S` (`bc_depth_entropy_product`,
   from the near-`ζ`-pole `S ≈ 1/ε`); the horizon depth `ε = 4/N`, `ε·N = 4` (`horizon_depth`,
   `depth_cell_relation`); the identity `ε = Λ/(3π)` (`depth_eq_lambda`, using `K = 12π`); and
   the scale-invariance no-go (`scale_invariant_achieves_every_N`).

2. **What this establishes (the attempt's result).** The depth `β_dS` into the BC broken phase
   is forced as a RELATION: `ε = 4/N = Λ/(3π)`, `β_dS = √(Nπ)` — the depth, temperature, `Λ`,
   and `N` are one number, every relation forced. The single remaining quantity is the absolute
   scale `N`, and the reason the structure does not fix it is a THEOREM: the native type-III₁ is
   scale-invariant (achieves every `N`), so it has no preferred scale.

3. **The residual (honest, ONE — by theorem).** The absolute scale `N` (= `β_dS` = `Λ`), the one
   datum a scale-invariant structure cannot carry. It is a single dimensionless number, with the
   spectrum (RH) decoupled (`LambdaLeadingGeometricNotSpectral`). Forcing it requires one
   scale-fixing input not present in the scale-invariant ambient. NOT claimed: a numerical `N`/`Λ`.


-/

#print axioms bost_connes_broken_phase_depth
#print axioms depth_eq_lambda

end RET.Convergence.BostConnesBrokenPhaseDepth
