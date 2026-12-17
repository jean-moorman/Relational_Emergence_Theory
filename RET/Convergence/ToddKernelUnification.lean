/-
Copyright (c) 2026 RET program. GPL-3.0.

# ToddKernelUnification — one Bernoulli/Todd kernel generates both faces of 𝒟

**The analytic engine (Stirling / Euler–Maclaurin) and the topological generator (the J-hom image /
the Hopf twist {24,240}) are read off the SAME object: the Todd/Bernoulli kernel `t/(e^t − 1)`.**

`RHStirlingBernoulliCascade` showed the Stirling correction coefficients and the cascade denominators
are the same Bernoulli numbers `B₂, B₄`. This module closes the unification at the source: it pins the
ONE generating object — Mathlib's `bernoulliPowerSeries ℚ`, characterized by the Todd-kernel functional
equation `bernoulliPowerSeries · (exp − 1) = X` (i.e. `t/(e^t−1)`) — and extracts BOTH faces from its
coefficients:

  * **`toddKernel_genfun`** — THE object: `bernoulliPowerSeries ℚ * (exp ℚ − 1) = X` (the Todd kernel
    `t/(e^t − 1)`, Mathlib `bernoulliPowerSeries_mul_exp_sub_one`).
  * **`toddCoeff n = bernoulli n`** — the kernel's `n`-th coefficient (× `n!`) is the `n`-th Bernoulli
    number (the shared source read off the one series, `coeff_toddKernel` + `toddCoeff_eq_bernoulli`).
  * **FACE A (analytic / Stirling)** — `faceA_stirling`: the complex-Stirling corrections are
    `stirlingCoeff k = B_{2k}/(2k(2k−1))`, read off `toddCoeff` (`= toddCoeff 2 / 2`, `toddCoeff 4 / 12`).
    This is the archimedean density-of-states asymptotic (the `logΓ` / digamma engine).
  * **FACE B (topological / Hopf twist)** — `faceB_imJ_orders`: the Im J orders are
    `|Im J|_{4k−1} = den(B_{2k}/4k) = {24,240}`, read off the SAME `toddCoeff`; and
    `imJ_orders_are_hopf_cardinalities`: `{24,240}` ARE the Hopf-tower stem cardinalities of `ν, σ`
    (`hopfCard` at the levels' code-depths).

`todd_kernel_generates_both` packages all of it: one Todd kernel, both faces. This is the Principle-XVI
over-determination on the image/torsion face of 𝒟 (cf. `RHEInvariantSES`: Im J is the torsion image) —
𝒟's analytic engine and its topological generator are one generating function.

## REAL vs RESIDUAL

REAL (0-sorry): the one Todd kernel `bernoulliPowerSeries` + its functional equation; `toddCoeff =
bernoulli`; FACE A (Stirling) and FACE B (Im J orders = {24,240} = Hopf `ν,σ` cardinalities) both read
off it; `todd_kernel_generates_both`. RESIDUAL (unchanged, named in `RHStirlingBernoulliCascade`): the
continuous complex-Stirling asymptotic assembly (packaged Euler–Maclaurin). Does NOT prove RH.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.RHStirlingBernoulliCascade
import RET.Convergence.ImJBernoulli
import RET.Architecture.HopfTowerDecomposition
import RET.Convergence.HopfCardinalityFromBernoulli
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ToddKernelUnification

open PowerSeries
open RET.Convergence.RHStirlingBernoulliCascade
open RET.Architecture.HopfTowerDecomposition

/-! ## §1 — The one object: the Todd/Bernoulli kernel `t/(e^t − 1)` -/

/-- **THE object — the Todd/Bernoulli kernel `t/(e^t − 1)`** as the generating function
`bernoulliPowerSeries ℚ * (exp ℚ − 1) = X` (Mathlib `bernoulliPowerSeries_mul_exp_sub_one`). Both faces
of 𝒟 are coefficients of this one series. -/
theorem toddKernel_genfun :
    bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
  bernoulliPowerSeries_mul_exp_sub_one ℚ

/-- The `n`-th coefficient of the Todd kernel, scaled by `n!` — the extraction map from the one series.
-/
noncomputable def toddCoeff (n : ℕ) : ℚ :=
  PowerSeries.coeff n (bernoulliPowerSeries ℚ) * (n.factorial : ℚ)

/-- The Todd kernel's `n`-th coefficient is `bernoulli n / n!`. -/
theorem coeff_toddKernel (n : ℕ) :
    PowerSeries.coeff n (bernoulliPowerSeries ℚ) = bernoulli n / (n.factorial : ℚ) := by
  unfold bernoulliPowerSeries
  rw [coeff_mk]
  simp

/-- **The shared source — `toddCoeff n = bernoulli n`.** Both faces read the same Bernoulli numbers off
the one Todd kernel. -/
theorem toddCoeff_eq_bernoulli (n : ℕ) : toddCoeff n = bernoulli n := by
  have h : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [toddCoeff, coeff_toddKernel, div_mul_cancel₀ _ h]

theorem toddCoeff_two : toddCoeff 2 = 1 / 6 := by
  rw [toddCoeff_eq_bernoulli]; exact bernoulli_two

theorem toddCoeff_four : toddCoeff 4 = -1 / 30 := by
  rw [toddCoeff_eq_bernoulli]; exact bernoulli_four

/-! ## §2 — FACE A: the analytic engine (Stirling / Euler–Maclaurin) reads off the kernel -/

/-- **REAL — FACE A.** The complex-Stirling correction coefficients `B_{2k}/(2k(2k−1))` are read off the
Todd kernel: `stirlingCoeff 1 = toddCoeff 2 / 2 = 1/12`, `stirlingCoeff 2 = toddCoeff 4 / 12 = −1/360`.
The archimedean `logΓ` / digamma asymptotic. -/
theorem faceA_stirling :
    stirlingCoeff 1 = toddCoeff 2 / 2 ∧ stirlingCoeff 2 = toddCoeff 4 / 12 := by
  refine ⟨?_, ?_⟩
  · rw [stirlingCoeff_one, toddCoeff_two]; norm_num
  · rw [stirlingCoeff_two, toddCoeff_four]; norm_num

/-! ## §3 — FACE B: the topological generator (Hopf twist / J-hom image) reads off the kernel -/

/-- **REAL — FACE B.** The Im J orders `|Im J|_{4k−1} = den(B_{2k}/4k)` are read off the SAME Todd
kernel: `den(toddCoeff 2 / 4) = 24`, `den(toddCoeff 4 / 8) = 240`. -/
theorem faceB_imJ_orders :
    (toddCoeff 2 / 4).den = 24 ∧ (toddCoeff 4 / 8).den = 240 := by
  refine ⟨?_, ?_⟩
  · rw [toddCoeff_eq_bernoulli]; exact ImJBernoulli.ImJ_card_k_one
  · rw [toddCoeff_eq_bernoulli]; exact ImJBernoulli.ImJ_card_k_two

/-- **F — `hopfCard` at the code-depths of `Nu` and `Sigma` is `24` and `240`**, the two denominators
FACE B reads off the Todd kernel (`HopfCardinalityFromBernoulli.hopfCard_nu`, `hopfCard_sigma`). -/
theorem imJ_orders_are_hopf_cardinalities :
    RET.Convergence.HopfCardinalityFromBernoulli.hopfCard HopfLevel.Nu.depth = 24 ∧
    RET.Convergence.HopfCardinalityFromBernoulli.hopfCard HopfLevel.Sigma.depth = 240 :=
  ⟨RET.Convergence.HopfCardinalityFromBernoulli.hopfCard_nu,
   RET.Convergence.HopfCardinalityFromBernoulli.hopfCard_sigma⟩

/-! ## §4 — Capstone: one Todd kernel, both faces -/

/-- **REAL (assembled) — one Todd/Bernoulli kernel generates both faces of 𝒟.** The single object
`bernoulliPowerSeries ℚ` (the kernel `t/(e^t−1)`, `toddKernel_genfun`) has coefficients the Bernoulli
numbers (`toddCoeff 2 = 1/6`, `toddCoeff 4 = −1/30`); FACE A (the analytic/Stirling engine,
`B_{2k}/(2k(2k−1))`) and FACE B (the topological Hopf-twist / Im J orders `{24,240} =` the `ν,σ`
stem cardinalities) are BOTH read off it. 𝒟's analytic engine = its topological generator = one Todd
kernel — the Principle-XVI over-determination on the image/torsion face (`RHEInvariantSES`). -/
theorem todd_kernel_generates_both :
    (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X) ∧
    (toddCoeff 2 = 1 / 6 ∧ toddCoeff 4 = -1 / 30) ∧
    (stirlingCoeff 1 = toddCoeff 2 / 2 ∧ stirlingCoeff 2 = toddCoeff 4 / 12) ∧
    ((toddCoeff 2 / 4).den = 24 ∧ (toddCoeff 4 / 8).den = 240) ∧
    (RET.Convergence.HopfCardinalityFromBernoulli.hopfCard HopfLevel.Nu.depth = 24 ∧
      RET.Convergence.HopfCardinalityFromBernoulli.hopfCard HopfLevel.Sigma.depth = 240) :=
  ⟨toddKernel_genfun, ⟨toddCoeff_two, toddCoeff_four⟩, faceA_stirling, faceB_imJ_orders,
   imJ_orders_are_hopf_cardinalities⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The one Todd/Bernoulli kernel `bernoulliPowerSeries ℚ` + its functional
   equation `· (exp − 1) = X` (`toddKernel_genfun` = Mathlib `bernoulliPowerSeries_mul_exp_sub_one`);
   the extraction `toddCoeff n = bernoulli n` (`coeff_toddKernel` + `toddCoeff_eq_bernoulli`); FACE A
   (`faceA_stirling` — Stirling corrections off the kernel) and FACE B (`faceB_imJ_orders` — Im J
   orders `{24,240}` off the SAME kernel, via `ImJBernoulli`) with `imJ_orders_are_hopf_cardinalities`
   (`{24,240} =` the `ν,σ` Hopf stem cardinalities); capstone `todd_kernel_generates_both`.

2. **What this establishes.** 𝒟's analytic engine (Stirling / Euler–Maclaurin, the archimedean
   density-of-states) and its topological generator (the Hopf twist / J-hom image `{24,240}`) are read
   off ONE object — the Todd kernel `t/(e^t−1)`. This is the Principle-XVI over-determination on the
   image/torsion face of 𝒟 (the Im J side of `RHEInvariantSES`), now machine-checked to a single source.

3. **RESIDUAL (unchanged).** The continuous complex-Stirling asymptotic assembly (packaged
   Euler–Maclaurin; named in `RHStirlingBernoulliCascade`); and, on the cokernel face, the
   Weil-positivity sign (= RH). Does NOT prove RH.

4. 0-sorry. Axioms: all capstones — `toddKernel_genfun`, `toddCoeff_eq_bernoulli`, `faceA_stirling`,
   `faceB_imJ_orders`, `todd_kernel_generates_both` — are axiom-clean
   (`{propext, Classical.choice, Quot.sound}`). The Bernoulli denominators inherited from `ImJBernoulli`
   are now kernel-checkable (recurrence-solved); the earlier `native_decide`-inheritance note is obsolete.
   Audit below.
-/

#print axioms toddKernel_genfun
#print axioms toddCoeff_eq_bernoulli
#print axioms faceA_stirling
#print axioms faceB_imJ_orders
#print axioms todd_kernel_generates_both

end RET.Convergence.ToddKernelUnification
