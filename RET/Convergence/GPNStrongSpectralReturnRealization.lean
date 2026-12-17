/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongSpectralReturnRealization — the return loop with the ACTUAL scaling values (φ², ½, 𝒟)

`GPNStrongReturnFlow` established the return loop's radial closure abstractly (`out∘return = id`). This
module folds in the *concrete spectral values*: the out scales the radial defect by **φ²** (the golden
ratio squared, `Real.goldenRatio ^ 2 = φ + 1` — the generative rate), the return by **φ⁻²**, and the
closure's fixed point is **exactly the ½-weld** — which is the critical line, the GCC weld, and the 𝒟
(`X_BS∘X_DB`) self-dual locus.

## The concrete radial scaling

On the radial (the scale role, `Re`), measured from the weld `½`:

  * `outRadial s = ½ + φ² · (s − ½)` — the **out**: scale the radial defect `(s − ½)` by `φ²`;
  * `retRadial s = ½ + φ⁻² · (s − ½)` — the **return**: scale by `φ⁻²`;
  * `out_ret_id : outRadial (retRadial s) = s` — `out∘return = id`, concretely `φ²·φ⁻² = 1` (not abstract);
  * `outRadial_fixed_iff : outRadial s = s ↔ s = ½` — the **only** fixed point of the `φ²` scaling is the
    weld `½` (because `φ² ≠ 1`): the radial defect vanishes exactly at `½`.

## The closure IS the critical line (the payoff, lifted to ℂ)

`outC z := ⟨outRadial z.re, z.im⟩` scales the radial, fixing the frequency. Then `outC_fixed_iff :
outC z = z ↔ z.re = ½`: the return loop's closure (where the `φ²` scaling fixes content) is **exactly the
critical line**. And it coincides with the shipped loci — `outC z = z ↔ gccCollapse z = z` (the GCC
½-weld), `↔ zUnifier z = z` (the 𝒟 = macro-FE ∘ micro-conjugation = `X_BS∘X_DB` self-dual locus). The
abstract return closure now carries the actual values, and its fixed locus is the on-line condition of the
weld-theorem chain.

## GRADE — REAL (0-sorry, standard trio)

`φsq` (= φ², concrete), `outRadial`/`retRadial`, `out_ret_id` (concrete φ²·φ⁻²=1), `outRadial_fixed_iff`
(fixed ⟺ ½), `outC`/`retC`, `out_ret_id_C`, `outC_fixed_iff` (closure ⟺ critical line), the locus
identifications (`closure_iff_gccWeld`, `closure_iff_zUnifier`), capstone `spectral_return_loop`. Built on
Mathlib `goldenRatio` + shipped `GCCSpectralCollapse` + `RHConverterFixedPointAssembly`. 0-sorry /
0-new-axiom; NO `native_decide`.

**Honest scope.** This realizes the radial out/return with the actual `φ²` scaling and pins the closure to
`½` = the critical line = GCC weld = 𝒟 self-dual locus. It does NOT prove RH (the closure being the line is
the *fixed-point* fact, ζ-free); the arithmetic identification of the zeros with this locus is the separate
open (equivalent to RH) of the weld-theorem chain.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import Mathlib.NumberTheory.Real.GoldenRatio
import RET.Convergence.GCCSpectralCollapse
import RET.Convergence.RHConverterFixedPointAssembly
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongSpectralReturnRealization

open Complex
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_fixed_iff_onLine)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)

/-! ## §1 — the concrete scaling factor φ² (the golden ratio squared, the generative rate) -/

/-- The concrete return-flow scaling factor: `φ²`, the golden ratio squared (`= φ + 1`). -/
noncomputable def φsq : ℝ := Real.goldenRatio ^ 2

/-- **REAL — the actual value.** `φ² = φ + 1`. -/
theorem φsq_eq : φsq = Real.goldenRatio + 1 := Real.goldenRatio_sq

/-- **REAL — `φ² > 1`.** (so the scaling is a genuine expansion; its only fixed point is the weld). -/
theorem one_lt_φsq : 1 < φsq := by rw [φsq_eq]; linarith [Real.goldenRatio_pos]

theorem φsq_pos : 0 < φsq := by linarith [one_lt_φsq]
theorem φsq_ne_zero : φsq ≠ 0 := φsq_pos.ne'
theorem φsq_ne_one : φsq ≠ 1 := by linarith [one_lt_φsq]

/-! ## §2 — the radial out/return with the concrete φ² scaling -/

/-- The **out** (forward radial action): scale the radial defect `(s − ½)` by `φ²`, around the weld `½`. -/
noncomputable def outRadial (s : ℝ) : ℝ := 1 / 2 + φsq * (s - 1 / 2)

/-- The **return**: scale the radial defect by `φ⁻²`. -/
noncomputable def retRadial (s : ℝ) : ℝ := 1 / 2 + φsq⁻¹ * (s - 1 / 2)

/-- **REAL — out∘return = identity, concretely (`φ²·φ⁻² = 1`).** The radial loop closes with the actual
scaling values. -/
theorem out_ret_id (s : ℝ) : outRadial (retRadial s) = s := by
  unfold outRadial retRadial
  have h : φsq * φsq⁻¹ = 1 := mul_inv_cancel₀ φsq_ne_zero
  have key : φsq * (1 / 2 + φsq⁻¹ * (s - 1 / 2) - 1 / 2) = s - 1 / 2 := by
    have he : (1 / 2 + φsq⁻¹ * (s - 1 / 2) - 1 / 2) = φsq⁻¹ * (s - 1 / 2) := by ring
    rw [he, ← mul_assoc, h, one_mul]
  linarith [key]

/-- **REAL — the fixed point of the `φ²` scaling is exactly the ½-weld.** `outRadial s = s ↔ s = ½`: since
`φ² ≠ 1`, the only point the out fixes is the weld — the radial defect vanishes exactly at `½`. -/
theorem outRadial_fixed_iff (s : ℝ) : outRadial s = s ↔ s = 1 / 2 := by
  unfold outRadial
  constructor
  · intro h
    have h2 : (φsq - 1) * (s - 1 / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (by linarith [h3] : φsq = 1) φsq_ne_one
    · linarith [h3]
  · intro h; rw [h]; ring

/-! ## §3 — lifted to ℂ: the closure IS the critical line -/

/-- The out on a complex content: scale the radial (`Re`) by `φ²`, fixing the frequency (`Im`). -/
noncomputable def outC (z : ℂ) : ℂ := ⟨outRadial z.re, z.im⟩

/-- The return on a complex content. -/
noncomputable def retC (z : ℂ) : ℂ := ⟨retRadial z.re, z.im⟩

/-- **REAL — out∘return = identity on ℂ.** -/
theorem out_ret_id_C (z : ℂ) : outC (retC z) = z := by
  apply Complex.ext
  · exact out_ret_id z.re
  · rfl

/-- **REAL — the return loop's closure is exactly the critical line.** `outC z = z ↔ Re z = ½`: the `φ²`
scaling fixes a content iff it sits on the critical line (the radial defect vanishes). -/
theorem outC_fixed_iff (z : ℂ) : outC z = z ↔ z.re = 1 / 2 := by
  rw [Complex.ext_iff]
  constructor
  · rintro ⟨hre, _⟩; exact (outRadial_fixed_iff z.re).mp hre
  · intro h; exact ⟨(outRadial_fixed_iff z.re).mpr h, rfl⟩

/-! ## §4 — the closure locus = GCC weld = 𝒟 (X_BS∘X_DB) self-dual locus -/

/-- **REAL — the return-loop closure is the GCC ½-weld.** `outC z = z ↔ gccCollapse z = z`: the `φ²`
scaling's fixed point coincides with the GCC source=sink weld. -/
theorem closure_iff_gccWeld (z : ℂ) : outC z = z ↔ gccCollapse z = z := by
  rw [outC_fixed_iff, gccCollapse_fixed_iff_onLine]

/-- **REAL — the return-loop closure is the 𝒟 (`X_BS∘X_DB`) self-dual locus.** `outC z = z ↔ zUnifier z = z`:
the closure coincides with the fixed locus of the macro-FE ∘ micro-conjugation (the cross-view `X_BS∘X_DB`
comparison) — `Re = ½`. -/
theorem closure_iff_zUnifier (z : ℂ) : outC z = z ↔ zUnifier z = z := by
  rw [outC_fixed_iff, zUnifier_fixed_locus]

/-! ## §5 — capstone: the return loop with the actual values -/

/-- **REAL — the spectral return loop, with the concrete scaling values.** (i) `out∘return = id`; (ii) the
out scales the radial defect by `φ²` concretely; (iii) the closure (fixed point) is exactly the ½-weld =
critical line. The abstract return closure now carries the actual `φ²` and `½`. -/
theorem spectral_return_loop (z : ℂ) :
    outC (retC z) = z ∧
    (outC z).re = 1 / 2 + φsq * (z.re - 1 / 2) ∧
    (outC z = z ↔ z.re = 1 / 2) :=
  ⟨out_ret_id_C z, rfl, outC_fixed_iff z⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `φsq` (= φ², `φsq_eq : φ²=φ+1`, `one_lt_φsq`); `outRadial`/`retRadial` (the φ²/φ⁻²
   radial scaling); `out_ret_id` (concrete φ²·φ⁻²=1); `outRadial_fixed_iff` (fixed ⟺ ½, via φ²≠1);
   `outC`/`retC`/`out_ret_id_C`/`outC_fixed_iff` (closure ⟺ critical line); `closure_iff_gccWeld` /
   `closure_iff_zUnifier` (the closure locus = GCC weld = 𝒟/`X_BS∘X_DB` self-dual locus); capstone
   `spectral_return_loop`.

2. **What this folds in.** The abstract return loop now carries the actual spectral values: the out scales
   by `φ²` (the golden-ratio generative rate), out∘return = id concretely (φ²·φ⁻²=1), and the closure's
   fixed point is exactly the ½-weld — the critical line, GCC weld, and 𝒟 self-dual locus. This connects the
   return flow to the weld-theorem chain (the closure = where the radial defect `Re−½` vanishes = on-line).

3. **HONEST.** This is the *fixed-point* fact (the φ² scaling fixes exactly `Re=½`), ζ-free. It does NOT
   prove RH: the arithmetic identification of ζ's zeros with this locus is the separate open (equivalent to RH) of the
   weld-theorem chain. The values folded in are real (φ², ½) and shipped (GCC weld, zUnifier 𝒟 locus).

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms out_ret_id
#print axioms outRadial_fixed_iff
#print axioms outC_fixed_iff
#print axioms closure_iff_gccWeld
#print axioms spectral_return_loop

end RET.Convergence.GPNStrongSpectralReturnRealization
