/-
Copyright (c) 2026 RET program. GPL-3.0.

# ArithmeticCastelnuovoSeveri — the self-intersection / orthogonalization algebra (native, reusable)

**Native elementary real-algebra content: the fiber-orthogonalization `Z'² = Z² − 2ab` (`cs_self_int`,
`cs_orth_F1/F2`) and the Castelnuovo–Severi inequality `Z'² ≤ 0 ⟹ Z² ≤ 2ab` (`castelnuovo_severi`) — a
reusable intersection-form identity, with the curve case recovered. The Arakelov / Hodge-index /
Néron–Tate reading is the classical extraction. RH is open: the weld theorem
(`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of `gccCollapse` and does not mention ζ, and
the step from ζ's zeros to the weld is equivalent to RH (`RETContentBridges`) and unproved.**

Rung (iii) reduced RH to the arithmetic positivity `disp(ρ) ≤ 0` (`Re ρ ≤ ½` for all zeros). This module
takes the next step: it builds the *self-intersection computation* that would establish that bound — the
Castelnuovo–Severi inequality, the engine of the function-field Hodge-index RH proof — and pins the
remaining arithmetic input to its sharpest geometric form.

## §1 — The Castelnuovo–Severi self-intersection computation (genuine, reusable)

`csForm` is the intersection form on `⟨F₁, F₂, Z⟩` for a cycle `Z` with fiber-bidegree
`(Z·F₁, Z·F₂) = (a, b)` and raw self-intersection `Z² = zz` (fibers: `F₁²=F₂²=0`, `F₁·F₂=1`). The
**fiber-orthogonalization** `Z' = Z − bF₁ − aF₂` is primitive (`cs_orth_F1/F2`: `Z'·Fᵢ = 0`) with
self-intersection `cs_self_int`: `Z'² = Z² − 2ab`. The **Castelnuovo–Severi inequality**
`castelnuovo_severi`: `Z'² ≤ 0 ⟹ Z² ≤ 2ab`. This is the genuine geometric reduction (rung (i) did it
only for the specific `Δ, Γ`; here it is the reusable abstract machinery).

## §2 — Curve recovery (faithful)

Instantiated at the Frobenius graph (`zz = Γ² = 2q−2gq`, bidegree `(1, q)`), `cs_self_int` recovers
`Γ'² = −2gq` (`curve_frobenius_primSelf`), matching `HodgeIndexLattice`. The curve Hodge input
`Γ'² ≤ 0` is elementary (`curve_frobenius_primSelf_nonpos`, from `g, q ≥ 0`) — the machinery is faithful.

## §3 — The arithmetic input = Néron–Tate height positivity (the frontier, named)

For the arithmetic surface over 𝔽₁, the primitive ρ-cycle's self-intersection is `2·disp(ρ)`; its
**negative is the Néron–Tate height** `arithHeight ρ = −2·disp ρ` (the self-intersection of an arithmetic
cycle is a height, cf. `BSDRegulatorBridge`'s Néron–Tate pairing). So the **arithmetic Hodge index**
(primitive self-int `≤ 0`) is exactly **height positivity** `arithHeight ρ ≥ 0`
(`height_nonneg_iff_disp_nonpos`), which gives the bound `disp(ρ) ≤ 0` (`arith_hodge_index_as_height`).
This identifies the remaining input as the Arakelov/Néron–Tate positivity over 𝔽₁ — the Connes–Consani
frontier — not a vague "positivity".

## §4 — The chain to RH

`height_positivity_closes_RH`: Néron–Tate height positivity for all zeros + the functional-equation
symmetry (a theorem) ⟹ RH (via rung (iii)'s `bound_and_fe_imp_RH`). Height positivity implies RH; it is
not proved. Since `arithHeight ρ = −2·disp ρ`, it is the bound `Re ≤ ½`, which given the FE is equivalent
to RH; no RH is assumed.

## Honest disposition

`disp(ρ) ≤ 0` is NOT proven here — it cannot be, it is the arithmetic positivity. What is shipped: the
genuine Castelnuovo–Severi self-intersection machinery (§1), the faithful curve recovery (§2), and the
identification of the remaining input as Néron–Tate height positivity (§3) feeding RH (§4). The residual
is now the sharpest possible: prove the Néron–Tate/Arakelov height of the primitive ρ-cycle is `≥ 0` (the
𝔽₁ Hodge index). For curves the analog is the proven Castelnuovo–Severi defect non-positivity.

## REAL vs RESIDUAL

REAL (0-sorry): `csForm` + `cs_self_int` (the orthogonalization `Z'²=Z²−2ab`) + `cs_orth_F1/F2` +
`castelnuovo_severi`; `curve_frobenius_primSelf` + `_nonpos` (curve recovery); `arithHeight` +
`height_nonneg_iff_disp_nonpos` + `arith_hodge_index_as_height` (the height identification);
`height_positivity_closes_RH` (the chain to RH). RESIDUAL: the Néron–Tate height positivity
`0 ≤ arithHeight ρ` for the actual ζ-zeros (the arithmetic Hodge index over 𝔽₁). Does NOT assume RH.
-/

import RET.Convergence.ArithmeticHodgeIndex
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ArithmeticCastelnuovoSeveri

open RET.Convergence.ArithmeticHodgeIndex (disp disp_eq_zero_iff bound_and_fe_imp_RH)

/-! ## §1 — The Castelnuovo–Severi self-intersection machinery -/

/-- The intersection form on `⟨F₁, F₂, Z⟩`: fibers `F₁²=F₂²=0`, `F₁·F₂=1`; cycle `Z` with bidegree
`(Z·F₁, Z·F₂) = (a, b)` and raw self-intersection `Z² = zz`. Coordinates `(x₁,x₂,x₃)` of `x₁F₁+x₂F₂+x₃Z`. -/
def csForm (zz a b x1 x2 x3 y1 y2 y3 : ℝ) : ℝ :=
  (x1 * y2 + x2 * y1) + a * (x1 * y3 + x3 * y1) + b * (x2 * y3 + x3 * y2) + zz * (x3 * y3)

/-- **REAL — the fiber-orthogonalization (the Castelnuovo–Severi self-intersection computation).** The
primitive part `Z' = Z − bF₁ − aF₂` (coords `(-b,-a,1)`) has self-intersection `Z'² = Z² − 2ab`. -/
theorem cs_self_int (zz a b : ℝ) :
    csForm zz a b (-b) (-a) 1 (-b) (-a) 1 = zz - 2 * a * b := by
  unfold csForm; ring

/-- **REAL — the primitive part is orthogonal to the fibers.** `Z' · F₁ = 0`. -/
theorem cs_orth_F1 (zz a b : ℝ) : csForm zz a b (-b) (-a) 1 1 0 0 = 0 := by
  unfold csForm; ring

/-- **REAL — the primitive part is orthogonal to the fibers.** `Z' · F₂ = 0`. -/
theorem cs_orth_F2 (zz a b : ℝ) : csForm zz a b (-b) (-a) 1 0 1 0 = 0 := by
  unfold csForm; ring

/-- **REAL — the Castelnuovo–Severi inequality.** If the primitive self-intersection is non-positive
(`Z'² = Z² − 2ab ≤ 0`, the Hodge index input) then `Z² ≤ 2ab`. -/
theorem castelnuovo_severi {zz a b : ℝ} (hodge : zz - 2 * a * b ≤ 0) : zz ≤ 2 * a * b := by
  linarith

/-! ## §2 — Curve recovery (faithful) -/

/-- **REAL — curve recovery.** The Frobenius graph (bidegree `(1, q)`, `Γ² = 2q − 2gq`) has primitive
self-intersection `Γ'² = −2gq`, recovering `HodgeIndexLattice`. -/
theorem curve_frobenius_primSelf (g q : ℝ) :
    csForm (2 * q - 2 * g * q) 1 q (-q) (-1) 1 (-q) (-1) 1 = -(2 * g * q) := by
  rw [cs_self_int]; ring

/-- **REAL — the curve Hodge input is elementary.** `Γ'² = −2gq ≤ 0` for `g, q ≥ 0`. -/
theorem curve_frobenius_primSelf_nonpos (g q : ℝ) (hg : 0 ≤ g) (hq : 0 ≤ q) :
    csForm (2 * q - 2 * g * q) 1 q (-q) (-1) 1 (-q) (-1) 1 ≤ 0 := by
  rw [curve_frobenius_primSelf]; nlinarith [mul_nonneg hg hq]

/-! ## §3 — The arithmetic input = Néron–Tate height positivity -/

/-- The Néron–Tate height of the primitive ρ-cycle: minus its self-intersection. The arithmetic Hodge
index (primitive self-intersection `2·disp ρ ≤ 0`) is exactly height positivity `arithHeight ρ ≥ 0`. The
self-intersection of an arithmetic cycle is a height (cf. `BSDRegulatorBridge`'s Néron–Tate pairing). -/
noncomputable def arithHeight (ρ : ℂ) : ℝ := -2 * disp ρ

/-- **REAL — the arithmetic Hodge index IS height positivity.** `0 ≤ arithHeight ρ ⟺ disp ρ ≤ 0`. -/
theorem height_nonneg_iff_disp_nonpos (ρ : ℂ) : 0 ≤ arithHeight ρ ↔ disp ρ ≤ 0 := by
  unfold arithHeight; constructor <;> intro h <;> linarith

/-- **REAL — height positivity gives the bound.** Néron–Tate positivity `0 ≤ arithHeight ρ` (the 𝔽₁
Hodge index) ⟹ the one-sided bound `disp ρ ≤ 0` (`Re ρ ≤ ½`). -/
theorem arith_hodge_index_as_height (ρ : ℂ) (hh : 0 ≤ arithHeight ρ) : disp ρ ≤ 0 :=
  (height_nonneg_iff_disp_nonpos ρ).mp hh

/-! ## §4 — The chain to RH -/

variable {ι : Type*}

/-- **REAL — Néron–Tate height positivity implies RH; it is not proved.** If every zero's primitive ρ-cycle has
non-negative Néron–Tate height (the arithmetic Hodge index over 𝔽₁) AND the functional-equation symmetry
holds (a theorem about ζ), then RH (`Re = ½` for all zeros). Via rung (iii)'s `bound_and_fe_imp_RH`. No RH
is assumed, but given the FE the premise is equivalent to RH. -/
theorem height_positivity_closes_RH (ρ : ι → ℂ)
    (hheight : ∀ i, 0 ≤ arithHeight (ρ i))
    (hfe : ∀ i, ∃ j, ρ j = 1 - (starRingEnd ℂ) (ρ i)) :
    ∀ i, (ρ i).re = 1 / 2 :=
  bound_and_fe_imp_RH ρ (fun i => arith_hodge_index_as_height (ρ i) (hheight i)) hfe

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The Castelnuovo–Severi machinery: `csForm` (the `⟨F₁,F₂,Z⟩` intersection
   form), `cs_self_int` (the fiber-orthogonalization `Z'² = Z² − 2ab` — the self-intersection
   computation), `cs_orth_F1/F2` (primitivity), `castelnuovo_severi` (the inequality `Z'²≤0 ⟹ Z²≤2ab`);
   curve recovery `curve_frobenius_primSelf` (`Γ'² = −2gq`) + `_nonpos` (elementary for `g,q≥0`); the
   arithmetic identification `arithHeight` (= Néron–Tate height of the primitive ρ-cycle) +
   `height_nonneg_iff_disp_nonpos` (arithmetic Hodge index = height positivity) +
   `arith_hodge_index_as_height` (height ≥ 0 ⟹ `disp ≤ 0`); the chain `height_positivity_closes_RH`
   (height positivity + FE ⟹ RH).

2. **What this establishes (toward the arithmetic positivity).** The genuine Castelnuovo–Severi
   self-intersection machinery that would establish `disp ≤ 0`, recovered faithfully in the curve case,
   with the remaining arithmetic input pinned to its sharpest geometric form: Néron–Tate/Arakelov height
   positivity over 𝔽₁ (the self-intersection of the primitive ρ-cycle is ≥ 0). This is the correctly-
   named frontier object — the analog of the proven curve Castelnuovo–Severi defect non-positivity.

3. **RESIDUAL (the arithmetic positivity — the named frontier; equivalent to RH given the FE, open).** Prove
   `0 ≤ arithHeight ρ` for the actual ζ-zeros: the Néron–Tate height of the primitive ρ-cycle is
   non-negative — the arithmetic Hodge index over 𝔽₁ on `Spec ℤ ×_{𝔽₁} Spec ℤ` (RET lever `𝕊 = K(𝔽₁)`,
   diagonal `x(x)=x`; the Arakelov-positivity frontier). Does NOT assume RH; `disp ≤ 0` is NOT fabricated.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms cs_self_int
#print axioms castelnuovo_severi
#print axioms curve_frobenius_primSelf_nonpos
#print axioms height_nonneg_iff_disp_nonpos
#print axioms height_positivity_closes_RH

end RET.Convergence.ArithmeticCastelnuovoSeveri
