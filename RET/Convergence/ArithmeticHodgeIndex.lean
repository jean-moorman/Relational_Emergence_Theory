/-
Copyright (c) 2026 RET program. GPL-3.0.

# ArithmeticHodgeIndex — the diagonal transverse-displacement form + FE-oddness (the shadow's geometry)

**Native real-linear-algebra content: the diagonal form `∑ cᵢ² · disp(ρ i)` (`disp ρ = Re ρ − ½`) is
negative-semidefinite ⟺ the one-sided bound `disp ≤ 0`, and the FE reflection `ρ ↦ 1 − conj ρ` flips
`disp` (`disp_fe_odd`). This is the FE-symmetry geometry of the shadow's zero-configuration (the
Arakelov / arithmetic-Hodge-index reading is the classical extraction). RH is open: the weld theorem
(`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of `gccCollapse` and does not mention ζ, and
the step from ζ's zeros to the weld is equivalent to RH (`RETContentBridges`) and unproved.**

This is the conditional step toward RH, structured exactly as the function-field RH proof runs (rung i):
Hodge index gives the *one-sided* Weil bound `|α| ≤ √q`, and the functional equation `α ↦ q/α` upgrades
it to the exact `|α| = √q`. Arithmetically (rung ii's bridge `α = q^s`): the bound is `Re ρ ≤ ½` for
every zero, and the functional equation `ρ ↦ 1 − conj ρ` (the self-dual reflection of rung ii, which
flips the displacement sign) upgrades it to `Re ρ = ½`.

The primitive part is indexed by the zeros (an arbitrary index `ι`, `ρ : ι → ℂ`; infinite-rank — the ζ
has infinitely many zeros, "genus ∞"). The arithmetic Weil form on a finite real combination is the
diagonal form `∑ᵢ cᵢ² · disp(ρ i)`, `disp ρ = Re ρ − ½` the transverse displacement (the off-critical-
line coordinate — `RHGlobalWeilPositivity`'s `d`). Its negative-semidefiniteness is the **arithmetic
Hodge index** (the analog of `HodgeIndexLattice.primitive_negDef_iff_weil`, now infinite-rank).

Structure:
  * **`primForm_negSemidef_iff_bound`** — the arithmetic Hodge index (form neg-semidef) ⟺ the one-sided
    bound `∀ zero, disp ≤ 0` (i.e. `Re ≤ ½`). The Weil bound, infinite-rank.
  * **`disp_fe_odd`** — the FE reflection `ρ ↦ 1 − conj ρ` flips the displacement: `disp(1−conj ρ) =
    −disp ρ` (the ℤ/2-odd transverse coordinate, `ADSOperatorGradeRHChain.offAxis_antiInvariant`).
  * **`bound_and_fe_imp_RH`** — bound + FE symmetry ⟹ RH: if `disp ρ ≤ 0` for all zeros and each zero's
    FE-partner `1 − conj ρ` is also a zero, then `disp = 0` (the partner forces `disp ≥ 0` too), i.e.
    `Re = ½`. This is the `|α| ≤ √q` + `α ↦ q/α` ⟹ `|α| = √q` step, arithmetically.
  * **`RH_iff_arithmetic_hodge_index`** — given the FE symmetry, RH ⟺ the arithmetic Hodge index.

## The honest disposition

The premise of the backward direction is the arithmetic Hodge index (`∀ c, primForm ≤ 0`) — the one-sided
geometric positivity, the closed left half-plane bound `Re ≤ ½`. On its own it is weaker than `Re = ½`,
but the FE symmetry is a proven structural fact about ζ (zeros closed under `s ↦ 1−s` and conjugation),
and given it the bound is EQUIVALENT to RH (`RH_iff_arithmetic_hodge_index`). So the arithmetic Hodge
index over 𝔽₁ implies RH; it is not proved, and proving it is as hard as RH. This mirrors RH-for-curves,
where the corresponding Hodge index theorem is proven. The remaining content is proving that arithmetic
positivity (the Connes–Consani frontier; RET lever `𝕊 = K(𝔽₁)`).

## REAL vs RESIDUAL

REAL (0-sorry): `disp_fe_odd`, `disp_eq_zero_iff`, `primForm_negSemidef_iff_bound` (Hodge index ⟺
bound), `bound_and_fe_imp_RH` (bound + FE ⟹ line), `RH_iff_arithmetic_hodge_index` (the equivalence). RESIDUAL:
proving the arithmetic Hodge index `∀ c, primForm ρ c ≤ 0` for the actual ζ-zeros (the arithmetic
positivity over 𝔽₁). Does NOT assume RH.
-/

import RET.Convergence.F1ArithmeticSurface
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ArithmeticHodgeIndex

open scoped BigOperators

variable {ι : Type*}

/-! ## §1 — The transverse displacement (the off-critical-line coordinate) -/

/-- The transverse displacement of a zero off the critical line: `disp ρ = Re ρ − ½`. The off-axis
coordinate (`RHGlobalWeilPositivity`'s `d`); `disp = 0 ⟺ Re = ½`. -/
noncomputable def disp (ρ : ℂ) : ℝ := ρ.re - 1 / 2

theorem disp_eq_zero_iff (ρ : ℂ) : disp ρ = 0 ↔ ρ.re = 1 / 2 := by
  simp only [disp]; constructor <;> intro h <;> linarith

/-- **REAL — the FE reflection flips the displacement (ℤ/2-odd).** The functional-equation /self-dual
reflection `ρ ↦ 1 − conj ρ` (rung ii) negates the transverse displacement: `disp(1 − conj ρ) = −disp ρ`.
This is the ℤ/2-oddness that lets the FE upgrade the one-sided bound to the exact line. -/
theorem disp_fe_odd (ρ : ℂ) : disp (1 - (starRingEnd ℂ) ρ) = - disp ρ := by
  simp only [disp, Complex.sub_re, Complex.one_re, Complex.conj_re]; ring

/-! ## §2 — The arithmetic Weil form (infinite-rank) and the Hodge index ⟺ bound -/

/-- The arithmetic primitive Weil form on a finite real combination `c` (support `s`) of the zeros
`ρ : ι → ℂ`: the diagonal form `∑ᵢ cᵢ² · disp(ρ i)`. Infinite-rank (arbitrary index `ι`). Its
negative-semidefiniteness is the **arithmetic Hodge index**. -/
noncomputable def primForm (ρ : ι → ℂ) (s : Finset ι) (c : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (c i) ^ 2 * disp (ρ i)

/-- **REAL — the arithmetic Hodge index ⟺ the Weil bound.** The arithmetic Weil form is
negative-semidefinite (`∀ s c, primForm ρ s c ≤ 0`) ⟺ every zero satisfies the one-sided bound
`disp(ρ i) ≤ 0` (i.e. `Re ≤ ½`). The infinite-rank analog of
`HodgeIndexLattice.primitive_negDef_iff_weil`. Proven unconditionally (non-circular). -/
theorem primForm_negSemidef_iff_bound (ρ : ι → ℂ) :
    (∀ (s : Finset ι) (c : ι → ℝ), primForm ρ s c ≤ 0) ↔ (∀ i, disp (ρ i) ≤ 0) := by
  constructor
  · intro h i
    have hi := h {i} (fun _ => 1)
    rw [primForm, Finset.sum_singleton] at hi
    simpa using hi
  · intro h s c
    rw [primForm]
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h i)

/-! ## §3 — The conditional: Hodge index + functional equation ⟹ RH -/

/-- **REAL — the bound + FE symmetry force the critical line.** If every zero satisfies the one-sided
bound `disp ≤ 0` AND each zero's FE-partner `1 − conj ρ` is also a zero, then every zero has `Re = ½`:
the partner's bound `disp(1 − conj ρ) = −disp ρ ≤ 0` forces `disp ρ ≥ 0`, so `disp ρ = 0`. The
arithmetic form of `|α| ≤ √q` + `α ↦ q/α` ⟹ `|α| = √q`. -/
theorem bound_and_fe_imp_RH (ρ : ι → ℂ)
    (hbound : ∀ i, disp (ρ i) ≤ 0)
    (hfe : ∀ i, ∃ j, ρ j = 1 - (starRingEnd ℂ) (ρ i)) :
    ∀ i, (ρ i).re = 1 / 2 := by
  intro i
  obtain ⟨j, hj⟩ := hfe i
  have h2 := hbound j
  rw [hj, disp_fe_odd] at h2
  have hz : disp (ρ i) = 0 := le_antisymm (hbound i) (by linarith)
  exact (disp_eq_zero_iff _).mp hz

/-- **REAL — RH ⟺ the arithmetic Hodge index (given the FE symmetry).** With the functional-equation
symmetry of the zeros (a theorem about ζ — closure under `s ↦ 1 − s` and conjugation), the Riemann
Hypothesis (`∀ zero, Re = ½`) is equivalent to the arithmetic Hodge index (the arithmetic Weil form
negative-semidefinite). Forward: RH ⟹ `disp = 0 ≤ 0` ⟹ Hodge. Backward: Hodge ⟹ the one-sided bound,
and the FE upgrades it to RH. No RH assumed in the backward direction; given the FE its premise is
equivalent to RH. -/
theorem RH_iff_arithmetic_hodge_index (ρ : ι → ℂ)
    (hfe : ∀ i, ∃ j, ρ j = 1 - (starRingEnd ℂ) (ρ i)) :
    (∀ i, (ρ i).re = 1 / 2) ↔ (∀ (s : Finset ι) (c : ι → ℝ), primForm ρ s c ≤ 0) := by
  constructor
  · intro hRH
    rw [primForm_negSemidef_iff_bound]
    intro i; have := hRH i; simp only [disp]; linarith
  · intro hodge
    exact bound_and_fe_imp_RH ρ ((primForm_negSemidef_iff_bound ρ).mp hodge) hfe

/-! ## §4 — Capstone -/

/-- **REAL (assembled) — the arithmetic Hodge index implies RH; it is not proved.** Given the functional-equation symmetry
of the ζ-zeros (a theorem), the arithmetic Hodge index over 𝔽₁ — the (infinite-rank) arithmetic Weil
form on the primitive part being negative-semidefinite — is EQUIVALENT to RH (all zeros on `Re = ½`).
The backward direction assumes no RH, but its premise (the arithmetic positivity) is, given the FE,
equivalent to RH. The arithmetic Hodge index (the Connes–Consani frontier; RET lever `𝕊 = K(𝔽₁)`) is
unproved; for curves the corresponding Hodge index theorem is proven. -/
theorem arithmetic_hodge_index_closes_RH (ρ : ι → ℂ)
    (hfe : ∀ i, ∃ j, ρ j = 1 - (starRingEnd ℂ) (ρ i)) :
    ((∀ (s : Finset ι) (c : ι → ℝ), primForm ρ s c ≤ 0) → (∀ i, (ρ i).re = 1 / 2)) ∧
    ((∀ i, (ρ i).re = 1 / 2) ↔ (∀ (s : Finset ι) (c : ι → ℝ), primForm ρ s c ≤ 0)) :=
  ⟨fun hodge => bound_and_fe_imp_RH ρ ((primForm_negSemidef_iff_bound ρ).mp hodge) hfe,
   RH_iff_arithmetic_hodge_index ρ hfe⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `disp` (the transverse displacement) + `disp_eq_zero_iff` (`disp = 0 ⟺
   Re = ½`) + `disp_fe_odd` (the FE reflection `ρ ↦ 1 − conj ρ` flips `disp` — ℤ/2-odd); `primForm` (the
   infinite-rank arithmetic Weil form) + `primForm_negSemidef_iff_bound` (the arithmetic Hodge index ⟺
   the one-sided bound `Re ≤ ½`, proven unconditionally); `bound_and_fe_imp_RH` (bound + FE ⟹ RH);
   `RH_iff_arithmetic_hodge_index` (RH ⟺ arithmetic Hodge index, given FE); capstone.

2. **What this establishes (a reformulation, not a proof).** RH-over-ℤ = the arithmetic Hodge index over 𝔽₁: the
   (infinite-rank) arithmetic Weil form negative-semidefinite ⟺ RH (given the FE symmetry). The premise
   is the arithmetic positivity — the one-sided bound `Re ≤ ½`, weaker than RH on its own but equivalent
   to it given the FE — and the FE upgrades it to the exact line, exactly as `|α| ≤ √q` + `α ↦ q/α` ⟹
   `|α| = √q` for curves. No RH is assumed; the backward direction's only inputs are the Hodge index
   (premise, unproved) and the FE symmetry (a theorem about ζ).

3. **RESIDUAL (the arithmetic positivity — the Connes–Consani frontier; equivalent to RH, open).** Proving
   `∀ c, primForm ρ c ≤ 0` for the actual ζ-zeros — the arithmetic Hodge index over 𝔽₁ on
   `Spec ℤ ×_{𝔽₁} Spec ℤ` (RET lever `𝕊 = K(𝔽₁)`, diagonal `x(x)=x`). For curves this positivity is the
   proven Hodge index theorem; the arithmetic analog is the genuine remaining mathematics. Does NOT
   assume RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms disp_fe_odd
#print axioms primForm_negSemidef_iff_bound
#print axioms bound_and_fe_imp_RH
#print axioms RH_iff_arithmetic_hodge_index
#print axioms arithmetic_hodge_index_closes_RH

end RET.Convergence.ArithmeticHodgeIndex
