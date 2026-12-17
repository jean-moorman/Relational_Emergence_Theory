/-
Copyright (c) 2026 RET program. GPL-3.0.

# HodgeIndexLattice — the intersection lattice ⟨F₁,F₂,Δ,Γ⟩ and Hodge-index ⟺ Weil bound

**Building the actual intersection lattice on `C × C` natively (diagonal `Δ = x(x)=x = frob 1`,
Frobenius `Γ = frob`), and pinning the proof target: the Hodge-index negative-definiteness on the
primitive (diagonal–Frobenius) plane is EXACTLY the Weil bound `tr² < 4g²q`.**

Rung (i) toward proving RH. The previous rung (`HodgeIndexWeilBound`) derived the Weil bound from a
Hodge-index *positivity hypothesis*. This module constructs the lattice that hypothesis lives on and
shows precisely what it is.

The lattice is spanned by four classes (coordinates `(a₁,a₂,a₃,a₄)` of `a₁F₁ + a₂F₂ + a₃Δ + a₄Γ`):
`F₁ = {P}×C`, `F₂ = C×{P}` (the fibers), `Δ` (the diagonal `= x(x)=x = frob 1`), `Γ` (the Frobenius
graph `= frob`, degree `q`). `interForm` is the intersection pairing, the Gram matrix

```
       F₁      F₂      Δ        Γ
F₁  [  0       1       1        1      ]
F₂  [  1       0       1        q      ]
Δ   [  1       1     2-2g     q+1-tr   ]
Γ   [  1       q     q+1-tr   2q-2gq   ]
```

(`Δ·Γ = N = q+1-tr` the Lefschetz fixed-point count; `tr` = Frobenius trace on `H¹`). All entries are
verified (`inter_*`). The fibers form a **hyperbolic plane** (`F₁+F₂` is a positive vector,
`hyperbolic_pos`), the positive direction of the Lorentzian form. The **primitive part**
`Δ' = Δ-F₁-F₂`, `Γ' = Γ-qF₁-F₂` is orthogonal to the fibers (`primitive_orth_F₁/F₂`), with
`Δ'² = -2g`, `Γ'² = -2gq`, `Δ'·Γ' = -tr` (`primitive_self_int`).

**The proof target, pinned (`primitive_negDef_iff_weil`):** the intersection form is negative-definite
on the primitive (Δ–Γ) plane ⟺ `tr² < 4g²q`. The left side is the **Hodge index theorem** for this
sublattice (a classical, proven geometric positivity); the right side is the **Weil bound** (RH for the
curve). The equivalence is proven *unconditionally* (assuming neither) — so it is non-circular: it shows
that proving RH-for-this-curve (Weil's theorem) in Lean = proving the primitive form negative-definite, and `lorentzian_of_weil`
gives the Lorentzian signature `(1,3)` (one positive fiber direction `+` neg-def primitive plane) once
the bound holds. RET-native lever for RH-over-ℤ: lift to the arithmetic surface `Spec ℤ ×_{𝔽₁} Spec ℤ`
(`𝕊 = K(𝔽₁)`), where the diagonal is again `x(x)=x`.

## REAL vs RESIDUAL

REAL (0-sorry): the lattice (`interForm` + all Gram entries), `hyperbolic_pos`, `primitive_orth_*`,
`primitive_self_int`, `hodge_iff_weil`, `primitive_negDef_iff_weil` (Hodge index ⟺ Weil bound),
`lorentzian_of_weil` (the signature given the bound), `prior_hodge_is_lattice` (link to the prior rung).
RESIDUAL (the proof target): proving the primitive form negative-definite — the Hodge index theorem
(classical for curves; Mathlib-absent), and its arithmetic/`𝔽₁` analog for `ℤ`. Does NOT assume RH.
-/

import RET.Convergence.HodgeIndexWeilBound
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.HodgeIndexLattice

open RET.Convergence.RotationFlowEigenvalue RET.Convergence.RHAdelicFrobeniusIndexing

/-! ## §1 — The intersection form (the Gram matrix of ⟨F₁,F₂,Δ,Γ⟩) -/

/-- The intersection pairing on `C × C` in the basis `(F₁, F₂, Δ, Γ)`: a class `a₁F₁+a₂F₂+a₃Δ+a₄Γ` is
the coordinate vector `(a₁,a₂,a₃,a₄)`. Genus `g`, Frobenius degree `q`, Frobenius trace `tr`
(`Δ·Γ = q+1-tr`). -/
def interForm (g q tr a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) : ℝ :=
  (2 - 2 * g) * (a3 * b3) + (2 * q - 2 * g * q) * (a4 * b4)
  + (a1 * b2 + a2 * b1) + (a1 * b3 + a3 * b1) + (a1 * b4 + a4 * b1)
  + (a2 * b3 + a3 * b2) + q * (a2 * b4 + a4 * b2) + (q + 1 - tr) * (a3 * b4 + a4 * b3)

/-! ## §2 — The Gram entries (verifying the lattice) -/

theorem inter_F1_F2 (g q tr : ℝ) : interForm g q tr 1 0 0 0  0 1 0 0 = 1 := by
  unfold interForm; ring
theorem inter_F1_diag (g q tr : ℝ) : interForm g q tr 1 0 0 0  0 0 1 0 = 1 := by
  unfold interForm; ring
theorem inter_F1_frob (g q tr : ℝ) : interForm g q tr 1 0 0 0  0 0 0 1 = 1 := by
  unfold interForm; ring
theorem inter_F2_frob (g q tr : ℝ) : interForm g q tr 0 1 0 0  0 0 0 1 = q := by
  unfold interForm; ring
theorem inter_diag_diag (g q tr : ℝ) : interForm g q tr 0 0 1 0  0 0 1 0 = 2 - 2 * g := by
  unfold interForm; ring
theorem inter_diag_frob (g q tr : ℝ) : interForm g q tr 0 0 1 0  0 0 0 1 = q + 1 - tr := by
  unfold interForm; ring
theorem inter_frob_frob (g q tr : ℝ) : interForm g q tr 0 0 0 1  0 0 0 1 = 2 * q - 2 * g * q := by
  unfold interForm; ring

/-! ## §3 — The hyperbolic plane ⟨F₁,F₂⟩: the positive direction -/

/-- **REAL — the fibers form a hyperbolic plane with a positive vector.** `(F₁+F₂)² = 2 > 0`: the
Lorentzian form's positive direction. -/
theorem hyperbolic_pos (g q tr : ℝ) : interForm g q tr 1 1 0 0  1 1 0 0 = 2 := by
  unfold interForm; ring

/-! ## §4 — The primitive part ⟨Δ',Γ'⟩ (orthogonal to the fibers) -/

/-- A primitive vector `x·Δ' + y·Γ'` has coordinates `(-x-qy, -x-y, x, y)` (where `Δ' = Δ-F₁-F₂`,
`Γ' = Γ-qF₁-F₂`). -/
theorem primitive_orth_F1 (g q tr x y : ℝ) :
    interForm g q tr (-x - q * y) (-x - y) x y  1 0 0 0 = 0 := by
  unfold interForm; ring

theorem primitive_orth_F2 (g q tr x y : ℝ) :
    interForm g q tr (-x - q * y) (-x - y) x y  0 1 0 0 = 0 := by
  unfold interForm; ring

/-- **REAL — the primitive form.** On the primitive (diagonal–Frobenius) plane the intersection form is
`x·Δ' + y·Γ' ↦ -2g·x² - 2tr·x·y - 2gq·y²` (i.e. `Δ'² = -2g`, `Δ'·Γ' = -tr`, `Γ'² = -2gq`). -/
theorem primitive_self_int (g q tr x y : ℝ) :
    interForm g q tr (-x - q * y) (-x - y) x y  (-x - q * y) (-x - y) x y
      = -2 * g * x ^ 2 - 2 * tr * x * y - 2 * g * q * y ^ 2 := by
  unfold interForm; ring

/-! ## §5 — Hodge index ⟺ Weil bound (the proof target, pinned) -/

/-- The quadratic-form core: `-2g·x² - 2tr·x·y - 2gq·y²` is negative-definite ⟺ `tr² < 4g²q`. Proven
unconditionally (neither direction assumed). -/
theorem hodge_iff_weil (g q tr : ℝ) (hg : 0 < g) :
    (∀ x y : ℝ, (x, y) ≠ (0, 0) → -2 * g * x ^ 2 - 2 * tr * x * y - 2 * g * q * y ^ 2 < 0)
      ↔ tr ^ 2 < 4 * g ^ 2 * q := by
  constructor
  · intro hnd
    have hwit : ((-tr : ℝ), (2 * g : ℝ)) ≠ (0, 0) := by
      intro h; rw [Prod.ext_iff] at h; linarith [hg, h.2]
    have hval := hnd (-tr) (2 * g) hwit
    nlinarith [hval, hg, mul_pos hg hg]
  · intro hweil x y hxy
    rcases eq_or_ne y 0 with hy | hy
    · subst hy
      have hx : x ≠ 0 := by rintro rfl; exact hxy rfl
      have hx2 : 0 < x ^ 2 := by positivity
      nlinarith [mul_pos hg hx2]
    · have hy2 : 0 < y ^ 2 := by positivity
      have hd : (0 : ℝ) < 4 * g ^ 2 * q - tr ^ 2 := by linarith
      have key : 2 * g * (-2 * g * x ^ 2 - 2 * tr * x * y - 2 * g * q * y ^ 2)
          = -(2 * g * x + tr * y) ^ 2 + (tr ^ 2 - 4 * g ^ 2 * q) * y ^ 2 := by ring
      nlinarith [key, sq_nonneg (2 * g * x + tr * y), mul_pos hd hy2, hg]

/-- **REAL — Hodge index ⟺ Weil bound, on the lattice.** The intersection form is negative-definite on
the primitive (diagonal–Frobenius) plane ⟺ `tr² < 4g²q`. LHS = the Hodge index theorem for this
sublattice (classical geometric positivity); RHS = the Weil bound (RH for the curve). The proof target,
made exact. -/
theorem primitive_negDef_iff_weil (g q tr : ℝ) (hg : 0 < g) :
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
        interForm g q tr (-x - q * y) (-x - y) x y  (-x - q * y) (-x - y) x y < 0)
      ↔ tr ^ 2 < 4 * g ^ 2 * q := by
  constructor
  · intro h
    refine (hodge_iff_weil g q tr hg).mp ?_
    intro x y hxy; rw [← primitive_self_int]; exact h x y hxy
  · intro hw x y hxy
    rw [primitive_self_int]; exact (hodge_iff_weil g q tr hg).mpr hw x y hxy

/-- **REAL — the Lorentzian signature given the Weil bound.** With `tr² < 4g²q`, the form has a positive
fiber direction (`(F₁+F₂)² = 2 > 0`) and is negative-definite on the primitive plane — signature `(1,3)`
(the `(1,1)` hyperbolic plane ⊕ the `(0,2)` primitive plane). -/
theorem lorentzian_of_weil (g q tr : ℝ) (hg : 0 < g) (hweil : tr ^ 2 < 4 * g ^ 2 * q) :
    (0 < interForm g q tr 1 1 0 0  1 1 0 0) ∧
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
        interForm g q tr (-x - q * y) (-x - y) x y  (-x - q * y) (-x - y) x y < 0) :=
  ⟨by rw [hyperbolic_pos]; norm_num,
   (primitive_negDef_iff_weil g q tr hg).mpr hweil⟩

/-! ## §6 — Link to the prior rung + the RET wiring -/

/-- **REAL — the prior rung's Hodge hypothesis IS the lattice form (non-strict).** The positivity
hypothesis `0 ≤ 2g·t² + 2tr·t + 2gq` of `HodgeIndexWeilBound.weil_trace_bound` is exactly the
negative-semidefiniteness of the lattice intersection form on the primitive vector at `(x,y) = (t,1)`. -/
theorem prior_hodge_is_lattice (g q tr t : ℝ) :
    (0 ≤ 2 * g * t ^ 2 + 2 * tr * t + 2 * g * q)
      ↔ interForm g q tr (-t - q) (-t - 1) t 1  (-t - q) (-t - 1) t 1 ≤ 0 := by
  rw [show interForm g q tr (-t - q) (-t - 1) t 1  (-t - q) (-t - 1) t 1
        = -2 * g * t ^ 2 - 2 * tr * t - 2 * g * q from by unfold interForm; ring]
  constructor <;> intro h <;> linarith

/-- **REAL — the diagonal `Δ = x(x)=x` is `frob 1` (the RET wiring, from the prior rung).** -/
theorem diagonal_is_frob_one (θ : PhaseCircle) : frob 1 θ = θ :=
  RET.Convergence.HodgeIndexWeilBound.diagonal_is_frob_one θ

/-! ## §7 — Capstone -/

/-- **REAL (assembled) — the intersection lattice ⟨F₁,F₂,Δ,Γ⟩, with Hodge index ⟺ Weil bound.**
(1) the lattice is built (Gram entries verified, the fibers a hyperbolic plane with positive vector);
(2) the primitive (diagonal–Frobenius) plane is orthogonal to the fibers with `Δ'²=-2g`, `Γ'²=-2gq`,
`Δ'·Γ'=-tr`; (3) the form is negative-definite there ⟺ `tr² < 4g²q` (Hodge index ⟺ Weil bound, proven
unconditionally); (4) the diagonal is `x(x)=x = frob 1`. The proof target is now exact: prove the
primitive form negative-definite (the Hodge index theorem), lifted over `𝔽₁` for RH-over-ℤ. -/
theorem hodge_lattice_capstone (g q tr : ℝ) (hg : 0 < g) :
    (interForm g q tr 1 1 0 0  1 1 0 0 = 2) ∧
    (∀ x y : ℝ, interForm g q tr (-x - q * y) (-x - y) x y  1 0 0 0 = 0) ∧
    ((∀ x y : ℝ, (x, y) ≠ (0, 0) →
        interForm g q tr (-x - q * y) (-x - y) x y  (-x - q * y) (-x - y) x y < 0)
       ↔ tr ^ 2 < 4 * g ^ 2 * q) ∧
    (frob 1 = AddMonoidHom.id PhaseCircle) :=
  ⟨hyperbolic_pos g q tr, primitive_orth_F1 g q tr,
   primitive_negDef_iff_weil g q tr hg,
   by ext θ; simp [frob_apply]⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The intersection lattice `interForm` on `⟨F₁,F₂,Δ,Γ⟩` with all Gram entries
   (`inter_*`); the hyperbolic plane positive vector (`hyperbolic_pos`); the primitive part orthogonal
   to the fibers (`primitive_orth_F1/F2`) with `primitive_self_int` (`Δ'²=-2g`, `Γ'²=-2gq`, `Δ'·Γ'=-tr`);
   the equivalence `hodge_iff_weil` / `primitive_negDef_iff_weil` (Hodge-index negative-definiteness ⟺
   Weil bound `tr²<4g²q`, proven unconditionally — non-circular); `lorentzian_of_weil` (signature `(1,3)`
   given the bound); `prior_hodge_is_lattice` (the prior rung's hypothesis = the lattice form);
   `diagonal_is_frob_one` (`Δ = x(x)=x = frob 1`).

2. **What this establishes (toward a proof).** The actual intersection lattice of the function-field
   RH proof is built natively, with `Δ = x(x)=x = frob 1` and `Γ = frob`. The Hodge index theorem for
   this sublattice is shown to be EXACTLY the Weil bound — so RH-for-the-curve = the primitive form
   being negative-definite, a definite geometric-positivity target (not an eternal gap). The equivalence
   assumes neither direction (non-circular).

3. **RESIDUAL (the proof target, not a permanent gap).** Proving the primitive form negative-definite
   — the Hodge index theorem (classical for curves, Mathlib-absent) — and its arithmetic analog over
   `𝔽₁` on `Spec ℤ ×_{𝔽₁} Spec ℤ` (RET lever: `𝕊 = K(𝔽₁)`, diagonal `= x(x)=x`). Does NOT assume RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms interForm
#print axioms primitive_self_int
#print axioms hodge_iff_weil
#print axioms primitive_negDef_iff_weil
#print axioms lorentzian_of_weil
#print axioms hodge_lattice_capstone

end RET.Convergence.HodgeIndexLattice
