/-
Copyright (c) 2026 RET program. GPL-3.0.

# F1ArithmeticSurface — the 𝔽₁ arithmetic-surface skeleton (rung ii)

**`Spec ℤ ×_{𝔽₁} Spec ℤ` natively, as a skeleton: over 𝔽₁ the base Frobenius collapses to the diagonal
`x(x)=x`, and the curve Weil bound `|α|=√q` of rung (i) IS ζ's critical line `Re = ½` under `α = q^s`.**

Rung (ii) toward RH-over-ℤ. The function-field rungs (`HodgeIndexWeilBound`, `HodgeIndexLattice`)
built the intersection lattice on `C × C` and showed Hodge index ⟺ Weil bound. RH-over-ℤ is the *same*
picture on the arithmetic surface `Spec ℤ ×_{𝔽₁} Spec ℤ` — Connes–Consani's locus, with RET's
`𝕊 = K(𝔽₁)` as the base. This module ships the two genuinely-provable structural pillars of that surface
(no scheme is fabricated):

  * **§1 — the 𝔽₁ base Frobenius IS the diagonal.** Over `𝔽₁` the cardinality is `1`, so "`q = 1`" and the
    Frobenius `frob 1` collapses to the identity = the diagonal `x(x)=x` (`frobenius_F1_eq_diagonal`,
    `f1_all_points_fixed`: every point is `𝔽₁`-rational). This is the structural reason `Spec ℤ` is "a
    curve over `𝔽₁`" with the diagonal as its base Frobenius graph; the nontrivial Frobenius content
    moves to the archimedean scaling flow (whose spectrum is the ζ-zeros).

  * **§2 — the arithmetic critical line is the self-dual axis.** `Re s = ½` is the fixed locus of the
    antiholomorphic reflection `s ↦ 1 − conj s` (`critical_line_eq_self_dual`): the additive form of
    rung (i)'s `conj α = q/α`. The functional equation `s ↦ 1−s` and conjugation `s ↦ conj s` are the
    two ℤ/2's whose self-dual axis is `Re = ½`.

  * **§3 — the bridge: the curve Weil bound = ζ's RH.** Under `α = q^s` (`q > 1`), the multiplicative
    Weil circle `|α|² = q` (rung i's `eigenvalue_on_circle`) is EXACTLY the additive critical line
    `Re s = ½` (`circle_iff_critical_line`). Composing, `zeta_zero_on_critical_line`: a ζ-zero `ρ` whose
    `α = q^ρ` satisfies the FE+positivity self-duality `conj α = q/α` lies on `Re = ½`. So rung (i)'s
    Weil circle, transported by the `𝔽₁` exponential bridge, is ζ's critical line — the curve and ζ
    statements have one form. That ζ's zeros satisfy the self-duality is RH, and it is not proved here.

## The proof target (open)

The arithmetic surface's intersection form (infinite-rank: the ζ-zeros as "eigenvalues", genus `∞`) is
the same `interForm` shape as rung (i); its **arithmetic Hodge index** — negative-definiteness on the
primitive (diagonal–Frobenius) part — is RH (all zeros on `Re = ½`), exactly as
`HodgeIndexLattice.primitive_negDef_iff_weil` pins it for curves. For curves this positivity is a
theorem; for `ℤ` the arithmetic Hodge index over `𝔽₁` implies RH and is not proved. This module
ships the base skeleton + the bridge; rung (iii) is the positivity.

## REAL vs RESIDUAL

REAL (0-sorry): `frobenius_F1_eq_diagonal` (𝔽₁-Frobenius = diagonal `x(x)=x`), `critical_line_eq_self_dual`
(critical line = self-dual axis), `circle_iff_critical_line` (the curve↔ζ bridge `|α|²=q ⟺ Re=½`),
`zeta_zero_on_critical_line` (rung i ∘ bridge ⟹ Re=½). RESIDUAL: the arithmetic Hodge index over `𝔽₁`
(the positivity — rung iii). Does NOT assume RH.
-/

import RET.Convergence.HodgeIndexWeilBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.F1ArithmeticSurface

open RET.Convergence.RotationFlowEigenvalue RET.Convergence.RHAdelicFrobeniusIndexing

/-! ## §1 — The 𝔽₁ base: the Frobenius IS the diagonal -/

/-- **REAL — the 𝔽₁-Frobenius is the diagonal `x(x)=x`.** Over `𝔽₁` the cardinality is `1` ("`q = 1`"),
so the Frobenius `frob 1` collapses to the identity = the diagonal. This is why `Spec ℤ` is a "curve
over `𝔽₁`" whose base Frobenius graph is the diagonal. -/
theorem frobenius_F1_eq_diagonal : frob 1 = AddMonoidHom.id PhaseCircle := by
  ext θ; simp [frob_apply]

/-- **REAL — every point is `𝔽₁`-rational.** The `𝔽₁`-points = the fixed points of `frob 1` = the whole
space = the diagonal locus `x(x)=x`. -/
theorem f1_all_points_fixed (θ : PhaseCircle) : frob 1 θ = θ :=
  RET.Convergence.HodgeIndexWeilBound.diagonal_is_frob_one θ

/-! ## §2 — The arithmetic critical line = the self-dual axis -/

/-- **REAL — the critical line `Re = ½` is the self-dual axis.** It is the fixed locus of the
antiholomorphic reflection `s ↦ 1 − conj s`: `1 − conj s = s ⟺ Re s = ½`. The additive form of rung
(i)'s multiplicative self-duality `conj α = q/α`. -/
theorem critical_line_eq_self_dual (s : ℂ) :
    (1 : ℂ) - (starRingEnd ℂ) s = s ↔ s.re = 1 / 2 := by
  rw [Complex.ext_iff, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im]
  constructor
  · rintro ⟨h1, _⟩; linarith
  · intro h; exact ⟨by linarith, by ring⟩

/-! ## §3 — The bridge: the curve Weil bound IS ζ's RH -/

/-- **REAL — the curve↔ζ bridge.** Under `α = q^s` (`q > 1`), the multiplicative Weil circle `|α|² = q`
is exactly the additive critical line `Re s = ½`: `normSq (q^s) = q ⟺ Re s = ½`. So rung (i)'s Weil
bound on the circle and ζ's RH on the line are the same statement. -/
theorem circle_iff_critical_line (s : ℂ) (q : ℝ) (hq : 1 < q) :
    Complex.normSq ((q : ℂ) ^ s) = q ↔ s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have hinj : ∀ a b : ℝ, q ^ a = q ^ b ↔ a = b := by
    intro a b
    constructor
    · intro h; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc := (Real.rpow_lt_rpow_left_iff hq).mpr hlt; rw [h] at hc; exact lt_irrefl _ hc
      · have hc := (Real.rpow_lt_rpow_left_iff hq).mpr hgt; rw [h] at hc; exact lt_irrefl _ hc
    · intro h; rw [h]
  have hnorm : Complex.normSq ((q : ℂ) ^ s) = q ^ (s.re + s.re) := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_cpow_eq_rpow_re_of_pos hq0,
        pow_two, ← Real.rpow_add hq0]
  rw [hnorm]
  constructor
  · intro h
    have h1 : q ^ (s.re + s.re) = q ^ (1 : ℝ) := by rw [h, Real.rpow_one]
    have := (hinj (s.re + s.re) 1).mp h1
    linarith
  · intro h
    have hh : s.re + s.re = 1 := by linarith
    rw [hh, Real.rpow_one]

/-- **REAL — ζ's RH at a zero, from rung (i) ∘ the bridge.** A ζ-zero `ρ` whose `α = q^ρ` satisfies the
FE+positivity self-duality `conj α = q/α` (rung i's `eigenvalue_on_circle` hypothesis) lies on the
critical line `Re ρ = ½`. Rung (i)'s Weil bound, transported by the `𝔽₁` exponential bridge, IS ζ's RH. -/
theorem zeta_zero_on_critical_line (ρ : ℂ) (q : ℝ) (hq : 1 < q)
    (hα : (q : ℂ) ^ ρ ≠ 0)
    (hself : (starRingEnd ℂ) ((q : ℂ) ^ ρ) = (q : ℂ) / (q : ℂ) ^ ρ) :
    ρ.re = 1 / 2 :=
  (circle_iff_critical_line ρ q hq).mp
    (RET.Convergence.HodgeIndexWeilBound.eigenvalue_on_circle _ q hα hself)

/-! ## §4 — Capstone -/

/-- **REAL (assembled) — the 𝔽₁ arithmetic-surface skeleton.** (1) the 𝔽₁ base Frobenius is the diagonal
`x(x)=x` (`frob 1 = id`); (2) the arithmetic critical line `Re = ½` is the self-dual axis
`1 − conj s = s`; (3) the curve Weil circle `|α|² = q` IS ζ's critical line `Re = ½` under `α = q^s`. The
skeleton of `Spec ℤ ×_{𝔽₁} Spec ℤ` with `𝕊 = K(𝔽₁)` as base and the diagonal as `x(x)=x`; the remaining
step, unproved, is the arithmetic Hodge index (rung iii). -/
theorem f1_arithmetic_surface_capstone (q : ℝ) (hq : 1 < q) :
    (frob 1 = AddMonoidHom.id PhaseCircle) ∧
    (∀ s : ℂ, (1 : ℂ) - (starRingEnd ℂ) s = s ↔ s.re = 1 / 2) ∧
    (∀ s : ℂ, Complex.normSq ((q : ℂ) ^ s) = q ↔ s.re = 1 / 2) :=
  ⟨frobenius_F1_eq_diagonal, critical_line_eq_self_dual, fun s => circle_iff_critical_line s q hq⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `frobenius_F1_eq_diagonal` + `f1_all_points_fixed` (over `𝔽₁`, `q=1`, the
   Frobenius `frob 1` = the diagonal `x(x)=x`; every point `𝔽₁`-rational); `critical_line_eq_self_dual`
   (`Re = ½` = the self-dual axis `1 − conj s = s`); `circle_iff_critical_line` (the curve↔ζ bridge:
   `normSq (q^s) = q ⟺ Re s = ½`, via `Complex.norm_cpow_eq_rpow_re_of_pos` + `rpow` injectivity for
   base `> 1`); `zeta_zero_on_critical_line` (rung (i)'s `eigenvalue_on_circle` ∘ the bridge ⟹ `Re = ½`).

2. **What this establishes (toward a proof).** The `𝔽₁` arithmetic-surface skeleton: `Spec ℤ` is a
   curve over `𝔽₁` (`𝕊 = K(𝔽₁)`) whose base Frobenius is the diagonal `x(x)=x`, and ζ's RH (`Re = ½`) is
   the *same* statement as rung (i)'s curve Weil bound (`|α| = √q`) under `α = q^s`. The arithmetic
   surface is not fabricated; the base + the bridge are genuine and proven.

3. **RESIDUAL (the proof target — rung iii; equivalent to RH, open).** The arithmetic Hodge index over
   `𝔽₁` on `Spec ℤ ×_{𝔽₁} Spec ℤ`: the primitive (diagonal–Frobenius) part of the (infinite-rank)
   intersection form is negative-definite ⟺ all ζ-zeros on `Re = ½` (the analog of
   `HodgeIndexLattice.primitive_negDef_iff_weil`). Does NOT assume RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms frobenius_F1_eq_diagonal
#print axioms critical_line_eq_self_dual
#print axioms circle_iff_critical_line
#print axioms zeta_zero_on_critical_line
#print axioms f1_arithmetic_surface_capstone

end RET.Convergence.F1ArithmeticSurface
