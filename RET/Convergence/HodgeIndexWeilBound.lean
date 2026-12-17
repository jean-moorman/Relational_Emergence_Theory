/-
Copyright (c) 2026 RET program. GPL-3.0.

# HodgeIndexWeilBound — the Weil bound from Hodge-index positivity (the prototype of the positivity route to RH)

**RH-for-curves is PROVEN, and its proof is a positivity: the Hodge index theorem on `C × C`. This
module ships that proof's prototype natively — diagonal `Δ = x(x)=x` (`frob 1`), Frobenius `Γ = frob` —
deriving the Weil bound from the Hodge-index positivity, with NO RH-equivalent premise.**

This is the first concrete rung toward proving RH by positivity. RH over ℤ remains open. The frame: RH-via-positivity
has a fully proven instance — Weil's RH for curves over finite fields — whose engine is the Hodge index
theorem (the intersection form on a surface is Lorentzian; negative-definite on the primitive part).
The Weil eigenvalue bound `|α| = √q` falls out of the reverse Cauchy–Schwarz forced by that signature.
RET already holds the skeleton: the diagonal `Δ = {(x,x)} = x(x)=x` is `frob 1` (the identity
correspondence, `diagonal_is_frob_one`); the Frobenius correspondence `Γ` is `frob p` (`z ↦ zᵖ`); their
intersection (fixed points) is the `x(x)=x` locus (`RHAdelicFrobeniusIndexing.frob_fixed_iff`), counted
by `frob_fixedCard`. The geometric self-relation positivity `‖z‖² ≥ 0` is the shadow of the diagonal's
negative self-intersection.

## The intersection data on `C × C` (genus `g`, Frobenius degree `q`)

Standard numbers, with the fibers `F₁, F₂` (hyperbolic plane, the positive directions) and the
*primitive* parts `Δ', Γ'` (orthogonal to the fibers, where Hodge index makes the form negative):

  * `Δ'² = -2g`     — the diagonal `Δ = x(x)=x` (`frob 1`);
  * `Γ'² = -2g·q`   — the Frobenius graph `Γ = frob` (`z ↦ zᵖ`, degree `q`);
  * `Δ'·Γ' = -tr`,  `tr = q + 1 - N`,  `N = Γ·Δ = #Fix(Frob)` (= `frob_fixedCard` for the `𝔾ₘ` instance).

The **Hodge index theorem** says the form is negative semidefinite on the primitive span `⟨Δ', Γ'⟩`;
equivalently `-B` is positive semidefinite there, i.e.

  `∀ t, 0 ≤ 2g·t² + 2·tr·t + 2g·q`   (` = -B(t·Δ' + Γ', t·Δ' + Γ')`).

This is the **geometric positivity = Weil positivity** — a *proven classical theorem* for curves
(Castelnuovo–Severi / Hodge index), NOT an RH-equivalent black box. From it the Weil bound follows by
reverse Cauchy–Schwarz (`cauchy_schwarz_pos`).

## What this is, honestly

`weil_trace_bound` derives `tr² ≤ 4g²q` (the Weil bound, squared form `|N−(q+1)| ≤ 2g√q`) from the
Hodge-index positivity. `eigenvalue_on_circle` / `fe_and_positivity_force_circle` give the eigenvalue
form `|α|² = q` from the two ℤ/2-reflections: the **functional equation** `α ↦ q/α` (multiplicative
`s ↦ 1−s`) and the **positivity** `α ↦ conj α` (Hodge/Rosati) — exactly the self-dual-axis structure of
the additive RH (`Re = ½`), here on the multiplicative critical line `|α| = √q`.

The route this opens: the Hodge-index positivity is *taken as hypothesis* here only because the
full Hodge index theorem is Mathlib-absent (a tooling gap, NOT a logical one — it is a proven theorem,
independent of RH). For ℤ the analog is the *arithmetic* Hodge index over `𝔽₁` on
`Spec ℤ ×_{𝔽₁} Spec ℤ`, where RET's `𝕊 = K(𝔽₁)` is the lever: it implies RH-for-ℤ; it is not proved. The
function-field capstone here needs no RH input (its premise is the Hodge index, a theorem for curves).

## REAL vs RESIDUAL

REAL (0-sorry): `cauchy_schwarz_pos` (the Hodge-index reverse-CS), `weil_trace_bound` (Hodge positivity
⟹ Weil bound), `eigenvalue_on_circle` + `fe_and_positivity_force_circle` (FE + positivity ⟹ `|α|²=q`),
`diagonal_is_frob_one` (`Δ = frob 1`). RESIDUAL: the Hodge index theorem itself (classical, proven for
curves, Mathlib-absent) — and its arithmetic/`𝔽₁` analog for `ℤ` (the target for RH-over-ℤ, unproved). Does NOT assume RH.

**Status (2026-12):** RH over ℤ is open. `selfRelation_on_weld` concerns fixed points of `gccCollapse` and does not
mention ζ, and the step from ζ's zeros to the weld is equivalent to RH (`RETContentBridges`) and unproved.
-/

import RET.Convergence.RHAdelicFrobeniusIndexing
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.HodgeIndexWeilBound

open RET.Convergence.RotationFlowEigenvalue RET.Convergence.RHAdelicFrobeniusIndexing

/-! ## §1 — The Hodge-index core: reverse Cauchy–Schwarz -/

/-- **REAL — the Hodge-index inequality (reverse Cauchy–Schwarz).** If `A > 0` and the quadratic
`A·t² − 2b·t + C` is `≥ 0` for all `t` (the form is positive semidefinite — the Hodge-index positivity
on the primitive part, with sign flipped), then `b² ≤ A·C`. This is the linear-algebra heart of the
function-field RH proof: a Lorentzian form is negative-definite on the primitive part, so off-diagonal
pairings are dominated by the diagonal. -/
theorem cauchy_schwarz_pos (A b C : ℝ) (hA : 0 < A)
    (h : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * b * t + C) : b ^ 2 ≤ A * C := by
  have hne : A ≠ 0 := ne_of_gt hA
  have key : 0 ≤ A * (A * (b / A) ^ 2 - 2 * b * (b / A) + C) :=
    mul_nonneg (le_of_lt hA) (h (b / A))
  have eq1 : A * (A * (b / A) ^ 2 - 2 * b * (b / A) + C) = A * C - b ^ 2 := by
    field_simp; ring
  rw [eq1] at key
  linarith

/-! ## §2 — The Weil bound from Hodge-index positivity -/

/-- The Weil trace `tr = q + 1 − N` (`N = Γ·Δ = #Fix(Frob)`). The Weil bound is `tr² ≤ 4g²q`. -/
def weilTrace (q N : ℝ) : ℝ := q + 1 - N

/-- **REAL — the Weil bound from Hodge-index positivity.** Given the Hodge-index positivity on the
primitive span `⟨Δ', Γ'⟩` (`∀ t, 0 ≤ 2g·t² + 2·tr·t + 2g·q`, with `Δ'² = -2g` the diagonal `x(x)=x`,
`Γ'² = -2gq` the Frobenius `frob`, `Δ'·Γ' = -tr`), the Weil bound holds: `tr² ≤ 4g²q`. The eigenvalue
form is `|N − (q+1)| ≤ 2g√q`. No RH-equivalent premise — the premise is the (classical, proven) Hodge
index theorem. -/
theorem weil_trace_bound (g q tr : ℝ) (hg : 0 < g)
    (hodge : ∀ t : ℝ, 0 ≤ 2 * g * t ^ 2 + 2 * tr * t + 2 * g * q) :
    tr ^ 2 ≤ 4 * g ^ 2 * q := by
  have hA : (0 : ℝ) < 2 * g := by linarith
  have hcs : (-tr) ^ 2 ≤ (2 * g) * (2 * g * q) :=
    cauchy_schwarz_pos (2 * g) (-tr) (2 * g * q) hA (by
      intro t; have ht := hodge t; nlinarith [ht])
  nlinarith [hcs]

/-! ## §3 — The eigenvalue circle: FE + positivity ⟹ `|α|² = q` -/

/-- **REAL — the Weil eigenvalue bound on the circle.** If the conjugate of a Frobenius eigenvalue `α`
equals `q/α` (the two ℤ/2-reflections coinciding — see `fe_and_positivity_force_circle`), then
`‖α‖² = q`: the eigenvalue lies on the circle `|α| = √q`, the multiplicative critical line. -/
theorem eigenvalue_on_circle (α : ℂ) (q : ℝ) (hα : α ≠ 0)
    (h : (starRingEnd ℂ) α = (q : ℂ) / α) : Complex.normSq α = q := by
  have h2 : (starRingEnd ℂ) α * α = (q : ℂ) := by
    rw [h]; exact div_mul_cancel₀ (q : ℂ) hα
  have h3 : ((Complex.normSq α : ℝ) : ℂ) = (q : ℂ) := by
    rw [← h2, mul_comm, Complex.mul_conj]
  exact_mod_cast h3

/-- **REAL — the two ℤ/2-reflections force the circle.** The Frobenius eigenvalue `α` has a partner `β`
that is, by the **functional equation**, `q/α` (multiplicative `s ↦ 1−s`), and, by **positivity**
(Hodge/Rosati), `conj α`. When both hold, `q/α = conj α`, hence `‖α‖² = q` — the eigenvalue is on the
self-dual axis `|α| = √q`. This is the multiplicative form of the additive RH self-dual axis (`Re = ½`),
with positivity the leg that closes the bound. -/
theorem fe_and_positivity_force_circle (α β : ℂ) (q : ℝ) (hα : α ≠ 0)
    (hFE : β = (q : ℂ) / α) (hpos : β = (starRingEnd ℂ) α) :
    Complex.normSq α = q :=
  eigenvalue_on_circle α q hα (hpos.symm.trans hFE)

/-! ## §4 — The RET wiring: diagonal `= x(x)=x = frob 1`, Frobenius `= frob` -/

/-- **REAL — the diagonal `Δ = x(x)=x` is `frob 1`.** The diagonal / identity correspondence (the
`x(x)=x` locus) is the Frobenius cover at degree 1: `frob 1 = id`. The Frobenius correspondence `Γ` is
`frob p` (degree `p`), and `Γ ∩ Δ` (fixed points, `frob_fixed_iff`) is the `x(x)=x` locus counted by
`frob_fixedCard`. So the surface `C × C` carries `Δ = frob 1` and `Γ = frob p` as RET-native objects. -/
theorem diagonal_is_frob_one (θ : PhaseCircle) : frob 1 θ = θ := by
  rw [frob_apply, one_smul]

/-! ## §5 — Capstone -/

/-- **REAL (assembled) — the Weil bound from Hodge-index positivity, with `Δ = x(x)=x = frob 1`.**
(1) Hodge-index positivity ⟹ the Weil bound `tr² ≤ 4g²q`; (2) the FE reflection `α↦q/α` plus the
positivity reflection `α↦conj α` ⟹ the eigenvalue circle `‖α‖² = q`; (3) the diagonal is `frob 1`. The
prototype of the positivity route (function-field RH, Weil's theorem), natively, with NO RH-equivalent premise (the only input is the
classical, proven Hodge index theorem). The analog for ℤ, the arithmetic Hodge index over `𝔽₁`,
implies RH-for-ℤ; it is not proved. -/
theorem hodge_index_weil_bound_capstone
    (g q tr : ℝ) (hg : 0 < g)
    (hodge : ∀ t : ℝ, 0 ≤ 2 * g * t ^ 2 + 2 * tr * t + 2 * g * q)
    (α β : ℂ) (hα : α ≠ 0) (hFE : β = (q : ℂ) / α) (hpos : β = (starRingEnd ℂ) α) :
    (tr ^ 2 ≤ 4 * g ^ 2 * q) ∧ (Complex.normSq α = q) ∧ (frob 1 = AddMonoidHom.id PhaseCircle) :=
  ⟨weil_trace_bound g q tr hg hodge,
   fe_and_positivity_force_circle α β q hα hFE hpos,
   by ext θ; simp [frob_apply]⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `cauchy_schwarz_pos` (the Hodge-index reverse Cauchy–Schwarz — the
   Lorentzian-signature linear-algebra core); `weil_trace_bound` (Hodge-index positivity ⟹ Weil bound
   `tr² ≤ 4g²q`, with the `C × C` intersection data `Δ'²=-2g` [diagonal `x(x)=x`], `Γ'²=-2gq`
   [Frobenius `frob`], `Δ'·Γ'=-tr`); `eigenvalue_on_circle` + `fe_and_positivity_force_circle` (the
   functional-equation reflection `α↦q/α` + the positivity reflection `α↦conj α` ⟹ `‖α‖²=q`, the
   multiplicative critical line); `diagonal_is_frob_one` (`Δ = x(x)=x = frob 1`); capstone.

2. **What this establishes (toward a proof).** RH-for-curves is proven, via the
   Hodge index theorem; this rung ships that proof's prototype with RET's native diagonal (`frob 1` =
   `x(x)=x`) and Frobenius (`frob`). The premise is the Hodge-index positivity — a *classical proven
   theorem* (Castelnuovo–Severi), NOT an RH-equivalent assumption. The geometric self-relation
   positivity is the shadow of the diagonal's negative self-intersection `Δ'² = -2g`.

3. **RESIDUAL (the proof target, unproved).** Proving the Hodge index theorem in Lean
   (Mathlib-absent; classical for curves) and, for RH-over-ℤ, its arithmetic analog over `𝔽₁` on
   `Spec ℤ ×_{𝔽₁} Spec ℤ` (RET lever: `𝕊 = K(𝔽₁)`); that analog implies RH-over-ℤ and is not proved. The
   function-field capstone needs no RH input (premise = Hodge index, a theorem for curves).

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms cauchy_schwarz_pos
#print axioms weil_trace_bound
#print axioms eigenvalue_on_circle
#print axioms fe_and_positivity_force_circle
#print axioms diagonal_is_frob_one
#print axioms hodge_index_weil_bound_capstone

end RET.Convergence.HodgeIndexWeilBound
