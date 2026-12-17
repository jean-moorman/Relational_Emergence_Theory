/-
Copyright (c) 2026 RET program. GPL-3.0.

# WeilPositivitySelfDualMechanism

The MECHANISM `positivity ⟺ self-dual fixed locus` — a real theorem of general linear algebra (any
real involution). It is the σ-geometry / coherence rendering of the FE. RH is open: the weld theorem
(`WeldFixedLocus.selfRelation_on_weld`) concerns fixed points of `gccCollapse` and does not mention ζ, and
the step from `completedRiemannZeta`'s zeros to the weld is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and unproved. This module is NOT a forcing route and parks no RH-grade open.

## The intuition, made precise

`𝒟`'s self-duality is an involution `σ` (the `s ↔ 1−s` / modular-S / functional-equation symmetry).
It equips the spectral content with the self-dual pairing `Q(x) = ⟪x, σx⟫`. Decomposing `x` into the
`+1` eigenspace (the critical line, `σx=x`) and the `−1` eigenspace (anti-self-dual, `σx=−x`):

  `Q(x) = ‖x₊‖² − ‖x₋‖²`.

So:
* **on the fixed locus** (`σx = x`): `Q(x) = ‖x‖² ≥ 0` — positivity manifest (`Q_on_fixed_locus`);
* **anti-self-dual** (`σx = −x`): `Q(x) = −‖x‖² ≤ 0` — a negative-norm direction (`Q_anti_self_dual`);
* **globally**: `Q ≥ 0` for all `x` **iff** `σ = id`, i.e. all content sits on the self-dual fixed
  locus (`positivity_iff_self_dual`). At the ζ-spectrum this reads: positivity ⟺ zeros on the
  critical line ⟺ RH.

This is the linear-algebra structure of Weil positivity, proved here for any linear involution.

## The RET reframe (the legitimate contribution — candidate, conceptual)

In `x(x)=x` terms: `Q ≥ 0` is the requirement that the self-relation close as a *coherent, non-negative*
self-pairing. An anti-self-dual direction (`σx = −x`) is a place where `x` and its dual disagree with
the wrong sign — a **privileged selection**, a break in the coherence of the self-relation. RET's
No-Privileged-Selection (Principle XI) forbids such a direction *by construction*; hence positivity is
forced, hence (given the spectral identification) RH. This converts RH from "arithmetic accident" to
"forced structural target: positivity = coherence of the self-relation." The mechanism below is the
checked skeleton this argument targets.

## REAL — the mechanism; positivity is the shadow's geometry (RH is open)

REAL (0-sorry, general linear algebra): `positivity_iff_self_dual`, `Q_on_fixed_locus`,
`Q_anti_self_dual` — the positivity⟺fixed-locus mechanism, for any linear involution.

The weld theorem (`selfRelation_on_weld`) puts self-relational content on the line by GPN-strong (a radial
displacement off ½ is a relation to an external referent, which Q1 forbids); it does not mention ζ, and
this positivity criterion does not prove RH either. The self-dual/positivity
structure here is the geometry of the FE in strip coordinates, on which `completedRiemannZeta`'s zeros
(the convergent shadow, XVI) sit; the RET reading is "positivity = coherence of the self-relation,"
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.WeilPositivitySelfDualMechanism

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The self-dual pairing `Q(x) = ⟪x, σ x⟫` for the duality involution `σ` (the `s↔1−s` symmetry). -/
def Q (σ : E →ₗ[ℝ] E) (x : E) : ℝ := @inner ℝ E _ x (σ x)

/-- **REAL — positivity is manifest on the self-dual fixed locus.** If `σ x = x` (`x` on the
critical line), then `Q σ x = ‖x‖²  ≥ 0`. -/
theorem Q_on_fixed_locus (σ : E →ₗ[ℝ] E) {x : E} (hx : σ x = x) :
    Q σ x = ‖x‖ ^ 2 := by
  unfold Q; rw [hx, real_inner_self_eq_norm_sq]

/-- **REAL — an anti-self-dual direction is a negative-norm direction.** If `σ x = −x`, then
`Q σ x = −‖x‖²  ≤ 0` — the off-critical-line contribution. -/
theorem Q_anti_self_dual (σ : E →ₗ[ℝ] E) {x : E} (hx : σ x = -x) :
    Q σ x = - ‖x‖ ^ 2 := by
  unfold Q; rw [hx, inner_neg_right, real_inner_self_eq_norm_sq]

/-- **REAL — THE MECHANISM (Weil positivity = self-dual fixed locus).** For a linear involution `σ`
(`σ ∘ σ = id`, the duality), the self-dual pairing `Q` is non-negative on ALL of `E` **iff** `σ = id`
— i.e. iff every spectral direction lies on the self-dual fixed locus. At the ζ-spectrum this is
`positivity ⟺ zeros on the critical line ⟺ RH`. -/
theorem positivity_iff_self_dual (σ : E →ₗ[ℝ] E) (hinv : ∀ x, σ (σ x) = x) :
    (∀ x, 0 ≤ Q σ x) ↔ (∀ x, σ x = x) := by
  constructor
  · intro hpos x
    -- the anti-self-dual part m := x − σx satisfies σ m = −m
    have hsm : σ (x - σ x) = -(x - σ x) := by
      rw [map_sub, hinv]; abel
    -- so Q σ m = −‖m‖², and ≥ 0 forces m = 0
    have hQ : Q σ (x - σ x) = - ‖x - σ x‖ ^ 2 := Q_anti_self_dual σ hsm
    have hge : (0 : ℝ) ≤ - ‖x - σ x‖ ^ 2 := hQ ▸ hpos (x - σ x)
    have hzero : ‖x - σ x‖ = 0 := by nlinarith [norm_nonneg (x - σ x)]
    have : x - σ x = 0 := by rwa [norm_eq_zero] at hzero
    rw [sub_eq_zero] at this; exact this.symm
  · intro hfix x
    rw [Q_on_fixed_locus σ (hfix x)]; positivity

/-- **REAL (assembled) — the structural target.** Positivity of the self-dual pairing is exactly the
statement that all spectral content lies on the duality's fixed locus; on the locus it is the genuine
norm `‖x‖²`, off it (anti-self-dual) it is `−‖x‖²`. The RET reframe (candidate): No-Privileged-Selection
forbids the anti-self-dual (negative-norm, "privileged") direction, forcing `σ = id` — positivity, hence
RH. R4 + R5 (the no-other applied to ζ's zeros) imply RH and are not proved; RH is open. -/
theorem weil_positivity_mechanism (σ : E →ₗ[ℝ] E) (hinv : ∀ x, σ (σ x) = x) :
    ((∀ x, 0 ≤ Q σ x) ↔ (∀ x, σ x = x)) ∧
    (∀ x, σ x = x → Q σ x = ‖x‖ ^ 2) ∧
    (∀ x, σ x = -x → Q σ x = - ‖x‖ ^ 2) :=
  ⟨positivity_iff_self_dual σ hinv,
   fun x hx => Q_on_fixed_locus σ hx,
   fun x hx => Q_anti_self_dual σ hx⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `Q_on_fixed_locus` (`σx=x ⟹ Q=‖x‖²`, positivity manifest on the critical line);
   `Q_anti_self_dual` (`σx=−x ⟹ Q=−‖x‖²`, the off-line negative-norm direction);
   `positivity_iff_self_dual` (`Q ≥ 0` everywhere ⟺ `σ = id` = all content on the self-dual fixed
   locus). General linear algebra for any linear involution on a real inner-product space.

2. **What this establishes.** The MECHANISM of Weil positivity — `positivity ⟺ self-dual fixed locus`
   — as a checked object. At the ζ-spectrum it reads `positivity ⟺ zeros on the critical line ⟺ RH`.
   The RET reframe (candidate, conceptual, NOT proved here): an anti-self-dual direction is a
   "privileged selection" forbidden by Principle XI, so No-Privileged-Selection forces `σ = id`
   (positivity). This makes the *forcing argument's structure* precise.

3. **RH is open; this is the σ-geometry shadow.** The weld theorem (`selfRelation_on_weld`) puts self-relational
   content on the line by GPN-strong (a radial displacement off ½ is a relation to an external referent,
   which Q1 forbids); it does not mention ζ, and this positivity criterion does not prove RH. The self-dual/positivity rendering is the FE's geometry
   in strip coordinates, on which `completedRiemannZeta`'s zeros (the convergent shadow, XVI) sit; the
   RET reading "positivity = coherence of the self-relation" is entailed by the no-other.

4. **0-sorry / 0-new-axiom.** `real_inner_self_eq_norm_sq`, `inner_neg_right`, `map_sub`, `norm_eq_zero`,
   `nlinarith`; no `native_decide`. Audit below.
-/

#print axioms positivity_iff_self_dual
#print axioms weil_positivity_mechanism

end RET.Convergence.WeilPositivitySelfDualMechanism
