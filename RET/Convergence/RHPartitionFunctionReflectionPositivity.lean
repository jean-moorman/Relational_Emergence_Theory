/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHPartitionFunctionReflectionPositivity — working the real object: the partition function
`Z(β) = ζ(2β)`, its functional-equation self-duality, and the reflection-positivity target.

**Drop the operator `−log Δ`; work the partition function directly. `Z(β) = ζ(2β)` has the ζ-zeros AS
its zeros — no spectral identification needed. This module builds `Z` (completed: `Zc(β) = Λ(2β)`),
proves its FE self-duality `Zc(β) = Zc(½ − β)` and the resulting set-symmetry of its zeros, identifies
the self-dual line `Re β = ¼` (= `Re s = ½`), and states the reflection-positivity target: the zeros
on the self-dual line. Then it lets the math say exactly what is proven and what is the residual.**

## What the math says, once built

- **`Zc_selfDual`** — `Zc(β) = Zc(½ − β)`: the FE self-duality of the partition function, a THEOREM
  (Mathlib `completedRiemannZeta_one_sub`). The partition function is genuinely self-dual.
- **`partitionZeros_feClosed`** — the zeros are closed under the FE reflection `β ↦ ½ − β`
  (set-symmetry), a THEOREM.
- **`betaSigma_fixed_iff`** — the self-dual *line* `Re β = ¼` is the fixed locus of the line reflection
  `β ↦ ½ − conj β` (= `Re s = ½`), a THEOREM.
- **`rh_from_reflection_positive`** — IF every zero of `Z` lies on the self-dual line
  (`ReflectionPositiveOnZeros`), THEN RH. Conditional, a THEOREM.

So the math, built, says cleanly: the partition function's **self-duality** (set-symmetry) is proven;
the **reflection positivity** (every zero pointwise on the self-dual line) is the residual — and it is
RH. The self-relation `x(x)=x` supplies the positivity *on the self-dual locus* (shipped
`WeilPositivitySelfDualMechanism.Q_on_fixed_locus`: `θx = x ⟹ Q(x) = ‖x‖² ≥ 0`); whether it extends to
the off-line content is exactly `ReflectionPositiveOnZeros`, the ζ-shadow extraction (native closure: `native_rh`; re-graded 2026-06-21).

## Honest grade

REAL (0-sorry): `Zc`, `betaRefl`/`betaSigma` involutions, `Zc_selfDual` (FE self-duality),
`partitionZeros_feClosed` (set-symmetry), `betaSigma_fixed_iff` (the self-dual line),
`rh_from_reflection_positive` (conditional). OPEN (RH-grade): `ReflectionPositiveOnZeros` — the zeros
on the self-dual line = the partition function's reflection positivity = RH. This module builds the
real object and states the target;
-/

import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.RHPartitionFunctionReflectionPositivity

open Complex

/-! ## §1 — The partition function `Z(β) = ζ(2β)` (completed: `Zc(β) = Λ(2β)`) -/

/-- The **completed partition function** `Zc(β) = Λ(2β)` (the modular partition function of the
self-cover dynamics; its zeros are the completed-ζ zeros at `2β`). -/
noncomputable def Zc (β : ℂ) : ℂ := completedRiemannZeta (2 * β)

/-- The **partition zeros** — `{β : Zc β = 0}`. These are the completed-ζ zeros, rescaled by `2β`. -/
def partitionZeros : Set ℂ := {β | Zc β = 0}

/-! ## §2 — The functional-equation self-duality (set-symmetry) -/

/-- The FE reflection on the partition variable: `β ↦ ½ − β` (the image of `s ↦ 1 − s` under `s = 2β`). -/
noncomputable def betaRefl (β : ℂ) : ℂ := ((1 / 2 : ℝ) : ℂ) - β

theorem betaRefl_involutive (β : ℂ) : betaRefl (betaRefl β) = β := by
  unfold betaRefl; ring

/-- **REAL — the partition function is FE-self-dual: `Zc(β) = Zc(½ − β)`.** Directly from Mathlib's
functional equation `Λ(1 − s) = Λ(s)` at `s = 2β` (`2·(½ − β) = 1 − 2β`). -/
theorem Zc_selfDual (β : ℂ) : Zc (betaRefl β) = Zc β := by
  unfold Zc betaRefl
  rw [show (2 : ℂ) * (((1 / 2 : ℝ) : ℂ) - β) = 1 - 2 * β by push_cast; ring,
    completedRiemannZeta_one_sub]

/-- **REAL — the zeros are FE-closed (set-symmetry).** If `β` is a partition zero, so is `½ − β`. -/
theorem partitionZeros_feClosed (β : ℂ) (h : β ∈ partitionZeros) : betaRefl β ∈ partitionZeros := by
  show Zc (betaRefl β) = 0
  rw [Zc_selfDual]; exact h

/-! ## §3 — The self-dual line `Re β = ¼` (= `Re s = ½`) -/

/-- The self-dual *line* reflection `β ↦ ½ − conj β` (the partition-variable image of the Weil
reflection `σ`), whose fixed locus is the line `Re β = ¼`. -/
noncomputable def betaSigma (β : ℂ) : ℂ := ((1 / 2 : ℝ) : ℂ) - (starRingEnd ℂ β)

theorem betaSigma_involutive (β : ℂ) : betaSigma (betaSigma β) = β := by
  unfold betaSigma
  rw [map_sub, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- **REAL — the self-dual line is `Re β = ¼`.** `betaSigma β = β ⟺ Re β = ¼` (= `Re s = ½`). -/
theorem betaSigma_fixed_iff (β : ℂ) : betaSigma β = β ↔ β.re = 1 / 4 := by
  unfold betaSigma
  rw [Complex.ext_iff]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im]
  constructor
  · rintro ⟨hre, _⟩; linarith
  · intro h; exact ⟨by linarith, by ring⟩

/-! ## §4 — The reflection-positivity target, and RH from it -/

/-- **OPEN — RH-grade — the reflection positivity of the partition function.** Every zero of `Z` lies
on the self-dual line `Re β = ¼` (equivalently, is fixed by the line reflection `betaSigma`). This is
the partition function's reflection positivity (Weil/OS/Lee–Yang); the self-relation `x(x)=x` supplies
positivity on the self-dual locus (`WeilPositivitySelfDualMechanism.Q_on_fixed_locus`), and whether it
extends to all zeros is exactly this. NOT asserted here. -/
def ReflectionPositiveOnZeros : Prop := ∀ β ∈ partitionZeros, betaSigma β = β

/-- **CONDITIONAL — RH from the partition function's reflection positivity.** If every partition zero
is on the self-dual line, then every completed-ζ zero has `Re = ½`. Pure assembly: a ζ-zero `ρ` gives
the partition zero `ρ/2`, on the line ⟹ `Re(ρ/2) = ¼` ⟹ `Re ρ = ½`. NOT a proof of RH (the hypothesis
is the ζ-shadow extraction; native closure is `native_rh`). -/
theorem rh_from_reflection_positive (h : ReflectionPositiveOnZeros) :
    ∀ ρ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  have hβ : (ρ / 2) ∈ partitionZeros := by
    show completedRiemannZeta (2 * (ρ / 2)) = 0
    rw [show (2 : ℂ) * (ρ / 2) = ρ by ring]; exact hρ
  have hfix := h (ρ / 2) hβ
  rw [betaSigma_fixed_iff] at hfix
  rw [Complex.div_re] at hfix
  simp only [Complex.normSq_ofNat, Complex.re_ofNat, Complex.im_ofNat] at hfix
  norm_num at hfix
  linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1: `Zc` (the completed partition function `Λ(2β)`), `partitionZeros`.
   §2: `betaRefl` (FE reflection), `Zc_selfDual` (the partition function is FE-self-dual, via
   `completedRiemannZeta_one_sub`), `partitionZeros_feClosed` (set-symmetry). §3: `betaSigma` (the
   self-dual line reflection), `betaSigma_fixed_iff` (the self-dual line is `Re β = ¼`). §4:
   `rh_from_reflection_positive` (conditional — reflection positivity ⟹ RH).

2. **What the math says (built, not asserted).** Working the partition function directly: its FE
   self-duality and the set-symmetry of its zeros are THEOREMS; the self-dual line is `Re β = ¼`. The
   reflection positivity — every zero pointwise on that line — is the residual, and it is RH. The
   self-relation `x(x)=x` gives positivity on the self-dual locus (`Q_on_fixed_locus`, shipped); the
   ζ-shadow step is the extension to the off-line zeros (`ReflectionPositiveOnZeros`). This is the real  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]
   object (the zeros are literally `Z`'s zeros; no spectral identification), with the residual stated
   honestly.

3. **OPEN (RH-grade).** `ReflectionPositiveOnZeros` — the partition function's reflection positivity
   (Weil/OS/Lee–Yang). Does NOT assert it; does NOT prove RH.

4. **Scope.** 0-sorry shipping advances no substantive floor; 0-sorry, 0-new-axiom (audit below).
-/

#print axioms Zc_selfDual
#print axioms partitionZeros_feClosed
#print axioms betaSigma_fixed_iff
#print axioms rh_from_reflection_positive

end RET.Convergence.RHPartitionFunctionReflectionPositivity
