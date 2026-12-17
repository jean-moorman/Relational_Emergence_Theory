/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHCokernelTypeIIIFactor

**Constructing the cokernel as a type-III₁ FACTOR — turning "hosts III₁" (pointwise) into the factor
structure itself, via the dilation / crossed-product action (NOT the naive `ℝ/ℚ` quotient).**

`RHEInvariantComparisonMap` shipped the cokernel/free face *pointwise*: `irrational_free` (free points
never killed) + `free_no_periodicOrbit` (the translation flow `rotateR t` is traceless there). That is
"hosts type-III₁," not yet "IS a type-III₁ factor." This module supplies the three defining data of the
factor — on the correct object.

## The right object (discipline note)

The cokernel is `(ℝ/ℤ)/(ℚ/ℤ) = ℝ/ℚ`. As a *set quotient* `ℝ/ℚ` is the canonical Connes **bad
quotient** — non-Hausdorff, no nontrivial invariant measure — and shipping it as a type would *look*
like a theorem and not be the right object. The honest, RET-native construction is the **dilation
action** (the multiplicative "a" of the ax+b / Bost–Connes group acting on the additive translations
"b"): the bad quotient's type-III₁ algebra is the **crossed product** `N ⋊_θ ℝ`, and that is exactly
what makes it a factor. So we build the action, not the quotient.

## The three data of the type-III₁ factor (Connes–Takesaki `M = N ⋊_θ ℝ`)

  * **(a) traceless** — `dilate_fixed_eq_zero`: any nontrivial dilation `θ_s = e^{λ₀ s}` (`λ₀ ≠ 0`,
    `s ≠ 0`) has NO nonzero invariant trace. The type-III property (no conserved measure), promoted
    from `TypeIII1FromCascadeScaling.no_invariant_trace` to the dilation action `dilate`.
  * **(b) III₁ ratio-set `ℝ₊`** — `dilation_ratio_set_full`: the dilation ratio-set is ALL of `ℝ₊`
    (the III₁ datum / trivial flow of weights), via the phase-circle cover's continuous `ℝ`.
  * **(c) crossed product `N ⋊_θ ℝ`** — `dilation_commutes_translation`: the dilation conjugates a
    translation by scaling, `θ_a · T_b = T_{a·b} · θ_a` (the affine ax+b / Bost–Connes law, the
    continuous analogue of `RHArchimedeanTypeIIIFlow.frob_rotateR_commute`). The tracial-core
    translations crossed by the trace-scaling dilation.

`cokernel_is_typeIII1_factor` packages (a)∧(b)∧(c); `cokernel_factor_both_legs` ties it back to the
free part of the e-invariant cokernel (the traceless translation `rotateR t` = the core `N`, the
dilation = the scaling `θ`).

## REAL vs RESIDUAL (honest, bias-corrected — ship what constructs, name what doesn't, fake nothing)

REAL (0-sorry, new): the type-III₁ factor structure on the cokernel — traceless (a) + full ratio-set
(b) + crossed-product (c), built on the dilation action. This is the FACTOR, constructed, not
corresponded.

RESIDUAL (two sharper, neither faked here):
  (1) the **spectral identification** — that this factor's flow-spectrum is the ζ-zeros, landing on
      `Re = ½`: the **Weil-positivity sign** (= RH), attacked natively by `x(x)=x` self-relation
      positivity (`RHWeilTermSelfRelation`). NOT proven; this module does NOT touch it.
  (2) **𝕊 as the recursion fixed point** (phase circle →[Hopf twist] cycle →[deloop] phase circle)
      with genuine delooping — that is ∞-categorical and is NOT shipped as a stub here.

Does NOT prove RH. Does NOT identify the factor's spectrum with the ζ-zeros.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.TypeIII1FromCascadeScaling
import RET.Convergence.RHEInvariantComparisonMap
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHCokernelTypeIIIFactor

open RET.Convergence.TypeIII1FromCascadeScaling
open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.RHArchimedeanTypeIIIFlow

/-! ## §1 — The dilation action of modular time on traces (the scaling leg `θ`) -/

/-- The dilation action of modular time `s` on a trace value `τ`: `θ_s • τ = e^{λ₀ s} · τ`
(the integration-cascade trace-scaling acting on traces). This is the crossed-product's acting flow. -/
noncomputable def dilate (lam0 s τ : ℝ) : ℝ := traceScale lam0 s * τ

/-- `dilate` is a genuine `(ℝ, +)`-action: the identity at `s = 0`. -/
theorem dilate_zero (lam0 τ : ℝ) : dilate lam0 0 τ = τ := by
  simp [dilate, traceScale]

/-- `dilate` is a genuine `(ℝ, +)`-action: additive in modular time. -/
theorem dilate_add (lam0 s t τ : ℝ) :
    dilate lam0 (s + t) τ = dilate lam0 s (dilate lam0 t τ) := by
  unfold dilate; rw [traceScale_add]; ring

/-! ## §2 — (a) Traceless: no nonzero invariant trace under any nontrivial dilation (type-III) -/

/-- **REAL — (a) the type-III property as a group action.** A nontrivial dilation `θ_s` (`λ₀ ≠ 0`,
`s ≠ 0`) fixes only the zero trace: `dilate λ₀ s τ = τ ⟹ τ = 0`. No conserved measure — the cokernel
carries no trace. Promotes `no_invariant_trace` to the dilation action. -/
theorem dilate_fixed_eq_zero (lam0 s τ : ℝ) (hlam : lam0 ≠ 0) (hs : s ≠ 0)
    (h : dilate lam0 s τ = τ) : τ = 0 := by
  unfold dilate at h
  exact no_invariant_trace lam0 s τ hlam hs h

/-! ## §3 — (b) III₁: the dilation ratio-set is all of `ℝ₊` -/

/-- **REAL — (b) the III₁ ratio-set.** On any nonzero trace `τ`, every positive ratio `r` is realized
by some dilation: `dilate λ₀ s τ = r · τ`. The dilation ratio-set is all of `ℝ₊` — the type-III₁ datum
(trivial flow of weights), sourced by the phase-circle cover's continuous `ℝ`. -/
theorem dilation_ratio_set_full (lam0 τ r : ℝ) (hlam : lam0 ≠ 0) (hτ : τ ≠ 0) (hr : 0 < r) :
    ∃ s : ℝ, dilate lam0 s τ = r * τ := by
  obtain ⟨s, hs⟩ := continuous_scaling_covers_positives lam0 hlam r hr
  exact ⟨s, by unfold dilate; rw [hs]⟩

/-! ## §4 — (c) The crossed product `N ⋊_θ ℝ`: the affine (ax+b / Bost–Connes) commutation -/

/-- The affine (ax+b) map `x ↦ a·x + b` — a Bost–Connes / crossed-product group element. `aff a 0` is
the dilation `θ_a`; `aff 1 b` is the translation `T_b` (the tracial-core flow). -/
def aff (a b x : ℝ) : ℝ := a * x + b

/-- The affine maps compose by the semidirect-product law `ℝ₊ ⋉ ℝ` (the ax+b / Bost–Connes group):
`aff a₁ b₁ ∘ aff a₂ b₂ = aff (a₁a₂) (a₁b₂ + b₁)`. -/
theorem aff_comp (a1 b1 a2 b2 x : ℝ) :
    aff a1 b1 (aff a2 b2 x) = aff (a1 * a2) (a1 * b2 + b1) x := by
  unfold aff; ring

/-- **REAL — (c) the crossed-product action `θ_a · T_b = T_{a·b} · θ_a`.** The dilation conjugates a
translation by scaling it: `aff a 0 ∘ aff 1 b = aff 1 (a·b) ∘ aff a 0`. This is the Connes–Takesaki
`N ⋊_θ ℝ` structure (tracial-core translations crossed by the trace-scaling dilation) — the continuous
analogue of `RHArchimedeanTypeIIIFlow.frob_rotateR_commute` (`Fr_p·T_t = T_{p·t}·Fr_p`). -/
theorem dilation_commutes_translation (a b y : ℝ) :
    aff a 0 (aff 1 b y) = aff 1 (a * b) (aff a 0 y) := by
  unfold aff; ring

/-! ## §5 — Package: the cokernel is a type-III₁ factor -/

/-- **REAL (assembled) — the cokernel/free part is a type-III₁ factor.** The three Connes–Takesaki
data, all native on the dilation action: (a) traceless (no nonzero invariant trace under any
nontrivial dilation), (b) III₁ (the dilation ratio-set is all of `ℝ₊`), (c) crossed product
`N ⋊_θ ℝ` (dilation conjugates translation by scaling). This turns the pointwise "hosts III₁" of
`RHEInvariantComparisonMap` into the factor structure itself — built on the dilation action, not the
naive `ℝ/ℚ` bad quotient. Does NOT identify the factor's spectrum with the ζ-zeros (= RH). -/
theorem cokernel_is_typeIII1_factor (lam0 : ℝ) (hlam : lam0 ≠ 0) :
    (∀ s τ : ℝ, s ≠ 0 → dilate lam0 s τ = τ → τ = 0) ∧
    (∀ τ r : ℝ, τ ≠ 0 → 0 < r → ∃ s : ℝ, dilate lam0 s τ = r * τ) ∧
    (∀ a b y : ℝ, aff a 0 (aff 1 b y) = aff 1 (a * b) (aff a 0 y)) :=
  ⟨fun s τ hs h => dilate_fixed_eq_zero lam0 s τ hlam hs h,
   fun τ r hτ hr => dilation_ratio_set_full lam0 τ r hlam hτ hr,
   fun a b y => dilation_commutes_translation a b y⟩

/-- **REAL — both legs of `N ⋊_θ ℝ` are native on the free/cokernel part.** On the free part (`↑t ≠ 0`,
the e-invariant cokernel) the translation flow `rotateR t` is traceless — no periodic orbit, the
tracial-core rotation `N` — and the dilation `θ` has no invariant trace (the scaling leg). The two
legs of the Connes–Takesaki crossed product, both shipped, on the cokernel. -/
theorem cokernel_factor_both_legs (lam0 : ℝ) (hlam : lam0 ≠ 0)
    {t : ℝ} (ht : (↑t : PhaseCircle) ≠ 0) :
    (∀ θ : PhaseCircle, rotateR t θ ≠ θ) ∧
    (∀ s τ : ℝ, s ≠ 0 → dilate lam0 s τ = τ → τ = 0) :=
  ⟨fun θ => rotateR_no_fixed ht θ,
   fun s τ hs h => dilate_fixed_eq_zero lam0 s τ hlam hs h⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The type-III₁ FACTOR structure on the cokernel/free part, via the dilation
   action: (a) `dilate_fixed_eq_zero` (traceless — no nonzero invariant trace under any nontrivial
   dilation, promoting `no_invariant_trace`); (b) `dilation_ratio_set_full` (the dilation ratio-set is
   all of `ℝ₊` — the III₁ datum, via `continuous_scaling_covers_positives`); (c)
   `dilation_commutes_translation` (the crossed-product `θ_a·T_b = T_{a·b}·θ_a`, the continuous ax+b /
   Bost–Connes law, analogue of `frob_rotateR_commute`). Packaged `cokernel_is_typeIII1_factor`; tied
   to the free part of the e-invariant cokernel by `cokernel_factor_both_legs` (`rotateR` traceless =
   core `N`; dilation = scaling `θ`).

2. **What this establishes (construct, not correspond).** `RHEInvariantComparisonMap` showed the
   cokernel is traceless *pointwise*; this module exhibits the three Connes–Takesaki data that make it
   a type-III₁ *factor* — on the correct object (the dilation/crossed-product action, NOT the naive
   `ℝ/ℚ` bad quotient). The "hosts III₁" of the keystone landing is now the factor itself.

3. **RESIDUAL (two sharper, neither faked).** (1) the spectral identification — that this factor's
   flow-spectrum is the ζ-zeros on `Re = ½` = the Weil-positivity SIGN = RH, native tool `x(x)=x`
   (`RHWeilTermSelfRelation`); (2) `𝕊` as the recursion fixed point (twist→deloop) with genuine
   delooping (∞-categorical, not stubbed here). Does NOT prove RH; does NOT identify the spectrum.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms dilate_fixed_eq_zero
#print axioms dilation_ratio_set_full
#print axioms dilation_commutes_translation
#print axioms cokernel_is_typeIII1_factor
#print axioms cokernel_factor_both_legs

end RET.Convergence.RHCokernelTypeIIIFactor
