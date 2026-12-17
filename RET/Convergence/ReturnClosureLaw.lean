/-
Copyright (c) 2026 RET program. GPL-3.0.

# ReturnClosureLaw — the 7→1 return as the global self-closure `x(x)=x` (idempotent form).

The native capture of the 7→1 return: it is an **idempotent self-closure** `P` — `P ∘ P = P`, the
operator-level `x(x)=x` (applying the self-relation twice equals applying it once). Idempotence has one
defining consequence, and it is exactly the return-closure intuition made precise:

> **what RETURNS (`range P`) is exactly what is CLOSED/fixed (`P x = x`).**

The return projects onto its own fixed locus; the returned content and the closed content coincide by
`x(x)=x` alone (`mem_range_iff_fixed`, `closedLocus_eq_range`). The phase/FE closure is the reflection
involution `σ` (`ρ ↦ 1−ρ`); the 7→1 return is its idempotent symmetrization `P = (1+σ)/2` whose closed
locus is the critical line. The **return-closure law** is then: the generated content lands in
`range P = closedLocus P` — it returns *on the line*.

## What is built here (0-sorry) vs. the open law

REAL (0-sorry): the native global-`x(x)=x` structure — `mem_range_iff_fixed` (returned = closed for any
idempotent), `closedLocus_eq_range`, and `ReturnsClosed` (the law stated precisely as
`gen ⊆ closedLocus P`). RESIDUAL (open, RH-grade): that the *generated ζ-content* actually satisfies
`ReturnsClosed` — i.e. lies in the closed/critical-line locus — is **R5 (Weil positivity)**, which
discharges **R4** and yields RH. This module captures the law natively; it does NOT discharge it, and
does NOT smuggle it. The discharge is the arithmetic landing, left open and honestly marked.
-/

import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ReturnClosureLaw

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-! ## §1 — The global `x(x)=x`: what returns IS what is closed -/

/-- **REAL — the defining structure of the idempotent return.** For an idempotent return `P`
(`P ∘ₗ P = P`, the operator-level `x(x)=x`), the returned content (`range P`) equals the self-closed
content (`P x = x`). What comes back is what self-closes. -/
theorem mem_range_iff_fixed {P : E →ₗ[𝕜] E} (hP : P ∘ₗ P = P) (x : E) :
    x ∈ LinearMap.range P ↔ P x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    simpa using LinearMap.congr_fun hP y
  · intro hx
    exact ⟨x, hx⟩

/-- The closed/returned locus of an idempotent self-closure `P`: its fixed points. -/
def closedLocus (P : E →ₗ[𝕜] E) : Set E := {x | P x = x}

/-- **REAL — returned = closed, as sets.** The image of the idempotent return is exactly its closed
locus. The global `x(x)=x` identifies "what comes back" with "what is self-closed". -/
theorem closedLocus_eq_range {P : E →ₗ[𝕜] E} (hP : P ∘ₗ P = P) :
    closedLocus P = ↑(LinearMap.range P) := by
  ext x
  rw [closedLocus, Set.mem_setOf_eq, SetLike.mem_coe, mem_range_iff_fixed hP]

/-! ## §2 — The return-closure law (the open premise, captured precisely) -/

/-- **THE RETURN-CLOSURE LAW (open, = R5 / Weil positivity / RH).** The generated content `gen` returns
closed: every generated element lies in the self-closed locus of the idempotent return `P`. By
`closedLocus_eq_range`, equivalently `gen ⊆ range P`. For the spectral instantiation (`P` = the FE
symmetrization, `closedLocus P` = the critical line, `gen` = the ζ-zeros), this is exactly "every zero
returns on the line" = RH. It is captured here, NOT discharged. -/
def ReturnsClosed (P : E →ₗ[𝕜] E) (gen : Set E) : Prop := gen ⊆ closedLocus P

/-- **REAL — the law in image form.** `ReturnsClosed` is equivalent to "all generated content lies in the
image of the return" — generation factors through the closure. -/
theorem returnsClosed_iff_subset_range {P : E →ₗ[𝕜] E} (hP : P ∘ₗ P = P) (gen : Set E) :
    ReturnsClosed P gen ↔ gen ⊆ ↑(LinearMap.range P) := by
  rw [ReturnsClosed, closedLocus_eq_range hP]

/-- **REAL — a returned element is fixed by the return.** Immediate, but it is the content of the law:
once generated content has returned closed, the closure acts on it as the identity (`x(x)=x` at the
element level). -/
theorem fixed_of_returnsClosed {P : E →ₗ[𝕜] E} {gen : Set E} (h : ReturnsClosed P gen)
    {x : E} (hx : x ∈ gen) : P x = x :=
  h hx

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `mem_range_iff_fixed` (for any idempotent return `P`, `range P` = its fixed
   locus — what returns is what self-closes, the global `x(x)=x`); `closedLocus_eq_range` (returned =
   closed, as sets); `returnsClosed_iff_subset_range`, `fixed_of_returnsClosed` (the law in image/element
   form).

2. **What this captures.** The 7→1 return is an idempotent self-closure `P` (`P∘P=P`, operator-level
   `x(x)=x`). Its sole structural consequence — returned content = closed content — is the native
   meaning of "generated content returns through the phase closure". The phase/FE involution `σ` gives the
   return `P=(1+σ)/2` whose closed locus is the critical line.

3. **The ζ-shadow law (equivalent to RH, open; the weld theorem `selfRelation_on_weld` is ζ-free).** `ReturnsClosed P gen` — that the generated ζ-content lands in the closed
   locus — is Weil positivity (R5), discharging R4 and yielding RH. It is stated precisely here and is
   the single open premise; it is NOT proved and NOT smuggled. The discharge is the arithmetic landing.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms mem_range_iff_fixed
#print axioms closedLocus_eq_range
#print axioms returnsClosed_iff_subset_range

end RET.Convergence.ReturnClosureLaw
