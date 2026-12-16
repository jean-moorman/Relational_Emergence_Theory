/-
Copyright (c) 2026 RET program. GPL-3.0.

# NoPrivilegedSelectionForcing — attempting the R5 discharge: does No-Privileged-Selection force σ = id?

The discharge target is `σ = id` (no anti-self-dual content), which on the ζ-spectrum is
`closedLocus = {Re = ½}` containing everything = RH. This module formalizes the *condition* precisely and
proves what it is equivalent to, then states the forcing question openly.

## The condition, and what it equals (0-sorry)

A direction with `σ x = −x` (the `−1` eigenspace) is where `x` and its dual point opposite ways — the
self-pairing is `Q(x) = −‖x‖² < 0`, i.e. `x(x) = −(x·x)`: an *anti*-self-relation, not `x(x)=x`. These are
the candidate "privileged selections" Principle XI targets. `noAntiSelfDual_iff_selfDual`: for an
involution `σ`, **"no nonzero anti-self-dual direction" ⟺ "σ = id"** — exactly self-duality / all content
on the critical line. So the No-Privileged-Selection *condition* is precisely the discharge target.

## The forcing question (open — NOT pre-judged either way)

Does Principle XI / the emergence principle `x(x)=x` *establish* the condition for the ζ-spectrum — i.e.
force "no anti-self-dual content"? Reading it forward: `x(x)=x` says genuine existence is a *positive*
self-relation; an anti-self-dual direction (`x(x) = −x·x`) is an anti-self-relation, which `x(x)=x` would
exclude from genuine existence. The ζ-shadow content is whether the ζ-spectrum's self-relation is governed by  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]
`x(x)=x` *totally* (so its content has no anti-component), i.e. whether the FE self-pairing `Q` IS the
genuine non-negative self-pairing of the emergent content. This is R5; it is equivalent to Weil
positivity; whether RET's emergence forces it (rather than merely characterizing it) is genuinely open —
this module sets up the target exactly and does not assume the answer.
-/

import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.NoPrivilegedSelectionForcing

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The anti-self-dual directions of `σ`: the `−1` eigenspace, where `x` and its dual `σx` point
opposite ways. In `x(x)=x` terms, the *anti*-self-relation directions — the candidate "privileged
selections" Principle XI targets. -/
def antiSelfDual (σ : E →ₗ[ℝ] E) : Set E := {x | σ x = -x}

/-- **REAL — the No-Privileged-Selection condition = self-duality (`σ = id`).** For an involution `σ`,
"no nonzero anti-self-dual direction" is exactly "`σ = id`" (all content self-dual / on the critical
line). Forward: every `x` yields the anti-self-dual vector `x − σx`; killing all of them forces `σx = x`.
Backward: `σ = id` with `σx = −x` gives `x = −x`, hence `x = 0`. So the condition Principle XI would need
is *precisely* the discharge target. -/
theorem noAntiSelfDual_iff_selfDual (σ : E →ₗ[ℝ] E) (hinv : ∀ x, σ (σ x) = x) :
    (∀ x ∈ antiSelfDual σ, x = 0) ↔ (∀ x, σ x = x) := by
  constructor
  · intro h x
    have hmem : (x - σ x) ∈ antiSelfDual σ := by
      show σ (x - σ x) = -(x - σ x)
      rw [map_sub, hinv x]; abel
    have hz := h _ hmem
    rw [sub_eq_zero] at hz
    exact hz.symm
  · intro h x hx
    have hx' : σ x = -x := hx
    have hxx : x = -x := (h x).symm.trans hx'
    have hadd : x + x = 0 := by
      have := hxx; rwa [eq_neg_iff_add_eq_zero] at this
    have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; exact hadd
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `noAntiSelfDual_iff_selfDual` — for an involution `σ`, "no nonzero
   anti-self-dual (privileged) direction" ⟺ "`σ = id`". The No-Privileged-Selection *condition* equals
   the discharge target exactly (`σ = id` = all on the critical line, wired in
   `ReturnProjectionCriticalLine`).

2. **The attempt's honest status — NOT pre-judged.** This sets up the discharge target precisely. Whether
   Principle XI / `x(x)=x` *establishes* the condition for the ζ-spectrum (forces no anti-self-dual
   content) is R5: it reads forward as "genuine `x(x)=x` existence has no anti-self-relation (`−1`)
   component", and is equivalent to Weil positivity. This module does NOT claim the forcing holds and does
   NOT claim it fails — it makes the target exact. The forcing itself is the open frontier.

3. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms noAntiSelfDual_iff_selfDual

end RET.Convergence.NoPrivilegedSelectionForcing
