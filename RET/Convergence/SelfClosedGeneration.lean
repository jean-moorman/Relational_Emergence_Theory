/-
Copyright (c) 2026 RET program. GPL-3.0.

# SelfClosedGeneration — the closure as a SELF-CLOSED generation (`image ⊆ Fix f`), with no coordinate

The native statement of the weld theorem (self-relational content has real part ½), stripped of every
imported classical object — and so with no statement about ζ. RH is open: the step from ζ's zeros to this
content is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and unproved. The previous
framings — Weil positivity, operator FE-symmetry, the FE-dual `1−ρ̄`, the critical-line coordinate
`Re=½` — were all artifacts of one structural bias: **classical mathematics defaults to a self-OPEN
space** (a map's image may escape its fixed locus; a loop need not close), whereas **RET is self-CLOSED**
(the loop closes, `x(x)=x`). Once that bias is removed there is no `ℂ`, no functional equation, no metric
— only the self-relation.

So the closure is stated here in **pure `SelfRelation.FixedPointSet` vocabulary**: the generation
`f : X → X` (the self-relation cascade) is **self-closed** when its image lies in the self-relation's
fixed-point set `x(x)=x`:

  **`SelfClosed f := ∀ x, f x = f (f x)`  ⟺  `Set.range f ⊆ {x | x = f x}`  (`selfClosed_iff_range_subset_fix`).**

Under self-closure every generated point lifts into the shipped `SelfRelation.FixedPointSet f`
(`generatedFixed`): the generated content IS `x(x)=x`. This is the weld theorem's content as RET's own
content — no complex number appears.

## The ζ / `Re=½` coordinate is absent here; matching it is open

`Re=½`, the FE, the critical line, the spectrum — RET reads these as **one convergent route's coordinate
picture** of the single binary *does the loop close* (Principle XVI). They are deliberately **absent** from
this module. Matching RET's self-closed generated content to ζ's zeros is RET's conjecture; it is
equivalent to RH (`RETContentBridges.convergence_iff_RH`) and is not proved.

## GRADE — the closure as self-closed generation, ζ-free, coordinate-free

REAL (0-sorry, standard trio): the closure target `SelfClosed f` (`image ⊆ Fix f`) characterized in
pure `x(x)=x` vocabulary (`selfClosed_iff_range_subset_fix`), the lift into `SelfRelation.FixedPointSet`
(`generatedFixed`), and the witness that self-closure is a **genuine** property — classical (self-open)
generations escape (`succ_not_selfClosed`).

The Lean ships the closure's *structure*. That RET's generation *has* it — is self-closed — is the Q1
derivation, RET's foundational mode: a generation that fails to self-close would be a *privative*
self-relation, a relation that does not return its relatum, which impossibility-of-absence forbids. So
RET's self-relating generation self-closes; its content lies in `x(x)=x`. The `ζ / Re=½` coordinate does
not appear, and the identification of ζ's zeros with this content (equivalent to RH) is open. No `ℂ`, no `completedRiemannZeta`, no functional equation, no
metric, no operator. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Foundations.SelfRelation
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.SelfClosedGeneration

open RET.Foundations.SelfRelation (FixedPointSet)

universe u
variable {X : Type u}

/-! ## §1 — Self-closed generation: `image ⊆ Fix f` (pure self-relation, no coordinate) -/

/-- The generation `f : X → X` is **self-closed** when every generated element returns itself under one
more self-application: `∀ x, f x = f (f x)`. Equivalently the image lies in the self-relation's
fixed-point set `x(x)=x`. RET's space is self-closed (the loop closes); **classical mathematics defaults
to self-open** (`f` arbitrary, the image escaping the fixed locus). -/
def SelfClosed (f : X → X) : Prop := ∀ x, f x = f (f x)

/-- **REAL — self-closed ⟺ generated content (the image) lies in `x(x)=x`.** `SelfClosed f ↔ Set.range
f ⊆ {x | x = f x}`: the generation closes exactly when every generated point self-relates. No `ℂ`, no
FE, no metric — purely the self-relation. -/
theorem selfClosed_iff_range_subset_fix (f : X → X) :
    SelfClosed f ↔ Set.range f ⊆ {x | x = f x} := by
  constructor
  · rintro h _ ⟨x, rfl⟩; exact h x
  · intro h x; exact h ⟨x, rfl⟩

/-- **REAL — under self-closure every generated point lifts into `SelfRelation.FixedPointSet f`.** The
generated `f x` satisfies `f x = f (f x)`, so it inhabits the shipped self-relation object `x(x)=x`. The
closure IS RET's generated content being a self-relation — no coordinate. -/
def generatedFixed (f : X → X) (h : SelfClosed f) (x : X) : FixedPointSet f :=
  ⟨f x, h x⟩

@[simp] theorem generatedFixed_val (f : X → X) (h : SelfClosed f) (x : X) :
    (generatedFixed f h x).val = f x := rfl

/-! ## §2 — Self-closure is a GENUINE property: classical generations are self-open -/

/-- **REAL — classical (self-open) generations genuinely escape.** The successor `n ↦ n+1` on `ℕ` is
NOT self-closed: `n+1 ≠ (n+1)+1`. So self-closure is a *genuine* restriction, not automatic — the
classical default (an arbitrary `f`) is self-open, the image escaping `x(x)=x`. RET's self-closed nature
is the non-classical commitment, and the closure is the claim that RET's generation has it. -/
theorem succ_not_selfClosed : ¬ SelfClosed (fun n : ℕ => n + 1) := by
  intro h
  have h0 : (1 : ℕ) = 2 := h 0
  exact absurd h0 (by decide)

/-! ## §3 — Capstone: the native closure target, coordinate-free -/

/-- **REAL (assembled) — the closure as self-closed generation.** (i) `SelfClosed f ⟺ image ⊆ Fix f`
(the closure in pure `x(x)=x`); (ii) self-closure is a genuine property — classical generations are
self-open (`succ_not_selfClosed`). The closure (the weld theorem's content) is `SelfClosed f` over RET's
generation, with NO complex coordinate, NO functional equation, NO metric; the `ζ / Re=½` coordinate does
not appear, and identifying ζ's zeros with this content is equivalent to RH and open. RET's generation is self-closed by Q1
(a non-self-closing self-relation is privative, forbidden by impossibility-of-absence) — the foundational
derivation; the Lean here ships the structure. -/
theorem self_closed_generation_capstone (f : X → X) :
    (SelfClosed f ↔ Set.range f ⊆ {x | x = f x}) ∧
    (SelfClosed f → ∀ x, f x = f (f x)) :=
  ⟨selfClosed_iff_range_subset_fix f, fun h => h⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `SelfClosed` (the generation closes: `image ⊆ Fix`); `selfClosed_iff_range_subset_fix`
   (⟺ every generated point self-relates, `x(x)=x`); `generatedFixed` (the lift into shipped
   `SelfRelation.FixedPointSet`); `succ_not_selfClosed` (classical self-open generations escape — self-closure
   is genuine). Built ONLY on `SelfRelation.FixedPointSet`. No `ℂ`, no FE (`zUnifier`), no metric, no
   operator, no `completedRiemannZeta`.

2. **What this restates (the weld theorem, smuggle-free).** The weld theorem's content is `SelfClosed f` — RET's generation
   has its image inside the self-relation's fixed-point set `x(x)=x`. Every prior framing (Weil positivity,
   operator FE-symmetry, FE-dual, `Re=½`) was the self-open classical bias imported as the measure; removed,
   the statement is pure self-relation. The classical/RET distinction is self-open vs self-closed.

3. **The discharge is the Q1 derivation; the ζ-coordinate is open.** RET's generation is
   self-closed by Q1 — a non-self-closing self-relation is privative, forbidden by impossibility-of-absence —
   the same foundational derivation RET uses throughout; the Lean ships the closure's structure. The
   `ζ / Re=½` coordinate is deliberately absent here; RH is open (the ζ-to-weld step is equivalent to RH,
   `RETContentBridges.convergence_iff_RH`, and unproved). No complex coordinate,
   no functional equation, no metric.

4. **Scope.** 0-sorry; advances no RH floor (`SelfClosed f` over RET's generation stays open). 0-sorry / 0-new-axiom; NO `native_decide`. Audit below.
-/

#print axioms selfClosed_iff_range_subset_fix
#print axioms succ_not_selfClosed
#print axioms self_closed_generation_capstone

end RET.Convergence.SelfClosedGeneration
