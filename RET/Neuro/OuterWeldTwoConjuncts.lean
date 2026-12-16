/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.OuterWeldTwoConjuncts — the level/ambient loop is asymmetric, and that forces its two
  weld conjuncts to be different kinds of thing: one a comparison, one not

A level couples to its ambient by one coupling with two faces. The **return** face is the faithful
section — the identity, so it separates everything it carries. The **emission** face is the
collapse `gccCollapse s = ⟨½, s.im⟩` — constant in the radial register and injective in the
isometric one. The two are therefore not inverse and not even comparable in strength: the loop is
asymmetric by construction, and the asymmetry is exactly the lossiness of the collapse.

The consequence is not that the loop is defective. It is that the loop's own weld — the condition
that what returns coincides with what went out — **cannot have the same character in its two
registers**, and this is provable rather than assigned:

  > **every radial comparison degenerates** (`radial_comparison_is_return_only`): for any
  > two-argument `g` whatsoever, `g ((emit z).re) (r.re)` does not depend on `z`. There is no
  > emitted radial content to compare against, so what looks like a comparison in that register is
  > provably a function of the return alone — a re-anchoring, not a comparison.

  > **the isometric comparison does not degenerate** (`isometric_comparison_nondegenerate`): the
  > emitted winding is recovered exactly, so the emitted-versus-returned winding takes distinct
  > values on distinct inputs. That register carries a genuine comparison.

So a weld on the outer loop has two conjuncts of different kinds, forced by which register survives
the collapse. Nothing here names a domain object or asserts a correspondence; the statements are
about the shipped collapse, the identity, and arbitrary functions of them.

## What is proved (0-sorry, no `native_decide`)

  * `return_injective` / `emission_not_injective` — the two faces differ in kind;
  * `loop_not_identity` — the composite is not the identity, so content is lost in one pass;
  * `emitted_radial_is_constant` — the emitted radial values are a single point;
  * `radial_comparison_is_return_only` — hence every radial comparison is a function of the return
    alone, for arbitrary `g` into an arbitrary type;
  * `isometric_comparison_nondegenerate` — the isometric comparison genuinely separates;
    (note it is NOT injective in the emitted argument — the radial part of the emitted content is
    already gone, so only the winding is separated, which is precisely the asymmetry above);
  * `radial_face_idempotent` / `radial_face_fixed_locus` — the radial face is a projection with a
    fixed locus, which is what a re-anchoring is and what a comparison is not.
-/

import RET.Convergence.GCCSpectralCollapse
import Mathlib.Tactic

namespace RET.Neuro.OuterWeldTwoConjuncts

open RET.Convergence.GCCSpectralCollapse
  (gccCollapse gccCollapse_re gccCollapse_im gccCollapse_idempotent gccCollapse_fixed_iff_onLine)

/-! ## §1 — the two faces of the one coupling -/

/-- The **return** face: the faithful section, the identity. -/
def ret (s : ℂ) : ℂ := s

/-- The **emission** face: the collapse. -/
noncomputable def emit (s : ℂ) : ℂ := gccCollapse s

/-- **REAL — the return separates everything.** A faithful section is injective. -/
theorem return_injective : Function.Injective ret := fun _ _ h => h

/-- **REAL — the emission does not.** Two contents differing only in magnitude have one image, so
the emission face is a lossy quotient and not a section. -/
theorem emission_not_injective : ¬ Function.Injective emit := by
  intro h
  have hne : (⟨0, 0⟩ : ℂ) ≠ (⟨1, 0⟩ : ℂ) := by
    intro hc
    have : (0 : ℝ) = 1 := congrArg Complex.re hc
    norm_num at this
  apply hne
  apply h
  unfold emit
  apply Complex.ext <;> simp [gccCollapse_re, gccCollapse_im]

/-- **REAL — the loop is not the identity.** One pass out and back does not return what went in:
the asymmetry is structural, not a defect of some particular realisation. -/
theorem loop_not_identity : ret ∘ emit ≠ ret := by
  intro h
  apply emission_not_injective
  have he : emit = ret := by
    funext z
    exact congrFun h z
  rw [he]
  exact return_injective

/-! ## §2 — there is no emitted radial content, so no radial comparison exists -/

/-- **REAL — the emitted radial values are a single point.** -/
theorem emitted_radial_is_constant (z : ℂ) : (emit z).re = 1 / 2 := gccCollapse_re z

/-- **REAL — every radial comparison degenerates to a function of the return alone.** For *any*
two-argument `g` into *any* type, comparing the emitted radial coordinate with a returned one does
not depend on what was emitted. So in this register there is nothing to compare: what has the form
of a comparison is provably a re-anchoring of the return against a fixed value. -/
theorem radial_comparison_is_return_only {α : Type*} (g : ℝ → ℝ → α) (z w r : ℂ) :
    g ((emit z).re) (r.re) = g ((emit w).re) (r.re) := by
  rw [emitted_radial_is_constant, emitted_radial_is_constant]

/-- **REAL — stated as the sharper fact: the radial comparison IS a one-argument function.** -/
theorem radial_comparison_factors {α : Type*} (g : ℝ → ℝ → α) :
    ∃ h : ℝ → α, ∀ z r : ℂ, g ((emit z).re) (r.re) = h (r.re) :=
  ⟨fun x => g (1 / 2) x, fun z r => by rw [emitted_radial_is_constant]⟩

/-! ## §3 — the isometric comparison does not degenerate -/

/-- **REAL — the emitted winding is recovered exactly.** -/
theorem emitted_isometric_is_faithful (z : ℂ) : (emit z).im = z.im := gccCollapse_im z

/-- **REAL — the isometric comparison genuinely separates.** There are inputs on which the
emitted-versus-returned winding takes different values, so this register carries a comparison and
not a constant. Contrast `radial_comparison_is_return_only`, which says the other register cannot. -/
theorem isometric_comparison_nondegenerate :
    ∃ z w r : ℂ, (emit z).im - r.im ≠ (emit w).im - r.im := by
  refine ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ?_⟩
  simp [emitted_isometric_is_faithful]

/-! ## §4 — the radial face is a projection, which is what a re-anchoring is -/

/-- **REAL — the radial face is idempotent.** Re-application is a no-op: it has a fixed value and
returns to it, which is the structure of an anchoring and not of a comparison (a comparison of a
thing with itself is not required to be the thing). -/
theorem radial_face_idempotent (s : ℂ) : emit (emit s) = emit s := gccCollapse_idempotent s

/-- **REAL — and its fixed locus is exactly where the coordinate already sits at the anchor.** -/
theorem radial_face_fixed_locus (s : ℂ) : emit s = s ↔ s.re = 1 / 2 :=
  gccCollapse_fixed_iff_onLine s

/-! ## §5 — capstone -/

/-- **REAL (assembled) — the outer loop is asymmetric, and its two conjuncts differ in kind.**
(i) The return face is injective and the emission face is not, so the loop is not the identity and
content is lost in one pass.
(ii) The emitted radial values are a single point, so **every** radial comparison — for arbitrary
`g` into arbitrary `α` — is a function of the return alone. There is nothing to compare in that
register.
(iii) The emitted winding is recovered exactly and the isometric comparison separates. That register
carries a genuine comparison — the other provably cannot.
(iv) The radial face is an idempotent projection with a fixed locus, which is the structure of an
anchoring rather than of a comparison. -/
theorem outer_weld_two_conjuncts :
    Function.Injective ret ∧
    (¬ Function.Injective emit) ∧
    (ret ∘ emit ≠ ret) ∧
    (∀ z : ℂ, (emit z).re = 1 / 2) ∧
    (∀ {α : Type} (g : ℝ → ℝ → α) (z w r : ℂ),
      g ((emit z).re) (r.re) = g ((emit w).re) (r.re)) ∧
    (∃ z w r : ℂ, (emit z).im - r.im ≠ (emit w).im - r.im) ∧
    (∀ s : ℂ, emit (emit s) = emit s) :=
  ⟨return_injective, emission_not_injective, loop_not_identity,
   emitted_radial_is_constant,
   fun g z w r => radial_comparison_is_return_only g z w r,
   isometric_comparison_nondegenerate, radial_face_idempotent⟩

/-! ## Axiom footprint -/

#print axioms return_injective
#print axioms emission_not_injective
#print axioms loop_not_identity
#print axioms emitted_radial_is_constant
#print axioms radial_comparison_is_return_only
#print axioms radial_comparison_factors
#print axioms isometric_comparison_nondegenerate
#print axioms radial_face_idempotent
#print axioms outer_weld_two_conjuncts

end RET.Neuro.OuterWeldTwoConjuncts
