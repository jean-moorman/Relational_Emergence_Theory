/-
Copyright (c) 2026 RET program. GPL-3.0.

# BridgeLocalizationShadow

The 1-categorical SHADOW of the ∞-topos reframing of the bridge (maintainer,
2026-06-03): the discrete–spectral duality cast as the two primitive objects of
higher topos theory, with the bridge as the localization functor between them.

## The reframing (the TARGET — ∞-categorical, NOT formalized here)

  · Discrete pole = the intrinsic-recursive (ambient) coupling = Nothing-as-NULL
    = an **∞-groupoid** (pure iterated self-relation, the bare tower).
  · Spectral pole = the integration/generative coupling = Nothing-as-1-SET
    = an **∞-topos** (sheaves: a spectrum, sub-object classifier, internal logic).
  · Bridge = the 5 intermediating couplings = an **accessible left-exact
    localization** `L : 𝒫(discrete) → 𝒳` (sheafification) — the defining functor
    of an ∞-topos (Lurie HTT 6.1.0). The bridge trinary's third leg is "higher
    coherence" = exactly what localization/descent imposes.
  · `null → 1-set` = `∅ → *` = the GCC `Map(∅,*)`. `7 = 2 poles + 5-coupling L`.

## HONEST SCOPE

Genuine ∞-topos / ∞-groupoid / ∞-localization / ∞-truncation theory is NOT in
Mathlib and is NOT formalized here. This module ships the **1-categorical
shadow** — genuine theorems whose ∞-analogues are the target — plus the one
genuinely-formalizable hard nugget (§3). The ∞-statements are carried as the
interpretive frame, explicitly CANDIDATE-grade, never as theorems.

## What is REAL here (0-sorry)

  · §1 `gcc_is_contractible` — `Map(∅,*)` is contractible (`Subsingleton (∅ ⟶ *)`):
    the null→1-set hom is unique. (Genuine; the categorical content of GCC ≃ *.)
  · §2 `bridge_localization_preserves_oneSet` — a left-exact localization
    (`reflector` of a reflective subcategory, `[PreservesFiniteLimits]`)
    PRESERVES the 1-set (terminal = the spectral pole). The 1-categorical shadow
    of "the bridge-localization carries the spectral 1-set." (Sheafification is
    the canonical instance — Mathlib `presheafToSheaf`, proven lex.)
  · §3 `strictification_not_multiplicative` — THE NUGGET: the operator shadow
    `a ↦ Lₐ` (octonion ↦ its left-multiplication operator) is ADDITIVE/linear
    (`strictification_additive`, `Lmul_additive`) but provably NOT multiplicative
    (`Lₐ_b ≠ Lₐ ∘ L_b`), the failure being exactly the associator. So the
    associative (≤1-truncated, operator) shadow keeps the linear/kinematic content
    and provably DROPS the octonionic associator — the generative higher content.
    This is the precise sense in which the operator level is a lossy truncation.
-/

import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.BridgeLocalizationShadow

open CategoryTheory CategoryTheory.Limits
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator

/-! ## §1 — The poles and `null → 1-set = ∅ → *` (1-categorical shadow) -/

/-- **REAL.** The GCC `Map(∅,*)` is CONTRACTIBLE: the hom from the null (initial
`∅`) to the 1-set (any object, in particular the terminal `*`) is unique
(`Subsingleton`). This is the 1-categorical content of `GCC ≃ *` and of the
`null → 1-set` self-relation having exactly one route. -/
theorem gcc_is_contractible {C : Type*} [Category C] {I : C} (hI : IsInitial I)
    (T : C) : Subsingleton (I ⟶ T) :=
  ⟨fun f g => hI.hom_ext f g⟩

/-! ## §2 — The bridge as a left-exact localization preserves the 1-set -/

/-- **REAL (1-categorical shadow).** The bridge cast as an accessible left-exact
localization — the `reflector` of a reflective subcategory `ι`, preserving finite
limits — PRESERVES the 1-set: it sends the terminal (the spectral pole `*`) to a
terminal. The shadow of "the bridge-localization carries the spectral 1-set."
(Sheafification `presheafToSheaf J` is the canonical lex instance.) -/
noncomputable def bridge_localization_preserves_oneSet
    {C D : Type*} [Category C] [Category D] (ι : D ⥤ C) [Reflective ι]
    [PreservesFiniteLimits (reflector ι)] {T : C} (hT : IsTerminal T) :
    IsTerminal ((reflector ι).obj T) :=
  IsTerminal.isTerminalObj (reflector ι) T hT

/-! ## §3 — THE NUGGET: the operator shadow drops the associator (lossy truncation) -/

/-- The **operator shadow** of an octonion: its left-multiplication map
`Lₐ : 𝕆 → 𝕆`, `x ↦ a·x`. This is the assignment "generative element ↦ its
operator" that a Hilbert/operator realization would use. -/
def Lmul (a : OO) : OO → OO := fun x => a * x

/-- **REAL.** The operator `Lₐ` is ADDITIVE (linear): the kinematic/linear content
is carried faithfully by the operator shadow. -/
theorem Lmul_additive (a x y : OO) : Lmul a (x + y) = Lmul a x + Lmul a y :=
  mul_add a x y

/-- **REAL.** The assignment `a ↦ Lₐ` is ADDITIVE in `a` (pointwise): the linear
structure of the generative element is preserved by the operator shadow. -/
theorem strictification_additive (a b x : OO) :
    Lmul (a + b) x = Lmul a x + Lmul b x :=
  add_mul a b x

/-- **REAL — THE NUGGET.** The assignment `a ↦ Lₐ` is provably NOT multiplicative:
`L_{a·b} ≠ Lₐ ∘ L_b`, witnessed by the three fresh octonion imaginaries. The
failure `L_{a·b}(c) − (Lₐ∘L_b)(c) = (ab)c − a(bc) = associator a b c` is EXACTLY
the associator. So strictification to operators (the associative, ≤1-truncated
shadow) keeps the additive/linear content but DROPS the octonionic associator —
the generative higher content. The operator level is a lossy truncation; the
generation lives in the part it cannot hold. -/
theorem strictification_not_multiplicative :
    Lmul (e1 * e2) ≠ (Lmul e1 ∘ Lmul e2) := by
  intro h
  have hpt := congrFun h eL
  simp only [Lmul, Function.comp] at hpt
  have hz : associator e1 e2 eL = 0 := by unfold associator; rw [hpt, sub_self]
  exact associator_e1_e2_eL_ne_zero hz

/-- **REAL (assembled).** The operator shadow `a ↦ Lₐ` is additive (linear content
kept) yet not multiplicative (associator dropped): the precise truncation account
of the associative/non-associative split — one map, faithful on the kinematic
(linear) layer, lossy on the generative (multiplicative/associator) layer. -/
theorem operator_shadow_keeps_linear_drops_associator :
    (∀ a x y : OO, Lmul a (x + y) = Lmul a x + Lmul a y) ∧
    (Lmul (e1 * e2) ≠ (Lmul e1 ∘ Lmul e2)) :=
  ⟨Lmul_additive, strictification_not_multiplicative⟩

/-! ## R-α verification

1. **HONEST SCOPE.** Genuine ∞-topos theory (∞-groupoid pole, ∞-topos pole, the
   bridge AS the ∞-localization `L`, the operator realization AS the
   `(≤1)`-truncation of `L`) is NOT in Mathlib and is NOT formalized. This module
   ships the 1-categorical SHADOW + the genuine octonion obstruction. The
   ∞-reframing is CANDIDATE-grade interpretive frame, not theorem.

2. **§1–§2 REAL (1-categorical, 0-sorry).** `gcc_is_contractible` (the null→1-set
   hom is unique = `Map(∅,*) ≃ *`); `bridge_localization_preserves_oneSet` (a lex
   reflective localization preserves the terminal = the spectral 1-set). These
   instantiate the shadow of poles + bridge-as-localization. The lex localization
   archetype is sheafification (`presheafToSheaf`, Mathlib-proven lex), cited as
   the canonical instance.

3. **§3 REAL (0-sorry) — the nugget.** `strictification_not_multiplicative`
   (`decide`-backed via `associator_e1_e2_eL_ne_zero`) with `Lmul_additive` /
   `strictification_additive`: the operator shadow `a ↦ Lₐ` is additive but not
   multiplicative — strictification to operators keeps the linear/kinematic
   content and DROPS the octonionic associator (the generative higher content).
   This is the formalized core of the truncation reframing: it CONFIRMS the
   operator level is a lossy truncation and LOCATES the generation in the dropped
   associator — NOT an obstruction to realization per se (the localization carries
   the associator as an internal algebra-object morphism `μ`, no operator
   composition demanded), but the precise loss incurred by the operator shadow.

4. **Scope.** 0-sorry; ships the 1-categorical shadow +
   the genuine strictification obstruction; the ∞-program (steps 1–3 in full)
   remains open and is the target.
-/

#print axioms gcc_is_contractible
#print axioms strictification_not_multiplicative

end RET.Convergence.BridgeLocalizationShadow
