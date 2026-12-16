/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.SelfRelation: x(x) = x as a 1-categorical fixed point

The Research Guide identifies the self-relation equation `x(x) = x` as
the compressed form of the framework's iterated self-relation
(Part II / Part V / Part IX). RET-0 Remark (vi) (WS2 Session 2) provides
the formal correlate at the (∞, 1)-categorical level: for an object
`X ∈ 𝓢` with endomorphism `f : X → X`, the equation `x(x) = x` denotes
the **homotopy fixed-point object**

  X^hf := lim_{BN} F  ≃  Σ(x : X), Id_X(f(x), x),

read in three canonically equivalent ways:

* **(a) categorical** — the homotopy limit of the constant `BN`-diagram
  with value `(X, f)`;
* **(b) arrow-category** — the homotopy equalizer in `𝓢^{Δ[1]}` of the
  parallel pair `(id_X, f)`;
* **(c) type-theoretic** — the dependent sum `Σ(x : X), Id_X(f(x), x)`
  in the internal HoTT of `𝓢`.

This module formalises the 1-categorical correlate. At the 1-cat level,
all three readings collapse to the same construction — the equalizer of
`𝟙 X` and `f : X ⟶ X` in `C`. In `Type u`, this is the subtype
`{x : X // x = f x}` (Mathlib's `Types.equalizerIso`).

The module provides:

* the categorical reading, `FixedPoint X f`, with its universal property;
* the type-theoretic reading, `FixedPointSet f`, with a direct universal
  property at the function level;
* their equivalence in `Type u` (`fixedPoint_iso_fixedPointSet`).

Tier 2 (WS13) inherits the upgrade: replacing 1-categorical equalisers
with ∞-categorical homotopy limits gives the genuine `X^hf` at the
descriptive ∞-cat layer. **The 1-categorical content of this module is
complete and closure-grade**; the ∞-categorical lift is descriptive
content pending Mathlib upstream ∞-cat infrastructure, not a Mathlib-
blocker for the 1-cat substrate shipped here.

## References

* WS2 Findings, Session 2 — Resolution of G3, Remark RET-0.(vi).
* WS4 Findings — discrete-trinary formalisation `BN ⥤ 𝓢` (the
  program-internal counterpart this module aligns with).
* `00_RESEARCH_GUIDE.md` Part II ("The Self-Relation Equation"); Part V
  ("The Three Trinaries" — the discrete trinary).
-/

import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Equalizers

namespace RET.Foundations.SelfRelation

open CategoryTheory CategoryTheory.Limits

universe v u

/-! ## (a) Categorical reading

For any category `C` with the relevant equalizer, the fixed-point object
of an endomorphism `f : X ⟶ X` is the equalizer of `𝟙 X` and `f`. -/

variable {C : Type u} [Category.{v} C]

/-- The **fixed-point object** of an endomorphism `f : X ⟶ X` in a
category `C` (with equalizers): the equalizer of `𝟙 X` and `f`. The
1-categorical analogue of the homotopy fixed-point `X^hf` from
RET-0 (vi). -/
noncomputable abbrev FixedPoint {X : C} (f : X ⟶ X) [HasEqualizer (𝟙 X) f] : C :=
  equalizer (𝟙 X) f

/-- The canonical inclusion `FixedPoint f ⟶ X`. -/
noncomputable abbrev FixedPoint.ι {X : C} (f : X ⟶ X) [HasEqualizer (𝟙 X) f] :
    FixedPoint f ⟶ X :=
  equalizer.ι (𝟙 X) f

/-- The defining condition: the inclusion `ι` equalises `𝟙 X` and `f`. -/
theorem FixedPoint.condition {X : C} (f : X ⟶ X) [HasEqualizer (𝟙 X) f] :
    FixedPoint.ι f ≫ 𝟙 X = FixedPoint.ι f ≫ f :=
  equalizer.condition (𝟙 X) f

/-- Universal property: any morphism `k : W ⟶ X` that satisfies
`k ≫ 𝟙 X = k ≫ f` (equivalently, `k = k ≫ f`) factors uniquely through
`FixedPoint f`. -/
theorem FixedPoint.universal {X : C} (f : X ⟶ X) [HasEqualizer (𝟙 X) f]
    {W : C} (k : W ⟶ X) (h : k ≫ 𝟙 X = k ≫ f) :
    ∃! l : W ⟶ FixedPoint f, l ≫ FixedPoint.ι f = k :=
  equalizer.existsUnique k h

/-! ## (c) Type-theoretic reading

For a function `f : X → X`, the type-theoretic fixed-point set
`{x : X // x = f x}` has a direct universal property: any function
`k : W → X` with `k = f ∘ k` factors uniquely through it. -/

/-- The **fixed-point set** of a function `f : X → X`: the subtype of
elements equal to their image under `f`. The Type-level expression of
`x(x) = x`. -/
def FixedPointSet {X : Type u} (f : X → X) : Type u :=
  { x : X // x = f x }

/-- The canonical injection of the fixed-point set into `X`. -/
def FixedPointSet.val {X : Type u} (f : X → X) : FixedPointSet f → X :=
  Subtype.val

/-- Universal property at the function level: any `k : W → X` with
`k = f ∘ k` lifts uniquely to a function `W → FixedPointSet f`. -/
def FixedPointSet.lift {X W : Type u} (f : X → X) (k : W → X)
    (h : ∀ w, k w = f (k w)) : W → FixedPointSet f :=
  fun w => ⟨k w, h w⟩

@[simp]
theorem FixedPointSet.lift_val {X W : Type u} (f : X → X) (k : W → X)
    (h : ∀ w, k w = f (k w)) (w : W) :
    (FixedPointSet.lift f k h w).val = k w :=
  rfl

theorem FixedPointSet.lift_unique {X W : Type u} (f : X → X) (k : W → X)
    (h : ∀ w, k w = f (k w))
    (m : W → FixedPointSet f) (hm : ∀ w, (m w).val = k w) :
    m = FixedPointSet.lift f k h := by
  funext w
  apply Subtype.ext
  exact hm w

/-! ## (a) ↔ (c): categorical equalizer in `Type u` agrees with the fixed-point set

Mathlib's `Types.equalizerIso` gives `equalizer g h ≅ {x : Y // g x = h x}`
for `g h : Y ⟶ Z` in `Type u`. Specialising to `g = 𝟙 X` (which on
elements acts as the identity) and `h = f` recovers the fixed-point
set. -/

/-- The categorical fixed-point object in `Type u` is canonically
isomorphic to the Mathlib-canonical equalizer subtype. -/
noncomputable def fixedPoint_iso_fixedPointSet {X : Type u} (f : X ⟶ X) :
    (FixedPoint f : Type u) ≅ { x : X // 𝟙 X x = f x } :=
  Types.equalizerIso (𝟙 X) f

/-- Bridge to the literal `FixedPointSet` form. Same underlying set,
different proposition shape due to Mathlib's `ConcreteCategory.hom`
coercion convention: Mathlib's equalizer subtype carries
`(ConcreteCategory.hom (𝟙 X)) x = (ConcreteCategory.hom f) x`, while
`FixedPointSet (fun x => f x)` carries `x = (fun x => f x) x`. The
identity-morphism reduction `𝟙 X x = x` (Mathlib `CategoryTheory.id_apply`,
`@[simp]`) bridges the two. -/
noncomputable def fixedPoint_iso_fixedPointSet_literal {X : Type u} (f : X ⟶ X) :
    (FixedPoint f : Type u) ≅ FixedPointSet (fun x : X => f x) := by
  refine (Types.equalizerIso (𝟙 X) f).trans ?_
  refine ⟨TypeCat.ofHom (fun y => ⟨y.val, ?_⟩),
          TypeCat.ofHom (fun y => ⟨y.val, ?_⟩), ?_, ?_⟩
  · simpa using y.prop
  · simpa using y.prop
  · ext y; rfl
  · ext y; rfl

/-! ## (b) Arrow-category reading

At the 1-categorical level, the arrow-category reading of `x(x) = x`
collapses to the categorical reading: viewing `(𝟙 X, f)` as a parallel
pair of morphisms `X ⇉ X` is precisely the input to the equalizer
construction in `C`, and the equalizer in the arrow category
`C ⥤ Cat[walking-arrow]` of two such parallel arrows recovers
`equalizer (𝟙 X) f` itself by component-wise computation. The genuine
∞-categorical separation between (a) and (b) appears only when higher
coherences are present, which Mathlib does not yet model.

We therefore record (b) as a definitional alias of (a), with a docstring
explaining the collapse. -/

/-- At the 1-categorical level, the arrow-category reading of `x(x) = x`
is definitionally the same as the categorical reading. We expose this as
an alias to make the three-readings structure visible in the module
surface; the substantive (a) ↔ (b) distinction lives in WS13's
∞-categorical scaffolding. -/
noncomputable abbrev FixedPoint.arrowReading {X : C} (f : X ⟶ X)
    [HasEqualizer (𝟙 X) f] : C :=
  FixedPoint f

end RET.Foundations.SelfRelation
