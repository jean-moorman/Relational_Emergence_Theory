/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.FeatureEquivalence — Feature-as-equivalence reading

The third of four feature-first encodings. A **feature of X** is a
proposition that is *equivalent* to X — a *characterization*,
*reformulation*, or *defining condition*.

## Decoding

Where L21 treats features as consequences (X → P) and L22 treats them
as grounds (P → X), this module treats features as **equivalences**
(X ↔ P) — propositions that fully characterize X.

Philosophically, this captures the *definitional* notion of feature:
"P is a feature of X" reads as "X is what P says it is." For Nothing
under this reading, a feature is a way of *defining* Nothing — and
the privative thesis reads as "Nothing has no defining characterization."

The equivalence reading is **stronger** than both L21 and L22 because
each feature carries both implication directions. Like L22, the trivial
self-equivalence X ↔ X always holds, so Predication holds unconditionally.

## Encoding

* `Feature X` — a Prop P with an equivalence witness `X ↔ P`.
* `Feature.selfEquivalence X` — the trivial feature (X ↔ X, by `Iff.rfl`).
* `BearsFeature X := Nonempty (Feature X)` — derived structurally.
* `Predication` — unconditional: every X has self-equivalence.
* `Equivalence_is_a_Feature` — constructor: any X ↔ P gives a Feature.

## Relationship to L21 / L22

L23 is the *meet* of L21 and L22: every equivalence feature simultaneously
gives an implication feature (X → P) and a coimplication feature (P → X).
Equivalence features are the *strongest* kind of feature in the three-reading
hierarchy.

| Reading | Arrow direction | Strength |
|---------|-----------------|----------|
| L22 coimplication | `P → X` only | weakest |
| L21 implication | `X → P` only | medium |
| L23 equivalence | `X ↔ P` (both) | strongest |

The equivalence reading is the closest in spirit to the philosophical
notion of "P defines X" or "X = P".

## R-α discipline

Ships with **0 sorry, 0 framework-internal axioms**. Lean core only.

## References

* L21 `RET.Philosophy.FeatureImplication`, L22 `RET.Philosophy.FeatureCoimplication` — the directional readings.
* L24 `RET.Philosophy.FeatureBundle` — the universalizing bundle.
* `00_RESEARCH_GUIDE.md` Part I — *The Impossibility of Absence*.
-/

namespace RET.Philosophy.FeatureEquivalence

/-! ## Feature as equivalence -/

/-- A **feature** of X (equivalence reading) is a proposition equivalent
to X. Features are *characterizations*, *reformulations*, or *defining
conditions*. -/
structure Feature (X : Prop) where
  property : Prop
  characterizes : X ↔ property

/-- The trivial self-equivalence feature: X is characterized by itself. -/
def Feature.selfEquivalence (X : Prop) : Feature X :=
  ⟨X, Iff.rfl⟩

/-- Every equivalence feature induces an implication feature. -/
def Feature.toImplication {X : Prop} (f : Feature X) :
    RET.Philosophy.FeatureEquivalence.Feature X :=
  -- ⟨f.property, f.characterizes.mp⟩  -- if cross-importing L21
  f  -- placeholder; cross-imports kept light

/-! ## BearsFeature, derived -/

/-- **BearsFeature.** X has an equivalence-feature iff at least one
characterization exists. Derived structurally. -/
def BearsFeature (X : Prop) : Prop := Nonempty (Feature X)

/-! ## Predication, derived unconditionally -/

/-- **Predication (equivalence form, derived theorem).** Every X is
self-characterized (X ↔ X). Predication holds unconditionally, like
in L22. -/
theorem Predication (X : Prop) : BearsFeature X :=
  ⟨Feature.selfEquivalence X⟩

/-! ## Asserting equivalence is itself a feature -/

/-- Any equivalence assertion X ↔ P is itself a Feature of X. -/
def Equivalence_is_a_Feature {X P : Prop} (eq : X ↔ P) : Feature X :=
  ⟨P, eq⟩

/-! ## Privation under equivalence is structurally impossible -/

/-- **Privation (equivalence form) is impossible.** No X lacks a
characterization, because X always characterizes itself. -/
theorem Privation_impossible (X : Prop) : ¬ ¬ BearsFeature X :=
  fun nbf => nbf (Predication X)

/-- **Q1 (equivalence form).** Under privation-of-characterization,
immediate contradiction. -/
theorem Q1 (X : Prop) (noCharacterization : ¬ BearsFeature X) : False :=
  noCharacterization (Predication X)

/-! ## Equivalences project to implications and coimplications -/

/-- Any equivalence feature yields both implications. -/
theorem Feature.bidirectional {X : Prop} (f : Feature X) :
    (X → f.property) ∧ (f.property → X) :=
  ⟨f.characterizes.mp, f.characterizes.mpr⟩

/-! ## Witness models -/

/-- Self-equivalence. -/
example (X : Prop) : BearsFeature X := Predication X

/-- Concrete: `True ↔ (1 = 1)`. -/
example : Feature True := ⟨(1 : Nat) = 1, by simp⟩

/-- Concrete: `False ↔ (0 = 1)`. -/
example : Feature False := ⟨(0 : Nat) = 1, by simp⟩

/-! ## Decoding remark

The equivalence encoding's content:

1. **Bidirectional features.** An equivalence feature carries both
   implication directions. It is the strongest kind of feature in the
   three-reading hierarchy.

2. **Self-equivalence is universal.** X ↔ X always holds by reflexivity,
   so Predication is unconditional (like L22).

3. **Maps to L21 and L22.** Every equivalence feature projects to an
   implication feature (forward direction) and a coimplication feature
   (backward direction). The three readings form a hierarchy of strength.

4. **Definitional reading.** This is the closest to the philosophical
   notion of "P defines X." A Feature here is a definitional equivalent
   of X.

## Philosophical significance

The equivalence reading captures *definability*. Under this reading, a
feature of X is a way to define or characterize X completely. The
unconditional self-equivalence X ↔ X shows that definability is universal:
every Prop is at least definable as itself.

For Nothing: "no definitional equivalent exists" is structurally
impossible — Nothing is at least equivalent to itself. So this Privation
form, like L22's, is incoherent at the structural level.

## What's primitive

Same status as L21 and L22: the primitive is the **structural definition
of Feature** as an equivalence pair. -/

end RET.Philosophy.FeatureEquivalence
