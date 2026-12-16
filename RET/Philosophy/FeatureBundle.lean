/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.FeatureBundle — Feature-as-bundle (universal relation) reading

The fourth and most general of the feature-first encodings. A **feature
of X** in this reading is *any* structural relationship between X and
some property. The relationship type is parametric — implication,
coimplication, equivalence, contradiction, or any other binary relation
between propositions.

## Decoding

L21 (implication), L22 (coimplication), and L23 (equivalence) each fix
a specific *kind* of relationship between X and the attributed property.
This module **universalizes**: a bundle feature carries:

1. A property P,
2. A *relation kind* (a binary relation on Props), and
3. Evidence that X relates to P in that way.

By varying the relation kind, the bundle reading subsumes L21/L22/L23
and admits further extensions (negative features via contradiction,
modal features, etc.).

This is the **most universal** of the feature-first encodings. It
captures "feature" at the most abstract structural level: a feature is
any way X stands in relation to something.

## Encoding

* `FeatureBundle X` — a triple `⟨property, relation, evidence⟩` where
  `relation : Prop → Prop → Prop` and `evidence : relation X property`.
* `FeatureBundle.trivial X` — the trivial bundle: `(True, λ _ _ => True, trivial)`.
* `BearsFeatureBundle X` — derived structurally.
* `Predication` — derived unconditionally.
* Embeddings: `fromImplication`, `fromCoimplication`, `fromEquivalence` —
  show that L21, L22, L23 features each embed into bundles.

## Universality regained

The bundle reading recovers the **abstract universality** of L10 while
remaining structurally grounded. L10 universally quantified over
`BearsFeature : Prop`; L24 universally quantifies over the *relation
kind* used to define features. Both are universal moves, but L24's
universality is structurally honest — it makes explicit the parameter
("which relation defines feature-hood?") that L10 left implicit.

## R-α discipline

Ships with **0 sorry, 0 framework-internal axioms**. Lean core only.
Imports L21/L22/L23 to define the embedding functions explicitly.

## References

* L21 `FeatureImplication`, L22 `FeatureCoimplication`,
  L23 `FeatureEquivalence` — the specialized readings unified here.
* `00_RESEARCH_GUIDE.md` Part I — *The Impossibility of Absence*.
* `WS13_findings.md` 2026-05-11 — Feature-first encoding sweep.
-/

import RET.Philosophy.FeatureImplication
import RET.Philosophy.FeatureCoimplication
import RET.Philosophy.FeatureEquivalence

namespace RET.Philosophy.FeatureBundle

/-! ## Feature as bundle: arbitrary structural relation -/

/-- A **feature bundle** of X is a triple: a property P, a relation
kind R on Props, and evidence that X stands in relation R to P.

This is the most general feature notion: features are arbitrary
structural relationships. -/
structure FeatureBundle (X : Prop) where
  property : Prop
  relation : Prop → Prop → Prop
  evidence : relation X property

/-! ## The trivial bundle -/

/-- The trivial bundle: every X is related to True via the always-True
relation. -/
def FeatureBundle.trivial (X : Prop) : FeatureBundle X :=
  ⟨True, fun _ _ => True, True.intro⟩

/-! ## BearsFeatureBundle, derived -/

/-- **BearsFeatureBundle.** X has at least one bundle feature. -/
def BearsFeatureBundle (X : Prop) : Prop := Nonempty (FeatureBundle X)

/-- **Predication (bundle form, derived).** Every X has the trivial
bundle. Unconditional. -/
theorem Predication (X : Prop) : BearsFeatureBundle X :=
  ⟨FeatureBundle.trivial X⟩

/-! ## Embeddings from the specialized readings

L21, L22, L23 features each embed into bundles by specifying the
appropriate relation kind. -/

/-- L21 implication features embed as bundles with `(fun X P => X → P)`. -/
def fromImplication {X : Prop}
    (f : RET.Philosophy.FeatureImplication.Feature X) :
    FeatureBundle X :=
  ⟨f.property, fun X P => X → P, f.attributed⟩

/-- L22 coimplication features embed as bundles with `(fun X P => P → X)`. -/
def fromCoimplication {X : Prop}
    (f : RET.Philosophy.FeatureCoimplication.Feature X) :
    FeatureBundle X :=
  ⟨f.property, fun X P => P → X, f.grounds⟩

/-- L23 equivalence features embed as bundles with `(fun X P => X ↔ P)`. -/
def fromEquivalence {X : Prop}
    (f : RET.Philosophy.FeatureEquivalence.Feature X) :
    FeatureBundle X :=
  ⟨f.property, fun X P => X ↔ P, f.characterizes⟩

/-! ## Bundle-form assertion produces a feature -/

/-- Any structural relation R between X and some P, with evidence, is
a Feature Bundle of X. Universal version of the "asserting Privation is
feature-conferring" pattern. -/
def Relation_is_a_Feature {X P : Prop} (R : Prop → Prop → Prop)
    (ev : R X P) : FeatureBundle X :=
  ⟨P, R, ev⟩

/-! ## Privation in the bundle reading is structurally impossible -/

/-- **Privation (bundle form) is impossible.** No X lacks all
structural relationships, because the trivial bundle (always-True
relation) is universal. -/
theorem Privation_impossible (X : Prop) : ¬ ¬ BearsFeatureBundle X :=
  fun nbf => nbf (Predication X)

/-- **Q1 (bundle form).** Under privation-of-bundles, immediate
contradiction. -/
theorem Q1 (X : Prop) (noBundles : ¬ BearsFeatureBundle X) : False :=
  noBundles (Predication X)

/-! ## Witness models -/

/-- Every X has at least the trivial bundle. -/
example (X : Prop) : BearsFeatureBundle X := Predication X

/-- An implication-derived bundle on True. -/
example : FeatureBundle True :=
  fromImplication (RET.Philosophy.FeatureImplication.Feature.tautology True)

/-- A coimplication-derived bundle on True. -/
example : FeatureBundle True :=
  fromCoimplication (RET.Philosophy.FeatureCoimplication.Feature.selfGround True)

/-- An equivalence-derived bundle on True. -/
example : FeatureBundle True :=
  fromEquivalence (RET.Philosophy.FeatureEquivalence.Feature.selfEquivalence True)

/-- A bundle from a custom relation: True equality (False = False also works). -/
example : FeatureBundle True :=
  Relation_is_a_Feature (fun X P => X = P) (rfl : True = True)

/-! ## Decoding remark

The bundle encoding's content:

1. **Universal relation kind.** Features are parameterized over what
   counts as a relation between X and its property. Implication,
   coimplication, equivalence, identity, negation, and any other binary
   relation on Props all give bundle features.

2. **Subsumes L21, L22, L23.** Each specialized reading embeds into
   bundles via the appropriate relation kind. The embeddings are
   structurally faithful (the underlying data is preserved).

3. **Trivial bundle is universal.** The always-True relation `(fun _ _ => True)`
   makes every X a Feature bundle witness. Predication is unconditional.

4. **Universality regained.** L10's abstract universal-Prop encoding is
   recovered structurally here, by quantifying over relation kinds rather
   than over abstract `BearsFeature` propositions. The universality is
   structurally explicit.

## Philosophical significance

The bundle reading captures **feature-hood at the most abstract level**:
a feature is any way X stands in relation to something. This matches
RET's substantive use of "feature" as encompassing many kinds of
distinguishing structure (consequences, grounds, equivalents,
contradictions, modal relations, …).

Each specialized reading (L21/L22/L23) captures one mode; the bundle
captures all modes at once and is open to extension by any new relation
kind.

## What's primitive

The primitive is the **structural definition of FeatureBundle**:
"a feature is a (property, relation kind, evidence) triple." This is
a definition that admits parametric specialization to any chosen
relation kind. The "abstract universality" of L10 is recovered as
quantification over relation kinds.

## The four feature-first readings compared

| Reading | Module | Feature form | Predication | Privation |
|---------|--------|--------------|-------------|-----------|
| Abstract | L10 | parameter | thesis | thesis |
| Implication | L21 | X → P | derived (conditional) | derivable; gives ¬ X |
| Coimplication | L22 | P → X | derived (unconditional) | impossible |
| Equivalence | L23 | X ↔ P | derived (unconditional) | impossible |
| Bundle | L24 | R X P | derived (unconditional) | impossible |

L21 is the closest to the original L10 in argument structure. L22/L23/L24
exhibit the dual structural fact: privation-of-feature is impossible
when features are read as relations that include the self-relation as
trivial witness. -/

end RET.Philosophy.FeatureBundle
