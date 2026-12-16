/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.FeatureImplication — Feature-as-implication reading

The first of four feature-first encodings. A **feature of X** is a
proposition that X implies — a *consequence* or *attribute* of X.

## Decoding

In L10's abstract encoding, `BearsFeature : Prop` is a parameter; Predication
is a free thesis (`IsNothing → BearsFeature`). This module replaces the
abstract `BearsFeature` with a **structural definition**: features are
implications X → P, and BearsFeature X is the existence of at least one
such implication.

Under this structural reading, Predication becomes a **derived theorem**
(every X has the trivial feature X → True). The philosophical content of
"asserting Privation is itself a feature-conferring act" is witnessed by
`Privation_is_a_Feature` — a constructor that takes any privative-style
assertion X → ¬ Q and packages it as a Feature.

The primitive moves from "Predication-as-thesis" to "Feature-as-structural-definition."
Both encodings derive Q1; the structural encoding makes the meta-argument
mechanically explicit.

## Encoding

* `Feature X` — a Prop P with an X-implication witness `X → P`.
* `Feature.tautology X` — the canonical trivial feature (X → True).
* `BearsFeature X := Nonempty (Feature X)` — derived structurally.
* `Predication` — derived theorem: every X bears a feature (trivially).
* `Privation_is_a_Feature` — constructor: any X → ¬ Q gives a Feature.
* `Q1` — re-derived using the structural Feature.

## R-α discipline

Ships with **0 sorry, 0 framework-internal axioms**. Lean core only.

## Relationship to L10 and L12

- **L10** (`Q1ImpossibilityOfAbsence`): abstract — Predication is a thesis,
  BearsFeature is a Prop parameter.
- **L21** (this module): structural-propositional — Predication is a
  theorem of the Feature definition.
- **L12** (`Q1ImpossibilityOfAbsenceTyped`): structural-typed — Feature
  is a structure on a `Type u`; Predication is derivable for non-empty
  types (every inhabitant has a feature).

L21 sits between L10 (abstract) and L12 (typed): it provides the
structural definition at the propositional level.

## References

* `00_RESEARCH_GUIDE.md` Part I — *The Impossibility of Absence*.
* `WS13_findings.md` 2026-05-11 entry — Feature-first encoding sweep.
* L10, L12, L13/L17/L19 — related encodings.
-/

namespace RET.Philosophy.FeatureImplication

/-! ## Feature as implication -/

/-- A **feature** of X is a proposition that X implies. Features are
*consequences* or *attributes* of X.

This is the "standard" reading of feature: P is a feature of X iff X
implies P. -/
structure Feature (X : Prop) where
  property : Prop
  attributed : X → property

/-- The trivial feature: every X implies True. -/
def Feature.tautology (X : Prop) : Feature X :=
  ⟨True, fun _ => True.intro⟩

/-! ## BearsFeature, derived -/

/-- **BearsFeature.** X bears a feature iff at least one Feature of X
exists. Derived from the structural Feature definition. -/
def BearsFeature (X : Prop) : Prop := Nonempty (Feature X)

/-! ## Predication, derived as theorem -/

/-- **Predication (derived theorem).** Every X bears a feature
(trivially — via the tautology feature X → True). No longer a primitive
thesis. -/
theorem Predication (X : Prop) : BearsFeature X :=
  ⟨Feature.tautology X⟩

/-! ## Asserting privation is itself a feature -/

/-- **The meta-argument formalized.** Any privative-style assertion
(X implies that some Q does not hold) is itself a Feature of X — the
property attributed is "¬ Q" and the attribution is the privation
witness. This is the constructor witnessing "asserting Privation is
feature-conferring."

The self-reference is benign: we package a function into a Feature
constructor. No circular dependency. -/
def Privation_is_a_Feature {X Q : Prop} (priv : X → ¬ Q) : Feature X :=
  ⟨¬ Q, priv⟩

/-! ## Q1 — re-derived using structural Feature -/

/-- **Q1 (re-derived from structural Feature).** Under the privative
hypothesis that X is incompatible with bearing any feature, X is
refutable.

In the structural encoding, `¬ BearsFeature X` is `¬ Nonempty (Feature X)`
— and since the trivial feature always exists, `BearsFeature X` is
unconditionally true. So `X → ¬ BearsFeature X` is `X → False = ¬ X`. -/
theorem Q1 (X : Prop) (priv : X → ¬ BearsFeature X) : ¬ X :=
  fun hx => priv hx (Predication X)

/-! ## Connection to L10's abstract Predication

L10's `Predication : Prop := IsNothing → BearsFeature` can be recovered
by instantiating L10's abstract `BearsFeature` with this module's
structural `BearsFeature`. Under that instantiation, L10's Predication
becomes a theorem (via this module's `Predication`). -/

/-- L10's abstract Predication is recovered. -/
example (X : Prop) : X → BearsFeature X := fun _ => Predication X

/-! ## Witness models -/

/-- Every Prop has the trivial feature. -/
example : BearsFeature True := Predication True

/-- `False` also has the trivial feature (vacuously). -/
example : BearsFeature False := Predication False

/-- Privation gives False directly when X holds: the privative thesis
plus X-holding contradicts the unconditional Predication. -/
example (hx : True) (priv : True → ¬ BearsFeature True) : False :=
  priv hx (Predication True)

/-! ## Decoding remark

The structural encoding's faithfulness rests on:

1. **Feature as implication.** A feature of X is a proposition X implies.
   The definition captures the philosophical "X has property P" via the
   type-theoretic "X → P."

2. **Trivial feature always exists.** Every X implies True, so every X
   has at least one feature. This trivially derives Predication.

3. **Privation-as-Feature constructor.** The constructor witnesses
   "asserting Privation is feature-conferring" — Privation, viewed as
   `X → ¬ Q`, is literally a Feature constructor argument. The reflexive
   structure (Privation produces the Feature that Privation-itself denies)
   is the formal content of Q1.

4. **Q1 is trivial in the structural encoding.** Because BearsFeature is
   always true, Privation (`X → ¬ BearsFeature X`) reduces to `¬ X`
   directly. Q1 is then a one-step modus tollens. This trivialization is
   the formal expression of "structural definitions make the philosophical
   move mechanical."

## What's primitive now

The primitive is the **structural definition of Feature**: "a feature of
X is a Prop that X implies." This is a definition (stipulation about what
"feature" means), not a thesis (assertion of substantive truth).

Compare:
- L10 primitive: Predication thesis (substantive claim).
- L21 primitive: Feature definition (stipulation).

Both encodings derive Q1; L21 relocates the primitive deeper, from claim
to definition. -/

end RET.Philosophy.FeatureImplication
