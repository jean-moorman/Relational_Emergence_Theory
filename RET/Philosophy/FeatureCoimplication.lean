/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.FeatureCoimplication — Feature-as-coimplication reading

The second of four feature-first encodings. A **feature of X** is a
proposition that *implies* X — a *ground*, *sufficient condition*, or
*determiner* of X.

## Decoding

Where the implication reading (L21) treats features as *consequences* of
X (P that X implies), the coimplication reading treats features as
*causes* of X (P that imply X). The arrow is reversed.

Philosophically, this captures a *grounding* notion of feature:
"P is a feature of X" reads as "P determines X." For Nothing under this
reading, a "feature" would be something that grounds Nothing — and the
privative thesis "Nothing has no features" reads as "Nothing has no
grounds."

The coimplication reading has a distinctive property: every X has
*itself* as a trivial coimplication feature (X → X is the identity
implication). So Predication holds **unconditionally** — every X is
its own ground, without needing X to be asserted.

This makes Privation in the coimplication reading structurally
impossible: there's no candidate X for which "no ground exists,"
because X always self-grounds.

## Encoding

* `Feature X` — a Prop P with a coimplication witness `P → X`.
* `Feature.selfGround X` — the trivial feature (X → X, the identity).
* `BearsFeature X := Nonempty (Feature X)` — derived structurally.
* `Predication` — unconditional theorem: every X has at least the
  self-grounding feature.
* `Coimplication_is_a_Feature` — constructor: any P → X gives a Feature.

## Relationship to L21

L21 (implication reading) and L22 (this module) are **dual** in the
arrow direction:

| | L21 implication | L22 coimplication |
|---|----------------|-------------------|
| Feature | `X → property` | `property → X` |
| Trivial witness | `X → True` | `X → X` |
| Predication | conditional on X | unconditional |
| Privative thesis | "X has no consequences" | "X has no grounds" (impossible) |
| Q1 in this reading | refutes X under Privation | refutes Privation itself |

The implication reading is the "natural" one for RET because it matches
the impossibility-of-absence reasoning. The coimplication reading is a
**dual perspective** that exhibits a different structural fact: every X
self-grounds, so ungroundedness is structurally impossible.

## R-α discipline

Ships with **0 sorry, 0 framework-internal axioms**. Lean core only.

## References

* L21 `RET.Philosophy.FeatureImplication` — the dual reading.
* L24 `RET.Philosophy.FeatureBundle` — the universalizing bundle.
* `00_RESEARCH_GUIDE.md` Part I — *The Impossibility of Absence*.
-/

namespace RET.Philosophy.FeatureCoimplication

/-! ## Feature as coimplication -/

/-- A **feature** of X (coimplication reading) is a proposition that
implies X. Features are *grounds*, *sufficient conditions*, or
*determiners* of X. -/
structure Feature (X : Prop) where
  property : Prop
  grounds : property → X

/-- The trivial self-grounding feature: X implies itself. -/
def Feature.selfGround (X : Prop) : Feature X :=
  ⟨X, fun hx => hx⟩

/-- The vacuous False-grounding feature: False implies anything. -/
def Feature.vacuous (X : Prop) : Feature X :=
  ⟨False, fun hf => hf.elim⟩

/-! ## BearsFeature, derived -/

/-- **BearsFeature.** X has a coimplication-feature iff at least one
ground exists. Derived structurally. -/
def BearsFeature (X : Prop) : Prop := Nonempty (Feature X)

/-! ## Predication, derived unconditionally -/

/-- **Predication (coimplication form, derived theorem).** Every X has
a coimplication-feature unconditionally — namely, X itself (via the
self-grounding identity).

This is **stronger** than L21's conditional Predication (`X → BearsFeature`).
In the coimplication reading, Predication holds without requiring X to
be asserted: X self-grounds regardless. -/
theorem Predication (X : Prop) : BearsFeature X :=
  ⟨Feature.selfGround X⟩

/-! ## Asserting coimplication is itself a feature -/

/-- Any coimplicative assertion P → X is itself a Feature of X. -/
def Coimplication_is_a_Feature {X P : Prop} (h : P → X) : Feature X :=
  ⟨P, h⟩

/-! ## Privation under coimplication is structurally impossible -/

/-- **Privation (coimplication form) is impossible.** "X has no
coimplication-features" contradicts the structural self-grounding fact.
There is no candidate X for which Privation can coherently hold. -/
theorem Privation_impossible (X : Prop) : ¬ ¬ BearsFeature X :=
  fun nbf => nbf (Predication X)

/-- **Q1 (coimplication form).** Under privation-of-grounds, immediate
contradiction (because Predication is unconditional). Unlike L21's Q1
which refutes X, this Q1 refutes the *privative hypothesis* itself —
no X can lack all grounds because X always self-grounds. -/
theorem Q1 (X : Prop) (noGrounds : ¬ BearsFeature X) : False :=
  noGrounds (Predication X)

/-! ## Witness models -/

/-- `True` is self-grounded. -/
example : BearsFeature True := Predication True

/-- `False` is self-grounded (vacuously: False → False holds). -/
example : BearsFeature False := Predication False

/-- Even a complicated proposition is self-grounded. -/
example (X : Prop) : BearsFeature X := Predication X

/-- A non-trivial coimplication: True → X for any True-prop. -/
example {X : Prop} (h : True → X) : Feature X :=
  Coimplication_is_a_Feature h

/-! ## Decoding remark

The coimplication encoding's content:

1. **Reversed arrow direction.** Features here are causes / grounds /
   sufficient conditions, not consequences. The reading captures "P
   determines X" rather than "X has property P."

2. **Unconditional Predication.** Every X self-grounds (X → X), so
   features always exist. Predication doesn't need X as hypothesis.

3. **Privation is structurally impossible.** The coimplication-form
   privative thesis "X has no grounds" contradicts the self-grounding
   trivial feature. No X can satisfy this Privation.

4. **Different argument structure from L21.** L21's Q1 refutes X under
   Privation; L22's "Q1" refutes Privation under structural Predication.
   Both routes establish "Privation is incoherent" but via different
   targets.

## Philosophical significance

The coimplication reading reveals that the impossibility-of-absence
move has a **dual aspect**: not just "Nothing characterizes itself
contradictorily as having no features (consequences)" but also "Nothing
cannot lack grounds because every Prop self-grounds."

Both readings show the privative move fails. The implication reading
captures the original argument's force (Privation + Predication
contradict); the coimplication reading captures a structural fact
(self-grounding is universal, so ungroundedness is impossible).

## What's primitive

Same status as L21: the primitive is the **structural definition of
Feature** (here, as P → X). This is a definition, not a thesis. -/

end RET.Philosophy.FeatureCoimplication
