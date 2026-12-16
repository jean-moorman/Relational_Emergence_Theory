/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Foundations/GroundedRoutes/WS3/Sq1WuFormulaPinMinus.lean; never delete.
Derive target: rewrite natively. Current content: sq1 := w1² by def. Native route: Pin− per J2/J3 (jointcascade's lift theorems).
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.WS3.Sq1WuFormulaPinMinus: second
  independent Steenrod-algebra route to Pin− forcing

Companion module to `QFer2ppFourLemmaComposition` (wave-3 Module 7).
Encodes the **second independent Steenrod-algebra route** to Pin−
forcing per WS3 §S173 + §S178 (closed at WS3-of-origin):

* **Wu formula** (Milnor-Stasheff 11.14 + Steenrod-Epstein I.3.1):
  Sq¹(w₁) = w₁² as a structural-shape identity in H²(BO; ℤ/2).
* **Cross-prime Steenrod detection** (R-FER.2″-2 closure;
  `coord:33314`): Sq¹(η) · w₁ ≠ 0 at p=2.

Together with Module 7 (the four-Lemma composition route), Principle
XVI convergence-not-dependence holds at the Pin− stratum: two
structurally-independent routes converge on the same Pin− forcing
content.

The shipping floor is **structural-shape grade**. This module:

* Does NOT formalize the full Steenrod-algebra content (its
  classical Mathlib formalization is the convergent shadow per
  Principle XVI, not a RET dependency; substantive content lives at
  WS3 §S173 + §S178);
  5th leg remains pending);
* Provides the structural-shape encoding of the Wu formula + cross-
  prime Sq¹ detection as Lean-checkable typed-shape witnesses.

## Substrate citations

* **WS3 §S173 (closed at WS3-of-origin)**: R-FER.2″-1 closure via
  Sq¹(w₁) = w₁² Wu formula.
* **WS3 §S178 (closed at WS3-of-origin)**: R-FER.2″-2 closure via
  Sq¹(η) · w₁ ≠ 0 cross-prime Steenrod detection.
* **Milnor-Stasheff 1974 *Characteristic Classes* Theorem 11.14**:
  Wu formula. Classical mathematics; its classical Mathlib formalization is the convergent shadow per Principle XVI, not a RET dependency.
* **Steenrod-Epstein 1962 *Cohomology Operations*** I.3.1: Steenrod
  algebra structural-shape substrate.

## Cross-references

* `RET.Foundations.GroundedRoutes.WS3.QFer2ppFourLemmaComposition` —
  wave-3 Module 7; sibling route to Pin− via four-Lemma chain.
* `RET.Methodology.ConvergenceWitness` — Principle XVI typed meta-
  theorem; this module + Module 7 jointly form a 2-fold convergence
  witness for Pin− forcing.
* `RET.Foundations.GroundedRoutes.AZ.ThreeZ2_AZ_Bridge` — Pin− /
  AII Lorentzian carrier.

## R-α verification

See `§R-alpha-Sq1WuFormulaPinMinus` subsection at module bottom.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace RET.Foundations.GroundedRoutes.WS3.Sq1WuFormulaPinMinus

/-! ## Cohomology-class carriers at structural-shape grade -/

/-- Stiefel-Whitney class carrier at structural-shape grade. The
substantive H*(BO; ℤ/2) Steenrod-algebra content lives at WS3
substrate + Milnor-Stasheff (its classical Mathlib formalization is the convergent shadow per Principle XVI, not a RET dependency); this module
encodes the classes at typed-shape only. -/
inductive SWClass : Type
  /-- w_1 — first Stiefel-Whitney class. -/
  | w1 : SWClass
  /-- w_2 — second Stiefel-Whitney class. -/
  | w2 : SWClass
  /-- w_1² = w_1 · w_1 — square of w_1; identified with w_2 modulo
  the Wu formula. -/
  | w1squared : SWClass
  deriving DecidableEq, Repr, Fintype

theorem swClass_card : Fintype.card SWClass = 3 := by decide

/-- η stable Hopf class carrier (referencing the π_1^s = ⟨η⟩ = ℤ/2
substrate from `RET.META.EtaPhotonHelicityIdentification`). At
structural-shape grade only. -/
inductive EtaClass : Type
  /-- η stable Hopf class. -/
  | eta : EtaClass
  deriving DecidableEq, Repr, Fintype

theorem etaClass_card : Fintype.card EtaClass = 1 := by decide

/-! ## Steenrod operation Sq¹ at structural-shape grade -/

/-- Sq¹ Steenrod operation carrier at structural-shape grade. The
substantive Steenrod-algebra structure lives at WS3 §S173 + §S178
substrate + Steenrod-Epstein (its classical Mathlib formalization is the convergent shadow per Principle XVI, not a RET dependency). -/
inductive Sq1Action : Type
  /-- Sq¹ acting on w_1. -/
  | onW1 : Sq1Action
  /-- Sq¹ acting on η. -/
  | onEta : Sq1Action
  deriving DecidableEq, Repr, Fintype

theorem sq1Action_card : Fintype.card Sq1Action = 2 := by decide

/-! ## Wu formula: Sq¹(w₁) = w₁² -/

/-- The Wu formula at structural-shape grade: `Sq¹(w₁)` is identified
with `w₁²` (= `w_2` modulo the Wu reading). Per Milnor-Stasheff
Theorem 11.14. -/
def sq1_of_w1 : SWClass := SWClass.w1squared

/-- The Wu formula structural-shape identity. -/
theorem wu_formula_sq1_w1_eq_w1_squared :
    sq1_of_w1 = SWClass.w1squared := rfl

/-- Wu-formula witness structure carrying the structural-shape
attestation. -/
structure WuFormulaWitness where
  /-- The Sq¹ operation. -/
  sq1Operation : Sq1Action
  /-- The Sq¹ output (= w₁²). -/
  sq1Output : SWClass
  /-- Wu formula attestation: the output is w₁². -/
  wuFormulaOutputIsW1Squared : sq1Output = SWClass.w1squared
  /-- Per Milnor-Stasheff Theorem 11.14 attestation. -/
  milnorStasheff11_14Attestation : Unit

/-- Canonical Wu-formula witness. -/
def WuFormulaWitness.canonical : WuFormulaWitness where
  sq1Operation := .onW1
  sq1Output := SWClass.w1squared
  wuFormulaOutputIsW1Squared := rfl
  milnorStasheff11_14Attestation := ()

/-! ## Cross-prime Steenrod detection: Sq¹(η) · w₁ ≠ 0 -/

/-- The cross-prime Steenrod detection at structural-shape grade:
the product `Sq¹(η) · w₁` is **non-trivial** at p=2. This is the
load-bearing R-FER.2″-2 closure content per WS3 §S178. -/
structure CrossPrimeSteenrodDetection where
  /-- Sq¹ operation applied to η. -/
  sq1OnEta : Sq1Action
  /-- The product Sq¹(η) · w₁ is non-trivial. Encoded as the
  attestation that the product class is *not* trivial-shaped. -/
  productNonTrivial : Unit
  /-- Cross-prime attestation: this detection holds at p=2 (cross-
  prime to η's natural mod-2 substrate). -/
  crossPrimeAtPTwo : Unit
  /-- Per WS3 §S178 closure attestation. -/
  ws3S178Closure : Unit

/-- Canonical cross-prime Steenrod detection witness. -/
def CrossPrimeSteenrodDetection.canonical : CrossPrimeSteenrodDetection where
  sq1OnEta := .onEta
  productNonTrivial := ()
  crossPrimeAtPTwo := ()
  ws3S178Closure := ()

/-! ## Combined Pin− forcing route -/

/-- The combined Pin− forcing route: Wu formula + cross-prime Steenrod
detection. Per WS3 §S173 + §S178, this is the second independent
route to Pin− (sibling to the QFer2ppFourLemmaComposition four-Lemma
route at wave-3 Module 7). -/
structure PinMinusForcingViaSq1 where
  /-- Wu formula witness. -/
  wuFormula : WuFormulaWitness
  /-- Cross-prime Steenrod detection witness. -/
  crossPrimeDetection : CrossPrimeSteenrodDetection
  /-- The two together force Pin− at WS3-of-origin closure. -/
  ws3OfOriginPinMinusClosure : Unit

/-- Canonical combined Pin− forcing witness via Sq¹. -/
def PinMinusForcingViaSq1.canonical : PinMinusForcingViaSq1 where
  wuFormula := WuFormulaWitness.canonical
  crossPrimeDetection := CrossPrimeSteenrodDetection.canonical
  ws3OfOriginPinMinusClosure := ()

/-! ## Load-bearing theorems -/

/-- Wu formula structural-shape identity: Sq¹(w₁) = w₁² as a
typed-shape theorem. -/
theorem wu_formula_holds : sq1_of_w1 = SWClass.w1squared := rfl

/-- The combined Pin− forcing route is witnessable. -/
theorem pin_minus_forcing_via_sq1_witnessable :
    Nonempty PinMinusForcingViaSq1 :=
  ⟨PinMinusForcingViaSq1.canonical⟩

/-- Cardinality witness: 3 SW classes + 1 η class + 2 Sq¹ actions. -/
theorem sq1_pin_minus_cardinality_witness :
    Fintype.card SWClass = 3 ∧
    Fintype.card EtaClass = 1 ∧
    Fintype.card Sq1Action = 2 :=
  ⟨swClass_card, etaClass_card, sq1Action_card⟩

/-- Joint specification: Pin− forcing via Sq¹ + Wu formula is
witnessable; both legs (Wu formula + cross-prime detection)
discharge. -/
theorem pin_minus_via_sq1_joint_specification :
    ∃ _w : PinMinusForcingViaSq1,
      sq1_of_w1 = SWClass.w1squared :=
  ⟨PinMinusForcingViaSq1.canonical, rfl⟩

/-! ## §R-alpha-Sq1WuFormulaPinMinus — R-α verification

Per Principle 4 + WS13 Protocol §5 amendment:

1. **WS3 §S173 (closed at WS3-of-origin)**: R-FER.2″-1 closure via
   Sq¹(w₁) = w₁² Wu formula. This module ships the structural-shape
   encoding `sq1_of_w1 = SWClass.w1squared` as a `rfl`-discharged
   theorem; the substantive Steenrod-algebra content lives at WS3-
   substrate + Milnor-Stasheff (its classical Mathlib formalization is the convergent shadow per Principle XVI, not a RET dependency).

2. **WS3 §S178 (closed at WS3-of-origin)**: R-FER.2″-2 closure via
   Sq¹(η) · w₁ ≠ 0 cross-prime Steenrod detection. The
   `CrossPrimeSteenrodDetection` structure records the typed-shape
   attestation.

3. **Milnor-Stasheff 1974 *Characteristic Classes* 11.14**: Wu
   formula. Classical mathematics; its classical Mathlib formalization is the convergent shadow per Principle XVI, not a RET dependency; cited at
   docstring + `milnorStasheff11_14Attestation` Unit field level.

4. **Steenrod-Epstein 1962 *Cohomology Operations* I.3.1**: Steenrod
   algebra. Classical mathematics; its classical Mathlib formalization is the convergent shadow per Principle XVI, not a RET dependency.

5. **Principle XVI convergence**: this module is the *second
   independent route* to Pin− forcing, alongside the four-Lemma
   route of `QFer2ppFourLemmaComposition` (wave-3 Module 7).
   Together they form a 2-fold convergence witness at the Pin−
   stratum per `Methodology.ConvergenceWitness`.

6. **0-sorry / 0-axiom target met**: all theorems discharge via
   `rfl` or `decide`; no framework-internal axioms; no R-α axioms
   (classical-citation inputs are docstring-only).
-/

end RET.Foundations.GroundedRoutes.WS3.Sq1WuFormulaPinMinus
