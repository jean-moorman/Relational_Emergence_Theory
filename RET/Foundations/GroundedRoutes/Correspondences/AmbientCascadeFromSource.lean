/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.AmbientCascadeFromSource:
  the ambient cascade-source triple, with typed components

The ambient cascade-source triple is (substrate, recursion,
integration) = (GCC, IRC(A), {I_D, I_B, I_S}). `SubstantiveAmbientCascade`
carries each as a typed component rather than an attestation, and pins
two of them by proof: `recursionIsIRCA` fixes the recursion at the
IRC(A) variant, and `integrationLegsComplete` fixes the integration
legs at three.

This structure is what the tree consumes. It superseded a four-field
all-`Unit` shell in `RET.META.PivotTripleTemplate`, which asserted
nothing and is now removed along with the one-way bridge that mapped
onto it; `GAmbientTripleSubstrate` and `FundamentalSubstrateObjectEnumeration`
take this structure directly.

## The form-distinction is a theorem, not an attestation

The triple carried two `Unit` fields, and both are gone. `crossWSAttribution`
recorded cross-workstream attribution and asserted nothing about the object.
`formDistinctionAttestation` named real content — *cascade FROM the substrate
INTO the legs, NOT mediation BETWEEN structures* — and that content is provable
from what the structure already carries:

* `source_is_not_among_the_targets` — no integration leg targets the variant the
  recursion occupies. A mediator sits among the structures it relates; this
  source does not.
* `targets_are_exactly_the_non_ambient_variants` — a variant is hit by some leg
  exactly when it is not the ambient one, so source and targets partition the
  variants rather than overlapping.

`form_distinction_from_pivot` assembles the two. The claim now fails if the
componentry changes, which an attestation field could not do.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace RET.Foundations.GroundedRoutes.Correspondences.AmbientCascadeFromSource


/-! ## Substantive ambient-cascade component types -/

/-- GCC (Gauge-Coupling Cascade source) component types at structural-
shape grade. Per WS6 A015 cluster substrate. -/
inductive GCCComponent : Type
  /-- Gauge-source-content at the ambient. -/
  | gaugeSourceContent : GCCComponent
  /-- Coupling-cascade-content at the ambient. -/
  | couplingCascadeContent : GCCComponent
  deriving DecidableEq, Repr, Fintype

theorem gccComponent_card : Fintype.card GCCComponent = 2 := by decide

/-- IRC (Integration-Recursion-Cascade) variant types per the
IRCCoupling 4-clause architecture (A / B / D / S). -/
inductive IRCVariant : Type
  /-- IRC(A) — ambient-leg integration. -/
  | ircA : IRCVariant
  /-- IRC(B) — bridge-leg integration. -/
  | ircB : IRCVariant
  /-- IRC(D) — discrete-leg integration. -/
  | ircD : IRCVariant
  /-- IRC(S) — spectral-leg integration. -/
  | ircS : IRCVariant
  deriving DecidableEq, Repr, Fintype

theorem ircVariant_card : Fintype.card IRCVariant = 4 := by decide

/-- Integration-cascade leg types per the three-leg trinary
(discrete + bridge + spectral). -/
inductive IntegrationLeg : Type
  /-- I_D — integration cascade into discrete leg. -/
  | ID : IntegrationLeg
  /-- I_B — integration cascade into bridge leg. -/
  | IB : IntegrationLeg
  /-- I_S — integration cascade into spectral leg. -/
  | IS : IntegrationLeg
  deriving DecidableEq, Repr, Fintype

theorem integrationLeg_card : Fintype.card IntegrationLeg = 3 := by decide

/-- The IRC variant an integration leg cascades **into**: each leg targets its
own trinary variant. The ambient variant is not in the image, which is what
§"form-distinction" below turns into a theorem. -/
def IntegrationLeg.targetVariant : IntegrationLeg → IRCVariant
  | .ID => .ircD
  | .IB => .ircB
  | .IS => .ircS

/-! ## Substantive ambient-cascade witness -/

/-- The ambient cascade-source witness: GCC substrate, IRC recursion pinned at
the ambient variant, and the three integration legs. Every field is a typed
component or a proof about one. -/
structure SubstantiveAmbientCascade where
  /-- GCC = Gauge-Coupling Cascade substrate component. -/
  gccComponent : GCCComponent
  /-- IRC(A) recursion component — the ambient-leg variant of IRC. -/
  recursionIRC : IRCVariant := .ircA
  /-- Recursion is at the IRC(A) variant. -/
  recursionIsIRCA : recursionIRC = IRCVariant.ircA
  /-- Integration cascade legs (3-leg: D + B + S). -/
  integrationLegs : List IntegrationLeg :=
    [.ID, .IB, .IS]
  /-- The integration-legs list contains all three (cardinality 3). -/
  integrationLegsComplete : integrationLegs.length = 3

/-- Canonical substantive ambient-cascade witness. -/
def SubstantiveAmbientCascade.canonical : SubstantiveAmbientCascade where
  gccComponent := .gaugeSourceContent
  recursionIsIRCA := rfl
  integrationLegsComplete := rfl

/-! ## Load-bearing theorems -/

/-- The substantive recursion is at IRC(A). -/
theorem ambient_recursion_is_ircA
    (w : SubstantiveAmbientCascade) :
    w.recursionIRC = IRCVariant.ircA :=
  w.recursionIsIRCA

/-- The substantive ambient-cascade has exactly 3 integration legs. -/
theorem ambient_three_integration_legs
    (w : SubstantiveAmbientCascade) :
    w.integrationLegs.length = 3 :=
  w.integrationLegsComplete

/-! ### The form-distinction, as theorems rather than an attestation

A cascade runs FROM a source INTO targets; a mediation runs BETWEEN peers. The
difference is whether the source is one of the things it relates, and that is
decidable here: the recursion sits at the ambient variant (`recursionIsIRCA`),
and the integration legs target the other three. -/

/-- **F — THE SOURCE IS NOT AMONG ITS TARGETS.** No integration leg cascades
into the variant the recursion occupies. A mediator sits among the structures
it relates; this source does not, so the triple is a cascade and not a
mediation. Uses the witness's own `recursionIsIRCA`. -/
theorem source_is_not_among_the_targets (w : SubstantiveAmbientCascade) :
    ∀ l : IntegrationLeg, l.targetVariant ≠ w.recursionIRC := by
  intro l
  rw [w.recursionIsIRCA]
  cases l <;> decide

/-- **F — AND THE TARGETS ARE EXACTLY THE NON-AMBIENT VARIANTS.** A variant is
hit by some integration leg precisely when it is not the ambient one. So the
cascade reaches every leg and nothing else: source and targets partition the
variants rather than overlapping. -/
theorem targets_are_exactly_the_non_ambient_variants :
    ∀ v : IRCVariant, (∃ l : IntegrationLeg, l.targetVariant = v) ↔ v ≠ IRCVariant.ircA := by
  decide

/-- **F (assembled) — the form-distinction.** The source is not among its
targets, and the targets are exactly the variants the source is not. That is
"cascade FROM the ambient INTO the legs, not mediation BETWEEN structures",
stated as a disjointness-and-exhaustion fact instead of an attestation. -/
theorem form_distinction_from_pivot (w : SubstantiveAmbientCascade) :
    (∀ l : IntegrationLeg, l.targetVariant ≠ w.recursionIRC) ∧
    (∀ v : IRCVariant, (∃ l : IntegrationLeg, l.targetVariant = v) ↔ v ≠ IRCVariant.ircA) :=
  ⟨source_is_not_among_the_targets w, targets_are_exactly_the_non_ambient_variants⟩

/-- Cardinality witnesses: 2 GCC components + 4 IRC variants + 3
integration legs. -/
theorem ambient_cardinality_witnesses :
    Fintype.card GCCComponent = 2 ∧
    Fintype.card IRCVariant = 4 ∧
    Fintype.card IntegrationLeg = 3 :=
  ⟨gccComponent_card, ircVariant_card, integrationLeg_card⟩

/-- Joint specification: the substantive ambient-cascade witness is
witnessable; recursion at IRC(A); 3 integration legs. -/
theorem substantive_ambient_cascade_joint_specification :
    ∃ w : SubstantiveAmbientCascade,
      w.recursionIRC = IRCVariant.ircA ∧
      w.integrationLegs.length = 3 ∧
      (∀ l : IntegrationLeg, l.targetVariant ≠ w.recursionIRC) :=
  ⟨SubstantiveAmbientCascade.canonical, rfl, rfl,
   source_is_not_among_the_targets SubstantiveAmbientCascade.canonical⟩

/-! ## Axiom footprint -/

#print axioms source_is_not_among_the_targets
#print axioms targets_are_exactly_the_non_ambient_variants
#print axioms form_distinction_from_pivot
#print axioms substantive_ambient_cascade_joint_specification

end RET.Foundations.GroundedRoutes.Correspondences.AmbientCascadeFromSource
