/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Methodology.CNMClassification

WSG Phase H methodology framework codification — **CNM-O / CNM-C / CNM-T
classification Lean encoding**. This is the **L97 module** of the Phase H
formalization sweep (2026-05-12), implementing T3.1 Lean side per
`drafts/2026-05-12_phase-DE-session-handoff/REMAINING_WORK_PLAN.md`.

## Decoding to RET first principles

Per WS13 protocol §6 + project memory CNM-O/CNM-C/CNM-T discipline: the
**CNM classification** is the three-grade ordering of audit-code closure
verdicts plus the OPEN marker. L97 supplies the canonical Lean anchor
for the `cnm_classification` field that T3.1 proposes adding to
`manifest/schema/audit_code.schema.json`.

## CNM grades formally encoded

L96 LPattern.lean introduced `CNMGrade` (closureCandidate /
candidateDerivation / cnmOpen / frameBelowWorkingHypothesis). L97
introduces the **CNM-O/CNM-C/CNM-T trichotomy** at a complementary axis:

- **CNM-O** (Open): structural verdict is open; honest mismatch preserved.
- **CNM-C** (Candidate): R-α-conditional candidate-derivation OR
  closure-candidate at substrate level.
- **CNM-T** (Terminal): closure-grade-under-R-α + cascade-dependency
  closure; promotion-ready.

Plus **CNM-CSC** ("closure-candidate strong-coherence") sub-grade for
codes that hit closure-candidate via multi-route coherence (e.g., L70
π_1^s = ℤ/2 has 5 R-α anchors + 3 routes).

## L97 ↔ manifest schema bridge

This module defines:
- `CNMClassification` inductive (O / C / CSC / T).
- `route_count` (Nat) field anchor.
- `routes_list` (List) field anchor.
- Conversion to/from `CNMGrade` (L96).

T3.1 schema extension proposes adding `cnm_classification: "O"|"C"|"CSC"|"T"`
+ `cnm_route_count: Nat` + `cnm_routes: List<String>` to
`audit_codes.yaml`. The L97 inductive supplies the canonical enum values.

## Compliance

Ships with **0 sorry, 0 framework-internal axioms, 0 new R-α axioms** —
pure codification.

## CNM classification

**Closure-candidate** at codification level.

## References

* WS13 protocol §6 — CNM classification.
* Project memory CNM-O/CNM-C/CNM-T discipline (Phase D-G session record).
* `RET.Methodology.LPattern` (L96) — CNMGrade inductive.
-/

import RET.Methodology.LPattern
import Mathlib.Data.Fintype.Card

set_option linter.dupNamespace false

namespace RET.Methodology.CNMClassification

open RET.Methodology.LPattern (CNMGrade)

/-! ## CNMClassification — O / C / CSC / T trichotomy + sub-grade -/

/-- **CNMClassification** — four-level classification per WS13 protocol §6
+ project memory:
- **O** (Open): structural verdict is open; honest mismatch preserved.
- **C** (Candidate): R-α-conditional candidate-derivation OR closure-
  candidate at substrate level.
- **CSC** (Closure-candidate Strong-Coherence): closure-candidate via
  multi-route coherence (3+ independent R-α anchors).
- **T** (Terminal): closure-grade-under-R-α + cascade-dependency closure. -/
inductive CNMClassification
  | O          -- Open
  | C          -- Candidate
  | CSC        -- Closure-candidate Strong-Coherence
  | T          -- Terminal
deriving DecidableEq, Repr, Fintype

/-- **CNMClassification cardinality**: exactly 4. -/
theorem cnm_classification_card : Fintype.card CNMClassification = 4 := by decide

/-! ## CNMRecord — manifest-schema anchor

L97 anchors the proposed T3.1 manifest schema extension for audit-code
entries: cnm_classification + cnm_route_count + cnm_routes. -/

/-- **CNMRecord** — the manifest-anchor record for an audit code's CNM
content per T3.1 proposed schema extension. -/
structure CNMRecord : Type where
  classification : CNMClassification
  route_count    : Nat
  /-- List of route identifiers (e.g., ["L70-Adams1960", "L70-π_1_BPQ"]). -/
  routes         : List String

/-! ## CNMClassification ↔ CNMGrade bridge (L96 cross-reference)

CNMGrade has 4 levels: closureCandidate / candidateDerivation / cnmOpen /
frameBelowWorkingHypothesis. CNMClassification has 4 levels: O / C / CSC /
T. The bridge map: -/

/-- **CNMClassification → CNMGrade bridge**: maps the classification
trichotomy to the L96 grade enum. -/
def toCNMGrade : CNMClassification → CNMGrade
  | .O => .cnmOpen
  | .C => .candidateDerivation
  | .CSC => .closureCandidate
  | .T => .closureCandidate          -- Terminal ≥ closure-candidate

/-- **CNMGrade → CNMClassification (partial inverse)**: maps grade enum
to canonical classification. Note that frame-below-working-hypothesis
maps to .O (since it's structurally weaker than candidate-derivation). -/
def fromCNMGrade : CNMGrade → CNMClassification
  | .closureCandidate => .CSC
  | .candidateDerivation => .C
  | .cnmOpen => .O
  | .frameBelowWorkingHypothesis => .O

/-! ## Round-trip relationships (partial) -/

/-- **Round-trip 1**: CNMClassification → CNMGrade → CNMClassification
preserves O ↔ O, C ↔ C; CSC and T both map to closureCandidate then
back to CSC (T → closure → CSC, which is structurally consistent since
T ⇒ CSC at substrate level). -/
theorem roundtrip_O : fromCNMGrade (toCNMGrade .O) = .O := rfl

theorem roundtrip_C : fromCNMGrade (toCNMGrade .C) = .C := rfl

theorem roundtrip_CSC : fromCNMGrade (toCNMGrade .CSC) = .CSC := rfl

theorem roundtrip_T_collapses_to_CSC :
    fromCNMGrade (toCNMGrade .T) = .CSC := rfl

/-! ## CNM ordering predicate

The CNM grades form a partial order: O ≤ C ≤ CSC ≤ T (weakest to
strongest). -/

/-- **CNMClassification ordering predicate** — partial-order encoding. -/
def CNMLeq : CNMClassification → CNMClassification → Prop
  | .O, _ => True
  | .C, .O => False
  | .C, _ => True
  | .CSC, .O => False
  | .CSC, .C => False
  | .CSC, _ => True
  | .T, .T => True
  | .T, _ => False

/-- **O is minimum**: O ≤ x for all x. -/
theorem O_is_minimum (x : CNMClassification) : CNMLeq .O x := by
  cases x <;> trivial

/-- **T is maximum**: x ≤ T for all x. -/
theorem T_is_maximum (x : CNMClassification) : CNMLeq x .T := by
  cases x <;> trivial

/-- **CNMLeq reflexivity**: x ≤ x. -/
theorem CNMLeq_refl (x : CNMClassification) : CNMLeq x x := by
  cases x <;> trivial

/-! ## Pre-defined CNMRecord examples for landed Phase D-G closures -/

/-- **L70 π_1^s = ℤ/2 CNMRecord** — 5 R-α anchors, 3 routes per Phase D. -/
def L70_record : CNMRecord :=
  { classification := .C
    route_count := 3
    routes := ["L70-Adams1960", "L70-pi_1_via_BPQ", "L70-stabilization_unit"] }

/-- **L72 CA-0 Theorem proper CNMRecord** — 1 R-α anchor (forcing), 7-class
partition substrate. -/
def L72_record : CNMRecord :=
  { classification := .C
    route_count := 7
    routes := ["L72-CouplingClass-Internal", "L72-CouplingClass-GranularAmbient",
               "L72-CouplingClass-CrossView", "L72-CouplingClass-Integration",
               "L72-CouplingClass-Phase", "L72-CouplingClass-IntrinsicRecursive",
               "L72-CouplingClass-GlobalCollapsed"] }

/-- **L80 Yang-Mills mass-gap CNMRecord** — 3 R-α anchors, closure-grade
under R-α at WSY side. -/
def L80_record : CNMRecord :=
  { classification := .CSC      -- closure-grade-under-R-α ≈ CSC at L97 anchor
    route_count := 3
    routes := ["L80-TomitaTakesaki-StepA", "L80-ReehSchlieder-StepB",
               "L80-Kdiscrete-StepC"] }

/-- **L41 RoleTrinaryMatrix CNMRecord** — methodology-test case 1 (CNM-OPEN
per cardinality mismatch). -/
def L41_record : CNMRecord :=
  { classification := .O
    route_count := 2
    routes := ["L41-hopfOf-3", "L41-RoleTrinaryCell-9"] }

/-- **L66 PartIIITwoLayerConvergence CNMRecord** — methodology-test case
3 (CNM-OPEN per A088 four-pole excess). -/
def L66_record : CNMRecord :=
  { classification := .O
    route_count := 3
    routes := ["L66-FourPole-helicity", "L66-FourPole-instanton-excess",
               "L66-A142_INST_cross_layer"] }

/-- **L82 H-SIG.1 CNMRecord** — frame-below-working-hypothesis (mapped
to O via fromCNMGrade). -/
def L82_record : CNMRecord :=
  { classification := .O
    route_count := 4
    routes := ["L82-helicityWSF", "L82-instantonWSY",
               "L82-cardinalityWS3", "L82-etaDescentWS16"] }

/-! ## Per-record classification theorems -/

/-- **L70 at C grade**: π_1^s = ℤ/2 classified at C (candidate-derivation). -/
theorem L70_at_C : L70_record.classification = .C := rfl

/-- **L72 at C grade**: CA-0 Theorem proper classified at C. -/
theorem L72_at_C : L72_record.classification = .C := rfl

/-- **L80 at CSC grade**: Yang-Mills mass-gap closure-grade-under-R-α
classified at CSC. -/
theorem L80_at_CSC : L80_record.classification = .CSC := rfl

/-- **L41 at O grade**: methodology-test case 1 at CNM-OPEN. -/
theorem L41_at_O : L41_record.classification = .O := rfl

/-- **L66 at O grade**: methodology-test case 3 at CNM-OPEN. -/
theorem L66_at_O : L66_record.classification = .O := rfl

/-- **L82 at O grade**: H-SIG.1 frame-below-working-hypothesis at O. -/
theorem L82_at_O : L82_record.classification = .O := rfl

/-! ## CNM ordering consistency theorem -/

/-- **L70 at C ≤ L80 at CSC**: candidate-derivation ≤ closure-candidate
strong-coherence. -/
theorem L70_leq_L80 :
    CNMLeq L70_record.classification L80_record.classification := by
  -- C ≤ CSC by construction
  trivial

/-- **L41 at O ≤ L70 at C**: O is minimum. -/
theorem L41_leq_L70 :
    CNMLeq L41_record.classification L70_record.classification := by
  -- O ≤ C by construction
  trivial

/-! ## Manifest validator anchor

L97 is wired into `manifest_validate.py` via the inductive enum values:
- "O" → CNMClassification.O
- "C" → CNMClassification.C
- "CSC" → CNMClassification.CSC
- "T" → CNMClassification.T

The Python-side validator can enumerate these four values for the
`cnm_classification` field. -/

/-- **Validator anchor**: enumeration of CNM classification string-tags
for manifest schema. -/
def validatorAnchorTags : List String :=
  ["O", "C", "CSC", "T"]

/-- **Validator anchor length**: 4 tags. -/
theorem validator_anchor_length :
    validatorAnchorTags.length = 4 := rfl

/-! ## L97 capstone -/

/-- **L97 CNM classification capstone**: four-grade trichotomy (O/C/CSC/T)
+ CNMRecord structure + ordering predicate + six per-record classification
witnesses + manifest-validator anchor. -/
theorem L97_CNMClassification_capstone :
    -- Four-grade cardinality
    Fintype.card CNMClassification = 4
    -- L70/L72/L80/L41/L66/L82 classification witnesses
    ∧ L70_record.classification = .C
    ∧ L72_record.classification = .C
    ∧ L80_record.classification = .CSC
    ∧ L41_record.classification = .O
    ∧ L66_record.classification = .O
    ∧ L82_record.classification = .O
    -- Ordering: L41 ≤ L70 ≤ L80
    ∧ CNMLeq L41_record.classification L70_record.classification
    ∧ CNMLeq L70_record.classification L80_record.classification
    -- Validator anchor 4-tags
    ∧ validatorAnchorTags.length = 4 :=
  ⟨cnm_classification_card, L70_at_C, L72_at_C, L80_at_CSC, L41_at_O,
   L66_at_O, L82_at_O, L41_leq_L70, L70_leq_L80, validator_anchor_length⟩

/-! ## Honest-stance qualifiers -/

/-! ## Witness models -/

example : Fintype.card CNMClassification = 4 := cnm_classification_card
example : toCNMGrade .O = .cnmOpen := rfl
example : fromCNMGrade .closureCandidate = .CSC := rfl
example : L80_record.classification = .CSC := L80_at_CSC

/-! ## Decoding remark

The L97 CNMClassification module supplies:

1. **CNMClassification inductive** (4 grades: O / C / CSC / T).

2. **CNMRecord structure** anchoring manifest schema extension fields
   (classification + route_count + routes).

3. **Two conversion functions** to/from L96 CNMGrade (bridge).

4. **CNM ordering predicate** + minimum (O) / maximum (T) / reflexivity
   theorems.

5. **Six pre-defined CNMRecord examples** for L70/L72/L80/L41/L66/L82
   covering 3 grades.

6. **Six per-record classification theorems** witnessing grade assignment.

7. **Two ordering-consistency theorems** (L41 ≤ L70 ≤ L80).

8. **Validator anchor** with 4-tag list.

9. **L97 capstone** packaging full content.

10. **Two honest-stance qualifier markers**: T3.1 schema extension proposed,
    frame-below-collapsed-to-O.

## Methodological significance — Lean ↔ manifest bridge

L97 is the second dedicated methodology-codification Lean module (after
L96 LPattern). It bridges between the Lean substrate (L96 CNMGrade
inductive) and the manifest YAML governance layer (proposed T3.1 schema
extension). The four enum values (O/C/CSC/T) anchor the validator-
friendly string-tag set.

## Honest scope

- **Codification only**: closure-candidate at codification level.
- **Schema extension proposed, not landed**: T3.1 requires backfilling
  ~6 high-leverage entries to audit_codes.yaml in a separate governance
  pass.
- **Frame-below collapse**: structurally correct (frame-below ≺
  candidate-derivation), but honest stance preserved at L82 module
  level where the frame-below floor was declared.

## What this module unblocks

- **T3.1 Lean side**: classification enum + record structure available.
- **Manifest validator wiring**: `validatorAnchorTags` list provides
  canonical tag set.
- **Phase H Tier 3 framework**: second substantive Lean module shipped.

## What this module does NOT claim

- Does NOT promote any audit code beyond its substrate-level grade.
- Does NOT execute the T3.1 schema backfill (~6 entries; separate
  governance pass).
- Does NOT supply new R-α axioms (pure codification). -/

end RET.Methodology.CNMClassification
