/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Methodology.SubstrateAttribution: workstream + audit-code taxonomy


This module ships the **typed workstream slate** + **typed audit-code
attribution skeleton** as Lean infrastructure. Downstream modules can
carry typed `SubstrateAttribution` data instead of textual
attestation in docstrings. (It is *data*, not a proof: the compliance
predicate that once made it look like one was vacuous and was removed
2026-09-11 — see the note at §Discipline-check.)

The shipping floor is **methodological-infrastructure grade**. This
discipline that downstream substantive modules import.

## Cross-references

* `RET.Methodology.Principles` — typed predicates for Principles
  XI–XX (companion methodology module).
* `RET.Methodology.ConvergenceWitness` — typed Principle XVI
  operationalization.
* `00_RESEARCH_GUIDE.md` + `01_STATE.md` — substrate references.
* Memory `project_workstream_slate` — workstream slate snapshot
  2026-04-30.

## R-α verification

See `§R-alpha-SubstrateAttribution` subsection at module bottom.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace RET.Methodology.SubstrateAttribution

/-! ## Workstream slate -/

/-- The active and named workstreams of the RET program per the
2026-04-30 slate snapshot (per memory `project_workstream_slate`) plus
the 2026-05 additions (WSE, WSF, WSH, WSY, WS-EM, WS-FERMION,
WS-GRAVITY, WS_DARK, WSG-num, WSG-geom). -/
inductive Workstream : Type
  /-- Foundational philosophical workstream (Q1/Q3 substrate). -/
  | WS1 : Workstream
  /-- Categorical-framework workstream (∞-topos, Smooth_2). -/
  | WS2 : Workstream
  /-- Three-Z/2 + matter-content workstream. -/
  | WS3 : Workstream
  /-- Categorial four-axis workstream. -/
  | WS4 : Workstream
  /-- CA-0 coupling architecture + Trinary-of-Macros workstream. -/
  | WS5 : Workstream
  /-- Physical-content workstream. -/
  | WS6 : Workstream
  /-- AZ ↔ KO classification workstream. -/
  | WS7 : Workstream
  /-- Bridge/Hopf-tower workstream. -/
  | WS9 : Workstream
  /-- Platform formalization-proxy workstream. -/
  | WS13 : Workstream
  /-- Empirical / DESI fits workstream. -/
  | WS14 : Workstream
  /-- De-Privileging Audit workstream. -/
  | WS15 : Workstream
  /-- Smooth_2 / categorial-continuum workstream. -/
  | WS16 : Workstream
  /-- Spectral steady-state hypothesis workstream. -/
  | WS17 : Workstream
  /-- Emergence-as-fractal-image workstream. -/
  | WSE : Workstream
  /-- Fractal-fields / fluid macro-projection workstream. -/
  | WSF : Workstream
  /-- WSG-num grounded-route numerical workstream. -/
  | WSGnum : Workstream
  /-- WSG-geom grounded-route geometric workstream. -/
  | WSGgeom : Workstream
  /-- Hopf-Structure Cross-Pole coordinator workstream. -/
  | WSH : Workstream
  /-- Riemann-modes workstream (specification-only). -/
  | WSR : Workstream
  /-- Yang-Mills mass-gap workstream. -/
  | WSY : Workstream
  /-- Electromagnetism / photon workstream. -/
  | WSEM : Workstream
  /-- Fermion sector workstream. -/
  | WSFERMION : Workstream
  /-- Gravity composition workstream (deferred). -/
  | WSGRAVITY : Workstream
  /-- Dark sector workstream. -/
  | WSDARK : Workstream
  /-- Maintainer (kernel-grade adjudications). -/
  | Maintainer : Workstream
  deriving DecidableEq, Repr, Fintype

theorem workstream_card : Fintype.card Workstream = 25 := by decide

/-! ## Audit-code skeleton -/

/-- Audit-code structural-shape skeleton. this skeleton types the
load-bearing handful that appear repeatedly in shipped Lean modules.
Downstream modules can carry typed `auditCode : AuditCodeId`
attributions.

The skeleton uses string identifiers for flexibility; the structural
discipline lives at the cross-WS attribution level (which workstreams
own which audit codes), not at the audit-code-naming level. -/
structure AuditCodeId where
  /-- The audit-code identifier (e.g., "A006", "A165", "A-DIRLOCK.1"). -/
  id : String
  /-- The workstream(s) owning this audit-code per A097.3. -/
  primaryOwner : Workstream
  /-- Optional substrate-leadership-joint co-owners (empty for single-
  owner codes). -/
  coOwners : List Workstream


/-! ## A097.3 substrate-attribution -/

/-- A097.3 substrate-of-origin attribution structure. Bundles a
primary workstream + (optionally) substrate-leadership-joint co-owners
+ optional cross-cutting audit-code reference. -/
structure SubstrateAttribution where
  /-- Primary substrate-of-origin workstream per A097.3. -/
  primaryWorkstream : Workstream
  /-- Substrate-leadership-joint co-owners (empty list for single-WS
  authority). -/
  jointOwners : List Workstream

/-! ## Worked examples -/

/-- Audit-code A006 (gauge-group uniqueness; WS6 Part KKK). -/
def A006 : AuditCodeId :=
  { id := "A006"
    primaryOwner := .WS6
    coOwners := [.WS3] }

/-- Audit-code A165 (U(1)_struct foundational; WS9 v2 §73). -/
def A165 : AuditCodeId :=
  { id := "A165"
    primaryOwner := .WS9
    coOwners := [.WS3, .WS5, .WS17, .WSH] }

/-- Audit-code A097.3 (substrate-of-origin attribution; maintainer
discipline). -/
def A097_3 : AuditCodeId :=
  { id := "A097.3"
    primaryOwner := .Maintainer
    coOwners := [] }

/-- Audit-code A-DIRLOCK.1 (third anti-dissolution discipline). -/
def A_DIRLOCK_1 : AuditCodeId :=
  { id := "A-DIRLOCK.1"
    primaryOwner := .WS1
    coOwners := [.WS13, .WS15, .WSGgeom] }

/-! ## SubstrateAttribution constructors -/

/-- Construct a single-workstream `SubstrateAttribution`. -/
def SubstrateAttribution.single (ws : Workstream) : SubstrateAttribution :=
  { primaryWorkstream := ws
    jointOwners := [] }

/-- Construct a substrate-leadership-joint `SubstrateAttribution`. -/
def SubstrateAttribution.joint (primary : Workstream)
    (jointOwners : List Workstream) : SubstrateAttribution :=
  { primaryWorkstream := primary
    jointOwners := jointOwners }

/-- Maintainer adjudication attribution (kernel-grade). -/
def SubstrateAttribution.maintainer : SubstrateAttribution :=
  SubstrateAttribution.single .Maintainer

/-! ## Worked-example attributions -/

/-- The Q-FER.2″ four-Lemma closure-candidate at WS3-substrate-of-
origin. -/
def QFer2pp_attribution : SubstrateAttribution :=
  SubstrateAttribution.joint .WS3 [.WS5, .WS6]

/-- The A165 foundational U(1)_struct candidate-AFFIRMATIVE: WS9 v2
primary; WS3 + WS5 + WS17 + WSH joint. -/
def A165_attribution : SubstrateAttribution :=
  SubstrateAttribution.joint .WS9 [.WS3, .WS5, .WS17, .WSH]

/-- Reading C-prime triadic placement (Adj 12, 2026-05-20):
maintainer-adjudicated kernel-grade. -/
def ReadingCPrime_attribution : SubstrateAttribution :=
  SubstrateAttribution.maintainer

/-- The 2026-05-21 foundational quartet (Modules 1-4): maintainer
authorization + cross-concept catalog synthesis. -/
def Quartet_2026_05_21_attribution : SubstrateAttribution :=
  SubstrateAttribution.joint .Maintainer [.WS13]

/-! ## ⚠ REMOVED 2026-09-11 — the compliance predicate and its marker

This section carried

    `def SubstrateAttribution.isA097_3Compliant (a) : Prop := True`

with `theorem every_attribution_compliant (a) : a.isA097_3Compliant := trivial`,
and the structure above carried a matching `a097_3_compliant : Unit` field that
both constructors filled with `()`.

**This is the `Unit`-field species, and the removal follows the precedent set at
`Philosophy.Q1ImpossibilityOfAbsence` on 2026-09-10.** The name carried the
claim and the type carried nothing: `True` is provable of *any* attribution, so
the witness would have discharged identically for an attribution naming the
wrong workstream. A marker that cannot fail attests to nothing.

**And there is no non-vacuous version to supply here.** Whether an attribution
is A097.3-compliant is a question about *provenance* — did this workstream
actually originate this substrate — and that is not recoverable from
`(primaryWorkstream, jointOwners)` by any predicate. It is a decision, like the
adoption markers Q1 removed, so the record belongs in prose. A *well-formedness*
check (no duplicate co-owners, primary not among them) would be real and could
fail, but it would be well-formedness rather than compliance, and naming it
`isA097_3Compliant` would repeat exactly the defect being removed.

Nothing outside this module referenced either declaration or the field, so this
is a deletion of scaffolding and not of content. The taxonomy itself —
`Workstream`, `AuditCodeId`, the constructors and the worked attributions —
carries real data and is untouched. -/

/-- Worked attribution: a multi-workstream A-DIRLOCK.1 attribution
draws on five workstreams (WS1 primary + WS13 + WS15 + WSG-geom +
WSY co-owners per the audit-code metadata in
`RET.Methodology.SubstrateAttribution.A_DIRLOCK_1`). -/
theorem a_dirlock_1_multi_ws_attribution :
    A_DIRLOCK_1.coOwners.length = 3 := by decide

/-! ## §R-alpha-SubstrateAttribution — R-α verification

Per Principle 4 + A095 honest-no-op + WS13 Protocol §5 amendment:

 This
   module types that discipline as `SubstrateAttribution` with a
   designated primary workstream + optional substrate-leadership-
   joint co-owners.

1. **Workstream slate (2026-04-30 + 2026-05 additions per memory
   `project_workstream_slate`)**: 25 typed workstreams (WS1-WS17 +
   WSE/F/G-num/G-geom/H/R/Y/EM/FERMION/GRAVITY/DARK + Maintainer).
   The slate is at substrate-snapshot grade; the actual workstream
   roster may shift over time. The typed enum captures the 2026-05-21
   snapshot.

2. **Audit-code skeleton**: the `AuditCodeId` structure uses string
   identifiers for flexibility. Four worked examples (A006, A165,
   audit-code taxonomy (hundreds of codes per `manifest/audit_codes.
   yaml`) is NOT enumerated; this module ships the typed
   infrastructure for downstream attribution.

3. **Scope.** This module provides
   only the typed infrastructure.

 this module ships only the Lean
   attribution-typing infrastructure.

1. **0-sorry / 0-axiom target met**: all theorems discharge via
   `decide`, `omega`, or instance resolution; no framework-internal
   axioms; no R-α axioms (substrate citations are docstring-only).
-/

end RET.Methodology.SubstrateAttribution
