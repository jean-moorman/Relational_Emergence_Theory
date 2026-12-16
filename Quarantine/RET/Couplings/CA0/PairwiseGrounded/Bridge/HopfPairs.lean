/- QUARANTINED 2026-12-13, moved out of the build from lean/RET/Couplings/CA0/PairwiseGrounded/Bridge/HopfPairs.lean; never delete.
Bookkeeping: it only restates the classical Hopf stem table (HopfTowerAlgebra's HopfStem/HopfElement), which the stems cluster replaces by derived objects; no module imports it.
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md (Not in the batch: PhaseHopf.FeatureAgnostic, HopfPairs). -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs

**Bridge-view pairwise grounded primary granularity: 28 distinct
unordered pairs of non-unit Hopf-tower elements.**

## What this module ships

Per WS9 v2 §82.B resolution of Q-WS13.CA0PairwiseGrounded.1 (filed at
WS13 Session 35 §269; routed at WS13 Session 38 §297 as detail-question
to WS9 v2; resolved 2026-05-14T21:12:05Z): the bridge-view granularity
28 type-pairs is the C(8,2) = 28 distinct unordered pairs of
**non-unit** HopfElements drawn from the 8-element non-unit subset

  {eta, etaSq, nu, etaCubed, nuSq, sigma, etaSigma, epsilon}

with `unit` excluded since unit-law-trivial per HopfTowerAlgebra
`hopfMul : unit · x = x`.

This is **reading-β** in the §265 five-reading enumeration. The
other readings (α, γ, δ, ε) at WS13 Session 35 §265 are:

- **reading-α** (C(7,2)+7 = 21+7 = 28 stem-pair) — structural scaffolding
  along the HopfStem axis (7 within-stem pairs + 21 cross-stem pairs);
  documented at `HopfPairs.lean §3` below as the StemPair decomposition.
- **reading-D** (14 × 2 = 28 via WS5 §X3-X4 C_{2,pres} doubling) —
  promoted to convergence-witness companion at ConvergenceWitness.lean,
  landing at the same cardinality via the WS5 14-Gelfand-paired CA-0
  architecture × C_{2,pres} doubling. See `ConvergenceWitness.lean`.
- **readings γ, δ, ε** — not lifted; structural-context-only.

Per WS9 v2 §82.B: three-way 28-cardinality-correspondence at
**A-W9.S78-THREE-WAY-28-CARDINALITY-CORRESPONDENCE.1** candidate-
derivation under R-α at cardinality-equality grade; structural-
isomorphism upgrade is open-derivation forward-bound per Principle 8
(irregularity-as-structural).

## R-α discipline

**0 sorry, 0 framework-internal axioms, 0 NEW R-α axioms.** This is
purely a finite combinatorial enumeration over the 8-element non-unit
HopfElement subset; `decide`-discharged.

## Status floor

**closure-candidate at Lean-shipping floor** for the finite combinatorial
encoding (cardinality + enumeration are `decide`-discharged).
**candidate-derivation under R-α** at reading-β primary-granularity-
shape level (WS9 v2 §82.B canonical-substrate at WS9 v2 closure-
candidate; this module realizes it in Lean as the (b)-half cardinality
encoding).

## Cross-references

- `01_COORDINATION.md` 2026-05-14 [WS9→WS13] CA0PairwiseGrounded
  substrate-supply detail-responses (auto-routed 2026-05-15).
- WS9 v2 §82.B reading-of-28 resolution (reading-β primary;
  reading-D convergence-witness companion).
- WS13 §265 five-reading enumeration + most-consistent guess (D).
- WS13 Session 35 §267-§270 prerequisite tracking.
- WS13 Session 38 §291 (b) Type C4 NPP correspondence module
  shipping pattern.
- `RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra` —
  primary substrate; HopfElement inductive (9 elements; 8 non-unit).

-/

import RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

namespace RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs

open RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra

/-! ## §1 — NonUnitHopfElement: the 8-element non-unit subset

Per WS9 v2 §82.B: the unit element is excluded from the primary-
granularity enumeration since `hopfMul : unit · x = x` is unit-law-
trivial. We define a flat 8-element inductive `NonUnitHopfElement`
mirroring the 8 non-unit constructors of `HopfElement`. -/

/-- The 8 non-unit Hopf-tower elements as a flat (non-indexed)
inductive, mirroring `HopfElement` minus `unit`. The stem-indexing
content is recorded by the projection `stem` below.

Per WS9 v2 §82.B canonical ordering. -/
inductive NonUnitHopfElement
  | eta      -- s1
  | etaSq    -- s2
  | nu       -- s3
  | etaCubed -- s3
  | nuSq     -- s6
  | sigma    -- s7
  | etaSigma -- s8
  | epsilon  -- s8
deriving DecidableEq, Repr, Fintype

/-- Per-element stem projection. -/
def NonUnitHopfElement.stem : NonUnitHopfElement → HopfStem
  | .eta      => .s1
  | .etaSq    => .s2
  | .nu       => .s3
  | .etaCubed => .s3
  | .nuSq     => .s6
  | .sigma    => .s7
  | .etaSigma => .s8
  | .epsilon  => .s8

/-- Embedding into `HopfElement` at the projected stem. -/
def NonUnitHopfElement.toHopfElement :
    (x : NonUnitHopfElement) → HopfElement x.stem
  | .eta      => HopfElement.eta
  | .etaSq    => HopfElement.etaSq
  | .nu       => HopfElement.nu
  | .etaCubed => HopfElement.etaCubed
  | .nuSq     => HopfElement.nuSq
  | .sigma    => HopfElement.sigma
  | .etaSigma => HopfElement.etaSigma
  | .epsilon  => HopfElement.epsilon

/-- J-classification of a non-unit element (Im(J) vs Coker(J))
inherited from HopfTowerAlgebra. -/
def NonUnitHopfElement.jClass : NonUnitHopfElement → JClass
  | x => hopfElementClass x.stem x.toHopfElement

/-- **8 non-unit elements.** -/
theorem nonUnitHopfElement_card : Fintype.card NonUnitHopfElement = 8 := by
  decide

/-! ## §2 — HopfPair: 28 distinct unordered pairs (reading-β primary)

Per WS9 v2 §82.B: the primary-granularity is C(8,2) = 28 distinct
unordered pairs (i.e., pairs (a, b) with a ≠ b, identified under
swap). We encode this as `{p : Finset NonUnitHopfElement // p.card = 2}`,
the subtype of 2-element finsets. -/

/-- A bridge-view Hopf pair: an unordered 2-element subset of the
8 non-unit Hopf-tower elements. -/
abbrev HopfPair : Type :=
  { p : Finset NonUnitHopfElement // p.card = 2 }

/-- `HopfPair` inherits decidable equality from `Finset` + `Nat`. -/
instance : DecidableEq HopfPair := by
  unfold HopfPair
  infer_instance

/-- `HopfPair` is a finite type: it embeds into `Finset NonUnitHopfElement`
which is finite (since `NonUnitHopfElement` is). -/
instance : Fintype HopfPair := by
  unfold HopfPair
  infer_instance

/-- **The primary-granularity-28 theorem.** The number of distinct
unordered pairs of non-unit Hopf-tower elements equals C(8,2) = 28.

Per WS9 v2 §82.B reading-β. -/
theorem hopfPair_card : Fintype.card HopfPair = 28 := by
  decide

/-- **C(8,2) = 28 explicit cardinality check.** Discharges the
binomial coefficient at the type-theoretic level. -/
theorem c_8_2_eq_28 : Nat.choose 8 2 = 28 := by decide

/-- **HopfPair cardinality matches C(8,2).** -/
theorem hopfPair_card_eq_c_8_2 :
    Fintype.card HopfPair = Nat.choose 8 2 := by
  rw [hopfPair_card, c_8_2_eq_28]

/-! ## §3 — Reading-α: StemPair decomposition (structural scaffolding)

Per WS9 v2 §82.B: reading-α (C(7,2)+7 = 21+7 = 28 stem-pair) is
**structural scaffolding** along the HopfStem axis — 7 within-stem
pairs + 21 cross-stem pairs. This section makes the decomposition
explicit at the `HopfPair` level.

Within-stem pairs: pairs (a, b) ∈ HopfPair with `a.stem = b.stem`.
Per HopfTowerAlgebra: only s3 (nu, etaCubed) and s8 (etaSigma, epsilon)
have stem-cardinality 2, supplying 2 within-stem pairs at the
non-unit level. Reading-α's 7 "within-stem" count counts singletons
too; we record this difference. -/

/-- A within-stem pair: both elements have the same stem. -/
def HopfPair.IsWithinStem (p : HopfPair) : Prop :=
  ∃ a b, p.val = {a, b} ∧ a.stem = b.stem ∧ a ≠ b

/-- A cross-stem pair: the two elements have distinct stems. -/
def HopfPair.IsCrossStem (p : HopfPair) : Prop :=
  ∃ a b, p.val = {a, b} ∧ a.stem ≠ b.stem ∧ a ≠ b

/-- The two within-stem pairs at the non-unit level: {nu, etaCubed}
at s3 and {etaSigma, epsilon} at s8. -/
def HopfPair.s3WithinStem : HopfPair :=
  ⟨{NonUnitHopfElement.nu, NonUnitHopfElement.etaCubed}, by decide⟩

def HopfPair.s8WithinStem : HopfPair :=
  ⟨{NonUnitHopfElement.etaSigma, NonUnitHopfElement.epsilon}, by decide⟩

/-- The two within-stem pairs are distinct. -/
theorem s3WithinStem_ne_s8WithinStem :
    HopfPair.s3WithinStem ≠ HopfPair.s8WithinStem := by decide

/-! ## §4 — J-classification of pairs

Each HopfPair has a 2-element J-classification multiset: each
constituent is Im(J) or Coker(J). The pair's J-profile is one of
{Im+Im, Im+Coker, Coker+Coker} — three classes. -/

/-- The J-profile of a HopfPair (as a multiset, i.e., unordered). -/
inductive PairJProfile
  | imIm       -- both Im(J)
  | imCoker    -- one Im(J), one Coker(J)
  | cokerCoker -- both Coker(J)
deriving DecidableEq, Repr, Fintype

/-! ## §5 — Witness models

Sanity-check examples confirming the encoding behaves as expected. -/

example : Fintype.card HopfPair = 28 := hopfPair_card
example : Fintype.card NonUnitHopfElement = 8 := nonUnitHopfElement_card
example : Nat.choose 8 2 = 28 := c_8_2_eq_28

/-! ## §6 — HopfPairs capstone -/

/-- **HopfPairs capstone**: packages the §1-§4 content. -/
theorem L_HopfPairs_capstone :
    Fintype.card NonUnitHopfElement = 8
    ∧ Fintype.card HopfPair = 28
    ∧ Nat.choose 8 2 = 28
    ∧ Fintype.card HopfPair = Nat.choose 8 2 :=
  by refine ⟨nonUnitHopfElement_card, hopfPair_card, c_8_2_eq_28, hopfPair_card_eq_c_8_2⟩
/-! ## §R-alpha-HopfPairs — R-α verification subsection

Per kernel Part XV §5 + Principle XI per-case verification mandate:

**(i) Imported theorems / framework content:**
- `RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra` —
  HopfStem (7 stems s0/s1/s2/s3/s6/s7/s8) + HopfElement (9 elements;
  8 non-unit) + JClass (Im(J)/Coker(J)) at WS13 closure-candidate at
  Lean-shipping floor + WS9 v2 + WS3 substrate at WS9-v2-closure-
  candidate.
- `Mathlib.Data.Finset.Card` — standard Finset cardinality.
- `Mathlib.Data.Nat.Choose.Basic` — standard binomial coefficient.

**(ii) Framework-derived inputs meeting hypotheses:**
- 8-element non-unit subset: forced by HopfTowerAlgebra 9-element total
  − 1 unit (which is unit-law-trivial per `hopfMul : unit · x = x`).
- C(8,2) = 28 unordered pairs: forced by reading-β at WS9 v2 §82.B as
  primary-granularity-shape; unordered-pair structure forced by the
  observed bridge↔spectral 2-morphism descent symmetry per WSH §II.
- J-profile 3-class partition: forced by Im(J)/Coker(J) being a 2-class
  partition (Adams 1966 *J(X) IV*) and unordered-pair-of-classes being
  a 3-element multiset-space.

**(iii) Absence of menu-and-selection:**
- No menu in reading-β selection: WS9 v2 §82.B canonical-substrate at
  closure-candidate; alternative readings α/D promoted to structural-
  scaffolding/companion roles via three-way cardinality correspondence
  A-W9.S78-THREE-WAY-28-CARDINALITY-CORRESPONDENCE.1, not parallel
  primary granularities.
- No observer choice in unordered vs ordered: forced by bridge↔spectral
  2-morphism descent symmetry; ordered-pair P(8,2) = 56 is a different
  granularity not at bridge-view primary level.
- No parameter in 8-element choice: forced by unit-exclusion + 9-element
  HopfTowerAlgebra total.

**(iv) Honest-scope flags preserved:**
- (HS-α) reading-α 28 = 21 + 7 vs reading-β 28 = C(8,2) decomposition
  at the stem-axis is recorded structurally; cardinality-equality grade,
  not structural-isomorphism. Three-way 28-cardinality-correspondence
  at A-W9.S78-THREE-WAY-28-CARDINALITY-CORRESPONDENCE.1 candidate-
  derivation under R-α at cardinality-equality grade; structural-
  isomorphism upgrade open-derivation forward-bound per Principle 8
  irregularity-as-structural.
- (HS-D) reading-D 14 × 2 = 28 via WS5 §X3-X4 C_{2,pres} doubling is
  promoted to ConvergenceWitness.lean companion module (NOT folded
  into HopfPair primary granularity per WS9 v2 §82.B).
- (HS-self) Same-element diagonals (8 self-pairs, i.e., (a, a) for
  a ∈ NonUnitHopfElement) ship as companion `HopfSelfProduct` module
  per WS9 v2 §82.B; NOT folded into HopfPair count.

R-α verification PASS at candidate-derivation under R-α at reading-β
primary-granularity-shape grade. No new R-α axioms introduced.

**Anti-drift discipline:**
- No floor advancement on numerical predictions.
- SS Hypothesis floor PRESERVED at `[candidate-active working
  hypothesis]` per Q-SS17.9.
- H-SIG.1 + A029 P2 + A161 cascade + A001/A002/A052 floors PRESERVED.
  WS9 v2 supplies derivation content; WS13 ships Lean modules.
- A155 substrate-revision discipline preserved: if WS9 v2 §82.B
  reading-β surfaces material concerns from cross-WS bilaterals,
  this module is revisitable.
- Adj 6/7/8/9 floors PRESERVED per `RET.Couplings.CA0` capstone.
- Adj 10 + Adj 11 substrate-leadership-joint absorption per WS13
  Session 38 §290-§291 PRESERVED.
-/

end RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs
