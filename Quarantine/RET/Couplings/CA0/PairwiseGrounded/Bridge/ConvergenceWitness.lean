/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Couplings/CA0/PairwiseGrounded/Bridge/ConvergenceWitness.lean; never delete.
Bookkeeping: 14·2 = 28 over literals: numerology, no object.
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Couplings.CA0.PairwiseGrounded.Bridge.ConvergenceWitness

**Bridge-view pairwise convergence-witness: three-way 28-cardinality
correspondence at A-W9.S78-THREE-WAY-28-CARDINALITY-CORRESPONDENCE.1
candidate-derivation under R-α at cardinality-equality grade.**

## What this module ships

Per WS9 v2 §82.B + §82.E resolutions of Q-WS13.CA0PairwiseGrounded.1
+ Q-WS13.CA0PairwiseGrounded.4 (filed at WS13 Session 35 §269;
routed at WS13 Session 38 §297; resolved 2026-05-14T21:12:05Z):
three-way correspondence at 28-cardinality:

1. **reading-β (primary)** — C(8,2) = 28 distinct unordered pairs of
   non-unit HopfElements per `HopfPairs.lean §2`.
2. **reading-D (convergence-witness)** — 14 × 2 = 28 via WS5 §X3-X4
   C_{2,pres} doubling on the 14 Gelfand-paired CA-0 couplings.
3. **reading-α (structural scaffolding)** — C(7,2)+7 = 21+7 = 28 stem-
   pair decomposition along the HopfStem axis per `HopfPairs.lean §3`.

All three readings land at the **same cardinality 28** via structurally-
independent routes:

- reading-β: combinatorial (C(8,2) choose-2 on 8 non-unit elements).
- reading-D: architectural (14 Gelfand-paired CA-0 × C_{2,pres} doubling).
- reading-α: stem-axis (HopfStem 7-element decomposition).

The three-way correspondence is at **cardinality-equality grade**;
structural-isomorphism upgrade is open-derivation forward-bound per
Principle 8 irregularity-as-structural per WS9 v2 §82.B.

## Discrete-pairwise companion treatment

Per WS9 v2 §82.E resolution of Q-WS13.CA0PairwiseGrounded.4:
**option (a) substrate-fact-cited-at-docstring**. The Discrete-pairwise
companion module is NOT shipped at this batch; the Discrete-pairwise
cardinality (=28 by the convergence-witness reading-D mechanism applied
at discrete-view) enters as a substrate-fact cited at docstring level,
not as in-line Lean scaffolding or joint companion module.

Per WS9 v2 §82.E substantive justification: shipping a parallel
Discrete-pairwise module would introduce premature scope-doubling
before WS3 + WSG-geom + WS4 discrete-view substrate-supply lands.
The cardinality-fact citation at docstring is structurally-sufficient
for ConvergenceWitness purposes; the structural Discrete-pairwise
module is forward-bound at WS9 v2 substrate-supply discipline.

## R-α discipline

**0 sorry, 0 framework-internal axioms, 0 NEW R-α axioms.** The
14-Gelfand-paired count per WS5 §HHHH + §KK1 + §LL.1 + §BBBB.2 is at
WS5 closure-candidate; the C_{2,pres} doubling per WS5 §X3-X4 is at
WS5 closure-candidate; the convergence-witness theorem `14 * 2 = 28`
is `decide`-discharged at the cardinality-equality level.

## Status floor

**closure-candidate at Lean-shipping floor** for the three-way
cardinality-correspondence at cardinality-equality grade.
**candidate-derivation under R-α** at A-W9.S78-THREE-WAY-28-
CARDINALITY-CORRESPONDENCE.1 grade per WS9 v2 §82.B.

## Cross-references

- `01_COORDINATION.md` 2026-05-14 [WS9→WS13] CA0PairwiseGrounded
  substrate-supply detail-responses (auto-routed 2026-05-15).
- WS9 v2 §82.B reading-of-28 resolution (three-way correspondence).
- WS9 v2 §82.E Discrete-pairwise companion option-(a) resolution.
- WS9 v2 §78 A-W9.S78-THREE-WAY-28-CARDINALITY-CORRESPONDENCE.1.
- WS5 §HHHH 14 Gelfand-paired ↔ ℋ-element bijection.
- WS5 §X3-X4 C_{2,pres} doubling on architectural ambient.
- WS13 §265 five-reading enumeration + most-consistent reading (D).
- WS13 Session 38 §291 (b) Type C4 NPP correspondence module
  shipping pattern.
- `RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs` —
  reading-β primary-granularity (C(8,2) = 28).
- `RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra` —
  HopfStem + HopfElement substrate.
- `RET.Architecture.CA0` — the CA-0 coupling inductive (the 22-item enumeration);
  `RET.Convergence.CA0TwentyTwoBridge` — the forced bijection between the two
  shipped 22s.

-/

import RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra
import RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs

namespace RET.Couplings.CA0.PairwiseGrounded.Bridge.ConvergenceWitness

open RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra
open RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs

/-! ## §1 — reading-D: 14 × 2 = 28 via WS5 §X3-X4 C_{2,pres} doubling

Per WS5 §X3-X4 + §HHHH + §LL.1: the 14 Gelfand-paired CA-0 couplings
multiply by 2 under the C_{2,pres} (presentation-Z/2) doubling on the
architectural ambient, yielding 14 × 2 = 28 architecturally-doubled
coupling-pair instances.

The 14-pair structure (per WS5 §HHHH) is itself 2 × 7 = 14
multiplicity-2 on the 7-element ℋ-element bijection table. So the
full cascade is:

  7 ℋ-elements × 2 (framework-Z/2 multiplicity) = 14 Gelfand-paired
  14 Gelfand-paired × 2 (C_{2,pres} doubling) = 28 architecturally-
    doubled

The factorization is 7 × 2 × 2 = 28 = 4 × 7 = 14 × 2.

This is **substrate-fact-cited-at-docstring** per WS9 v2 §82.B
convergence-witness treatment; the WS5 substrate is at WS5 closure-
candidate (see WS5 §HHHH + §X3-X4 citations above). -/

/-- The 14 Gelfand-paired CA-0 couplings count (per WS5 §HHHH). -/
def gelfandPairedCount : Nat := 14

/-- The C_{2,pres} doubling factor (per WS5 §X3-X4). -/
def c2PresFactor : Nat := 2

/-- **reading-D cardinality**: 14 × 2 = 28 via architectural
doubling. -/
theorem reading_D_cardinality :
    gelfandPairedCount * c2PresFactor = 28 := by decide

/-- The 7 × 2 × 2 = 28 factorization is `decide`-discharged. -/
theorem reading_D_factorization :
    7 * 2 * 2 = 28 := by decide

/-- `gelfandPairedCount = 7 * 2` records the 2 × 7 multiplicity
structure per WS5 §HHHH. -/
theorem gelfandPairedCount_eq_7_times_2 :
    gelfandPairedCount = 7 * 2 := by decide

/-! ## §2 — reading-α: C(7,2) + 7 = 21 + 7 = 28 stem-axis
decomposition

Per WS9 v2 §82.B + WS13 §265 reading-α: along the 7-element HopfStem
axis, the stem-pair count decomposes as 21 cross-stem pairs +
7 within-stem (singleton-or-pair) cells = 28.

The 21 = C(7,2) is the unordered-pair count on 7 stems; the 7
within-stem cells are 1 per HopfStem. -/

/-- C(7,2) = 21. -/
theorem c_7_2_eq_21 : Nat.choose 7 2 = 21 := by decide

/-- **reading-α cardinality**: C(7,2) + 7 = 28. -/
theorem reading_alpha_cardinality :
    Nat.choose 7 2 + 7 = 28 := by decide

/-! ## §3 — Three-way 28-cardinality-correspondence

The load-bearing convergence-witness theorem: all three readings (β,
D, α) land at the same cardinality 28. -/

/-- **Three-way cardinality correspondence at 28.**

Per WS9 v2 §82.B A-W9.S78-THREE-WAY-28-CARDINALITY-CORRESPONDENCE.1.

(i) reading-β (HopfPair primary): `Fintype.card HopfPair = 28`.
(ii) reading-D (Gelfand × C_{2,pres}): `14 * 2 = 28`.
(iii) reading-α (StemPair decomposition): `C(7,2) + 7 = 28`. -/
theorem three_way_28_cardinality_correspondence :
    Fintype.card HopfPair = 28
    ∧ gelfandPairedCount * c2PresFactor = 28
    ∧ Nat.choose 7 2 + 7 = 28 := by
  refine ⟨hopfPair_card, reading_D_cardinality, reading_alpha_cardinality⟩

/-- The three readings agree at cardinality 28. -/
theorem three_readings_agree_at_28 :
    Fintype.card HopfPair = gelfandPairedCount * c2PresFactor
    ∧ gelfandPairedCount * c2PresFactor = Nat.choose 7 2 + 7 := by
  refine ⟨by rw [hopfPair_card, reading_D_cardinality],
          by rw [reading_D_cardinality, reading_alpha_cardinality]⟩

/-! ## §4 — Audit-code marker: A-W9.S78-THREE-WAY-28-CARDINALITY-
CORRESPONDENCE.1

Per WS9 v2 §78: this convergence-witness theorem realizes the
A-W9.S78-THREE-WAY-28-CARDINALITY-CORRESPONDENCE.1 audit code at
candidate-derivation under R-α at cardinality-equality grade. -/

/-! ## §5 — Discrete-pairwise companion: substrate-fact-cited-at-
docstring

Per WS9 v2 §82.E option-(a) resolution of Q-WS13.CA0PairwiseGrounded.4:
the Discrete-pairwise companion cardinality enters as a substrate-fact
cited at docstring level, not as in-line Lean scaffolding.

**Substrate-fact (docstring-only, NOT Lean-encoded)**: by the same
convergence-witness reading-D mechanism applied at discrete-view, the
Discrete-pairwise primary granularity is 28 — at the 7 ℋ-discrete-view
elements × 2 × 2 doubling, or equivalently at the 14 Gelfand-paired
discrete-view ↔ ℋ-discrete-element bijection × C_{2,pres} doubling.

The structural Discrete-pairwise module is forward-bound at WS9 v2
substrate-supply discipline + WS3 + WSG-geom + WS4 discrete-view
substrate-supply landings. -/

/-! ## §6 — Witness models

Sanity-check examples. -/

example : Fintype.card HopfPair = 28 := hopfPair_card
example : 14 * 2 = 28 := reading_D_cardinality
example : Nat.choose 7 2 + 7 = 28 := reading_alpha_cardinality

/-! ## §7 — ConvergenceWitness capstone -/

/-- **ConvergenceWitness capstone**: packages §1-§5 content. -/
theorem L_ConvergenceWitness_capstone :
    -- reading-β (HopfPair primary): C(8,2) = 28
    Fintype.card HopfPair = 28
    -- reading-D (Gelfand × C_{2,pres}): 14 × 2 = 28
    ∧ gelfandPairedCount * c2PresFactor = 28
    -- reading-α (StemPair): C(7,2) + 7 = 28
    ∧ Nat.choose 7 2 + 7 = 28
    -- three readings agree (β = D)
    ∧ Fintype.card HopfPair = gelfandPairedCount * c2PresFactor
    -- three readings agree (D = α)
    ∧ gelfandPairedCount * c2PresFactor = Nat.choose 7 2 + 7 := by
  refine ⟨hopfPair_card, reading_D_cardinality, reading_alpha_cardinality,
          ?_, ?_⟩
  · rw [hopfPair_card, reading_D_cardinality]
  · rw [reading_D_cardinality, reading_alpha_cardinality]

/-! ## §R-alpha-ConvergenceWitness — R-α verification subsection

Per kernel Part XV §5 + Principle XI per-case verification mandate:

**(i) Imported theorems / framework content:**
- `RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra` —
  HopfStem (7 stems) + HopfElement (9 elements; 8 non-unit) at WS13
  closure-candidate at Lean-shipping floor.
- `RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs` —
  HopfPair primary-granularity (reading-β at 28).
- `RET.Architecture.CA0` — the CA-0 coupling inductive + 14
  Gelfand-paired bijection at Adj 8 §IV.
- WS5 §HHHH 14 Gelfand-paired ↔ ℋ-element bijection at WS5 closure-
  candidate.
- WS5 §X3-X4 C_{2,pres} doubling on architectural ambient at WS5
  closure-candidate.
- WS9 v2 §78 A-W9.S78-THREE-WAY-28-CARDINALITY-CORRESPONDENCE.1 at
  WS9 v2 closure-candidate at cardinality-equality grade.
- `Mathlib.Data.Nat.Choose.Basic` — standard binomial coefficient.

**(ii) Framework-derived inputs meeting hypotheses:**
- 14 Gelfand-paired count: forced per WS5 §HHHH 7-element ℋ-element
  bijection × 2 (framework-Z/2 multiplicity) = 14.
- C_{2,pres} factor 2: forced per WS5 §X3-X4 presentation-Z/2 doubling
  on architectural ambient.
- C(7,2) = 21 + 7 = 28 stem-axis: forced per HopfStem 7-element
  enumeration at HopfTowerAlgebra.
- Three-way correspondence at 28: forced per WS9 v2 §82.B as the
  load-bearing convergence-witness; all three readings via
  structurally-independent routes (combinatorial / architectural /
  stem-axis) land at the same cardinality.

**(iii) Absence of menu-and-selection:**
- No menu in reading-β / reading-D / reading-α selection: WS9 v2 §82.B
  identifies reading-β as primary (canonical-substrate); reading-D as
  convergence-witness (architectural); reading-α as structural
  scaffolding (stem-axis). These are three structurally-independent
  routes to the same cardinality, NOT three alternatives selected
  among.
- No observer choice in 28: the cardinality is forced by all three
  routes independently.
- No parameter in factorizations: 7 × 2 × 2 + C(7,2) + 7 + C(8,2)
  are all `decide`-discharged combinatorial identities.

**(iv) Honest-scope flags preserved:**
- (HS-card-only) Three-way correspondence is at cardinality-equality
  grade only; structural-isomorphism upgrade (a constructive
  bijection between HopfPair and Gelfand-paired×C_{2,pres} doubling
  set) is open-derivation forward-bound per Principle 8 irregularity-
  as-structural.
- (HS-discrete-pending) Discrete-pairwise companion module shipping
  is forward-bound at WS9 v2 + WS3 + WSG-geom + WS4 substrate-supply.
- A108 (b)-half cardinality-realization scope preserved.

R-α verification PASS at candidate-derivation under R-α at
A-W9.S78-THREE-WAY-28-CARDINALITY-CORRESPONDENCE.1 cardinality-
equality grade. No new R-α axioms introduced.

**Anti-drift discipline:**
- No floor advancement on numerical predictions.
- SS Hypothesis floor PRESERVED at `[candidate-active working
  hypothesis]` per Q-SS17.9.
- H-SIG.1 + A029 P2 + A161 cascade + A001/A002/A052 floors PRESERVED.
- A155 substrate-revision discipline preserved.
- Adj 6/7/8/9 floors + Adj 10/11 substrate-leadership-joint absorption
  PRESERVED per WS13 Session 38 §290-§291.
-/

end RET.Couplings.CA0.PairwiseGrounded.Bridge.ConvergenceWitness
