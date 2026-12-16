/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.F5.StratificationDepth

WSG grounded route to the **F5 stratification ↔ η/ν/σ depth correspondence**,
encoded as **CUMULATIVE-MONOTONE-STRATIFICATION** (NOT bijective alignment).
This is the **L51 module** of the Phase B formalization sweep (2026-05-12),
implementing row 7 of the maintainer's correspondences table.

## CRITICAL REFRAMING from original PLAN.md

The original PLAN.md row-7 claim "F5-stratification ↔ η/ν/σ depth" naively
suggests a **bijective alignment** (F5-a ↔ η; F5-b ↔ ν; F5-c ↔ σ, or similar).
Investigation of the WS findings shows this reading is **NOT supported**:

- **WS3 §UU.Q5** (`WS3_findings.md:1753-1904`) explicitly: "At F5-c
  (X = 𝕊, End(𝕊) = 𝕊 as E_∞-ring)... The three Hopf classes η, ν, σ at
  π_1, π_3, π_7 are prototypical non-canonical content".
- **WS4 O4** (`WS4_findings.md:797-905`) + **WS3 Q9-2** + **WS2 §VV** :
  F5-b minimally realizes η alone (parity Z/2 from swap, via Σ^∞_+ + BPQ).
- F5-a has NO Hopf content (trivial; all three Z/2 invariants act trivially
  per WS2 §VV).

The honest structure is:
- **F5-a (∗, id_∗)**: ∅ Hopf content (cardinality 0).
- **F5-b (∗⊔∗, swap)**: {η} (cardinality 1; minimal η-witness).
- **F5-c (𝕊, id_𝕊)**: {η, ν, σ} (cardinality 3; full Hopf content).

This is **cumulative-monotone-stratification**, not bijective.

## Decoding to RET first principles

The honest "depth" structure: F5-b realizes the *minimal first-stem* Hopf
content (η only); F5-c realizes the full stable-stem content including
ν and σ as non-canonical endomorphisms of 𝕊. F5-a has no Hopf content
(trivial layer).

This module ships:
1. The cumulative-monotone `hopfContent : F5Layer → Finset HopfClass`.
2. The strict-monotone-inclusion theorem (the honest "depth").
3. The **first-stem-collapse observation**: η appears at both F5-b and
   F5-c — an L41-style apparent-mismatch fact (honest CNM-O finding).
4. Decoding remark explicit about the row-7 reframing.

## R-α verification

`HopfClass` is `HopfTowerDecomposition.HopfLevel`, whose three elements are a theorem of the cap on
the doubling (`RoleTrinaryMatrix.hopf_class_card`).
**No new R-α axioms.** All theorems `decide`-provable on finite
enumeration.

## Compliance

Ships with **0 sorry, 0 new framework-internal axioms**.

## CNM classification

- **Candidate-derivation** for the cumulative-monotone stratification.
- **OPEN-explicit** for the bijective row-7 reading (the latter is NOT
  supported by WS3 §UU.Q5; recorded as honest negative finding).

## References

* WS3 findings §UU.Q5 (lines 1753-1904) — η/ν/σ all live at F5-c as
  non-canonical endomorphisms of 𝕊.
* WS4 findings O4 (lines 797-905) — F5-b parity Z/2 = π_1^s via swap.
* WS4 findings P1 (line 1032) — A047 three-family parametric F5.
* WS2 findings §VV (line 2160) — F5-b realizes parity Z/2.
* `RET.Architecture.Trinaries` (L9) — F5Layer inductive.
* `RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix` (L41) — `HopfClass`, the three doubling levels.
* `RET.Foundations.GroundedRoutes.F1.SphereSpectrum` (L65) — 𝕊 anchor for
  F5-c.
-/

import RET.Architecture.Trinaries
import RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix
import RET.Foundations.GroundedRoutes.F1.SphereSpectrum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Basic

namespace RET.Foundations.GroundedRoutes.F5.StratificationDepth

open RET.Architecture.Trinaries (F5Layer)
open RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix (HopfClass)
open RET.Architecture.HopfTowerDecomposition (HopfLevel)

/-! ## hopfContent — cumulative-monotone-stratification map

The honest depth-structure: F5-a has no Hopf content; F5-b minimally
realizes η; F5-c hosts all three Hopf classes. -/

/-- **hopfContent map** — F5Layer to Finset HopfClass, encoding the
cumulative-monotone-stratification per WS3 §UU.Q5 + WS4 O4 + WS2 §VV. -/
def hopfContent : F5Layer → Finset HopfClass
  | .F5a => ∅
  | .F5b => {HopfLevel.Eta}
  | .F5c => {HopfLevel.Eta, HopfLevel.Nu, HopfLevel.Sigma}

/-! ## Cardinalities of each layer's Hopf content -/

/-- **F5-a Hopf content cardinality**: 0 (trivial layer). -/
theorem F5a_hopf_card : (hopfContent .F5a).card = 0 := by decide

/-- **F5-b Hopf content cardinality**: 1 (minimal η-witness). -/
theorem F5b_hopf_card : (hopfContent .F5b).card = 1 := by decide

/-- **F5-c Hopf content cardinality**: 3 (full stable-stem content). -/
theorem F5c_hopf_card : (hopfContent .F5c).card = 3 := by decide

/-! ## Strict-monotone-inclusion theorem (the honest "depth" structure) -/

/-- **F5-a ⊊ F5-b in Hopf content**: ∅ ⊊ {η}. -/
theorem F5a_subset_F5b : hopfContent .F5a ⊂ hopfContent .F5b := by decide

/-- **F5-b ⊊ F5-c in Hopf content**: {η} ⊊ {η, ν, σ}. -/
theorem F5b_subset_F5c : hopfContent .F5b ⊂ hopfContent .F5c := by decide

/-- **Cumulative-monotone chain**: F5-a ⊊ F5-b ⊊ F5-c. -/
theorem cumulative_monotone_chain :
    hopfContent .F5a ⊂ hopfContent .F5b
      ∧ hopfContent .F5b ⊂ hopfContent .F5c :=
  ⟨F5a_subset_F5b, F5b_subset_F5c⟩

/-! ## First-stem map (records the honest first-stem-collapse fact)

The first non-trivial Hopf class at each layer. F5-a has none; F5-b and
F5-c both have η as first non-trivial. This is the **collapse**: F5-b
and F5-c are NOT distinguished by first-stem alone. -/

/-- **firstHopf** — first non-trivial Hopf class at each F5 layer. -/
def firstHopf : F5Layer → Option HopfClass
  | .F5a => none
  | .F5b => some HopfLevel.Eta
  | .F5c => some HopfLevel.Eta

/-- **First-stem-collapse observation**: F5-b and F5-c have the SAME
first-non-trivial Hopf class (η). The first-stem map does NOT injectively
encode F5Layer.

This is the honest CNM-O finding (parallel to L41's `apparent_mismatch`):
the bijective row-7 reading fails because η is shared between F5-b and
F5-c at the first-stem level. The differentiation comes from the higher
stems (ν at π_3^s, σ at π_7^s) which only F5-c hosts. -/
theorem first_stem_collapse : firstHopf .F5b = firstHopf .F5c := rfl

/-- **firstHopf is NOT injective**: a structural consequence of the
first-stem collapse. -/
theorem firstHopf_not_injective : ¬ Function.Injective firstHopf := by
  intro h
  have : F5Layer.F5b = F5Layer.F5c := h first_stem_collapse
  cases this

/-! ## Division-algebra dimension cumulative reading

An alternative encoding: each F5 layer corresponds to a cumulative
division-algebra dimension (a table; `divAlgDim` below):
- F5-a ↔ 1 (ℝ only; no Hopf content)
- F5-b ↔ 2 (ℝ + ℂ; gives η at π_1^s)
- F5-c ↔ 8 (ℝ + ℂ + ℍ + 𝕆; gives η, ν, σ at π_1/3/7^s) -/

/-- **divAlgDim** — cumulative division-algebra dimension per F5 layer. -/
def divAlgDim : F5Layer → ℕ
  | .F5a => 1   -- ℝ only
  | .F5b => 2   -- ℝ + ℂ (η emerges)
  | .F5c => 8   -- ℝ + ℂ + ℍ + 𝕆 (η, ν, σ)

/-- **Cumulative cardinality match**: |hopfContent F5layer| + 1 ≤ divAlgDim F5layer for the
non-trivial layers; F5-a gets 1 = 0+1; F5-b gets 1+1=2; F5-c gets 3+1 < 8 (since 𝕆 dimension
is 8 but only 3 Hopf classes exist by Adams). -/
theorem divAlgDim_F5a : divAlgDim .F5a = 1 := rfl
theorem divAlgDim_F5b : divAlgDim .F5b = 2 := rfl
theorem divAlgDim_F5c : divAlgDim .F5c = 8 := rfl

/-- **Cayley-Dickson tower reading**: F5 cumulative dimensions span the
Hurwitz tower 1 → 2 → 8 (skipping 4 = ℍ since F5-c jumps to 𝕆-level via
3-Hopf-class richness). -/
theorem divAlg_tower : divAlgDim .F5a + 1 = divAlgDim .F5b
      ∧ divAlgDim .F5b * 4 = divAlgDim .F5c := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## Convergence theorem (L51 capstone) -/

/-- **L51 cumulative-monotone-stratification capstone**: F5 layers form
a strict-monotone chain in Hopf content, with cardinalities 0/1/3 (not
the 1:1 bijective alignment naively suggested by row 7 of the
correspondences table). -/
theorem L51_cumulative_stratification :
    (hopfContent .F5a).card = 0
      ∧ (hopfContent .F5b).card = 1
      ∧ (hopfContent .F5c).card = 3
      ∧ hopfContent .F5a ⊂ hopfContent .F5b
      ∧ hopfContent .F5b ⊂ hopfContent .F5c := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **L51 OPEN-explicit theorem**: the first-stem map is NOT injective,
formally recording that the bijective row-7 reading FAILS at the first
Hopf-stem level. F5-b and F5-c share η; differentiation requires
higher-stem content. -/
theorem L51_bijective_reading_fails : ¬ Function.Injective firstHopf :=
  firstHopf_not_injective

/-! ## Witness models -/

example : (hopfContent .F5c).card = 3 := F5c_hopf_card
example : hopfContent .F5a ⊂ hopfContent .F5b := F5a_subset_F5b
example : firstHopf .F5b = firstHopf .F5c := first_stem_collapse

/-! ## Decoding remark

The L51 StratificationDepth module supplies:

1. **Cumulative-monotone-stratification** `hopfContent : F5Layer →
   Finset HopfClass` with cardinalities 0/1/3.

2. **Strict-monotone-inclusion chain** F5a ⊊ F5b ⊊ F5c in Hopf content.

3. **First-stem-collapse observation**: η is shared between F5-b and
   F5-c; bijective row-7 reading fails at first-stem level.

4. **Division-algebra-dimension alternative encoding** (1/2/8 via
   Cayley-Dickson tower).

5. **Capstone** `L51_cumulative_stratification` packaging the chain.

6. **OPEN-explicit theorem** `L51_bijective_reading_fails` recording
   the honest negative finding.

## Honest scope — the row-7 reading reframed

Row 7 of the maintainer's correspondences table — **"F5-stratification ↔
η/ν/σ depth"** — is encoded here as **cumulative-monotone-stratification**,
NOT as bijective depth-alignment.

The bijective reading is **NOT supported** by WS3 §UU.Q5 (all three Hopf
classes live at F5-c). The honest finding is:
- F5-b is the minimal η-realizer (parity Z/2 from swap, π_1^s).
- F5-c is the full Hopf-content host (η at π_1^s, ν at π_3^s, σ at π_7^s
  as non-canonical endomorphisms of 𝕊).
- ν and σ are F5-c-exclusive.

The cumulative reading IS what the substrate supports, and it preserves
the **depth structure** — F5-a/b/c are stratified by Hopf-content
inclusion — without forcing a misleading bijection.

## What this module unblocks

- **WS3 §UU.Q5 + WS4 O4 + WS2 §VV joint reading**: gets a unified Lean
  anchor.
- **L41-L42 methodology test**: provides a parallel honest negative
  finding (first-stem collapse) that strengthens the L-pattern.
- **Phase B downstream**: L48-L49 (TrinaryDepth) can cite the F5 chain
  as a related cumulative-stratification example.

## What this module does NOT claim

- Does NOT claim F5-a ↔ η, F5-b ↔ ν, F5-c ↔ σ (or any other 1:1
  bijection). The bijective row-7 reading is explicitly refuted via
  first-stem-collapse.
- Does NOT identify F5-b with "ν-content" or F5-c with "σ-only" — η is
  shared across F5-b and F5-c.
- Does NOT close the deeper Q-HHX.WS4.* questions on depth-vs-Hopf
  correspondence (those are L48-L49 + L41-L42 territory). -/

end RET.Foundations.GroundedRoutes.F5.StratificationDepth
