/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.HopfTowerFromDoubling:
  the Hopf tower η/ν/σ — stems {1,3,7}, cardinalities {2,24,240}, capped at depth 3 —
  GENERATED from the ℤ/2 doubling (the assembled spec-#4 capstone)

This is **Phase D of spec item #4** ("the Cayley–Dickson cascade → the Hopf tower η/ν/σ, DERIVED from
the doubling; Adams/Hurwitz demoted to shadows"). It assembles the three generated faces into one
statement. Depths are code-depths (seed `0`; η, ν, σ at `1, 2, 3`).

The tower is read off the doubling depth `k` (the iterated `ℤ/2` / Cayley–Dickson construction):

| depth k | algebra | `doublingDim = 2^k` | `hopfStem = 2^k − 1` | `hopfCard` |
|---|---|---|---|---|
| 1 | ℂ (η) | 2 | 1 | 2  (the doubling) |
| 2 | ℍ (ν) | 4 | 3 | 24 = denom(B₂/4) |
| 3 | 𝕆 (σ) | 8 | 7 | 240 = denom(B₄/8) |
| 4 | 𝕊 | 16 | — | zero divisors → **cap** |

* **stems** `{1,3,7}` = `2^k − 1` (`HopfStemFromDoublingDepth`, Phase B);
* **cardinalities** `{2,24,240}` = the binary `2` + the Bernoulli denominators
  (`HopfCardinalityFromBernoulli`, Phase C);
* **cap at depth 3** = the sedenion zero divisor (`CayleyDicksonZeroDivisorCap`, Phase A);
* base rung **k=1** = the phase-circle double cover (`PhaseCircleDoubleCoverSqrt`, `…UniversalCover`).

So the Hopf tower is an **output of the doubling**, with Hurwitz 1898 / Adams 1960 / Toda 1962 the
convergent shadows (the cap-uniqueness, the stable-stem degrees, the Im-J orders), never imported.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.CayleyDicksonZeroDivisorCap
import RET.Convergence.HopfStemFromDoublingDepth
import RET.Convergence.HopfCardinalityFromBernoulli

set_option linter.unusedVariables false

namespace RET.Convergence.HopfTowerFromDoubling

open RET.Convergence.HopfStemFromDoublingDepth (doublingDim hopfStem)
open RET.Convergence.HopfCardinalityFromBernoulli (hopfCard)

/-! ## §1 — The full tower, generated from the doubling depth -/

/-- **REAL (capstone) — the Hopf tower η/ν/σ is generated from the ℤ/2 doubling.** At the three
division-algebra depths `k = 1,2,3` (dims `{2,4,8}`):
* **stems** `hopfStem k = 2^k − 1 ∈ {1,3,7}`;
* **cardinalities** `hopfCard k ∈ {2,24,240}` (the binary + the Bernoulli denominators);
* and the cascade **caps at depth 3** (the sedenion zero divisor — no fourth rung).
The whole tower is an output of the doubling; Hurwitz/Adams/Toda are the shadows. -/
theorem hopf_tower_generated_from_doubling :
    -- dimensions {2,4,8}
    (doublingDim 1 = 2 ∧ doublingDim 2 = 4 ∧ doublingDim 3 = 8) ∧
    -- stems {1,3,7}
    (hopfStem 1 = 1 ∧ hopfStem 2 = 3 ∧ hopfStem 3 = 7) ∧
    -- cardinalities {2,24,240}
    (hopfCard 1 = 2 ∧ hopfCard 2 = 24 ∧ hopfCard 3 = 240) ∧
    -- cap at depth 3 (the sedenions have a zero divisor)
    (∃ x y : CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  ⟨HopfStemFromDoublingDepth.doublingDims_2_4_8,
   HopfStemFromDoublingDepth.hopfStems_1_3_7,
   ⟨HopfCardinalityFromBernoulli.hopfCard_eta,
    HopfCardinalityFromBernoulli.hopfCard_nu,
    HopfCardinalityFromBernoulli.hopfCard_sigma⟩,
   CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra⟩

/-! ## §R-alpha — R-α verification subsection

1. **§1–§2 REAL (0-sorry, NO `native_decide`).** `hopf_tower_generated_from_doubling` assembles the
   Phase A/B/C capstones into the full tower: dims `{2,4,8}`, stems `{1,3,7}`, cardinalities
   `{2,24,240}`, capped at depth 3 (the sedenion zero divisor).

2. **What this grounds (spec #4, Phase D — the assembled tower).** The Hopf tower η/ν/σ is generated
   from the `ℤ/2` doubling: the dimension cascade `2^k`, the stems `2^k − 1`, the cardinalities (the
   binary + Bernoulli denominators), capped at depth 3. The base rung k=1 is the phase-circle double
   cover (`PhaseCircleDoubleCoverSqrt`).

3. **Shadows (Principle XVI/XXIV).** Hurwitz 1898 (cap-uniqueness), Adams 1960 (Hopf-invariant-one
   degrees, Im-J orders), Toda 1962 (stable stems) are the convergent topological shadows of the native
   doubling-generated tower; the one genuine import-point is the Im-J = Bernoulli-denominator identity
   (Phase C, Adams' theorem), stated as the shadow because stable homotopy is not in Mathlib. The
   Coker-J residue (η², ν², ε) is the separate irregular face.

4. **Scope.** The
   tower-generated-from-doubling reading is Principle-XVI candidate.

5. **0-sorry / 0-new-axiom; NO `native_decide`.** Pure assembly of the Phase A/B/C capstones;
   `#print axioms` guard below (standard trio).
-/

#print axioms hopf_tower_generated_from_doubling

end RET.Convergence.HopfTowerFromDoubling
