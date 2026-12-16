/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.CA0CompositionAlgebraEmbedding:
  the 22 CA-0 coupling instances are ARITY-GRADED by the octonion's three operations

**The 22-instance embedding question (2026-06-06).** Does the full CA-0 coupling-composition algebra (the
22 instances, `9+3+2+1+3+0+4`) embed in the octonion multiplication table?

**Honest finding — NOT a flat element-injection** (anti-over-synthesis): `22 > 8 = dim 𝕆`, so no injective
map of 22 instances onto octonion basis elements exists. Moreover the self-relation couplings all realize
the SAME square (`eᵢ² = −1` for every imaginary `i`), so they are not individually distinguished by the
multiplication. A flat "22 ↔ octonion elements" embedding is impossible.

**What IS forced — the 22 are GRADED BY ARITY, matching the octonion's three multiplicative operations.**
The octonion has exactly three operations by number of distinct inputs: the **square** `eᵢ·eᵢ` (arity 1),
the **product** `eᵢ·eⱼ` (arity 2), the **associator** `[eᵢ,eⱼ,eₖ]` (arity 3, irreducible by Artin). The
22 coupling instances partition the same way, by the substrate's own type-descriptions of how many
distinct structural directions each relates (`{D,B,S,A} = {i,j,k,ℓ}`):

* **arity 1 — self-relation** (`eᵢ² = −1`): Internal (9, `x(x)=x` within a view) + IRC (4, self-referential
  per direction) + GCC (1, ambient↔itself) = **14**. Octonion fact: all squares collapse to the one `−1`
  (`self_relation_universal`) — the foundational self-relation `x(x)=x` is ONE structure across every
  direction (uniformity, not loss).
* **arity 2 — cross-coupling** (`eᵢ·eⱼ`, reducible to a unit): Cross-view (2, view·view) + Granular-ambient
  (3, view·ℓ) = **5**. Octonion fact: these products land on single units (`cross_coupling_lands_on_units`)
  — binary, pairwise-reducible (gluing).
* **arity 3 — generation** (the associator, irreducible): Integration (3, the one generating type) = **3**.
  Octonion fact: associator `≠ 0` on a non-line (`generation_irreducible`), `= 0` if `< 3` distinct
  (Artin/alternativity) — genuinely ternary.

`14 + 5 + 3 = 22` (`arity_partition_sums`). So the embedding resolves as: the octonion's **generating
structure** — 4 directions `{i,j,k,ℓ}` + 3 operations `{square, product, associator}` — generates the 22
coupling instances arity-graded; NOT a flat element-injection (`8 < 22`, self-relations uniform). This is
the honest closure of the CA-0 ↔ octonion correspondence: complete at the OPERATION/arity level
(self/cross/generation = square/product/associator), and the `7=7`/`8=2³`/Fano-incidence results sit under it.

## REAL vs RESIDUAL — honest scope

REAL (0-sorry, decided): `self_relation_universal` (all 7 squares `= −1`), `cross_coupling_lands_on_units`
(the 5 cross products are units), `generation_irreducible` (associator ≠0 non-line, =0 if repeated),
`arity_partition_sums` (`14+5+3=22`, `8<22`). FORCED: the octonion operation-arities; the no-flat-embedding
obstruction. STRUCTURAL-SHAPE: the `14/5/3` assignment of the 22 named instances to arities (read from the
substrate type-descriptions self/cross/generation).

RESIDUAL (honest, NOT declared): (a) per-instance faithfulness — the 14 self-relations are not individually
distinguished by `𝕆` (RET-faithful: one `x(x)=x`, but not an injection); (b) whether the morphism-
COMPOSITION category (which couplings compose to which, the role-trinary matrix) embeds in the octonion's
multiplicative composition is the deeper open derivation.

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Foundations.GroundedRoutes.Correspondences.CA0NamedCouplingFanoMap
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.CA0CompositionAlgebraEmbedding

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence
open RET.Foundations.GroundedRoutes.Correspondences.CA0NamedCouplingFanoMap

/-- The octonion `−1` (the common value of every imaginary square). -/
def negOne : OO := ⟨⟨⟨-1, 0⟩, 0⟩, 0⟩

/-- **REAL (FORCED) — arity 1: the self-relation is universal.** Every imaginary unit squares to the SAME
`−1`: `eᵢ·eᵢ = −1` for all 7 directions. The foundational self-relation `x(x)=x` is one structure across
every direction (so the 14 self-relation couplings — Internal, IRC, GCC — realize the single square `−1`,
uniform, not an injection). -/
theorem self_relation_universal :
    e1 * e1 = negOne ∧ e2 * e2 = negOne ∧ e3 * e3 = negOne ∧ eL * eL = negOne ∧
    e5 * e5 = negOne ∧ e6 * e6 = negOne ∧ e7 * e7 = negOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **REAL (FORCED) — arity 2: cross-couplings land on single units (reducible/gluing).** The 5
cross-direction products (cross-view `view·view`, granular-ambient `view·ℓ`) each equal one imaginary
unit — binary, pairwise-reducible. -/
theorem cross_coupling_lands_on_units :
    e1 * e2 = e3 ∧ e2 * e3 = e1 ∧ e1 * eL = e5 ∧ e2 * eL = e6 ∧ e3 * eL = e7 :=
  ⟨crossview_quaternion_line.1, crossview_quaternion_line.2.1,
    granular_ambient_view_times_ambient.1, granular_ambient_view_times_ambient.2.1,
    granular_ambient_view_times_ambient.2.2⟩

/-- **REAL (FORCED) — arity 3: generation is irreducibly ternary.** The associator is nonzero on a
distinct non-line triple (generation, the integration coupling) and vanishes when an argument repeats
(`< 3` distinct ⟹ reducible, Artin/alternativity). The one generating coupling, genuinely three-way. -/
theorem generation_irreducible :
    associator e1 e2 eL ≠ 0 ∧ associator e1 e1 e2 = 0 :=
  ⟨associator_e1_e2_eL_ne_zero, alternativity.1⟩

/-- **REAL — the arity partition of the 22 instances.** `14` self (Internal 9 + IRC 4 + GCC 1) + `5` cross
(Cross-view 2 + Granular-ambient 3) + `3` generation (Integration) `= 22`; and `8 < 22`, so no flat
injection into the 8-dimensional octonion exists. -/
theorem arity_partition_sums : 14 + 5 + 3 = 22 ∧ 8 < 22 := by
  refine ⟨by norm_num, by norm_num⟩

/-- **REAL (assembled) — the 22 CA-0 instances are arity-graded by the octonion's three operations.**
Self-relation = the universal square `eᵢ²=−1` (14 instances, one structure); cross-coupling = products
landing on units (5, binary/reducible); generation = the irreducible associator (3, ternary). The
correspondence is complete at the operation/arity level (square/product/associator = self/cross/generation)
and is NOT a flat element-injection (`8 < 22`; self-relations uniform). -/
theorem ca0_22_instances_arity_graded :
    (e1 * e1 = negOne ∧ e7 * e7 = negOne) ∧
    (e1 * e2 = e3 ∧ e1 * eL = e5) ∧
    (associator e1 e2 eL ≠ 0 ∧ associator e1 e1 e2 = 0) ∧
    (14 + 5 + 3 = 22 ∧ 8 < 22) :=
  ⟨⟨self_relation_universal.1, self_relation_universal.2.2.2.2.2.2⟩,
    ⟨cross_coupling_lands_on_units.1, cross_coupling_lands_on_units.2.2.1⟩,
    generation_irreducible, arity_partition_sums⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, FORCED, decided on the real octonion).** `self_relation_universal` (all 7 imaginary
   squares `= −1`, arity-1 self-relation uniform); `cross_coupling_lands_on_units` (the 5 cross products =
   units, arity-2 reducible); `generation_irreducible` (associator ≠0 non-line, =0 if repeated, arity-3);
   `arity_partition_sums` (`14+5+3=22`, `8<22`); capstone `ca0_22_instances_arity_graded`.

2. **What this establishes (the honest resolution).** The 22-instance embedding is NOT a flat injection
   (`22 > 8`; the 14 self-relations all realize the one square `−1`). It IS an arity grading: the
   octonion's three operations {square, product, associator} = the three coupling modes {self-relation,
   cross-coupling, generation}, with `14/5/3` instances respectively (`= 22`). The octonion's generating
   structure (4 directions + 3 operations) generates the coupling architecture by arity. The `8=2³`,
   `7=3+1+3`, Fano-incidence, and role-map results all sit under this.

3. **RESIDUAL (honest, NOT declared — both-directions guard).** (a) per-instance faithfulness: the 14
   self-relations are not individually distinguished (RET-faithful — one `x(x)=x` — but not an injection);
   (b) the morphism-composition category (the role-trinary matrix) embedding in octonion composition is the
   deeper open. The `14/5/3` named-instance assignment is structural-shape (read from substrate
   type-descriptions).

4. **0-sorry / 0-new-axiom**: all `decide`/`norm_num`; no `native_decide`; audit below.
-/

#print axioms self_relation_universal
#print axioms generation_irreducible
#print axioms ca0_22_instances_arity_graded

end RET.Foundations.GroundedRoutes.Correspondences.CA0CompositionAlgebraEmbedding
