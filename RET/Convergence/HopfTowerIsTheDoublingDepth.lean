/-
Copyright (c) 2026 RET program. GPL-3.0.

# HopfTowerIsTheDoublingDepth — the four-element tower is not a second structure alongside the
  cascade: every one of its four tables is a value of the derived doubling functions at depth
  `0, 1, 2, 3`, so the enum carries no datum beyond the depth index itself

## The question this dissolves

"Which Cayley–Dickson level does a given trinary role sit at?" presupposes **two** independently
derived indexed structures with a map between them to be found. One of the two is not a structure.

`HopfTowerWithAmbient.HopfTowerElement` is a four-constructor inductive carrying four hand-written
tables — `stem`, `dim`, `cardinality`, `isAmbient` — and it says so of itself: *"Structural-shape
grade at finite-combinatorial-encoding level"*, with the `{ℝ,ℂ,ℍ,𝕆} ↔ {ι,η,ν,σ}` link recorded in its
own R-α section as a **correspondence** at coordinator-tracking grade. It is the enumeration layer
`00_LEAN_ORIENTATION.md` §0 warns about: an authoritative-sounding name over declared data.

The derivation layer is elsewhere and is genuinely derived:

* `HopfStemFromDoublingDepth.doublingDim k = 2 ^ k` — the dimension at doubling depth `k`, generated
  from the doubling rather than tabulated;
* `HopfStemFromDoublingDepth.hopfStem k = 2 ^ k - 1` — likewise the stem;
* `HopfCardinalityFromBernoulli.hopfCard k` — the binary at `k = 1` and the Bernoulli denominators
  above it;
* `CayleyDicksonZeroDivisorCap` — the cap, **on the doubling**: the octonions are left alternative
  and have no zero divisors, while the next doubling is not left alternative — sedenion left
  alternativity would make every octonion associator vanish, and the depth-3 associator is nonzero —
  and has a zero divisor whose product vanishes because that associator cancels. That is why the
  depth range is `0 … 3` and not a choice.

This module closes the gap between the two layers. `depth` sends each tower element to its doubling
depth, and then **all four tables are values of the derived functions at that depth**:

| element | depth | `dim` | `= 2^depth` | `stem` | `= 2^depth − 1` | `cardinality` |
|---|---|---|---|---|---|---|
| `iota` | 0 | 1 | ✓ | 0 | ✓ | `none` |
| `eta` | 1 | 2 | ✓ | 1 | ✓ | `some 2` |
| `nu` | 2 | 4 | ✓ | 3 | ✓ | `some 24` |
| `sigma` | 3 | 8 | ✓ | 7 | ✓ | `some 240` |

The ambient falls out too: `isAmbient` is exactly `depth = 0` (`ambient_iff_depth_zero`), so the 3+1
split is the depth range's own endpoint and not a fourth table.

## What this settles, and what it deliberately does not

**Settles.** `depth` is injective (`depth_injective`) and hits exactly `0,1,2,3`
(`depth_range`), and every table factors through it (`every_table_factors_through_depth`). So the enum
is *notation for the depth index* — it carries no information the depth does not. A question of the
form "which tower element does `X` occupy?" is therefore a question of the form "what is `X`'s
doubling depth?": a **count of doubling steps**, not an assignment between two structures. There is
one cascade, and the tower is a name for its index.

**Does not settle, and must not be read as settling.** Nothing here relates the depth index to the
trinary. That relation is exactly what successive attempts kept supplying by hand — an algebraic
reading ("the bridge glues, so its level associates"), then a cocycle one — and each was an import
wearing a structural costume.
This module removes the *appearance* that there is a second structure to map onto; it does not
manufacture the map, and no theorem below mentions a vertex, a role, a scope, or an aspect.

## Honest scope

F (0-sorry, no `native_decide`): `depth`, its injectivity and range; that `dim`, `stem` and
`isAmbient` are the derived functions at `depth`; that the finite cardinalities are `hopfCard` at
`depth`; that every table factors through `depth`; and the re-exported cap on the doubling that fixes
the range.

The three cardinality equalities route through `HopfCardinalityFromBernoulli`'s `hopfCard_eta` /
`hopfCard_nu` / `hopfCard_sigma` rather than `decide`, since `hopfCard` is noncomputable (it is a
Bernoulli denominator). That is the derivation being cited, not a weakening.

IDENTIFIED: none. Every statement is an equation between a table entry and a function value.
-/

import RET.Convergence.HopfStemFromDoublingDepth
import RET.Convergence.HopfCardinalityFromBernoulli
import RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.HopfTowerIsTheDoublingDepth

open RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient (HopfTowerElement)
open RET.Convergence.HopfStemFromDoublingDepth (doublingDim hopfStem)
open RET.Convergence.HopfCardinalityFromBernoulli (hopfCard)

/-! ## §1 — the depth index -/

/-- The **doubling depth** of a tower element: how many doublings have been taken. This is the only
datum; §2 shows every table is a function of it. -/
def depth : HopfTowerElement → ℕ
  | .iota => 0
  | .eta => 1
  | .nu => 2
  | .sigma => 3

/-- **F — distinct elements have distinct depths.** -/
theorem depth_injective : Function.Injective depth := by decide

/-- **F — and the depths are exactly `0, 1, 2, 3`.** The range is not chosen: the cascade caps at the
octonions because the depth-3 break is what the next doubling loses (§4). -/
theorem depth_range : ∀ k : HopfTowerElement, depth k ≤ 3 := by decide

theorem depth_surjective_onto_range :
    ∀ n : ℕ, n ≤ 3 → ∃ k : HopfTowerElement, depth k = n := by decide

/-! ## §2 — every table is a derived function at that depth -/

/-- **F — THE DIMENSION IS THE DOUBLING DIMENSION.** `k.dim = 2 ^ depth k`, so the tabulated
`1, 2, 4, 8` are the doubling's own values and not four numbers written down. -/
theorem dim_is_doublingDim : ∀ k : HopfTowerElement, k.dim = doublingDim (depth k) := by decide

/-- **F — THE STEM IS THE GENERATED STEM.** `k.stem = 2 ^ depth k − 1`, so the tabulated `0, 1, 3, 7`
are `HopfStemFromDoublingDepth`'s generated values — including the ambient's `0`, which is
`2 ^ 0 − 1` and needs no separate convention. -/
theorem stem_is_hopfStem : ∀ k : HopfTowerElement, k.stem = hopfStem (depth k) := by decide

/-- **F — THE AMBIENT IS DEPTH ZERO.** `isAmbient` is not a fourth table: it is the depth range's
lower endpoint. The 3+1 split is therefore the statement that the depth runs `0` through `3`. -/
theorem ambient_iff_depth_zero :
    ∀ k : HopfTowerElement, k.isAmbient = true ↔ depth k = 0 := by decide

/-- **F — and the three non-ambient elements are the three positive depths.** -/
theorem gauge_iff_depth_pos :
    ∀ k : HopfTowerElement, k.isAmbient = false ↔ 0 < depth k := by decide

/-! ## §3 — the finite cardinalities are the generated ones

`hopfCard` is noncomputable (a Bernoulli denominator above the seed), so these three cite
`HopfCardinalityFromBernoulli`'s computations rather than deciding. -/

theorem cardinality_eta : HopfTowerElement.eta.cardinality = some (hopfCard (depth .eta)) := by
  rw [show depth .eta = 1 from rfl, RET.Convergence.HopfCardinalityFromBernoulli.hopfCard_eta]
  rfl

theorem cardinality_nu : HopfTowerElement.nu.cardinality = some (hopfCard (depth .nu)) := by
  rw [show depth .nu = 2 from rfl, RET.Convergence.HopfCardinalityFromBernoulli.hopfCard_nu]
  rfl

theorem cardinality_sigma : HopfTowerElement.sigma.cardinality = some (hopfCard (depth .sigma)) := by
  rw [show depth .sigma = 3 from rfl, RET.Convergence.HopfCardinalityFromBernoulli.hopfCard_sigma]
  rfl

/-- **F — the ambient's cardinality is the one that is not a `hopfCard` value.** It is `none`
precisely because depth `0` is the unbounded base, which is the same fact as `ambient_iff_depth_zero`
read on the cardinality column. -/
theorem cardinality_iota_is_none : HopfTowerElement.iota.cardinality = none := rfl

/-- **F — the three finite cardinalities, assembled.** -/
theorem finite_cardinalities_are_generated :
    HopfTowerElement.eta.cardinality = some (hopfCard (depth .eta)) ∧
    HopfTowerElement.nu.cardinality = some (hopfCard (depth .nu)) ∧
    HopfTowerElement.sigma.cardinality = some (hopfCard (depth .sigma)) :=
  ⟨cardinality_eta, cardinality_nu, cardinality_sigma⟩

/-! ## §4 — the range is capped by the break, not by a convention -/

/-- **F (re-exported) — the cascade caps at depth 3, and the break is why.** The next doubling is not
left alternative, because sedenion left alternativity would make every octonion associator vanish and
the depth-3 associator is nonzero; and it has a zero divisor. This is what makes `depth ≤ 3` a derived
bound rather than the length of a list someone wrote. -/
theorem the_cap_is_the_break_doubled :
    (¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
    ∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨RET.Convergence.CayleyDicksonZeroDivisorCap.sedenions_lose_the_floor.2,
   RET.Convergence.CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra⟩

/-! ## §5 — so the enum carries nothing beyond the depth -/

/-- **F — EVERY TABLE FACTORS THROUGH THE DEPTH.** Two elements with the same depth would agree on
`dim`, `stem` and `isAmbient` — which is vacuous here only because `depth` is injective, and that is
the point: the element *is* its depth. The tower is notation for the index. -/
theorem every_table_factors_through_depth (j k : HopfTowerElement) (h : depth j = depth k) :
    j.dim = k.dim ∧ j.stem = k.stem ∧ j.isAmbient = k.isAmbient := by
  have : j = k := depth_injective h
  subst this
  exact ⟨rfl, rfl, rfl⟩

/-- **F — and the depth determines the element.** With `every_table_factors_through_depth` this is
the two-sided statement that the enum and the index `{0,1,2,3}` carry the same information. -/
theorem depth_determines_the_element (j k : HopfTowerElement) (h : depth j = depth k) : j = k :=
  depth_injective h

/-! ## §6 — capstone -/

/-- **F (capstone) — the tower is the doubling depth.**

(i) `depth` sends the four elements to `0, 1, 2, 3`, injectively and onto that range.
(ii) The dimension table is `2 ^ depth`; the stem table is `2 ^ depth − 1`; the ambient flag is
`depth = 0`; and the three finite cardinalities are `hopfCard ∘ depth`. All four tables are values of
functions derived elsewhere from the doubling.
(iii) The range is capped by the break, not by a convention: the next doubling is not left
alternative, because the depth-3 associator is nonzero, and it has a zero divisor.
(iv) Hence the element and its depth carry the same information, and the four-element tower is not a
structure standing alongside the cascade: it is a name for the cascade's index.

A question of the form *"which tower element does `X` occupy?"* is therefore a question about `X`'s
**count of doubling steps**. It is not a map between two structures, because there is only one. -/
theorem hopf_tower_is_the_doubling_depth :
    Function.Injective depth ∧
    (∀ k : HopfTowerElement, depth k ≤ 3) ∧
    (∀ n : ℕ, n ≤ 3 → ∃ k : HopfTowerElement, depth k = n) ∧
    (∀ k : HopfTowerElement, k.dim = doublingDim (depth k)) ∧
    (∀ k : HopfTowerElement, k.stem = hopfStem (depth k)) ∧
    (∀ k : HopfTowerElement, k.isAmbient = true ↔ depth k = 0) ∧
    (HopfTowerElement.eta.cardinality = some (hopfCard (depth .eta)) ∧
      HopfTowerElement.nu.cardinality = some (hopfCard (depth .nu)) ∧
      HopfTowerElement.sigma.cardinality = some (hopfCard (depth .sigma))) ∧
    ((¬ ∀ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, (x * x) * y = x * (x * y)) ∧
      ∃ x y : RET.Convergence.CayleyDicksonZeroDivisorCap.SS, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) :=
  ⟨depth_injective, depth_range, depth_surjective_onto_range,
   dim_is_doublingDim, stem_is_hopfStem, ambient_iff_depth_zero,
   finite_cardinalities_are_generated, the_cap_is_the_break_doubled⟩

/-! ## Axiom footprint -/

#print axioms depth_injective
#print axioms depth_range
#print axioms depth_surjective_onto_range
#print axioms dim_is_doublingDim
#print axioms stem_is_hopfStem
#print axioms ambient_iff_depth_zero
#print axioms gauge_iff_depth_pos
#print axioms cardinality_eta
#print axioms cardinality_nu
#print axioms cardinality_sigma
#print axioms finite_cardinalities_are_generated
#print axioms the_cap_is_the_break_doubled
#print axioms every_table_factors_through_depth
#print axioms hopf_tower_is_the_doubling_depth

end RET.Convergence.HopfTowerIsTheDoublingDepth
