/-
Copyright (c) 2026 RET program. GPL-3.0.

# SevenCouplingTowerLevels — seven labels for the seven CA-0 couplings, and nothing else

This is a **label type**. It carries seven constructors, `DecidableEq`, and no order.

## ⚠ RETRACTED 2026-09-05 (maintainer-directed) — the index `idx` and its successor wiring

This module previously carried an index `idx : TowerLevel → Fin 7` running
`intrinsic → source → structural → cross-view → phase → granular → generative`, a successor `next`
ascending it, and `next_strictMono` proving the ascent strict. **All three are removed.**

There is exactly one CA-0 ordering, and it is derived from **depth of self-relation**:

  > `CanonicalCouplingOrder.rank` — `IRC → GCC → granular → phase → internal → cross-view → integration`

pinned by `unique_linearization` (any rank bounded by seven respecting the forcing relation **is**
`rank`). Every other ordering of the seven is a fabrication. `idx` was one: it violated the forcing at
`gcc ≺ granular`, established from the granular carry being a faithful section of the collapse.

The removal goes further than the refutation that preceded it, and deliberately. Keeping a refuted
index beside the derived one leaves two orders in the tree and invites the second to be cited as a
convention; and a refutation adds nothing to `unique_linearization`, which already excludes *every*
incompatible rank rather than one exhibited rival. So the fabrication is gone rather than annotated.

**A declaration order is not an order.** The seven constructors below are listed in some sequence
because Lean requires one. Nothing may be read off that sequence — no `Fin 7` map, no successor, no
comparison. Anything order-bearing takes `CanonicalCouplingOrder.rank`.

## Why the labels stay

Three modules consume `TowerLevel` purely as labels, never as an order: `GPNStrongReturnFlow` uses it
as the arity of the out/return pair, `GPNStrongCascadeGeneration` and
`GPNStrongSevenCouplingGeneration` as constructor tags. Their own docstrings say so, and none
references `idx`.

The rung module `SevenCouplingTower` was removed 2026-09-03 (maintainer-authorised): its order was
the refuted one, two of its seven rungs were theorems about the classical `ζ`, and nothing imported
it. Its content is carried natively by `CanonicalCouplingOrder` (the order), `OnlyTheCascadeGenerates`
(which coupling generates, decided positionally over all seven) and `TheReturnRetractsToTheWeld`
(where the return lands).

The namespace stays `SevenCouplingTower`, so every existing reference resolves as before.
-/

namespace RET.Convergence.SevenCouplingTower

/-! ## The seven labels

Seven tags for the seven CA-0 couplings. **No order.** The constructor sequence is a Lean
requirement and carries no content; `CanonicalCouplingOrder.rank` is the order. -/

/-- The seven CA-0 couplings, as labels. Carries no order — see the module header. -/
inductive TowerLevel
  | irc | source | structural | crossView | phase | granular | integration
deriving DecidableEq

/-- **F — the seven labels are seven.** The only structural fact this type carries beyond
decidable equality: the labels are pairwise distinct, which is what a tag set needs and all it
needs. -/
theorem labels_are_distinct :
    TowerLevel.irc ≠ TowerLevel.source ∧
    TowerLevel.source ≠ TowerLevel.structural ∧
    TowerLevel.structural ≠ TowerLevel.crossView ∧
    TowerLevel.crossView ≠ TowerLevel.phase ∧
    TowerLevel.phase ≠ TowerLevel.granular ∧
    TowerLevel.granular ≠ TowerLevel.integration := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Axiom footprint -/

#print axioms labels_are_distinct

end RET.Convergence.SevenCouplingTower
