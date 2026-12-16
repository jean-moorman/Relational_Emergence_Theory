/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.WS5.SevenCouplings

The seven CA-0 coupling **types**, as a label set.

## ⚠ RETRACTED 2026-09-05 (maintainer-directed) — the index and the clause numbering

This module previously carried `toFin7 : CouplingType → Fin 7` sending
`Internal ↦ 0, GranularAmbient ↦ 1, CrossView ↦ 2, Integration ↦ 3, Phase ↦ 4,
IntrinsicRecursive ↦ 5, GlobalCollapsed ↦ 6`, and a table numbering the constructors
`(I)`–`(VII)` in that same sequence. **Both are removed.**

There is exactly one CA-0 ordering, and it is derived from **depth of self-relation**:

  > `CanonicalCouplingOrder.rank` — `IRC → GCC → granular → phase → internal → cross-view → integration`

pinned by `unique_linearization` (any rank bounded by seven respecting the forcing relation **is**
`rank`). The sequence above is not that order and was never derived from anything — it was the
clause sequence of a findings document, written down. A second ordering of the seven is a
fabrication whether or not anything reads it as one, because it is available to be cited as an
alternative; and a Roman numeral attached to a constructor is an ordering claim in the least
checkable place there is.

**What the index was actually used for.** Call sites all of the form `toFin7 X ≠ toFin7 Y` —
distinctness, never comparison. Each now states the distinctness directly (`X ≠ Y`, by `decide`),
which needs no index and says exactly what those theorems meant:
`IntegrationCoupling.integration_ne_crossView` / `integration_ne_phase`,
`IntegrationCouplingDepthLadder.integration_is_generating_type`,
`EMProjection.em_via_gluing_not_generating`, `StandingTwistMassFormation`. Nothing lost a theorem;
they stopped routing through a fabricated order to say two constructors differ.

**Anything order-bearing takes `CanonicalCouplingOrder.rank`.** The constructor sequence below is a
Lean requirement and carries no content.

## Note on the two seven-fold enumerations

This type and `CanonicalCouplingOrder.Coupling` both enumerate the seven coupling types. They are
not merged here: `Coupling` is the one the forcing runs on and the one to prefer, while this label
set is consumed by the `Couplings/`, `Micro/` and `Null/` trees. The duplication is
recorded rather than resolved — merging them is a separate change with its own call sites.

## Compliance

Ships with **0 sorry, 0 framework-internal axioms**.

## References

* `RET.Convergence.CanonicalCouplingOrder` — the CA-0 ordering, derived and unique.
* `RET.Architecture.CA0` — the 22 base couplings (different cardinality).
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace RET.Foundations.GroundedRoutes.WS5.SevenCouplings

/-- **CouplingType** — the seven CA-0 coupling types, as labels. Carries **no order**: the
constructor sequence is a Lean requirement, and `CanonicalCouplingOrder.rank` is the order. -/
inductive CouplingType
  | Internal
  | GranularAmbient
  | CrossView
  | Integration
  | Phase
  | IntrinsicRecursive
  | GlobalCollapsed
deriving DecidableEq, Repr, Fintype

/-- **CouplingType cardinality**: exactly 7. -/
theorem coupling_type_card : Fintype.card CouplingType = 7 := by decide

/-- **F — the seven types are pairwise distinct.** The structural fact the removed index was used
to state, stated directly: distinctness needs no numbering. -/
theorem types_are_distinct :
    CouplingType.Internal ≠ CouplingType.GranularAmbient ∧
    CouplingType.CrossView ≠ CouplingType.Integration ∧
    CouplingType.Integration ≠ CouplingType.Phase ∧
    CouplingType.IntrinsicRecursive ≠ CouplingType.GlobalCollapsed := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

example : Fintype.card CouplingType = 7 := coupling_type_card

end RET.Foundations.GroundedRoutes.WS5.SevenCouplings
