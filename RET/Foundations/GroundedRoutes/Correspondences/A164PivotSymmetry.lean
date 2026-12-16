/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.A164PivotSymmetry — the trinary-leg enumeration

This module holds one enumeration and its cardinality, and nothing else. `TrinaryLeg` names the
three legs of self-relation (discrete / bridge / spectral); `three_trinary_legs` counts them. Both
are consumed downstream:

| consumer | what it takes |
|---|---|
| `Correspondences.TowerLimitOnlyScope` | `base := Fintype.card TrinaryLeg`, `base_eq_three := three_trinary_legs` — the modulus of the limit-only tower |
| `Convergence.TrinaryIsTheDepthTwoBitAddress` | the same cardinality, against the depth-two stem |

Read the enumeration as an enumeration. It fixes a cardinality and indexes the legs; it does not
derive either.

## The pivot structures are NOT here — and the ones that used to be were vacuous

This module previously also carried `PivotTriple`, `AmbientTriple`, `DPairCorrespondence`,
`A164TotalStructure`, `three_legs_plus_ambient_equals_four` and a joint-specification theorem
existentially quantifying over them. Every field of every one of those structures was `Unit`, the
joint specification's conjuncts were `True`, and nothing anywhere in the tree referenced any of
them. They were attestations, not content, and they are removed. **The load-bearing content is:**

| was | is |
|---|---|
| `PivotTriple` — three `Unit` fields per leg | `Correspondences.TrinaryScopeFormalization` — the three legs' precision scopes, each a determination statement about what a reading fixes; and `Neuro.ScopeIsIndexedByTheVertex`, where a scope is *computed* from a vertex's two position bits and mentions no vertex by name |
| `DPairCorrespondence` — `dPairAttestation`, `hDS1Substrate`, `wickEtaIDualityAttestation`, all `Unit` | `Neuro.DualScopeIsTheRegisterExchange` — the discrete↔spectral exchange computed from the mirror register's arrow reversal (`dualScope_is_induced_by_the_mirror`), an involution swapping the two poles with the bridge its unique fixed point, uniqueness resting on no vertex being isolated |
| `AmbientTriple` — GCC / IRC(A) / integration / σ_T, all `Unit` | `Convergence.CanonicalCouplingOrder` — those couplings as positions of the forced passage, with the ambient beside them and excluded by the within-predicates, IRC and integration the two poles and GCC's window the five between (`the_meta_trinary`) |
| `A164TotalStructure` — 3 legs + 1 ambient | `Convergence.CA0SkeletonIsTetrahedron` — the trinary and its ambient as the skeleton's four vertices (`skeleton_is_tetrahedron`) |
| `three_legs_plus_ambient_equals_four` — `3 + 1 = 4` by `decide` | `Convergence.CompleteFigureIsTheBridgePrinciple.skeleton_complete_derived` — the figure on those four derived from No-Privileged-Selection plus 2-transitivity, rather than counted |

## Where the `3` is derived

`three_trinary_legs` is `decide` over a declared three-constructor type: it counts the legs, it does
not derive the count. The derivation is

  > `Convergence.OneReinforcingComponentAtTwoStrata.trinary_card_is_two_pow_two_minus_one` — the
  > trinary's cardinality is `2² − 1`: the four two-bit addresses less the one whose action is the
  > identity, the reinforcing component (`the_reinforcing_address`).

That module's `modulus_eq_tower_base` records that the derived value and `TowerLimitOnlyScope.base`
agree, so nothing running on `base` is disturbed. It records the agreement rather than re-pointing
`base` at the derived modulus because it is itself downstream of `TowerLimitOnlyScope`; re-pointing
would cycle. The value to build on is the one obtained by exclusion.

## References

* `00_RESEARCH_GUIDE.md` Part V — *The Three Trinaries*.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace RET.Foundations.GroundedRoutes.Correspondences.A164PivotSymmetry

/-! ## The three trinary legs (enumerated) -/

/-- The three legs of self-relation: discrete, bridge, spectral. -/
inductive TrinaryLeg : Type where
  | discrete
  | bridge
  | spectral
  deriving DecidableEq, Repr, Fintype

/-- **F — there are three legs.** A count of the constructors above; the *derivation* of the `3` is
`OneReinforcingComponentAtTwoStrata.trinary_card_is_two_pow_two_minus_one` (see the header). -/
theorem three_trinary_legs : Fintype.card TrinaryLeg = 3 := by decide

#print axioms three_trinary_legs

end RET.Foundations.GroundedRoutes.Correspondences.A164PivotSymmetry
