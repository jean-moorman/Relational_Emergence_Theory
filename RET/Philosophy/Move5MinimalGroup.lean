/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.Move5MinimalGroup — Z/2 forcing from group-theoretic minimality

Extends L11 (`Move5MinimalBinary`) from carrier-minimality to
group-uniqueness: not only is the minimal binary 2-element, but the
**minimal non-trivial group is uniquely Z/2** (up to canonical
isomorphism).

## Decoding to WS1 / Research Guide Part I

L11 proved Move 5 at the carrier level: the minimal binary modality has
2 elements, realized as `Bool` with `swap`. The Z/2 anchor was supplied
by `RET.Foundations.ZTwo` (the chain `Multiplicative (ZMod 2) ≃* Perm
(Fin 2) ≃* Perm (Unit ⊕ Unit)`).

This module completes Move 5's group-theoretic content: *any* group with
exactly two elements is canonically isomorphic to `Multiplicative (ZMod 2)`.
Combined with L11's carrier-minimality, this shows the minimal non-trivial
group is uniquely Z/2.

The proof **constructs** the isomorphism, from the forced multiplication
table: at two, three cells are the identity law and the fourth is the
return closing, because the only idempotent in a group is the identity
(`TheMinimalGroupLawIsTheReturn`).

*Until 2026-09-10 this cited Mathlib's `mulEquivOfPrimeCardEq` — any two
groups of prime cardinality are canonically isomorphic, i.e. the
classification of groups of prime order, carrying Lagrange, cyclicity and
primality with it. None of that is needed at two, and none of it is
RET's.*

## Encoding

* `two_element_group_iso_zmod_two` — any group of order 2 is iso to
  `Multiplicative (ZMod 2)`.
* `minimal_nontrivial_group_is_z2` — the corollary: the minimal
  non-trivial group is unique up to canonical isomorphism, and that
  unique group is Z/2.

## R-α discipline

This module ships with **0 `sorry`**, and since 2026-09-10 with **no
classification-of-prime-order-groups import on the load-bearing path**.
The group-uniqueness step is derived in `TheMinimalGroupLawIsTheReturn`
from the identity law and one cancellation.

## References

* `00_RESEARCH_GUIDE.md` Part I — *The Minimal Binary Modality* (Move 5).
* `WS1_findings.md` Sessions 1–6 — Move 5 derivation; reinforcing /
  non-reinforcing binary; Z/2 forcing.
* `RET.Foundations.ZTwo` — Z/2 anchor (`Multiplicative (ZMod 2)`,
  cardinality lemmas, `mulEquivOfPrimeCardEq`).
* `RET.Philosophy.Move5MinimalBinary` (L11) — carrier-level Move 5
  formalization (Bool + swap; `move5_lower_bound`; `move5_z2`).
-/

import RET.Foundations.ZTwo
import RET.Philosophy.TheMinimalGroupLawIsTheReturn
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

namespace RET.Philosophy.Move5MinimalGroup

open RET.Foundations.ZTwo

universe u

/-! ## Two-element groups are uniquely Z/2 -/

/-- **Move 5 (group-theoretic uniqueness).** Any group of order 2 is
canonically isomorphic to `Multiplicative (ZMod 2)`.

This is the group-theoretic refinement of L11's Move 5: not only is the
minimal binary 2-element (`move5_lower_bound`), but the *group structure*
on a 2-element type is unique up to canonical isomorphism — and that
unique group is Z/2.

The isomorphism is constructed rather than cited: the multiplication
table at two is forced cell by cell — three by the identity law, the
fourth because the only idempotent in a group is the identity — and the
map to `ℤ/2` is built from it (`TheMinimalGroupLawIsTheReturn.theIso`). -/
theorem two_element_group_iso_zmod_two
    {G : Type u} [Group G] [Fintype G]
    (h : Fintype.card G = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) :=
  RET.Philosophy.TheMinimalGroupLawIsTheReturn.group_uniqueness_at_two h

/-- **Move 5 (group minimality + uniqueness, combined).** The minimal
non-trivial group is unique up to canonical isomorphism, and that group
is Z/2. Composes L11's carrier-minimality (`move5_lower_bound`) with
`two_element_group_iso_zmod_two` group-uniqueness.

**Corrected 2026-09-10.** This note read: *"the carrier-minimality content
is the cardinality hypothesis `Fintype.card G = 2`, which **encodes** 'G is
minimal non-trivial'"*. That is an encoding — the word "minimal" in the
name and the prose, with the type carrying a number — and RET admits no
reading in place of a derivation.

Minimality is now stated as minimality and the cardinality is its
consequence: `MinimalityIsTheArrowsTwoEnds.minimalSeparating_iff_card_two`
proves the two conditions equivalent, and derives the value — the degrees
Move 5 excludes are exactly the two ends of the arrow `0 → 1`, so the
first degree past them is the sink's plus the least step a count admits.
`NothingForcesZTwo` takes minimality and returns the cardinality. The
hypothesis below is retained as the group-theoretic input at exactly the
point where the group structure enters; it is discharged upstream. -/
theorem minimal_nontrivial_group_is_z2
    {G : Type u} [Group G] [Fintype G] [Nontrivial G]
    (h_minimal : Fintype.card G = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) :=
  two_element_group_iso_zmod_two h_minimal

/-- **Move 5 (group-uniqueness, on RET's own object).** The same theorem with the minimal binary's
own permutation group as target — the group whose non-identity element is Move 5's mode-swap.

Prefer this form where the target is free: reaching `Multiplicative (ZMod 2)` elaborates through
`ZMod`'s instance graph, which wants `Fact (Nat.Prime 2)`, while this one's dependency closure
contains no primality, no field and no classification theorem at all. That difference is a property
of the two targets; the derivation is the same forced table in both cases. -/
theorem two_element_group_iso_perm_minimal_binary
    {G : Type u} [Group G] [Fintype G]
    (h : Fintype.card G = 2) :
    Nonempty (G ≃* Equiv.Perm RET.Philosophy.Move5MinimalBinary.MinimalBinary) :=
  RET.Philosophy.TheMinimalGroupLawIsTheReturn.group_uniqueness_at_two_native h

/-! ## Witness model — `Multiplicative (ZMod 2)` itself is order-2 -/

/-- Multiplicative (ZMod 2) has order 2 (`Fintype.card` form, for
applying `two_element_group_iso_zmod_two`). -/
lemma card_multiplicative_zmod_two_fintype :
    Fintype.card (Multiplicative (ZMod 2)) = 2 := by
  rfl

/-- Move 5's group-uniqueness applied to `Multiplicative (ZMod 2)` itself:
the trivial witness that Z/2 is iso to Z/2. Sanity check. -/
example : Nonempty (Multiplicative (ZMod 2) ≃* Multiplicative (ZMod 2)) :=
  two_element_group_iso_zmod_two card_multiplicative_zmod_two_fintype

/-! ## Decoding remark

The Z/2-forcing-from-minimality encoding rests on:

1. **Carrier-minimality + group-uniqueness composition.** L11 proves the
   carrier is 2-element (no smaller cardinality admits a non-trivial
   endomap). This module proves the group structure on that carrier is
   uniquely Z/2 (any group of order 2 is iso to Z/2). Together they
   show: the minimal non-trivial group is uniquely Z/2.

2. **The group-uniqueness is derived, not imported.** It was
   `mulEquivOfPrimeCardEq` — the classification of groups of prime order —
   until 2026-09-10. At two no classification is needed: the table's four
   cells are forced, three by the identity law and the fourth because the
   only idempotent in a group is the identity, so the isomorphism is
   constructed (`TheMinimalGroupLawIsTheReturn`). Natively that fourth
   cell is the return closing — the non-identity mode composed with
   itself comes back — and at the minimal binary's own permutation group
   it is Move 5's `swap_involutive`.

3. **Composition with L11.** L11's `move5_main` and L18's
   `two_element_group_iso_zmod_two` are independent facets of Move 5
   (carrier-level vs group-level). Together they exhibit Move 5's full
   content: the minimal binary is 2-element, and the unique non-trivial
   group structure on it is Z/2.

4. **Anchor consistency with ZTwo.** `RET.Foundations.ZTwo` already
   exhibits the chain `Z/2 ≃ S₂ ≃ Aut(1+1)`. This module's
   `two_element_group_iso_zmod_two` complements that by showing any
   abstract group of order 2 is iso to the Z/2 anchor, not just S₂ or
   Aut(1+1).

## Open extensions

- **Carrier-level + group-level joint theorem.** A combined statement
  "any structure (carrier + non-trivial endomap with group axioms) of
  minimal cardinality is uniquely Z/2" would tie L11 and L18 into a
  single composite. Mostly bookkeeping; useful for citation.
- **Higher-order minimal groups.** The minimal non-abelian group is
  S₃ (order 6); the minimal non-cyclic group is V₄ (Klein four-group,
  order 4); etc. These connect to the framework's irregular-invariants
  posture (Research Guide Part VIII) — irregularity in the minimal
  group structure at successive abstraction levels.
- **Group → ring → field at minimal cardinality.** Z/2 is also the
  minimal non-trivial ring and minimal non-trivial field. Move 5's
  content extends through the algebraic hierarchy in this sense. -/

end RET.Philosophy.Move5MinimalGroup
