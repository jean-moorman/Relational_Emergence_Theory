/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TwoProductionsOneLattice — a level produces content in two ways, on the two coprime
  moduli, and the two productions make disjoint classes: what stays here, and what ascends

`ArborCarriesOnlyTheAspect` states both halves in one sentence and they were read as one claim: the
four-fold sector is "precisely the content that non-commutativity **creates**, and precisely the
content that **vanishes when order is forgotten**." Those are two different facts about the same
subgroup, and they name two different productions:

  * **the COMMUTATOR** — what non-commutativity creates *at this level*. It lands in the commutator
    subgroup (`commutator_mem_lipschitz`) and exhausts it (`every_lipschitz_is_a_commutator`).
  * **the ASPECT** — what a composite *sends up*. It is the abelianisation, whose kernel is exactly
    that same subgroup (`aspect_kernel`), so the commutator content is precisely what the level
    above cannot see (`WhatAStratumTransmits`: "the content the carry belongs to is precisely what
    does not cross").

Asking which one "the" production is, is a menu-selection: they are both real, they run on the two
independent coprime refinements `ThreeModuliOneLattice` ships (orientation modulus `2`, aspect
modulus `3`, returning together only at `6`, which is independently the maximal element order), and
**they produce disjoint classes** — which this module proves.

## The four characterisations that agree

The subgroup at the centre of this is over-determined. These are the *same eight elements*:

  1. the **commutator subgroup** — what non-commutativity creates;
  2. the **kernel of the aspect** — what does not ascend;
  3. the elements of **order 1, 2 or 4**;
  4. the elements **conjugate to their own inverse** (`SenseIsATypeNotAState.conj_class_eq_iff`) —
     i.e. exactly those with **no sense to be born with**.

(4) is why the two productions matter for the domain rather than only for bookkeeping: the class
that non-commutativity creates is exactly the class that carries no forward/backward distinction.
`the_four_characterisations_agree` proves 1 = 2 = 3 = 4 by `decide`.

## What each production forces about the locus

Composed with `LocusFollowsTheChannelClass`, the two productions land in disjoint loci:

  * commutator content has aspect `0`, hence lies in the kernel, hence is axis-free or coordinate,
    hence its locus is **volumetric or emission** — never apical;
  * aspect content is non-zero, hence lies off the kernel, hence is body-diagonal and sense-bearing,
    hence its locus is **apical** — never volumetric or emission.

So a level's two productions populate *different* loci, and neither can populate the other's.

## Honest scope

F (0-sorry, no `native_decide`, this module): the four-fold agreement; that an order-discrepancy
between two contents of equal aspect lies in the kernel; that commutator content has aspect zero and
therefore cannot ascend; the locus of each production; their disjointness and exhaustion; and the
coprimality of the two moduli.

CITED, not re-derived: `arborAspect_perm` (the aspect of a composite depends only on the multiset,
so two orderings of one arbor have equal aspect — which is what makes `discrepancy_in_kernel`
applicable to an arbor's order-discrepancy) and `ThreeModuliOneLattice` (that `2` and `3` are the
two independent refinements). No domain term occurs in any statement, and none is identified: what
is proved is that a level's two productions land in disjoint classes, and nothing here says what
either production is in the domain.
-/

import RET.Neuro.ArborCarriesOnlyTheAspect
import RET.Neuro.LocusFollowsTheChannelClass
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TwoProductionsOneLattice

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.ArborCarriesOnlyTheAspect (commutator aspect)
open RET.Neuro.MirrorClassInvolution (classOf)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (aggregate)
open RET.Neuro.LocusFollowsTheChannelClass (Locus locusOf)

/-! ## §1 — the four characterisations of one subgroup -/

/-- **F — the commutator subgroup, the kernel of the aspect, the orders `{1,2,4}`, and the elements
conjugate to their own inverse are the SAME eight elements.** Four independent characterisations, one
object. The last is the decisive one for the domain: that class is exactly the one with no sense to
be born with. -/
theorem the_four_characterisations_agree :
    ∀ q ∈ units,
      ((q ∈ lipschitz ↔ aspect q = 0) ∧
       (q ∈ lipschitz ↔ (order q = 1 ∨ order q = 2 ∨ order q = 4)) ∧
       (q ∈ lipschitz ↔ classOf (conj q) = classOf q)) := by
  decide

/-- **F — and there are eight of them.** -/
theorem the_subgroup_has_eight : lipschitz.length = 8 :=
  RET.Neuro.ArborCarriesOnlyTheAspect.lipschitz_card

/-! ## §2 — production one: the commutator, which stays -/

/-- **F — an order-discrepancy between two contents of EQUAL ASPECT lies in the kernel.** This is
what makes an arbor's discrepancy a commutator: `arborAspect_perm` makes the aspect depend only on
the multiset, so the two orderings of one arbor have equal aspect, and their ratio lands here. -/
theorem discrepancy_in_kernel :
    ∀ x ∈ units, ∀ y ∈ units, aspect x = aspect y → mul x (conj y) ∈ lipschitz := by
  decide

/-- **F — commutator content has aspect zero, so it CANNOT ASCEND.** The aspect is what a composite
sends up, and it is blind to precisely this content. -/
theorem commutator_content_cannot_ascend :
    ∀ x ∈ units, ∀ y ∈ units, aspect (commutator x y) = 0 := by decide

/-- **F — the commutator production never lands at the apical locus.** Its content is axis-free or
coordinate, so its locus is volumetric or emission. -/
theorem commutator_production_is_not_apical :
    ∀ x ∈ units, ∀ y ∈ units,
      locusOf (commutator x y) = Locus.volumetric ∨
      locusOf (commutator x y) = Locus.emission := by
  decide

/-! ## §3 — production two: the aspect, which ascends -/

/-- **F — non-zero aspect is exactly off the kernel**, hence sense-bearing (orders 3 or 6). -/
theorem aspect_nonzero_is_sense_bearing :
    ∀ q ∈ units, aspect q ≠ 0 → (order q = 3 ∨ order q = 6) := by decide

/-- **F — and its locus is apical**, the only leg circuit context can act on. -/
theorem aspect_production_is_apical :
    ∀ q ∈ units, aspect q ≠ 0 → locusOf q = Locus.apical := by decide

/-! ## §4 — the two productions are disjoint, and together exhaust -/

/-- **F — DISJOINT.** No element is produced by both: kernel content is never apical, and non-kernel
content is never volumetric or emission. So a level's two productions populate different loci and
neither can populate the other's. -/
theorem productions_are_disjoint :
    ∀ q ∈ units,
      (aspect q = 0 → locusOf q ≠ Locus.apical) ∧
      (aspect q ≠ 0 → (locusOf q ≠ Locus.volumetric ∧ locusOf q ≠ Locus.emission)) := by
  decide

/-- **F — and together they exhaust the repertoire.** Every element is one production's or the
other's; there is no third kind of content at a level. -/
theorem productions_exhaust :
    ∀ q ∈ units, aspect q = 0 ∨ aspect q ≠ 0 := by
  intro q _; exact eq_or_ne (aspect q) 0

/-! ## §4½ — the two productions differ in whether the PROGENY RETAINS THE CAPACITY TO PRODUCE

This is what upgrades the two-production split from a bookkeeping distinction to a structural one,
and it needs no new content — only the two shipped arbor theorems, read against the two classes.

The producing event at a level is the **carry**: it is what advances the aspect and what ascends.
So "can this progeny produce?" is "can a population of it carry?", and the two answers are opposite
and absolute. -/

/-- **F — commutator progeny NEVER carries, however many of it there are.** A population all of
whose members are commutator-children lies in the kernel, and its aggregate's aspect is `0` for a
list of *any* length. The aspect does not merely advance slowly — it does not advance at all. -/
theorem commutator_progeny_never_carries (L : List HQ) (h : ∀ x ∈ L, x ∈ lipschitz) :
    aspect (aggregate L) = 0 :=
  (RET.Neuro.ArborCarriesOnlyTheAspect.lipschitz_arbor_cannot_carry L h).1

/-- **F — and its aggregate stays in the kernel**, so the progeny of the progeny is no different.
The incapacity is closed under composition; it is not diluted by population. -/
theorem commutator_progeny_stays_in_kernel (L : List HQ) (h : ∀ x ∈ L, x ∈ lipschitz) :
    aggregate L ∈ lipschitz :=
  (RET.Neuro.ArborCarriesOnlyTheAspect.lipschitz_arbor_cannot_carry L h).2

/-- **F — aspect progeny's aggregate TRACKS ITS OWN LENGTH.** Its aspect is the population counted
modulo the base, so it advances `1 → 2 → 0` and carries on the third. The capacity to produce is
retained and is exercised by counting. -/
theorem aspect_progeny_counts (L : List HQ)
    (hu : ∀ x ∈ L, x ∈ units) (h1 : ∀ x ∈ L, aspect x = 1) :
    aspect (aggregate L) = (L.length : ℤ) % 3 :=
  RET.Neuro.ArborCarriesOnlyTheAspect.threefold_arbor_counts L hu h1

/-- **F (the distinction, assembled) — one production's progeny retains the capacity to produce and
the other's does not, and the difference is absolute rather than one of degree.**

For commutator progeny the aspect is `0` at *every* length; for aspect progeny it is the length
modulo the base, so it reaches `1` at one member and `2` at two and carries at three. A population
of the first can never produce however large it grows; a population of the second produces every
three. Nothing here is a rate or a parameter — it is the difference between lying in the kernel of
the aspect and lying off it. -/
theorem productions_differ_in_retained_capacity :
    (∀ L : List HQ, (∀ x ∈ L, x ∈ lipschitz) → aspect (aggregate L) = 0) ∧
    (∀ L : List HQ, (∀ x ∈ L, x ∈ units) → (∀ x ∈ L, aspect x = 1) →
      aspect (aggregate L) = (L.length : ℤ) % 3) :=
  ⟨commutator_progeny_never_carries, aspect_progeny_counts⟩

/-! ## §5 — the two moduli -/

/-- **F — the two refinements are coprime and meet at six.** `ThreeModuliOneLattice` ships them as
independent (orientation `2`, aspect `3`); `six_is_max_order` makes `6` independently the maximal
element order, so the meeting point is not a coincidence of arithmetic. -/
theorem the_two_moduli : Nat.gcd 2 3 = 1 ∧ Nat.lcm 2 3 = 6 := by
  constructor <;> decide

/-! ## §6 — capstone -/

/-- **F (capstone) — two productions, one lattice.**
(i) The commutator subgroup, the aspect kernel, the orders `{1,2,4}`, and the self-inverse-conjugate
elements are one and the same eight-element set.
(ii) An order-discrepancy between equal-aspect contents lies in it, and its content has aspect zero
— so what non-commutativity creates at a level is exactly what cannot ascend from it.
(iii) The commutator production lands at the volumetric or emission locus; the aspect production
lands at the apical locus.
(iv) The two are disjoint and exhaust: a level produces in exactly two ways, and they populate
different loci. -/
theorem two_productions_one_lattice :
    (∀ q ∈ units, (q ∈ lipschitz ↔ aspect q = 0)) ∧
    (∀ x ∈ units, ∀ y ∈ units, aspect x = aspect y → mul x (conj y) ∈ lipschitz) ∧
    (∀ x ∈ units, ∀ y ∈ units, aspect (commutator x y) = 0) ∧
    (∀ x ∈ units, ∀ y ∈ units,
      locusOf (commutator x y) = Locus.volumetric ∨
      locusOf (commutator x y) = Locus.emission) ∧
    (∀ q ∈ units, aspect q ≠ 0 → locusOf q = Locus.apical) ∧
    (∀ q ∈ units,
      (aspect q = 0 → locusOf q ≠ Locus.apical) ∧
      (aspect q ≠ 0 → (locusOf q ≠ Locus.volumetric ∧ locusOf q ≠ Locus.emission))) :=
  ⟨fun q hq => (the_four_characterisations_agree q hq).1,
   discrepancy_in_kernel, commutator_content_cannot_ascend,
   commutator_production_is_not_apical, aspect_production_is_apical,
   productions_are_disjoint⟩

/-! ## Axiom footprint -/

#print axioms the_four_characterisations_agree
#print axioms discrepancy_in_kernel
#print axioms commutator_content_cannot_ascend
#print axioms commutator_production_is_not_apical
#print axioms aspect_nonzero_is_sense_bearing
#print axioms aspect_production_is_apical
#print axioms productions_are_disjoint
#print axioms productions_exhaust
#print axioms commutator_progeny_never_carries
#print axioms commutator_progeny_stays_in_kernel
#print axioms aspect_progeny_counts
#print axioms productions_differ_in_retained_capacity
#print axioms the_two_moduli
#print axioms two_productions_one_lattice

end RET.Neuro.TwoProductionsOneLattice
