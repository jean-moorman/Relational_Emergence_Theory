/-
Copyright (c) 2026 RET program. GPL-3.0.

# ConnectionCarriesTheMinimalBinary — a connection is a two-legged object, and the one-sidedness of
  its weld is Move 5 rather than a stipulation

`CrossViewLegsAreASectionRetraction` ships `Legs`, whose one-sided closure law `fwd (ret y) = y` is
taken as given from `GPNStrongReturnFlow` and whose consequences (section, retraction, idempotent
round trip, the round trip as the unique welding object) are then derived. What is *not* derived
there is the law itself: why a connection has two legs at all, and why exactly one of the two
composites is the identity.

This module supplies that, from Move 5.

## The chain

A connection is a *total correspondence* — connection is obligatory, since disconnection would be
brute structure. Being a relation, it is content (morphisms are the primary data), so by Q3 the only
relatum available to it is itself. Self-relation once actualised distinguishes its reinforcing from
its non-reinforcing mode, and for a correspondence those two modes are its two **senses**. So a
connection is a *pair* of legs, by exactly the move that gives a unit its pair of spirals — not by
anatomy and not by convention.

The pair is one object, so the two senses are welded: a closure law relating them. The law cannot be
two-sided, and that is the content formalised here:

  > `binary_collapses_iff_two_sided` — the two senses are indistinguishable *in kind* exactly when
  > both composites are the identity.

Under a two-sided weld the return identifies nothing (it never does) and neither does the forward
leg, so the two senses do the same thing and the distinction of Move 5 has collapsed to cardinality
one — the branch Move 5 rules out as "anything coarser collapses the self-relation to triviality".
Hence exactly one composite is the identity, which is `Legs` verbatim.

**Which leg carries which name is a labelling, not a selection.** `Legs`' own naming note defines
`fwd` as whatever undoes the other, so no privileged element is picked.

## What is and is not forced by the algebra

The algebra permits both: `identityConnection` is two-sided and `collapsingWitness` is not, and both
are constructed below. **What rules the two-sided case out is Move 5, not the type structure**, and
the module is arranged so that this is visible rather than hidden inside a definition.

## Scope

§1–§3 are over plain types and use no linear structure at all: the section/retraction consequences,
the round trip's idempotence, and the collapse criterion need only functions. Linearity enters in
`CrossViewLegsAreASectionRetraction` for `reflect` and the weld-uniqueness statement, and it is not
an import there either — a unit's state is the radial ⊕ isometric pair, which is a two-coordinate
module, and `2 ≠ 0` is the minimal binary being non-degenerate. §4 checks that the derived structure
and the shipped one agree, so this module licenses `Legs` rather than duplicating it.
-/

import RET.Philosophy.Move5MinimalBinary
import RET.Convergence.CrossViewLegsAreASectionRetraction
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ConnectionCarriesTheMinimalBinary

open RET.Philosophy.Move5MinimalBinary (MinimalBinary move5_lower_bound)

universe u v

variable {Src : Type u} {Tgt : Type v}

/-! ## §1 — a connection, as the pair Move 5 forces -/

/-- A **connection** between two carriers: a leg in each of its two senses, and the weld relating
them. Nothing here is typed as linear — the two senses and their weld are prior to any register
structure on the carriers. -/
structure Connection (Src : Type u) (Tgt : Type v) where
  /-- the leg in one sense -/
  fwd : Src → Tgt
  /-- the leg in the other sense -/
  ret : Tgt → Src
  /-- the weld: the two senses are one object, not two connections -/
  welds : ∀ y, fwd (ret y) = y

/-- The **round trip at the source**: out and back. -/
def roundTrip (C : Connection Src Tgt) (x : Src) : Src := C.ret (C.fwd x)

theorem roundTrip_apply (C : Connection Src Tgt) (x : Src) :
    roundTrip C x = C.ret (C.fwd x) := rfl

/-- **The return leg is a section — it identifies nothing.** This holds for every connection, with
no hypothesis: it is what the weld says. -/
theorem ret_injective (C : Connection Src Tgt) : Function.Injective C.ret := by
  intro a b h
  rw [← C.welds a, ← C.welds b, h]

/-- **The forward leg is a retraction — everything at the far end is reached.** -/
theorem fwd_surjective (C : Connection Src Tgt) : Function.Surjective C.fwd :=
  fun y => ⟨C.ret y, C.welds y⟩

/-- **The round trip at the source is a projection**, delivered by the weld and not assumed. -/
theorem roundTrip_idempotent (C : Connection Src Tgt) (x : Src) :
    roundTrip C (roundTrip C x) = roundTrip C x := by
  show C.ret (C.fwd (C.ret (C.fwd x))) = C.ret (C.fwd x)
  rw [C.welds]

/-- **The round trip at the far end is the identity** — the composite in the other order. The two
orders are maps at different carriers, which is the whole asymmetry. -/
theorem target_roundTrip_is_id (C : Connection Src Tgt) (y : Tgt) : C.fwd (C.ret y) = y := C.welds y

/-- **The weld is two-sided exactly when the forward leg identifies nothing.** -/
theorem twoSided_iff_fwd_injective (C : Connection Src Tgt) :
    (∀ x, roundTrip C x = x) ↔ Function.Injective C.fwd := by
  constructor
  · intro h a b hab
    rw [← h a, ← h b, roundTrip_apply, roundTrip_apply, hab]
  · intro h x
    exact h (C.welds (C.fwd x))

/-! ## §2 — the two senses are Move 5's minimal binary, and a two-sided weld collapses it -/

/-- The **senses** of a connection: Move 5's minimal binary, instantiated. A connection is content,
content self-relates, and self-relation actualised distinguishes exactly two modes. -/
abbrev Sense : Type := MinimalBinary

/-- The senses are genuinely two. -/
theorem senses_are_two : Fintype.card Sense = 2 := by decide

/-- Whether the leg in a given sense **identifies** — whether it brings distinct contents together.
Identifying is the one thing a weld is for, so this is the property against which the two senses are
compared. -/
def identifies (C : Connection Src Tgt) : Sense → Prop
  | false => ¬ Function.Injective C.fwd
  | true => ¬ Function.Injective C.ret

/-- **The return sense never identifies**, for any connection whatsoever. Half of the comparison is
therefore fixed, and the whole content sits in the other half. -/
theorem return_never_identifies (C : Connection Src Tgt) : ¬ identifies C true :=
  fun h => h (ret_injective C)

/-- **The minimal binary collapses exactly when the weld is two-sided.**

The two senses agree on what they do — neither identifies — precisely when both composites are the
identity. This is the branch Move 5 forbids: the distinction it forces has been coarsened away, and
what is left is a single mode wearing two names. -/
theorem binary_collapses_iff_two_sided (C : Connection Src Tgt) :
    (identifies C false ↔ identifies C true) ↔ (∀ x, roundTrip C x = x) := by
  rw [twoSided_iff_fwd_injective]
  constructor
  · intro h
    by_contra hni
    exact return_never_identifies C (h.mp hni)
  · intro hinj
    exact ⟨fun hf => absurd hinj hf, fun ht => absurd (ret_injective C) ht⟩

/-- **And then the two senses are literally indistinguishable** — the sense-to-kind assignment is not
injective, so the connection's own two-element sense type is not faithfully carried by its content.
Cardinality two in the type, cardinality one in what the legs do. -/
theorem two_sided_makes_the_senses_indistinguishable (C : Connection Src Tgt)
    (h : ∀ x, roundTrip C x = x) : ¬ Function.Injective (identifies C) := by
  intro hinj
  have hfalse_true : (false : Sense) = true :=
    hinj (propext ((binary_collapses_iff_two_sided C).mpr h))
  exact Bool.false_ne_true hfalse_true

/-- **Move 5, run on the connection.** If the two senses are to remain distinguished — which is what
Move 5 forces of any actualised self-relation, on pain of collapsing to triviality — then the weld is
one-sided. The one-sided closure law is a consequence, not a stipulation. -/
theorem move5_forces_one_sided (C : Connection Src Tgt)
    (hdistinguished : ¬ (identifies C false ↔ identifies C true)) :
    ¬ (∀ x, roundTrip C x = x) :=
  fun h => hdistinguished ((binary_collapses_iff_two_sided C).mpr h)

/-- **The converse, so the criterion is sharp rather than one-way.** A one-sided weld keeps the two
senses distinguished. -/
theorem one_sided_keeps_the_senses_distinguished (C : Connection Src Tgt)
    (h : ¬ (∀ x, roundTrip C x = x)) : ¬ (identifies C false ↔ identifies C true) :=
  fun hiff => h ((binary_collapses_iff_two_sided C).mp hiff)

/-- **The two legs differ in kind under a one-sided weld.** The return is injective and the forward
is not: one identifies, one does not. This is the falsifiable residue — not that a connection is
one-directional, but that its two senses are maps of different kinds. -/
theorem legs_differ_in_kind (C : Connection Src Tgt) (h : ¬ (∀ x, roundTrip C x = x)) :
    Function.Injective C.ret ∧ ¬ Function.Injective C.fwd :=
  ⟨ret_injective C, fun hinj => h ((twoSided_iff_fwd_injective C).mpr hinj)⟩

/-- **Under a two-sided weld the two carriers become interchangeable** — the connection is a
bijection, so nothing about it distinguishes its two ends. This is the same collapse read on the
carriers instead of on the legs. -/
theorem two_sided_makes_the_ends_interchangeable (C : Connection Src Tgt)
    (h : ∀ x, roundTrip C x = x) : Function.Bijective C.fwd ∧ Function.Bijective C.ret :=
  ⟨⟨(twoSided_iff_fwd_injective C).mp h, fwd_surjective C⟩,
   ⟨ret_injective C, fun x => ⟨C.fwd x, h x⟩⟩⟩

/-! ## §3 — both are constructible: the algebra does not choose, Move 5 does -/

/-- A **one-sided** connection. Two contents at the near end, one at the far end: the forward leg
identifies them and the return cannot undo that. -/
def collapsingWitness : Connection Bool Unit where
  fwd := fun _ => ()
  ret := fun _ => true
  welds := fun y => by cases y; rfl

theorem collapsingWitness_identifies : identifies collapsingWitness false := by
  intro h
  exact Bool.false_ne_true (h (rfl : collapsingWitness.fwd false = collapsingWitness.fwd true))

theorem collapsingWitness_is_one_sided : ¬ (∀ x, roundTrip collapsingWitness x = x) := fun h =>
  collapsingWitness_identifies ((twoSided_iff_fwd_injective collapsingWitness).mp h)

/-- A **two-sided** connection — the identity on one carrier. It satisfies the weld law and its two
senses are indistinguishable, by `two_sided_makes_the_senses_indistinguishable`. -/
def identityConnection (α : Type u) : Connection α α where
  fwd := id
  ret := id
  welds := fun _ => rfl

theorem identityConnection_is_two_sided (α : Type u) :
    ∀ x, roundTrip (identityConnection α) x = x := fun _ => rfl

/-- **The selection is Move 5's and not the algebra's, exhibited.** Both kinds of weld are
constructible, so nothing in the structure of a two-legged object forces one-sidedness. What forces
it is that the two senses must remain two — and the two-sided witness is exactly the one whose senses
are not. -/
theorem the_algebra_permits_both :
    (¬ (∀ x, roundTrip collapsingWitness x = x)) ∧
    (∀ x, roundTrip (identityConnection Bool) x = x) ∧
    (¬ Function.Injective (identifies (identityConnection Bool))) :=
  ⟨collapsingWitness_is_one_sided, identityConnection_is_two_sided Bool,
   two_sided_makes_the_senses_indistinguishable _ (identityConnection_is_two_sided Bool)⟩

/-! ## §4 — the derived structure and the shipped one agree -/

section Shipped

variable {𝕜 S T : Type*} [Field 𝕜] [AddCommGroup S] [Module 𝕜 S] [AddCommGroup T] [Module 𝕜 T]

/-- A shipped `Legs` **is** a connection: its two legs and its closure law are exactly the derived
data, with the linear structure forgotten. So this module licenses `Legs` rather than replacing it —
everything proved there about sections, retractions and the welding object stands on a law that is
now derived. -/
def ofLegs (L : RET.Convergence.CrossViewLegsAreASectionRetraction.Legs 𝕜 S T) : Connection S T where
  fwd := L.fwd
  ret := L.ret
  welds := L.closes

/-- And the two round trips are the same map. -/
theorem roundTrip_ofLegs (L : RET.Convergence.CrossViewLegsAreASectionRetraction.Legs 𝕜 S T)
    (x : S) :
    roundTrip (ofLegs L) x = RET.Convergence.CrossViewLegsAreASectionRetraction.roundTrip L x :=
  rfl

/-- The shipped one-sidedness criterion is the derived one. -/
theorem shipped_criterion_agrees
    (L : RET.Convergence.CrossViewLegsAreASectionRetraction.Legs 𝕜 S T) :
    ((∀ x, roundTrip (ofLegs L) x = x) ↔ Function.Injective L.fwd) :=
  twoSided_iff_fwd_injective (ofLegs L)

end Shipped

/-! ## §5 — capstone -/

/-- **A connection carries the minimal binary, and its weld is one-sided because of it.**

(i) A connection is a pair of legs with a weld; from the weld alone the return is a section, the
forward is a retraction, and the source-side round trip is a projection.
(ii) The two senses are Move 5's minimal binary, of cardinality two.
(iii) They are indistinguishable in kind exactly when the weld is two-sided, and then the
sense-to-kind assignment is not injective and the two carriers are interchangeable — the collapse
Move 5 forbids.
(iv) So a distinguished pair of senses forces a one-sided weld, which is `Legs`' closure law; and
conversely a one-sided weld keeps them distinguished.
(v) Under it the two legs differ in kind: the return identifies nothing and the forward does. -/
theorem connection_carries_the_minimal_binary (C : Connection Src Tgt) :
    Function.Injective C.ret ∧
    Function.Surjective C.fwd ∧
    (∀ x, roundTrip C (roundTrip C x) = roundTrip C x) ∧
    Fintype.card Sense = 2 ∧
    ((identifies C false ↔ identifies C true) ↔ (∀ x, roundTrip C x = x)) ∧
    (¬ (identifies C false ↔ identifies C true) → ¬ (∀ x, roundTrip C x = x)) ∧
    ((∀ x, roundTrip C x = x) → ¬ Function.Injective (identifies C)) ∧
    (¬ (∀ x, roundTrip C x = x) → Function.Injective C.ret ∧ ¬ Function.Injective C.fwd) :=
  ⟨ret_injective C, fwd_surjective C, roundTrip_idempotent C, senses_are_two,
   binary_collapses_iff_two_sided C, move5_forces_one_sided C,
   two_sided_makes_the_senses_indistinguishable C, legs_differ_in_kind C⟩

/-! ## Axiom footprint -/

#print axioms ret_injective
#print axioms fwd_surjective
#print axioms roundTrip_idempotent
#print axioms twoSided_iff_fwd_injective
#print axioms senses_are_two
#print axioms return_never_identifies
#print axioms binary_collapses_iff_two_sided
#print axioms two_sided_makes_the_senses_indistinguishable
#print axioms move5_forces_one_sided
#print axioms one_sided_keeps_the_senses_distinguished
#print axioms legs_differ_in_kind
#print axioms two_sided_makes_the_ends_interchangeable
#print axioms collapsingWitness_is_one_sided
#print axioms identityConnection_is_two_sided
#print axioms the_algebra_permits_both
#print axioms roundTrip_ofLegs
#print axioms shipped_criterion_agrees
#print axioms connection_carries_the_minimal_binary

end RET.Convergence.ConnectionCarriesTheMinimalBinary
