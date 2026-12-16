/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.SidesIndexTheLevelPair — a position's two sides INDEX a pair of closure coordinates, the
  side exchange IS the endpoint exchange, and so the shipped return face realizes the identification
  at every window position; at a pole the same construction yields coincident coordinates, so the
  bridge discriminates the window

## What was missing

`MediationRequiresTwoSides.identification_exists_iff_in_window` proves that an identification exists
at a position **iff** the position is in GCC's five-window. `SynapseIsTheMediator` cashes that into
an object at position **II** — the synapse is `midPair`, the return face of `swapEnds` — and names
what stays open: `the_realizations_still_open` lists **arbor, compartment, circuit**.

Between the two there is no map. `Sides p` is a subtype of `Bool` built from the passage's position
bits (`CanonicalCouplingOrder.ReceivesWithin` / `SendsWithin`); `Pair` is two closure coordinates
(`PairedSpiralTension`). Nothing in the tree connects them, so the existence theorem cannot be
cashed at any position where an object is not separately exhibited. That is the gap this module
closes, and it closes it uniformly rather than one position at a time.

**And the existence theorem's own witness is thin.** Its window-side witness is the constant map,
which is non-injective for the reason any constant map is. What is wanted is not *a* non-injective
endomorphism but the shipped return face — the one with an inhabited weld, idempotent, invariant
under the exchange. That is what this construction supplies.

## The bridge

At a window position both bits are set (`both_sides_realized`), so the two sides are named
(`inSide`, `outSide`) and distinct (`inSide_ne_outSide`). Then:

  * a **side-indexed assignment of closure coordinates is a pair** — `toPair`, and every pair arises
    (`toPair_surjective`), so the correspondence loses nothing;
  * the **side exchange is the endpoint exchange** — `toPair_swapSides`:
    `toPair (f ∘ swapSides) = swapEnds (toPair f)`. This is the load-bearing step: the abstract
    exchange of a position's two sides *is* the shipped `swapEnds`, not an analogue of it;
  * hence `midPair` — a return face of `swapEnds` with weld the diagonal — realizes the
    identification at that position, landing every assignment on the weld
    (`the_realization`).

## The discriminator, which is the point

The closure cycle does not discriminate the window: `TheCycleInstantiatedAtTheInnerLevels` proves
`L3_carries_the_cycle`, `L4_carries_the_cycle` and `L5_carries_the_cycle` with the *same three
conjuncts*, all about `Rung = ℤ × ℤ`, and every level carries them — the poles included. A property
every position has cannot be the one five have and two lack.

This construction does discriminate, and for a structural reason rather than by inspection:

  > **at a pole the sides carrier is a subsingleton, so every side-indexed assignment is constant**
  > (`at_a_pole_the_sides_cannot_separate`), and the induced pair is therefore **already on the
  > weld** (`the_pole_pair_is_already_welded`) — there is nothing for an identification to do;
  > **on the window the two sides separate** (`on_the_window_the_sides_can_separate`), so the
  > induced pair need not be welded (`the_window_pair_need_not_be_welded`).

That is `MediationRequiresTwoSides`' Q3 step carried onto the concrete carrier: not forbidden at the
poles, *unavailable* — the two coordinates coincide by construction because there is only one side
to evaluate at.

## Honest scope

F (0-sorry, no `native_decide`, this module): the two named sides and their distinctness; the side
exchange, its involutivity and its action on the two sides; that a side-indexed assignment is a pair
and that every pair arises; that the side exchange transports to `swapEnds`; that `midPair` lands
every induced pair on the weld; the pole degeneracy and the window separation; and the instances at
positions III (granular) and IV (phase).

**NOT claimed — and this is the module's boundary.** The construction is **uniform in `p`**: the same
object realizes the identification at all five window positions. So it settles *which object* carries
the identification at III and IV, and settles nothing about *what the closure coordinates are* at
those levels. The level-specific content — what the arbor's two sides carry, what the compartment's
do — is untouched here, and `f : Sides p → ℂ` is arbitrary throughout.

In particular this does **not** support reading proximal/distal, or any other level-specific pair,
off the construction. That the position's two sides are directional along the passage — in-side
receives from the finer level, out-side sends to the coarser — is `MediationRequiresTwoSides`'
definition of `realizedSide`, not a result proved here, and attaching a domain pair to that
direction is an identification this module does not make.

`Sides p ≃ Bool` on the window is thin, and is used as such: the content is in the exchange
transport and in the pole degeneracy, not in the cardinality.

No domain term occurs in any statement.
-/

import RET.Neuro.SynapseIsTheMediator
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.SidesIndexTheLevelPair

open RET.Convergence.CanonicalCouplingOrder (Position scopeAtPosition)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Convergence.MediationRequiresTwoSides
  (Sides realizedSide both_sides_realized sides_subsingleton_off_the_window
   identification_exists_iff_in_window)
open RET.Neuro.PairedSpiralTension (Pair)
open RET.Neuro.ReturnFaceDecidedAtEveryLevel
  (swapEnds midPair midPair_is_a_return_face the_pair_weld_is_the_diagonal)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace Weld returnFace_maps_into_weld)

/-! ## §1 — the two sides of a window position, named -/

/-- The **in-side**: the side on which something arrives within the passage. -/
def inSide (p : Position) (h : scopeAtPosition p = Scope.finiteExact) : Sides p :=
  ⟨false, (both_sides_realized p h).1⟩

/-- The **out-side**: the side on which something leaves within the passage. -/
def outSide (p : Position) (h : scopeAtPosition p = Scope.finiteExact) : Sides p :=
  ⟨true, (both_sides_realized p h).2⟩

theorem inSide_val (p : Position) (h : scopeAtPosition p = Scope.finiteExact) :
    (inSide p h).val = false := rfl

theorem outSide_val (p : Position) (h : scopeAtPosition p = Scope.finiteExact) :
    (outSide p h).val = true := rfl

/-- **F — the two sides are distinct.** So a window position genuinely has two, which is what the
construction below consumes. -/
theorem inSide_ne_outSide (p : Position) (h : scopeAtPosition p = Scope.finiteExact) :
    inSide p h ≠ outSide p h := by
  intro hc
  have hv : (false : Bool) = true := congrArg Subtype.val hc
  exact Bool.noConfusion hv

/-! ## §2 — the side exchange -/

/-- The **side exchange**: swap the in-side with the out-side. Available exactly because both sides
are realized — off the window the other label is not in the carrier. -/
def swapSides (p : Position) (h : scopeAtPosition p = Scope.finiteExact) : Sides p → Sides p :=
  fun s => ⟨!s.val, by
    rcases hs : s.val with _ | _
    · simp only [hs, Bool.not_false]; exact (both_sides_realized p h).2
    · simp only [hs, Bool.not_true]; exact (both_sides_realized p h).1⟩

theorem swapSides_inSide (p : Position) (h : scopeAtPosition p = Scope.finiteExact) :
    swapSides p h (inSide p h) = outSide p h := Subtype.ext rfl

theorem swapSides_outSide (p : Position) (h : scopeAtPosition p = Scope.finiteExact) :
    swapSides p h (outSide p h) = inSide p h := Subtype.ext rfl

/-- **F — the side exchange is an involution.** -/
theorem swapSides_involutive (p : Position) (h : scopeAtPosition p = Scope.finiteExact)
    (s : Sides p) : swapSides p h (swapSides p h s) = s :=
  Subtype.ext (Bool.not_not s.val)

/-- **F — and it genuinely moves the two sides**, so it is not the identity. -/
theorem swapSides_is_not_the_identity (p : Position)
    (h : scopeAtPosition p = Scope.finiteExact) :
    swapSides p h (inSide p h) ≠ inSide p h := by
  rw [swapSides_inSide]
  exact fun hc => inSide_ne_outSide p h hc.symm

/-! ## §3 — a side-indexed assignment of closure coordinates IS a pair -/

/-- **The bridge.** A closure coordinate assigned to each of a position's two sides is exactly a
`Pair`: the in-side's coordinate and the out-side's. -/
def toPair (p : Position) (h : scopeAtPosition p = Scope.finiteExact) (f : Sides p → ℂ) : Pair :=
  ⟨f (inSide p h), f (outSide p h)⟩

theorem toPair_hi (p : Position) (h : scopeAtPosition p = Scope.finiteExact) (f : Sides p → ℂ) :
    (toPair p h f).hi = f (inSide p h) := rfl

theorem toPair_lo (p : Position) (h : scopeAtPosition p = Scope.finiteExact) (f : Sides p → ℂ) :
    (toPair p h f).lo = f (outSide p h) := rfl

/-- **F — every pair arises this way.** The correspondence loses nothing: the two sides index the
two coordinates surjectively, so no pair is outside the construction's reach. -/
theorem toPair_surjective (p : Position) (h : scopeAtPosition p = Scope.finiteExact) (P : Pair) :
    ∃ f : Sides p → ℂ, toPair p h f = P := by
  refine ⟨fun s => cond s.val P.lo P.hi, ?_⟩
  cases P
  rfl

/-! ## §4 — THE EXCHANGE BRIDGE: the side exchange IS the endpoint exchange -/

/-- **F — the side exchange transports to the endpoint exchange.** Precomposing an assignment with
the swap of the position's two sides is applying the shipped `swapEnds` to the induced pair.

This is the load-bearing step. The abstract exchange of a position's two sides — built from the
passage's position bits — **is** the endpoint exchange on closure coordinates, not an analogue of
it. Everything after this is the shipped return-face machinery applied. -/
theorem toPair_swapSides (p : Position) (h : scopeAtPosition p = Scope.finiteExact)
    (f : Sides p → ℂ) :
    toPair p h (f ∘ swapSides p h) = swapEnds (toPair p h f) := by
  show (⟨f (swapSides p h (inSide p h)), f (swapSides p h (outSide p h))⟩ : Pair)
      = ⟨f (outSide p h), f (inSide p h)⟩
  rw [swapSides_inSide, swapSides_outSide]

/-! ## §5 — so the shipped return face realizes the identification -/

/-- **F (re-exported) — the identification is the shipped return face.** Not the constant map the
existence proof uses: `midPair` is invariant under the exchange, idempotent, and fixed exactly on
the diagonal. -/
theorem the_identification_is_the_shipped_return_face : IsReturnFace swapEnds midPair :=
  midPair_is_a_return_face

/-- **F — THE REALIZATION.** At any window position: the side exchange is the endpoint exchange, the
shipped return face lands every induced pair on the weld, and there the two coordinates coincide. -/
theorem the_realization (p : Position) (h : scopeAtPosition p = Scope.finiteExact)
    (f : Sides p → ℂ) :
    toPair p h (f ∘ swapSides p h) = swapEnds (toPair p h f) ∧
    midPair (toPair p h f) ∈ Weld swapEnds ∧
    (midPair (toPair p h f)).hi = (midPair (toPair p h f)).lo :=
  ⟨toPair_swapSides p h f,
   returnFace_maps_into_weld midPair_is_a_return_face _,
   rfl⟩

/-- **F — and the identification loses which side was which.** Two assignments differing by the side
exchange are carried to the same place, which is what an identification does and a conveyance does
not. -/
theorem the_realization_identifies_the_sides (p : Position)
    (h : scopeAtPosition p = Scope.finiteExact) (f : Sides p → ℂ) :
    midPair (toPair p h (f ∘ swapSides p h)) = midPair (toPair p h f) := by
  rw [toPair_swapSides]
  exact midPair_is_a_return_face.invariant _

/-! ## §6 — THE DISCRIMINATOR: at a pole the construction degenerates -/

/-- **F — at a pole every side-indexed assignment is constant.** The sides carrier is a subsingleton
there, so there is only one side to evaluate at and any two evaluations agree. This is
`MediationRequiresTwoSides`' Q3 step, carried onto the concrete carrier. -/
theorem at_a_pole_the_sides_cannot_separate (p : Position)
    (h : scopeAtPosition p ≠ Scope.finiteExact) (f : Sides p → ℂ) (s t : Sides p) :
    f s = f t := by
  haveI : Subsingleton (Sides p) := sides_subsingleton_off_the_window p h
  rw [Subsingleton.elim s t]

/-- **F — so the induced pair is ALREADY on the weld.** At a pole the two coordinates coincide by
construction: there is nothing for an identification to do, and the reason is availability rather
than prohibition. -/
theorem the_pole_pair_is_already_welded (p : Position)
    (h : scopeAtPosition p ≠ Scope.finiteExact) (f : Sides p → ℂ) (s t : Sides p) :
    (⟨f s, f t⟩ : Pair) ∈ Weld swapEnds := by
  rw [the_pair_weld_is_the_diagonal]
  exact at_a_pole_the_sides_cannot_separate p h f s t

/-- **F — on the window the two sides separate.** An assignment taking different values on the
in-side and the out-side exists, so the carrier is genuinely two-valued. -/
theorem on_the_window_the_sides_can_separate (p : Position)
    (h : scopeAtPosition p = Scope.finiteExact) :
    ∃ f : Sides p → ℂ, f (inSide p h) ≠ f (outSide p h) := by
  refine ⟨fun s => cond s.val 1 0, ?_⟩
  show (0 : ℂ) ≠ 1
  norm_num

/-- **F — so on the window the induced pair need NOT be welded.** The contrast with the poles is
exhibited rather than asserted: there every induced pair is welded, here some is not. -/
theorem the_window_pair_need_not_be_welded (p : Position)
    (h : scopeAtPosition p = Scope.finiteExact) :
    ∃ f : Sides p → ℂ, toPair p h f ∉ Weld swapEnds := by
  obtain ⟨f, hf⟩ := on_the_window_the_sides_can_separate p h
  refine ⟨f, ?_⟩
  rw [the_pair_weld_is_the_diagonal]
  exact hf

/-- **F (assembled) — THE BRIDGE DISCRIMINATES THE WINDOW.** On the window the two sides separate
and the induced pair need not be welded; at a pole every assignment is constant and every induced
pair is welded outright. So this construction distinguishes the five from the two — which the
closure cycle, carried identically at every level and at both poles, does not. -/
theorem the_bridge_discriminates_the_window (p q : Position)
    (hp : scopeAtPosition p = Scope.finiteExact)
    (hq : scopeAtPosition q ≠ Scope.finiteExact) :
    (∃ f : Sides p → ℂ, toPair p hp f ∉ Weld swapEnds) ∧
    (∀ (f : Sides q → ℂ) (s t : Sides q), (⟨f s, f t⟩ : Pair) ∈ Weld swapEnds) :=
  ⟨the_window_pair_need_not_be_welded p hp,
   fun f s t => the_pole_pair_is_already_welded q hq f s t⟩

/-! ## §7 — the two named opens: positions III and IV -/

theorem granular_is_in_the_window :
    scopeAtPosition Position.granular = Scope.finiteExact := by decide

theorem phase_is_in_the_window :
    scopeAtPosition Position.phase = Scope.finiteExact := by decide

/-- **F — POSITION III (granular / the arbor), realized.** The two sides index two closure
coordinates, their exchange is the endpoint exchange, and the shipped return face carries every
assignment onto the weld, identifying the two sides. -/
theorem the_arbor_realization (f : Sides Position.granular → ℂ) :
    toPair Position.granular granular_is_in_the_window (f ∘ swapSides _ granular_is_in_the_window)
        = swapEnds (toPair Position.granular granular_is_in_the_window f) ∧
    midPair (toPair Position.granular granular_is_in_the_window f) ∈ Weld swapEnds ∧
    midPair (toPair Position.granular granular_is_in_the_window
        (f ∘ swapSides _ granular_is_in_the_window))
      = midPair (toPair Position.granular granular_is_in_the_window f) :=
  ⟨(the_realization Position.granular granular_is_in_the_window f).1,
   (the_realization Position.granular granular_is_in_the_window f).2.1,
   the_realization_identifies_the_sides Position.granular granular_is_in_the_window f⟩

/-- **F — POSITION IV (phase / the compartment), realized**, by the same construction. -/
theorem the_compartment_realization (f : Sides Position.phase → ℂ) :
    toPair Position.phase phase_is_in_the_window (f ∘ swapSides _ phase_is_in_the_window)
        = swapEnds (toPair Position.phase phase_is_in_the_window f) ∧
    midPair (toPair Position.phase phase_is_in_the_window f) ∈ Weld swapEnds ∧
    midPair (toPair Position.phase phase_is_in_the_window
        (f ∘ swapSides _ phase_is_in_the_window))
      = midPair (toPair Position.phase phase_is_in_the_window f) :=
  ⟨(the_realization Position.phase phase_is_in_the_window f).1,
   (the_realization Position.phase phase_is_in_the_window f).2.1,
   the_realization_identifies_the_sides Position.phase phase_is_in_the_window f⟩

/-- **F — the realization is UNIFORM.** The same construction serves every window position, so what
is settled is which object carries the identification and not what the coordinates are at any
level. Stated so it cannot be read as level-specific content. -/
theorem the_realization_is_uniform (p q : Position)
    (hp : scopeAtPosition p = Scope.finiteExact)
    (hq : scopeAtPosition q = Scope.finiteExact)
    (f : Sides p → ℂ) (g : Sides q → ℂ) :
    (toPair p hp (f ∘ swapSides p hp) = swapEnds (toPair p hp f)) ∧
    (toPair q hq (g ∘ swapSides q hq) = swapEnds (toPair q hq g)) :=
  ⟨toPair_swapSides p hp f, toPair_swapSides q hq g⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — a position's two sides index the level's pair, and the identification is the
shipped return face.**

(i) At a window position both sides are realized, named and distinct, and the side exchange is an
involution that genuinely moves them.
(ii) A side-indexed assignment of closure coordinates **is** a pair, and every pair arises — the
correspondence loses nothing.
(iii) The side exchange transports to the endpoint exchange: `toPair (f ∘ swapSides) =
swapEnds (toPair f)`. The abstract exchange of the position's two sides *is* the shipped one.
(iv) Hence the shipped return face `midPair` — not the constant map the existence proof uses —
realizes the identification: it lands every induced pair on the weld and carries an assignment and
its side-swap to the same place.
(v) At a pole the sides carrier is a subsingleton, so every assignment is constant and every induced
pair is welded outright; on the window some is not. **The construction discriminates the window**,
which the closure cycle does not.
(vi) Positions III and IV are thereby realized, by the same uniform construction. -/
theorem sides_index_the_level_pair :
    (∀ (p : Position) (h : scopeAtPosition p = Scope.finiteExact),
      inSide p h ≠ outSide p h) ∧
    (∀ (p : Position) (h : scopeAtPosition p = Scope.finiteExact) (s : Sides p),
      swapSides p h (swapSides p h s) = s) ∧
    (∀ (p : Position) (h : scopeAtPosition p = Scope.finiteExact) (P : Pair),
      ∃ f : Sides p → ℂ, toPair p h f = P) ∧
    (∀ (p : Position) (h : scopeAtPosition p = Scope.finiteExact) (f : Sides p → ℂ),
      toPair p h (f ∘ swapSides p h) = swapEnds (toPair p h f)) ∧
    IsReturnFace swapEnds midPair ∧
    (∀ (p : Position) (h : scopeAtPosition p = Scope.finiteExact) (f : Sides p → ℂ),
      midPair (toPair p h f) ∈ Weld swapEnds) ∧
    (∀ (p : Position) (h : scopeAtPosition p ≠ Scope.finiteExact) (f : Sides p → ℂ)
      (s t : Sides p), (⟨f s, f t⟩ : Pair) ∈ Weld swapEnds) ∧
    (∀ (p : Position) (h : scopeAtPosition p = Scope.finiteExact),
      ∃ f : Sides p → ℂ, toPair p h f ∉ Weld swapEnds) ∧
    (scopeAtPosition Position.granular = Scope.finiteExact ∧
      scopeAtPosition Position.phase = Scope.finiteExact) :=
  ⟨inSide_ne_outSide, swapSides_involutive, toPair_surjective, toPair_swapSides,
   midPair_is_a_return_face,
   fun p h f => (the_realization p h f).2.1,
   fun p h f s t => the_pole_pair_is_already_welded p h f s t,
   the_window_pair_need_not_be_welded,
   ⟨granular_is_in_the_window, phase_is_in_the_window⟩⟩

/-! ## Axiom footprint -/

#print axioms inSide_ne_outSide
#print axioms swapSides_inSide
#print axioms swapSides_outSide
#print axioms swapSides_involutive
#print axioms swapSides_is_not_the_identity
#print axioms toPair_surjective
#print axioms toPair_swapSides
#print axioms the_identification_is_the_shipped_return_face
#print axioms the_realization
#print axioms the_realization_identifies_the_sides
#print axioms at_a_pole_the_sides_cannot_separate
#print axioms the_pole_pair_is_already_welded
#print axioms on_the_window_the_sides_can_separate
#print axioms the_window_pair_need_not_be_welded
#print axioms the_bridge_discriminates_the_window
#print axioms granular_is_in_the_window
#print axioms phase_is_in_the_window
#print axioms the_arbor_realization
#print axioms the_compartment_realization
#print axioms the_realization_is_uniform
#print axioms sides_index_the_level_pair

end RET.Neuro.SidesIndexTheLevelPair
