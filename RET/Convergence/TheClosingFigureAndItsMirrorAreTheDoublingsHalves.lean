/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheClosingFigureAndItsMirrorAreTheDoublingsHalves — the subsets of the trinary carry two forced
  characters, the address and the parity; together they are the depth-3 address, parity being the
  doubling's new bit; each parity class is a complete four-point figure at one distance; the mirror is
  the same address in the other half; and the faces are the edges of both figures

## §1 — the carrier and its law

The subsets of the trinary (`OneReinforcingComponentAtTwoStrata`, stratum two) compose by symmetric
difference (`symmAct`), with the empty subset the one element whose action is the identity
(`subset_action_reinforcing_iff`). There are `2³` of them (`card_subsets`). The distance between two
subsets is the number of vertices their difference relates (`dist`).

## §2 — two characters, both forced

* **The address** `addr S` is the depth-2 address the members of `S` compose to: at each of the two
  doublings, whether an odd number of them is imaginary there (`addr`). It carries symmetric difference
  to the bitwise exchange (`addr_symmDiff`), sends each singleton to its vertex's profile
  (`addr_singleton`), and is the only map doing both (`addr_unique`).
* **The parity** `parity S` is whether `S` relates an odd number of vertices. It carries symmetric
  difference to the exchange of `Bool` (`parity_symmDiff`), no permutation of the trinary changes it
  (`parity_invariant`), and it is the only character with both properties that is not constant
  (`parity_unique`).

The address of the whole trinary is the null address (`addr_univ`), because the bridge's profile is
the composite of the two poles' (`TrinaryIsTheDepthTwoBitAddress.composite_address_is_the_product` at
the level of bits). So the address's kernel is exactly the empty subset and the whole trinary
(`addr_eq_null_iff`).

## §3 — together they are the depth-3 address

`toAddress S := (parity S, addr S)` is a bijection onto `Bool × (Bool × Bool)` (`toAddress_bijective`):
the depth-3 address whose first bit is the third doubling's and whose last two are a depth-2 address
(`TrinaryIsTheDepthTwoBitAddress.addr3`, whose old half is the depth-2 level, `old_half_is_depth_two`).
So parity is which half of the third doubling a subset is in, and the address is which unit of the
previous level it copies. The unit at the symmetric difference of two subsets is the product of their
units up to sign (`unitOf_symmDiff`), and the empty subset's unit is the real unit (`unitOf_empty`): the
subsets' law is the doubling's own product, read without the sign.

## §4 — the two closing figures

The even subsets are four (`card_even`), contain the empty subset, are closed under symmetric
difference (`even_closed`), and any two distinct ones are at distance `2` (`even_equidistant`): a
complete four-point figure at one distance. The odd subsets are four, pairwise at distance `2`
(`odd_equidistant`), and are the even ones translated by any odd subset (`odd_is_a_translate`). Across
the two classes the distance is odd (`cross_distance_odd`). Each class's counts are the closing
figure's, `⟨4, 6, 4⟩` (`each_class_is_the_closing_figure`).

## §5 — the mirror

`mirror S` is the complement, the action of the whole trinary. It is an involution with no fixed point
(`mirror_involutive`, `mirror_no_fixed_point`), it exchanges the two classes (`mirror_flips_parity`),
it keeps the address (`mirror_keeps_the_address`), and it puts every subset at distance `3`, the
largest (`mirror_distance`). So in the depth-3 address it is the change of the new bit alone
(`mirror_is_the_other_half`).

## §6 — the faces

A face is a vertex of the trinary with a side: the subsets that do or do not relate it (`Face`,
`onFace`). There are six; each holds four subsets, two of each parity (`face_parity_split`); a face and
its opposite partition the subsets (`opposite_faces_partition`), and the opposite is an involution with
no fixed face (`opposite_involutive`, `opposite_no_fixed_point`). The mirror carries each face onto its
opposite (`mirror_maps_face_to_opposite`). The two even subsets on a face are at distance `2`, so each
face is an edge of the even figure, and distinct faces give distinct edges (`face_is_an_even_edge`);
likewise for the odd figure. The adjacency counts are the cube's `⟨8, 12, 6⟩`, and their dual the
octahedron's (`the_counts`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.OneReinforcingComponentAtTwoStrata
import RET.Convergence.JitterbugHalfSystolePassage
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex card_trinary_is_three)
open RET.Neuro.DualScopeIsTheRegisterExchange (profile)
open RET.Convergence.OneReinforcingComponentAtTwoStrata (symmAct subset_action_reinforcing_iff)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf addr3 composite_address_is_the_product)
open RET.Convergence.JitterbugHalfSystolePassage (PolyCount Platonic dual)

/-! ## §1 — the carrier and its law -/

/-- The **subsets of the trinary**. -/
abbrev Sub : Type := Finset TrinaryVertex

/-- **F — there are `2³` of them.** -/
theorem card_subsets : Fintype.card Sub = 2 ^ Fintype.card TrinaryVertex := Fintype.card_finset

/-- **F (re-exported) — the empty subset is the one whose action is the identity.** -/
theorem the_empty_subset_is_reinforcing (s : Sub) :
    IsEmpty (RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld.NonReinforcingLocus (symmAct s))
      ↔ s = ∅ :=
  subset_action_reinforcing_iff s

/-- The **distance** between two subsets: how many vertices their difference relates. -/
def dist (S T : Sub) : ℕ := (symmDiff S T).card

/-! ## §2 — two characters, both forced -/

/-- The bitwise exchange of two depth-2 addresses. -/
def axor (p q : Bool × Bool) : Bool × Bool := (xor p.1 q.1, xor p.2 q.2)

/-- The null depth-2 address. -/
def null : Bool × Bool := (false, false)

/-- The **address** of a subset: at each doubling, whether an odd number of its members is imaginary
there. -/
def addr (S : Sub) : Bool × Bool :=
  (decide (Odd (S.filter (fun v => (profile v.val).1 = true)).card),
   decide (Odd (S.filter (fun v => (profile v.val).2 = true)).card))

/-- The **parity** of a subset: whether it relates an odd number of vertices. -/
def parity (S : Sub) : Bool := decide (Odd S.card)

/-- **F — the address carries symmetric difference to the bitwise exchange.** -/
theorem addr_symmDiff (S T : Sub) : addr (symmDiff S T) = axor (addr S) (addr T) := by
  revert S T; decide

/-- **F — a singleton's address is its vertex's profile.** -/
theorem addr_singleton (v : TrinaryVertex) : addr {v} = profile v.val := by
  revert v; decide

/-- **F — the empty subset's address is null.** -/
theorem addr_empty : addr ∅ = null := by decide

/-- **F — the parity carries symmetric difference to the exchange of `Bool`.** -/
theorem parity_symmDiff (S T : Sub) : parity (symmDiff S T) = xor (parity S) (parity T) := by
  revert S T; decide

theorem parity_singleton (v : TrinaryVertex) : parity {v} = true := by
  simp [parity]

theorem parity_empty : parity ∅ = false := by decide

/-- **F — adding a vertex not yet related is the symmetric difference with its singleton.** -/
theorem insert_eq_symmDiff {a : TrinaryVertex} {s : Sub} (h : a ∉ s) :
    insert a s = symmDiff {a} s := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro (rfl | hx)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨hx, fun hxa => h (hxa ▸ hx)⟩
  · rintro (⟨rfl, -⟩ | ⟨hx, -⟩)
    · exact Or.inl rfl
    · exact Or.inr hx

/-- **F — THE ADDRESS IS FORCED.** Any map carrying symmetric difference to the bitwise exchange and
sending each singleton to its vertex's profile is the address. -/
theorem addr_unique (f : Sub → Bool × Bool)
    (hf : ∀ S T, f (symmDiff S T) = axor (f S) (f T))
    (hs : ∀ v, f {v} = profile v.val) : f = addr := by
  have h0 : f ∅ = null := by
    have h := hf ∅ ∅
    rw [symmDiff_self] at h
    have hself : ∀ p : Bool × Bool, axor p p = null := by
      rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
    exact h.trans (hself _)
  funext S
  induction S using Finset.induction_on with
  | empty => rw [h0, addr_empty]
  | insert a s ha ih =>
      rw [insert_eq_symmDiff ha, hf, addr_symmDiff, hs, addr_singleton, ih]

/-- **F — no permutation of the trinary changes the parity.** -/
theorem parity_invariant (σ : Equiv.Perm TrinaryVertex) (S : Sub) :
    parity (S.map σ.toEmbedding) = parity S := by
  simp [parity]

/-- **F — THE PARITY IS FORCED.** A character carrying symmetric difference to the exchange of `Bool`,
unchanged by every permutation of the trinary, and not constant, is the parity. -/
theorem parity_unique (f : Sub → Bool)
    (hf : ∀ S T, f (symmDiff S T) = xor (f S) (f T))
    (hinv : ∀ (σ : Equiv.Perm TrinaryVertex) (S : Sub), f (S.map σ.toEmbedding) = f S)
    (hne : ∃ S, f S = true) : f = parity := by
  have h0 : f ∅ = false := by
    have h := hf ∅ ∅
    rw [symmDiff_self] at h
    exact h.trans (Bool.xor_self _)
  have hsame : ∀ v w : TrinaryVertex, f {v} = f {w} := by
    intro v w
    have h := hinv (Equiv.swap v w) {v}
    simp only [Finset.map_singleton, Equiv.toEmbedding_apply, Equiv.swap_apply_left] at h
    exact h.symm
  have hext : ∀ c : Bool, (∀ v, f {v} = c) → ∀ S, f S = (c && parity S) := by
    intro c hc S
    induction S using Finset.induction_on with
    | empty => rw [h0, parity_empty]; cases c <;> rfl
    | insert a s ha ih =>
        rw [insert_eq_symmDiff ha, hf, parity_symmDiff, hc, ih, parity_singleton]
        cases c <;> cases parity s <;> rfl
  obtain ⟨v₀, -⟩ : ∃ v : TrinaryVertex, True := ⟨⟨Vertex.D, by decide⟩, trivial⟩
  have hall : ∀ v, f {v} = f {v₀} := fun v => hsame v v₀
  have hc : f {v₀} = true := by
    obtain ⟨S, hS⟩ := hne
    by_contra hc
    have hc' : f {v₀} = false := by simpa using hc
    have := hext false (fun v => (hall v).trans hc') S
    rw [hS] at this
    simp at this
  funext S
  have := hext true (fun v => (hall v).trans hc) S
  simpa using this

/-- **F — the address of the whole trinary is null**: the three profiles compose to the real unit,
because the bridge's profile is the composite of the two poles'. -/
theorem addr_univ : addr Finset.univ = null := by decide

/-- **F (re-exported) — the composite, at the level of units.** -/
theorem the_bridge_is_the_composite :
    addrOf (false, true) * addrOf (true, false) = addrOf (true, true) :=
  composite_address_is_the_product

/-- **F — THE ADDRESS'S KERNEL IS THE EMPTY SUBSET AND THE WHOLE TRINARY.** -/
theorem addr_eq_null_iff (S : Sub) : addr S = null ↔ S = ∅ ∨ S = Finset.univ := by
  revert S; decide

/-! ## §3 — together they are the depth-3 address -/

/-- The **depth-3 address** of a subset: the third doubling's bit, then a depth-2 address. -/
def toAddress (S : Sub) : Bool × (Bool × Bool) := (parity S, addr S)

/-- **F — THE SUBSETS ARE THE DEPTH-3 ADDRESSES.** -/
theorem toAddress_bijective : Function.Bijective toAddress := by decide

/-- **F — and the old half of the depth-3 addressing is the depth-2 level**: with its new bit off, a
depth-3 unit is the depth-2 unit at the remaining two bits, in the old half. -/
theorem old_half_is_depth_two (b1 b0 : Bool) : addr3 false b1 b0 = ⟨addrOf (b1, b0), 0⟩ := by
  revert b1 b0; decide

/-- The depth-3 unit at a subset's address. -/
def unitOf (S : Sub) : RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO :=
  addr3 (toAddress S).1 (toAddress S).2.1 (toAddress S).2.2

/-- **F — THE LAW IS THE DOUBLING'S PRODUCT.** The unit at the symmetric difference of two subsets is
the product of their units, up to sign: composing subsets is multiplying the depth-3 units, read
without the sign. -/
theorem unitOf_symmDiff (S T : Sub) :
    unitOf (symmDiff S T) = unitOf S * unitOf T ∨ unitOf (symmDiff S T) = -(unitOf S * unitOf T) := by
  revert S T; decide

/-- **F — and the empty subset's unit is the real unit.** -/
theorem unitOf_empty : unitOf ∅ = ⟨addrOf (false, false), 0⟩ := by decide

/-! ## §4 — the two closing figures -/

/-- The even subsets. -/
def even : Finset Sub := Finset.univ.filter (fun S => parity S = false)

/-- The odd subsets. -/
def odd : Finset Sub := Finset.univ.filter (fun S => parity S = true)

theorem card_even : even.card = 4 := by decide

theorem card_odd : odd.card = 4 := by decide

/-- **F — the even class contains the empty subset and is closed under symmetric difference.** -/
theorem even_closed : ∅ ∈ even ∧ ∀ S ∈ even, ∀ T ∈ even, symmDiff S T ∈ even := by
  refine ⟨by decide, ?_⟩
  intro S hS T hT
  simp only [even, Finset.mem_filter, Finset.mem_univ, true_and] at *
  rw [parity_symmDiff, hS, hT]; rfl

/-- **F — any two distinct even subsets are at distance two.** -/
theorem even_equidistant : ∀ S ∈ even, ∀ T ∈ even, S ≠ T → dist S T = 2 := by decide

/-- **F — and any two distinct odd subsets.** -/
theorem odd_equidistant : ∀ S ∈ odd, ∀ T ∈ odd, S ≠ T → dist S T = 2 := by decide

/-- **F — the odd subsets are the even ones translated by any odd subset.** -/
theorem odd_is_a_translate (U : Sub) (hU : U ∈ odd) : even.image (symmAct U) = odd := by
  revert U; decide

/-- **F — across the two classes the distance is odd.** -/
theorem cross_distance_odd : ∀ S ∈ even, ∀ T ∈ odd, Odd (dist S T) := by decide

/-- The pairs of distinct members of a class. -/
def edgesOf (C : Finset Sub) : Finset (Finset Sub) :=
  (C.powerset).filter (fun e => e.card = 2)

/-- **F — each class's counts are the closing figure's.** Four points, six pairs, four triples. -/
theorem each_class_is_the_closing_figure :
    (⟨even.card, (edgesOf even).card, (even.powerset.filter (fun f => f.card = 3)).card⟩ : PolyCount)
      = Platonic.tetra.count ∧
    (⟨odd.card, (edgesOf odd).card, (odd.powerset.filter (fun f => f.card = 3)).card⟩ : PolyCount)
      = Platonic.tetra.count := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §5 — the mirror -/

/-- The **mirror**: the action of the whole trinary, the complement. -/
def mirror (S : Sub) : Sub := symmAct Finset.univ S

theorem mirror_eq_compl (S : Sub) : mirror S = Sᶜ := by
  revert S; decide

theorem mirror_involutive (S : Sub) : mirror (mirror S) = S := by
  revert S; decide

theorem mirror_no_fixed_point (S : Sub) : mirror S ≠ S := by
  revert S; decide

/-- **F — the mirror exchanges the two classes.** -/
theorem mirror_flips_parity (S : Sub) : parity (mirror S) = !parity S := by
  revert S; decide

/-- **F — the mirror keeps the address.** -/
theorem mirror_keeps_the_address (S : Sub) : addr (mirror S) = addr S := by
  rw [mirror, symmAct, addr_symmDiff, addr_univ]
  rcases addr S with ⟨a, b⟩
  cases a <;> cases b <;> rfl

/-- **F — and it puts every subset at the largest distance.** -/
theorem mirror_distance (S : Sub) : dist S (mirror S) = 3 := by
  revert S; decide

/-- **F — IN THE DEPTH-3 ADDRESS THE MIRROR IS THE OTHER HALF**: the new bit changes and nothing else. -/
theorem mirror_is_the_other_half (S : Sub) :
    toAddress (mirror S) = (!(toAddress S).1, (toAddress S).2) := by
  simp only [toAddress, mirror_flips_parity, mirror_keeps_the_address]

/-! ## §6 — the faces -/

/-- A **face**: a vertex of the trinary, with a side. -/
abbrev Face : Type := TrinaryVertex × Bool

/-- A subset lies on a face when relating that vertex agrees with the side. -/
def onFace (f : Face) (S : Sub) : Bool := decide ((f.1 ∈ S) = (f.2 = true))

/-- The subsets on a face. -/
def faceSet (f : Face) : Finset Sub := Finset.univ.filter (fun S => onFace f S = true)

/-- The **opposite** face: the same vertex, the other side. -/
def opposite (f : Face) : Face := (f.1, !f.2)

theorem card_faces : Fintype.card Face = 6 := by decide

theorem opposite_involutive (f : Face) : opposite (opposite f) = f := by
  simp [opposite]

theorem opposite_no_fixed_point (f : Face) : opposite f ≠ f := by
  revert f; decide

/-- **F — a face and its opposite partition the subsets.** -/
theorem opposite_faces_partition (f : Face) (S : Sub) :
    (onFace f S = true ∨ onFace (opposite f) S = true) ∧
    ¬ (onFace f S = true ∧ onFace (opposite f) S = true) := by
  revert f S; decide

/-- **F — every face holds four subsets, two of each parity.** -/
theorem face_parity_split (f : Face) :
    (faceSet f).card = 4 ∧ (faceSet f ∩ even).card = 2 ∧ (faceSet f ∩ odd).card = 2 := by
  revert f; decide

/-- **F — the mirror carries each face onto its opposite.** -/
theorem mirror_maps_face_to_opposite (f : Face) : (faceSet f).image mirror = faceSet (opposite f) := by
  revert f; decide

/-- **F — each face is an edge of the even figure, and an edge of the odd one, and distinct faces give
distinct edges.** -/
theorem face_is_an_even_edge :
    (∀ f : Face, faceSet f ∩ even ∈ edgesOf even) ∧
    (∀ f : Face, faceSet f ∩ odd ∈ edgesOf odd) ∧
    Function.Injective (fun f : Face => faceSet f ∩ even) ∧
    Function.Injective (fun f : Face => faceSet f ∩ odd) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The pairs of subsets at distance one. -/
def adjacentPairs : Finset (Finset Sub) :=
  (Finset.univ : Finset Sub).powerset.filter (fun e => e.card = 2 ∧ ∀ S ∈ e, ∀ T ∈ e, S ≠ T → dist S T = 1)

/-- **F — the counts: subsets, adjacent pairs and faces are the cube's; their dual is the
octahedron's.** -/
theorem the_counts :
    (⟨Fintype.card Sub, adjacentPairs.card, Fintype.card Face⟩ : PolyCount) = Platonic.cube.count ∧
    dual ⟨Fintype.card Sub, adjacentPairs.card, Fintype.card Face⟩ = Platonic.octa.count := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §7 — capstone -/

/-- **F (capstone) — the closing figure and its mirror are the doubling's two halves.**

(i) The subsets of the trinary compose by symmetric difference, the empty one acting as the identity.
(ii) The address — what the members compose to at each doubling — and the parity are characters of that
law; the address is the only one agreeing with the profiles on singletons, and the parity the only
non-constant one no permutation of the trinary changes. The address's kernel is the empty subset and
the whole trinary.
(iii) Together they are a bijection onto the depth-3 addresses, the parity being the new doubling's bit,
and the unit at a symmetric difference is the product of the units, up to sign.
(iv) Each parity class is four subsets pairwise at distance two, with the closing figure's counts; the
even class contains the empty subset and is closed; the odd class is its translate.
(v) The mirror is an involution with no fixed point that exchanges the classes, keeps the address and
puts every subset at distance three: in the depth-3 address it changes the new bit alone.
(vi) The six faces pair into opposites partitioning the subsets; the mirror carries each face onto its
opposite; each face is an edge of each figure, injectively; the counts are the cube's, and their dual
the octahedron's. -/
theorem the_closing_figure_and_its_mirror_are_the_doublings_halves :
    (∀ S T : Sub, addr (symmDiff S T) = axor (addr S) (addr T)) ∧
    (∀ f : Sub → Bool × Bool, (∀ S T, f (symmDiff S T) = axor (f S) (f T)) →
      (∀ v, f {v} = profile v.val) → f = addr) ∧
    (∀ f : Sub → Bool, (∀ S T, f (symmDiff S T) = xor (f S) (f T)) →
      (∀ (σ : Equiv.Perm TrinaryVertex) (S : Sub), f (S.map σ.toEmbedding) = f S) →
      (∃ S, f S = true) → f = parity) ∧
    (∀ S : Sub, addr S = null ↔ S = ∅ ∨ S = Finset.univ) ∧
    Function.Bijective toAddress ∧
    (∀ S T : Sub, unitOf (symmDiff S T) = unitOf S * unitOf T ∨
      unitOf (symmDiff S T) = -(unitOf S * unitOf T)) ∧
    (∀ S ∈ even, ∀ T ∈ even, S ≠ T → dist S T = 2) ∧
    (∀ S ∈ odd, ∀ T ∈ odd, S ≠ T → dist S T = 2) ∧
    (∀ S : Sub, mirror (mirror S) = S ∧ mirror S ≠ S ∧
      toAddress (mirror S) = (!(toAddress S).1, (toAddress S).2) ∧ dist S (mirror S) = 3) ∧
    (∀ f : Face, (faceSet f).image mirror = faceSet (opposite f)) ∧
    (Function.Injective (fun f : Face => faceSet f ∩ even) ∧
      Function.Injective (fun f : Face => faceSet f ∩ odd)) ∧
    ((⟨Fintype.card Sub, adjacentPairs.card, Fintype.card Face⟩ : PolyCount) = Platonic.cube.count ∧
      dual ⟨Fintype.card Sub, adjacentPairs.card, Fintype.card Face⟩ = Platonic.octa.count) :=
  ⟨addr_symmDiff, addr_unique, parity_unique, addr_eq_null_iff, toAddress_bijective,
   unitOf_symmDiff, even_equidistant, odd_equidistant,
   fun S => ⟨mirror_involutive S, mirror_no_fixed_point S, mirror_is_the_other_half S,
     mirror_distance S⟩,
   mirror_maps_face_to_opposite, ⟨face_is_an_even_edge.2.2.1, face_is_an_even_edge.2.2.2⟩,
   the_counts⟩

/-! ## Axiom footprint -/

#print axioms addr_symmDiff
#print axioms addr_unique
#print axioms parity_unique
#print axioms addr_eq_null_iff
#print axioms toAddress_bijective
#print axioms old_half_is_depth_two
#print axioms unitOf_symmDiff
#print axioms unitOf_empty
#print axioms even_equidistant
#print axioms odd_is_a_translate
#print axioms each_class_is_the_closing_figure
#print axioms mirror_keeps_the_address
#print axioms mirror_is_the_other_half
#print axioms face_parity_split
#print axioms mirror_maps_face_to_opposite
#print axioms face_is_an_even_edge
#print axioms the_counts
#print axioms the_closing_figure_and_its_mirror_are_the_doublings_halves

end RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves
