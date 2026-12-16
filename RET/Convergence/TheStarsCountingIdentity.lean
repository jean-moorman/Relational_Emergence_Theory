/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStarsCountingIdentity — at an interior vertex that closes once, the corners and the passages' shortfalls
  from four make eight, and the passages and the crossings back together are even; at the regular block's
  shared corner the vertex is the eight cells' opposite corners, every face there is glued, and the turn,
  the crossing back and the passage have eight, twelve and six orbits

## §1 — orbit sizes

The parts of an equivalence together hold every point once (`sum_card_parts`), and a permutation's orbit
holds as many points as the flag's period under it (`part_card_eq_minimalPeriod`).

## §2 — the counting identity, and the parity

With `C`, `F`, `E` the orbits of the turn, the crossing back and the passage at an interior vertex that
closes once, and `d` the size of each passage orbit:

  > **`counting_identity`** — `C + Σ (4 − d) = 8`;
  > **`passages_and_crossings_back_are_even`** — `E + F` is even.

## §3 — the regular block's shared corner

In the regular block the corners reached from the empty cell's opposite corner are exactly the cells'
opposite corners (`the_vertex_is_the_opposite_corners`), every face of each is glued (`regular_interior`),
the vertex has twenty-four flags (`regular_card`), and every passage orbit there has four
(`regular_passage_orbit`). So the turn, the crossing back and the passage have eight, twelve and six
orbits (`the_regular_counts`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheStarsClosingOnceCountsTwo
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheStarsCountingIdentity

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (part parts cyc mem_part part_eq_iff sameCycle_equivalence sameCycle_of_pow pow_succ_apply)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub Face onFace)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
  (MeshGluing Flag EN sEdge sEdgeM glueFlag regular regularGlue regularPassage regularFlag regularFlag_eq
   cmap)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (axis)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (StarFlag Interior SameVertex CornerStep rho sigma passS the_star_count card_eq_mul_parts)
open RET.Convergence.TheStarsLoopsReturnIntoTheAmbient (ClosesOnce)
open RET.Convergence.TheStarsClosingOnceCountsTwo (closes_once_counts_two)
open RET.Convergence.TheGluingReadsBackThroughTheConjugate (Positive)

/-! ## §1 — orbit sizes -/

section generic

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **F — the parts of an equivalence hold every point once.** -/
theorem sum_card_parts {r : X → X → Prop} [DecidableRel r] (hr : Equivalence r) :
    ∑ P ∈ Finset.univ.image (part r), P.card = Fintype.card X := by
  have hU : (Finset.univ.image (part r)).biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Finset.mem_biUnion]
    exact ⟨part r x, Finset.mem_image_of_mem _ (Finset.mem_univ x), mem_part.mpr (hr.refl x)⟩
  have hd : ((Finset.univ.image (part r) : Finset (Finset X)) : Set (Finset X)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hQ
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro w hw hw'
    exact hPQ ((part_eq_iff hr y z).mpr (hr.trans (mem_part.mp hw) (hr.symm (mem_part.mp hw'))))
  calc ∑ P ∈ Finset.univ.image (part r), P.card
      = ((Finset.univ.image (part r)).biUnion id).card := (Finset.card_biUnion hd).symm
    _ = Fintype.card X := by rw [hU, Finset.card_univ]

/-- **F — an orbit holds as many points as the period.** -/
theorem part_card_eq_minimalPeriod (π : Perm X) (q : X) :
    (part (SameCycle π) q).card = Function.minimalPeriod π q := by
  have hpos : 0 < Function.minimalPeriod π q := by
    apply Function.minimalPeriod_pos_of_mem_periodicPts
    refine ⟨orderOf π, orderOf_pos π, ?_⟩
    show (π : X → X)^[orderOf π] q = q
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  set L := (List.range (Function.minimalPeriod π q)).map fun i => (π : X → X)^[i] q
  have hnd : L.Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj hij
    exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.mp hi) (List.mem_range.mp hj) hij
  have hset : L.toFinset = part (SameCycle π) q := by
    ext r
    rw [List.mem_toFinset, mem_part]
    simp only [L, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact sameCycle_of_pow i (by rw [Equiv.Perm.coe_pow])
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      refine ⟨n % Function.minimalPeriod π q, Nat.mod_lt _ hpos, ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
      exact hn
  rw [← hset, List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]

end generic

/-! ## §2 — the counting identity, and the parity -/

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-- **F — THE COUNTING IDENTITY.** At an interior vertex that closes once, the turn's orbits and the
passage orbits' shortfalls from four make eight. -/
theorem counting_identity (hI : Interior G v) (hc : ClosesOnce hI) :
    (cyc (rho (G := G) v) : ℤ) +
      ∑ P ∈ Finset.univ.image (part (SameCycle (passS hI))), (4 - (P.card : ℤ)) = 8 := by
  obtain ⟨h3, h2, -⟩ := the_star_count hI
  have h := closes_once_counts_two hI hc
  have hsum := sum_card_parts (sameCycle_equivalence (passS hI))
  have hE : (Finset.univ.image (part (SameCycle (passS hI)))).card = cyc (passS hI) := rfl
  rw [Finset.sum_sub_distrib, Finset.sum_const, hE, nsmul_eq_mul]
  have hcast : (∑ P ∈ Finset.univ.image (part (SameCycle (passS hI))), (P.card : ℤ)) =
      (Fintype.card (StarFlag G v) : ℤ) := by exact_mod_cast hsum
  rw [hcast]
  omega

/-- **F — each passage orbit's size is the flag's period under the passage.** -/
theorem passage_orbit_size (hI : Interior G v) (q : StarFlag G v) :
    (part (SameCycle (passS hI)) q).card = Function.minimalPeriod (passS hI) q :=
  part_card_eq_minimalPeriod _ q

/-- **F — THE PASSAGES AND THE CROSSINGS BACK TOGETHER ARE EVEN.** -/
theorem passages_and_crossings_back_are_even (hI : Interior G v) (hc : ClosesOnce hI) :
    Even (cyc (passS hI) + cyc (sigma hI)) := by
  obtain ⟨h3, h2, -⟩ := the_star_count hI
  have h := closes_once_counts_two hI hc
  rw [Nat.even_iff]
  omega

/-! ## §3 — the regular block's shared corner -/

/-- The empty cell's opposite corner. -/
def v₀ : Sub × Sub := (∅, Finset.univ)

/-- **F — a step across a glued face keeps a cell's corner opposite, and only an opposite corner steps to
an opposite one.** -/
theorem step_keeps_opposite : ∀ (T S : Sub) (F : Face), onFace F S = true →
    regularGlue (T, F) ≠ (T, F) →
    (S = Tᶜ ↔ cmap (axis F.1) S = ((regularGlue (T, F)).1)ᶜ) := by
  unfold regularGlue cmap; decide +kernel

/-- **F — each cell's opposite corner steps to its neighbour's.** -/
theorem opposite_steps : ∀ (s : Sub) (a : RET.Convergence.ElementaryOperationsAreTheTrinarySubsets.TrinaryVertex),
    a ∉ s → ∃ F : Face, onFace F sᶜ = true ∧ regularGlue (s, F) ≠ (s, F) ∧
      (insert a s, (insert a s)ᶜ) = ((regularGlue (s, F)).1, cmap (axis F.1) sᶜ) := by
  unfold regularGlue cmap; decide +kernel

/-- **F — THE VERTEX IS THE CELLS' OPPOSITE CORNERS.** -/
theorem the_vertex_is_the_opposite_corners (K : Sub × Sub) :
    SameVertex regular v₀ K ↔ K.2 = K.1ᶜ := by
  constructor
  · intro h
    have key : ∀ A B, SameVertex regular A B → (A.2 = A.1ᶜ ↔ B.2 = B.1ᶜ) := by
      intro A B hAB
      induction hAB with
      | rel A B hs =>
          obtain ⟨F, hF, hz, rfl⟩ := hs
          exact step_keeps_opposite A.1 A.2 F hF hz
      | refl A => exact Iff.rfl
      | symm A B _ ih => exact ih.symm
      | trans A B C _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key _ _ h).mp (by decide)
  · intro hK
    obtain ⟨T, S⟩ := K
    simp only at hK
    subst hK
    induction T using Finset.induction_on with
    | empty => exact Relation.EqvGen.refl _
    | insert a s ha ih =>
        obtain ⟨F, hF, hz, he⟩ := opposite_steps s a ha
        exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ⟨F, hF, hz, he⟩)

/-- **F — every face of each corner of the vertex is glued.** -/
theorem regular_interior : Interior regular v₀ := by
  intro K hK F hF
  rw [the_vertex_is_the_opposite_corners] at hK
  obtain ⟨T, S⟩ := K
  simp only at hK hF ⊢
  subst hK
  revert T F
  show ∀ (F : Face) (T : Sub), onFace F Tᶜ = true → regularGlue (T, F) ≠ (T, F)
  unfold regularGlue; decide

/-- **F — the vertex has twenty-four flags.** -/
theorem regular_card : Fintype.card (StarFlag regular v₀) = 24 := by
  have he : StarFlag regular v₀ ≃ {p : Sub × Flag // Positive p.2 ∧ p.2.1 = p.1ᶜ} :=
    Equiv.subtypeEquivRight (fun p => and_congr Iff.rfl (the_vertex_is_the_opposite_corners _))
  rw [Fintype.card_congr he, Fintype.card_subtype]
  unfold Positive RET.Convergence.TheGluingReadsBackThroughTheConjugate.flagSign
    RET.Convergence.TheGluingReadsBackThroughTheConjugate.refSign
  decide +kernel

/-- **F — the passage on the vertex's flags is the regular passage on the flags beneath.** -/
theorem regular_passS_val (x : StarFlag regular v₀) (n : ℕ) :
    ((passS regular_interior)^[n] x).1 = regularPassage^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      congr 1
      show glueFlag regular (x.1.1, sEdge x.1.2) = regularFlag (sEdgeM x.1)
      exact regularFlag_eq _

/-- **F — every passage orbit at the vertex holds four flags.** -/
theorem regular_passage_orbit (x : StarFlag regular v₀) :
    (part (SameCycle (passS regular_interior)) x).card = 4 := by
  rw [part_card_eq_minimalPeriod]
  have hx : x.1 = (x.1.1, (x.1.1ᶜ, x.1.2.2)) := by
    have := (the_vertex_is_the_opposite_corners (x.1.1, x.1.2.1)).mp x.2.2
    exact Prod.ext rfl (Prod.ext this rfl)
  have hp : Function.minimalPeriod (passS regular_interior) x =
      Function.minimalPeriod regularPassage x.1 := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    constructor
    · intro h
      show regularPassage^[n] x.1 = x.1
      rw [← regular_passS_val]; exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext ((regular_passS_val x n).trans h)
  rw [hp, hx]
  exact RET.Convergence.TheValenceIsThePassagesPeriod.regular_period_is_four _ _

/-- **F — THE REGULAR COUNTS.** At the regular block's shared corner the turn, the crossing back and the
passage have eight, twelve and six orbits. -/
theorem the_regular_counts :
    cyc (rho (G := regular) v₀) = 8 ∧ cyc (sigma regular_interior) = 12 ∧
      cyc (passS regular_interior) = 6 := by
  obtain ⟨h3, h2, -⟩ := the_star_count regular_interior
  have h4 := card_eq_mul_parts (sameCycle_equivalence (passS regular_interior)) 4 regular_passage_orbit
  rw [regular_card] at h3 h2 h4
  refine ⟨by omega, by omega, ?_⟩
  show parts (SameCycle (passS regular_interior)) = 6
  omega

/-! ## §4 — capstone -/

/-- **F (capstone) — the star's counting identity.**

(i) At an interior vertex that closes once, the turn's orbits and the passage orbits' shortfalls from four
make eight, each passage orbit's size being the period of its flags under the passage; and the passage's
orbits and the crossing back's together are even.
(ii) At the regular block's shared corner, the vertex is the cells' opposite corners, every face there is
glued, there are twenty-four flags, every passage orbit has four, and the three closures have eight,
twelve and six orbits. -/
theorem the_stars_counting_identity :
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : MeshGluing N) (w : N × Sub) (hI : Interior G w),
      ClosesOnce hI →
      ((cyc (rho (G := G) w) : ℤ) +
        ∑ P ∈ Finset.univ.image (part (SameCycle (passS hI))), (4 - (P.card : ℤ)) = 8) ∧
      Even (cyc (passS hI) + cyc (sigma hI))) ∧
    (∀ K : Sub × Sub, SameVertex regular v₀ K ↔ K.2 = K.1ᶜ) ∧
    Fintype.card (StarFlag regular v₀) = 24 ∧
    (cyc (rho (G := regular) v₀) = 8 ∧ cyc (sigma regular_interior) = 12 ∧
      cyc (passS regular_interior) = 6) :=
  ⟨fun N _ _ G w hI hc => ⟨counting_identity hI hc, passages_and_crossings_back_are_even hI hc⟩,
   the_vertex_is_the_opposite_corners, regular_card, the_regular_counts⟩

/-! ## Axiom footprint -/

#print axioms sum_card_parts
#print axioms part_card_eq_minimalPeriod
#print axioms counting_identity
#print axioms passages_and_crossings_back_are_even
#print axioms the_vertex_is_the_opposite_corners
#print axioms regular_interior
#print axioms regular_card
#print axioms regular_passage_orbit
#print axioms the_regular_counts
#print axioms the_stars_counting_identity

end RET.Convergence.TheStarsCountingIdentity
