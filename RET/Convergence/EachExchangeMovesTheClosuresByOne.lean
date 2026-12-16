/-
Copyright (c) 2026 RET program. GPL-3.0.

# EachExchangeMovesTheClosuresByOne — an exchange of two distinct points splits the closed orbit holding
  both or merges the two holding them, so it moves the number of closed orbits by exactly one; hence the
  closed orbits of a composite have the parity of the two factors' together with the carrier's; so at
  every interior vertex the passages and the crossings back together are even

## §1 — one exchange, one closure

For a permutation `P` and distinct points `a`, `b`: if one closed orbit holds both, `P * swap a b` has
one more (`split_count`); if two hold them, one fewer (`merge_count`, shipped). So the count moves by
exactly one (`exchange_moves_by_one`).

## §2 — the parity of a composite

  > **`cyc_mul_parity`** — `cyc (f * g) ≡ cyc f + cyc g + |X| (mod 2)`.

By induction on how far `g` is from the identity: the identity has as many closed orbits as points
(`cyc_one`), and `g` is one exchange of a point with its own image away from a permutation with one more
closed orbit (`split_at_the_image`); that exchange, moved onto `f`, moves `f`'s count by one.

## §3 — at an interior vertex

The passage is the inverse turn after the crossing back (`inv_rho_sigma`); the vertex's flags number
three per corner and two per face pair (`the_star_count`). So:

  > **`the_passages_and_crossings_back_are_even`** — at every interior vertex, the passage's closed
  > orbits and the crossing back's together are even.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles
import RET.Convergence.TheStarsCountingIdentity
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.EachExchangeMovesTheClosuresByOne

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc exchange_count split_at_the_image cyc_one cyc_le)
open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles
  (q sameCycle_iff_iterate split_apart merge_count cyc_inv')

/-! ## §1 — one exchange, one closure -/

section generic

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **F — an exchange inside one closed orbit splits it**: one more closed orbit. -/
theorem split_count {P : Perm X} {a b : X} (hab : a ≠ b) (hs : SameCycle P a b) :
    cyc (P * swap a b) = cyc P + 1 := by
  obtain ⟨m, hmL, hm⟩ := (sameCycle_iff_iterate P a b).mp hs
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact hab hm)
  have hQ : P * swap a b = q P a m := by unfold q; rw [hm]
  have hap := split_apart (p := P) (a := a) hm0 hmL
  rw [hm, ← hQ] at hap
  have hq : ∀ w, (P * swap a b)⁻¹ w = swap a b (P⁻¹ w) := by
    intro w; rw [mul_inv_rev, swap_inv, Perm.mul_apply]
  have e := exchange_count hq
  rw [if_pos (sameCycle_inv.mpr hs), if_neg (fun h => hap (sameCycle_inv.mp h)), cyc_inv',
    cyc_inv'] at e
  omega

/-- **F — AN EXCHANGE OF TWO DISTINCT POINTS MOVES THE CLOSED ORBITS BY EXACTLY ONE.** -/
theorem exchange_moves_by_one (P : Perm X) {a b : X} (hab : a ≠ b) :
    cyc (P * swap a b) = cyc P + 1 ∨ cyc (P * swap a b) + 1 = cyc P := by
  by_cases hs : SameCycle P a b
  · exact Or.inl (split_count hab hs)
  · exact Or.inr (merge_count hab hs)

/-! ## §2 — the parity of a composite -/

/-- **F — THE PARITY OF A COMPOSITE.** The closed orbits of `f * g` have the parity of `f`'s and `g`'s
together with the carrier's size. -/
theorem cyc_mul_parity (f g : Perm X) :
    cyc (f * g) % 2 = (cyc f + cyc g + Fintype.card X) % 2 := by
  suffices h : ∀ n, ∀ f g : Perm X, Fintype.card X - cyc g = n →
      cyc (f * g) % 2 = (cyc f + cyc g + Fintype.card X) % 2 from h _ f g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f g hn
    by_cases h1 : g = 1
    · subst h1
      rw [mul_one, cyc_one]
      omega
    · obtain ⟨a, ha⟩ : ∃ a, g a ≠ a := by
        by_contra hc; push Not at hc; exact h1 (Equiv.ext hc)
      obtain ⟨b, hb⟩ : ∃ b, g a = b := ⟨_, rfl⟩
      rw [hb] at ha
      have hg' : cyc (swap a b * g) = cyc g + 1 := by
        rw [← hb]; exact split_at_the_image g a (hb ▸ ha)
      have hle := cyc_le (swap a b * g)
      have hfg : f * g = (f * swap a b) * (swap a b * g) := by
        rw [mul_assoc, swap_mul_self_mul]
      have hih := ih (Fintype.card X - cyc (swap a b * g)) (by omega) (f * swap a b)
        (swap a b * g) rfl
      rw [hfg, hih, hg']
      rcases exchange_moves_by_one f (Ne.symm ha) with h | h <;> omega

end generic

/-! ## §3 — at an interior vertex -/

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (StarFlag Interior rho sigma passS inv_rho_sigma the_star_count)

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-- **F — THE PASSAGES AND THE CROSSINGS BACK TOGETHER ARE EVEN, at every interior vertex.** -/
theorem the_passages_and_crossings_back_are_even (hI : Interior G v) :
    Even (cyc (passS hI) + cyc (sigma hI)) := by
  obtain ⟨h3, h2, -⟩ := the_star_count hI
  have hp := cyc_mul_parity (rho (G := G) v)⁻¹ (sigma hI)
  rw [inv_rho_sigma, cyc_inv'] at hp
  rw [Nat.even_iff]
  omega

/-- **F — THE STAR'S TOTAL IS FOUR TIMES ITS CLOSURE COUNT, AND A MULTIPLE OF EIGHT.** At every interior
vertex, the corners together with each passage orbit's shortfall from four quarter-turns equal
`4 · (C − F + E)`, and this total is divisible by eight. -/
theorem the_stars_total_is_a_multiple_of_eight (hI : Interior G v) :
    (cyc (rho (G := G) v) : ℤ) +
        ∑ P ∈ Finset.univ.image (RET.Convergence.TheExchangesThatConnectMustReturn.part
          (SameCycle (passS hI))), (4 - (P.card : ℤ)) =
      4 * ((cyc (rho (G := G) v) : ℤ) - cyc (sigma hI) + cyc (passS hI)) ∧
    (8 : ℤ) ∣ (cyc (rho (G := G) v) : ℤ) +
        ∑ P ∈ Finset.univ.image (RET.Convergence.TheExchangesThatConnectMustReturn.part
          (SameCycle (passS hI))), (4 - (P.card : ℤ)) := by
  obtain ⟨h3, h2, -⟩ := the_star_count hI
  have hsum := RET.Convergence.TheStarsCountingIdentity.sum_card_parts
    (RET.Convergence.TheExchangesThatConnectMustReturn.sameCycle_equivalence (passS hI))
  have hE : (Finset.univ.image (RET.Convergence.TheExchangesThatConnectMustReturn.part
      (SameCycle (passS hI)))).card = cyc (passS hI) := rfl
  have hcast : (∑ P ∈ Finset.univ.image (RET.Convergence.TheExchangesThatConnectMustReturn.part
      (SameCycle (passS hI))), (P.card : ℤ)) = (Fintype.card (StarFlag G v) : ℤ) := by
    exact_mod_cast hsum
  have hev := the_passages_and_crossings_back_are_even hI
  obtain ⟨k, hk⟩ := hev
  have heq : (cyc (rho (G := G) v) : ℤ) +
      ∑ P ∈ Finset.univ.image (RET.Convergence.TheExchangesThatConnectMustReturn.part
        (SameCycle (passS hI))), (4 - (P.card : ℤ)) =
      4 * ((cyc (rho (G := G) v) : ℤ) - cyc (sigma hI) + cyc (passS hI)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hE, nsmul_eq_mul, hcast]
    omega
  refine ⟨heq, ?_⟩
  rw [heq]
  refine ⟨(cyc (rho (G := G) v) : ℤ) / 2 - cyc (sigma hI) + k, ?_⟩
  omega

/-! ## §4 — capstone -/

/-- **F (capstone) — each exchange moves the closures by one.**

(i) An exchange of two distinct points moves the closed orbits by exactly one: up inside one orbit,
down across two.
(ii) The closed orbits of a composite have the parity of the factors' together with the carrier's.
(iii) At every interior vertex the passage's and the crossing back's closed orbits together are even. -/
theorem each_exchange_moves_the_closures_by_one :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (P : Perm X) (a b : X), a ≠ b →
      cyc (P * swap a b) = cyc P + 1 ∨ cyc (P * swap a b) + 1 = cyc P) ∧
    (∀ (X : Type) [Fintype X] [DecidableEq X] (f g : Perm X),
      cyc (f * g) % 2 = (cyc f + cyc g + Fintype.card X) % 2) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : MeshGluing N) (w : N × Sub) (hI : Interior G w),
      Even (cyc (passS hI) + cyc (sigma hI))) :=
  ⟨fun _ _ _ P _ _ hab => exchange_moves_by_one P hab, fun _ _ _ f g => cyc_mul_parity f g,
   fun _ _ _ _ _ hI => the_passages_and_crossings_back_are_even hI⟩

/-! ## Axiom footprint -/

#print axioms split_count
#print axioms exchange_moves_by_one
#print axioms cyc_mul_parity
#print axioms the_passages_and_crossings_back_are_even
#print axioms the_stars_total_is_a_multiple_of_eight
#print axioms each_exchange_moves_the_closures_by_one

end RET.Convergence.EachExchangeMovesTheClosuresByOne
