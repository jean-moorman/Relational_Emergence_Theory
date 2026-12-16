/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnLegCarriesEveryClosure — once the turn and the crossing back have connected the vertex, each
  remaining crossing taken with its crossing back is a step of the return; a step that never sends two
  closed orbits to one is forced to split the orbit holding the pair, adding one closed orbit; so the
  return reaches the passage with one closure per pair, the based edge cycles cancel, the corners less
  the crossings plus the passages are two, and the lifted holonomies close once

## §1 — keeping closures apart

A step from `P` to `P'` **keeps closures apart** when two points on different closed orbits of `P` lie on
different closed orbits of `P'` (`KeepsApart`): two closures never advance to one. An exchange inside one
closed orbit keeps closures apart (`a_split_keeps_closures_apart`); an exchange across two joins them
(`a_merge_joins_two_closures`). So an exchange of distinct points that keeps closures apart has both
points on one closed orbit (`kept_apart_forces_one_orbit`), and adds one closed orbit
(`EachExchangeMovesTheClosuresByOne.split_count`).

## §2 — the return phase

From a merging state with one closed orbit (`TheStarsExchangesArrangeItsEdgeCycles.phase_one`), the
remaining pairs are taken as letters one at a time; the splitting state `SplitInv` is kept at each step.
`ReturnKeepsApart ρ σ` says every such step keeps closures apart. Under it:

  > **`returnInv_start`** — phase one's end is a splitting state;
  > **`returnInv_step`** — every remaining pair keeps the splitting state;
  > **`the_return_arrangement`** — the passage is reached with every point a letter, a list of based flags
  > one per passage orbit whose loops cancel, and `2·(passage) + 2·(turn) = carrier + 4`.

## §3 — at an interior vertex

With the inverse turn and the crossing back, under `ReturnKeepsApart` at the vertex:

  > **`the_return_counts_two`** — `C − F + E = 2`;
  > **`the_star_arrangement_of_the_return`** — the based edge cycles, each once, cancel;
  > **`the_star_closes_once_of_the_return`** — the arranged edges' lifted holonomies close once;
  > **`the_lone_singular_edge_of_the_return`** — a lone singular edge has passage period `4` modulo `8`.

The evenness of the passages and crossings back these use holds at every interior vertex
(`EachExchangeMovesTheClosuresByOne.the_passages_and_crossings_back_are_even`).

## §4 — the clause and the count

At a splitting state with `2·(passage) + 2·(turn) = carrier + 4`, every remaining step keeps closures
apart (`the_count_meets_the_clause`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.EachExchangeMovesTheClosuresByOne
import RET.Convergence.TheStarsLiftedHolonomiesCloseOnce
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheReturnLegCarriesEveryClosure

open Function Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn (cyc)
open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles
open RET.Convergence.EachExchangeMovesTheClosuresByOne (split_count)

/-! ## §1 — keeping closures apart -/

section apart

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A step **keeps closures apart**: points on different closed orbits before lie on different closed
orbits after — two closures never advance to one. -/
def KeepsApart (P P' : Perm X) : Prop := ∀ x y, ¬ SameCycle P x y → ¬ SameCycle P' x y

/-- **F — an exchange inside one closed orbit keeps closures apart.** -/
theorem a_split_keeps_closures_apart {P : Perm X} {a b : X} (hab : a ≠ b) (hs : SameCycle P a b) :
    KeepsApart P (P * swap a b) := by
  obtain ⟨m, hmL, hm⟩ := (sameCycle_iff_iterate P a b).mp hs
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact hab hm)
  have hQ : P * swap a b = q P a m := by unfold q; rw [hm]
  rw [hQ]
  intro x y hxy hQxy
  apply hxy
  by_cases hx : SameCycle P x a
  · rcases split_cover hm0 hmL hx.symm with h | h
    · exact hx.trans (split_a_within hm0 hmL (h.trans hQxy))
    · exact hx.trans (split_b_within hm0 hmL (h.trans hQxy))
  · exact (sameCycle_off hx).mp hQxy

/-- **F — an exchange across two closed orbits joins them.** -/
theorem a_merge_joins_two_closures {P : Perm X} {a b : X} (hab : a ≠ b) (hn : ¬ SameCycle P a b) :
    ¬ KeepsApart P (P * swap a b) :=
  fun h => h a b hn (sameCycle_of_iterate _ (merge_reaches hab hn))

/-- **F — an exchange of distinct points that keeps closures apart has both points on one closed
orbit.** -/
theorem kept_apart_forces_one_orbit {P : Perm X} {a b : X} (hab : a ≠ b)
    (h : KeepsApart P (P * swap a b)) : SameCycle P a b := by
  by_contra hn
  exact a_merge_joins_two_closures hab hn h

/-- **F — and then it adds one closed orbit.** -/
theorem kept_apart_adds_one {P : Perm X} {a b : X} (hab : a ≠ b)
    (h : KeepsApart P (P * swap a b)) : cyc (P * swap a b) = cyc P + 1 :=
  split_count hab (kept_apart_forces_one_orbit hab h)

end apart

/-! ## §2 — the return phase -/

section returnPhase

variable {X : Type*} [Fintype X] [DecidableEq X] {ρ σ : Perm X}

/-- **The return keeps closures apart**: at every splitting state, taking a remaining pair as letters
keeps closures apart. -/
def ReturnKeepsApart (ρ σ : Perm X) : Prop :=
  ∀ (P : Perm X) (act : X → Bool) (xs : List (List X × X)), SplitInv ρ σ P act xs →
    ∀ a, act a = false → KeepsApart P (P * swap a (σ a))

theorem letters_all : letters (fun _ : X => true) = Fintype.card X := by
  unfold letters; simp

variable (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x)
include hσ2 hσ1

/-- **F — phase one's end is a splitting state.** -/
theorem returnInv_start [Nonempty X]
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y) :
    ∃ (P : Perm X) (act : X → Bool) (xs : List (List X × X)), SplitInv ρ σ P act xs := by
  obtain ⟨P, act, I, h1⟩ := phase_one hσ2 hσ1 hconn
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨P, act, [([], x₀)], I.spec, I.symm, ?_, List.pairwise_singleton _ _,
    fun z => ⟨([], x₀), List.mem_singleton_self _, one_orbit h1 x₀ z⟩, ?_⟩
  · have := I.count; unfold letters; omega
  · simpa [back] using I.null x₀

/-- **F — THE RETURN STEP.** Under `ReturnKeepsApart`, taking any remaining pair as letters keeps the
splitting state. -/
theorem returnInv_step (hret : ReturnKeepsApart ρ σ) {P : Perm X} {act : X → Bool}
    {xs : List (List X × X)} (I : SplitInv ρ σ P act xs) {a : X} (ha : act a = false) :
    ∃ xs', SplitInv ρ σ (P * swap a (σ a)) (withPair act a (σ a)) xs' := by
  have hab : a ≠ σ a := fun h => hσ1 a h.symm
  have hb : act (σ a) = false := by rw [I.symm]; exact ha
  have hk := hret P act xs I a ha
  have hsame := kept_apart_forces_one_orbit hab hk
  obtain ⟨m, hmL, hbm⟩ := (sameCycle_iff_iterate P a (σ a)).mp hsame
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact hab hbm)
  have hQ : P * swap a (σ a) = q P a m := by unfold q; rw [hbm]
  have hw : withPair act a (σ a) = withPair act a ((P : X → X)^[m] a) := by rw [hbm]
  obtain ⟨xs', h1, h2, h3⟩ := words_step (σ := (σ : X → X)) hσ2 hm0 hmL hbm.symm ha
    (by rw [hbm]; exact hb) I.apart I.cover I.null
  refine ⟨xs', spec_step hσ2 I.spec ha hb, symm_step hσ2 I.symm a, ?_, ?_, ?_, ?_⟩
  · rw [kept_apart_adds_one hab hk, letters_step ha hb hab]; have := I.count; omega
  · rw [hQ]; exact h1
  · rw [hQ]; exact h2
  · rw [hQ, hw]; exact h3

/-- **F — THE RETURN PHASE.** Under `ReturnKeepsApart`, from any splitting state, taking every remaining
pair reaches the turn after the crossing back, with every point a letter, keeping the state. -/
theorem return_phase (hret : ReturnKeepsApart ρ σ) :
    ∀ n (P : Perm X) (act : X → Bool) (xs : List (List X × X)),
    SplitInv ρ σ P act xs → Fintype.card X = letters act + 2 * n →
    ∃ xs', SplitInv ρ σ (ρ * σ) (fun _ => true) xs' := by
  intro n
  induction n with
  | zero =>
      intro P act xs I hc
      have hP := all_letters I.spec (by omega)
      have hall : act = fun _ => true := by
        funext x
        have hu : (Finset.univ.filter fun x => act x = true) = Finset.univ :=
          Finset.eq_univ_of_card _ (by unfold letters at hc; omega)
        have : x ∈ Finset.univ.filter fun x => act x = true := by rw [hu]; exact Finset.mem_univ x
        simpa using this
      subst hP hall
      exact ⟨xs, I⟩
  | succ n ih =>
      intro P act xs I hc
      obtain ⟨a, ha⟩ : ∃ a, act a = false := by
        by_contra hne
        push Not at hne
        have hu : (Finset.univ.filter fun x => act x = true) = Finset.univ := by
          ext x; simp [hne x]
        have : letters act = Fintype.card X := by unfold letters; rw [hu]; rfl
        omega
      have hab : a ≠ σ a := fun h => hσ1 a h.symm
      have hb : act (σ a) = false := by rw [I.symm]; exact ha
      obtain ⟨xs', I'⟩ := returnInv_step hσ2 hσ1 hret I ha
      exact ih _ _ _ I' (by rw [letters_step ha hb hab]; omega)

/-- **F — THE RETURN'S ARRANGEMENT.** Under `ReturnKeepsApart`, on a nonempty finite carrier connected by
the turn and an involutive crossing back with no fixed point: there is a list of based flags of the
passage, every point on the orbit of exactly one, whose based loops, concatenated, cancel; and twice the
passage's closed orbits and twice the turn's are the carrier's size plus four. -/
theorem the_return_arrangement [Nonempty X] (hret : ReturnKeepsApart ρ σ)
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y) :
    (∃ xs : List (List X × X),
      (xs.Pairwise fun e f => ¬ SameCycle (ρ * σ) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (ρ * σ) e.2 z) ∧
      Cancels (σ : X → X) (xs.flatMap fun e =>
        e.1 ++ walk (ρ * σ) (fun _ => true) e.2 (minimalPeriod (ρ * σ) e.2) ++ back (σ : X → X) e.1) []) ∧
    2 * cyc (ρ * σ) + 2 * cyc ρ = Fintype.card X + 4 := by
  obtain ⟨P, act, xs, I⟩ := returnInv_start hσ2 hσ1 hconn
  have hle : letters act ≤ Fintype.card X := by
    unfold letters; exact (Finset.card_filter_le _ _).trans (by simp)
  have hcount := I.count
  have heven := RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.card_eq_mul_parts
    (RET.Convergence.TheExchangesThatConnectMustReturn.sameCycle_equivalence σ) 2
    (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.part_of_two σ hσ2 hσ1)
  obtain ⟨xs', I'⟩ :=
    return_phase hσ2 hσ1 hret ((Fintype.card X - letters act) / 2) P act xs I (by omega)
  have hc := I'.count
  rw [letters_all] at hc
  exact ⟨⟨xs', I'.apart, I'.cover, I'.null⟩, hc⟩

end returnPhase

/-! ## §3 — at an interior vertex -/

section star

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (StarFlag Interior rho sigma passS sigma_sigma sigma_ne connected star_nonempty the_star_count
   inv_rho_sigma)
open RET.Convergence.TheStarsLoopsReturnIntoTheAmbient (faceWord)
open RET.Convergence.TheStarsLiftedHolonomiesCloseOnce

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-- **The vertex's return keeps closures apart**: with the inverse turn and the crossing back, every step
of the return phase keeps closures apart. -/
def TheReturnKeepsApart (hI : Interior G v) : Prop :=
  ReturnKeepsApart (rho (G := G) v)⁻¹ (sigma hI)

theorem the_return_arrangement_at (hI : Interior G v) (hret : TheReturnKeepsApart hI) :
    (∃ xs : List (List (StarFlag G v) × StarFlag G v),
      (xs.Pairwise fun e f => ¬ SameCycle (passS hI) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (passS hI) e.2 z) ∧
      Cancels (sigma hI : StarFlag G v → StarFlag G v) (xs.flatMap fun e =>
        e.1 ++ walk (passS hI) (fun _ => true) e.2 (minimalPeriod (passS hI) e.2) ++
          back (sigma hI : StarFlag G v → StarFlag G v) e.1) []) ∧
    2 * cyc (passS hI) + 2 * cyc (rho (G := G) v) = Fintype.card (StarFlag G v) + 4 := by
  haveI := star_nonempty (G := G) (v := v)
  have h := the_return_arrangement (ρ := (rho (G := G) v)⁻¹) (σ := sigma hI)
    (sigma_sigma hI) (sigma_ne hI) hret (connected hI)
  rw [inv_rho_sigma, cyc_inv'] at h
  exact h

/-- **F — THE RETURN COUNTS TWO.** At an interior vertex whose return keeps closures apart, the corners
less the crossings back plus the passages are two. -/
theorem the_return_counts_two (hI : Interior G v) (hret : TheReturnKeepsApart hI) :
    (cyc (rho (G := G) v) : ℤ) - cyc (sigma hI) + cyc (passS hI) = 2 := by
  obtain ⟨-, h2, -⟩ := the_star_count hI
  have h := (the_return_arrangement_at hI hret).2
  omega

/-- **F — THE STAR'S ARRANGEMENT, FROM THE RETURN.** Each edge cycle once, based; their loops,
concatenated, cancel. -/
theorem the_star_arrangement_of_the_return (hI : Interior G v) (hret : TheReturnKeepsApart hI) :
    ∃ xs : List (List (StarFlag G v) × StarFlag G v),
      (xs.Pairwise fun e f => ¬ SameCycle (passS hI) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (passS hI) e.2 z) ∧
      Cancels (sigma hI : StarFlag G v → StarFlag G v)
        (xs.flatMap fun e => e.1 ++ faceWord hI e.2 ++ back (sigma hI : StarFlag G v → StarFlag G v) e.1)
        [] := by
  obtain ⟨⟨xs, h1, h2, h3⟩, -⟩ := the_return_arrangement_at hI hret
  refine ⟨xs, h1, h2, ?_⟩
  have heq : (xs.flatMap fun e => e.1 ++ walk (passS hI) (fun _ => true) e.2
        (minimalPeriod (passS hI) e.2) ++ back (sigma hI : StarFlag G v → StarFlag G v) e.1) =
      xs.flatMap fun e => e.1 ++ faceWord hI e.2 ++ back (sigma hI : StarFlag G v → StarFlag G v) e.1 :=
    flatMap_congr_mem xs _ _ (fun e _ => by rw [walk_all, visit_eq_range]; rfl)
  rwa [heq] at h3

/-- **F — THE STAR CLOSES ONCE, FROM THE RETURN.** At an interior vertex whose return keeps closures
apart, the arranged edges — read in reverse, each with its start's lift carried back along its basing
path and its passage period as valence — close once. -/
theorem the_star_closes_once_of_the_return (hI : Interior G v) (hret : TheReturnKeepsApart hI) :
    ∃ xs : List (List (StarFlag G v) × StarFlag G v),
      (xs.Pairwise fun e f => ¬ SameCycle (passS hI) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (passS hI) e.2 z) ∧
      RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.ClosesOnce (xs.reverse.map (edgeOf hI)) := by
  obtain ⟨xs, hap, hcov, hnull⟩ := the_star_arrangement_of_the_return hI hret
  refine ⟨xs, hap, hcov, ?_⟩
  have hap' : (xs.map Prod.snd).Pairwise fun a b => ¬ SameCycle (passS hI) a b :=
    List.Pairwise.map _ (fun _ _ h => h) hap
  have hcov' : ∀ z, ∃ y ∈ xs.map Prod.snd, SameCycle (passS hI) y z := by
    intro z; obtain ⟨e, he, h⟩ := hcov z; exact ⟨e.2, List.mem_map_of_mem he, h⟩
  obtain ⟨hE, hD⟩ := one_per_orbit (passS hI) _ hap' hcov'
  rw [List.length_map] at hE
  rw [List.map_map] at hD
  obtain ⟨-, h2, -⟩ := the_star_count hI
  have hEF := RET.Convergence.EachExchangeMovesTheClosuresByOne.the_passages_and_crossings_back_are_even hI
  have hN := normVal_of_cancels hI hnull
  have hw : xs.flatMap (fun e => e.1 ++ faceWord hI e.2 ++
      back (sigma hI : StarFlag G v → StarFlag G v) e.1) = xs.flatMap (loop hI) := rfl
  rw [hw] at hN
  unfold normVal at hN
  rw [wordVal_flatMap, wordVal_nil, mul_one, List.length_nil, Nat.zero_div, pow_zero] at hN
  rw [List.map_congr_left (fun e _ => wordVal_loop hI e), prod_central, List.map_reverse,
    List.sum_reverse] at hN
  have hlen := flatMap_loop_length hI xs
  have hsum := sum_succ_map xs (fun e => e.1.length)
  rw [hlen, hsum] at hN
  have hD' : (xs.map fun e => minimalPeriod (passS hI) e.2).sum = 2 * cyc (sigma hI) := by
    rw [← h2]; exact hD
  rw [hD', hE] at hN
  set B := (xs.map fun e => e.1.length).sum
  set Pr := (xs.reverse.map (liftOf hI)).prod
  have hpow : (2 * B + 2 * cyc (sigma hI)) / 2 = B + cyc (sigma hI) := by omega
  rw [hpow, ← mul_assoc, ← pow_add] at hN
  obtain ⟨k, hk⟩ := hEF
  have hexp : B + cyc (sigma hI) + (B + cyc (passS hI)) = 2 * (B + k) := by omega
  rw [hexp, m1_pow_two_mul, one_mul] at hN
  unfold RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.ClosesOnce
  have hmap : (xs.reverse.map (edgeOf hI)).map
      RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.Edge.lift =
      (xs.reverse.map (liftOf hI)).map Subtype.val := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left (fun e _ => edgeOf_lift hI e)
  rw [hmap, composite_eq_prod, show (xs.reverse.map (liftOf hI)).prod = Pr from rfl, hN]
  rfl

/-- **F — THE LONE SINGULAR EDGE, FROM THE RETURN.** At an interior vertex whose return keeps closures
apart, if every edge cycle but one has passage period `4` modulo `8`, so has that one. -/
theorem the_lone_singular_edge_of_the_return (hI : Interior G v) (hret : TheReturnKeepsApart hI)
    (x₀ : StarFlag G v)
    (hothers : ∀ y, ¬ SameCycle (passS hI) x₀ y → minimalPeriod (passS hI) y % 8 = 4) :
    minimalPeriod (passS hI) x₀ % 8 = 4 := by
  obtain ⟨xs, hap, hcov, hcl⟩ := the_star_closes_once_of_the_return hI hret
  obtain ⟨e₀, he₀, h0⟩ := hcov x₀
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_reverse.mpr he₀)
  have hpw : xs.reverse.Pairwise (fun e f => ¬ SameCycle (passS hI) e.2 f.2) := by
    rw [List.pairwise_reverse]; exact hap.imp (fun h h' => h h'.symm)
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨-, ⟨hpost, -⟩, hpre⟩ := hpw
  rw [hsplit, List.map_append, List.map_cons] at hcl
  have hv := RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.the_lone_edge_valence _ _ _ hcl
    (fun f hf => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact hothers e.2 (fun h => hpre e he e₀ List.mem_cons_self (h0.trans h).symm))
    (fun f hf => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact hothers e.2 (fun h => hpost e he (h0.trans h)))
  have hper : minimalPeriod (passS hI) e₀.2 = minimalPeriod (passS hI) x₀ := by
    obtain ⟨i, -, rfl⟩ := (sameCycle_iff_iterate (passS hI) e₀.2 x₀).mp h0
    exact (minimalPeriod_apply_iterate (mem_periodicPts_perm _ _) i).symm
  rw [← hper]; exact hv

end star

/-! ## §4 — the clause and the count -/

section count

variable {X : Type*} [Fintype X] [DecidableEq X] {ρ σ : Perm X}

/-- **F — at a splitting state with `2·(passage) + 2·(turn) = carrier + 4`, every remaining step keeps
closures apart.** -/
theorem the_count_meets_the_clause (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x)
    (hχ : 2 * cyc (ρ * σ) + 2 * cyc ρ = Fintype.card X + 4) : ReturnKeepsApart ρ σ := by
  intro P act xs I a ha
  have hab : a ≠ σ a := fun h => hσ1 a h.symm
  exact a_split_keeps_closures_apart hab (forced_same hσ2 hσ1 hχ I ha)

end count

/-! ## §5 — capstone -/

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (Interior rho sigma passS)

/-- **F (capstone) — the return leg carries every closure.**

(i) An exchange inside one closed orbit keeps closures apart; across two it joins them; so an exchange
that keeps closures apart has its points on one orbit and adds one closed orbit.
(ii) At an interior vertex whose return keeps closures apart, the corners less the crossings back plus
the passages are two, and the arranged edges' lifted holonomies close once. -/
theorem the_return_leg_carries_every_closure :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (P : Perm X) (a b : X), a ≠ b →
      KeepsApart P (P * swap a b) → SameCycle P a b ∧ cyc (P * swap a b) = cyc P + 1) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : MeshGluing N) (w : N × Sub) (hI : Interior G w),
      TheReturnKeepsApart hI →
      (cyc (rho (G := G) w) : ℤ) - cyc (sigma hI) + cyc (passS hI) = 2) :=
  ⟨fun _ _ _ _ _ _ hab h => ⟨kept_apart_forces_one_orbit hab h, kept_apart_adds_one hab h⟩,
   fun _ _ _ _ _ hI h => the_return_counts_two hI h⟩

/-! ## Axiom footprint -/

#print axioms a_split_keeps_closures_apart
#print axioms a_merge_joins_two_closures
#print axioms kept_apart_forces_one_orbit
#print axioms kept_apart_adds_one
#print axioms returnInv_start
#print axioms returnInv_step
#print axioms return_phase
#print axioms the_return_arrangement
#print axioms the_return_counts_two
#print axioms the_star_arrangement_of_the_return
#print axioms the_star_closes_once_of_the_return
#print axioms the_lone_singular_edge_of_the_return
#print axioms the_count_meets_the_clause
#print axioms the_return_leg_carries_every_closure

end RET.Convergence.TheReturnLegCarriesEveryClosure
