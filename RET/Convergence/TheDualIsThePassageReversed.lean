/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDualIsThePassageReversed — a passage of `n` advances runs from the arrow's source end to its sink
  end; reversing its direction alone forces `k ↦ n − k`, which exchanges the ends and fixes exactly the
  middle site; a body's count record is a reading on the four-advance passage, and the dual is that
  reading reversed; on the corners it comes with the leg switch; and on the doubling's cells the same
  reversal is the complement of every half

## §1 — the passage and its reversal

A passage of `n` advances has the sites `0, …, n` (`Fin (n + 1)`), with the source end at `0` and the
sink end at `n` (`siteOf`). With one advance the sites are the arrow's two ends, and their values are
the ends' degrees, `card Source = 0` and `card Sink = 1` (`the_arrow_is_the_one_advance_passage`).

  > **`the_reversal_is_forced`** — a map of the sites that reverses every precedence is
  > `Fin.rev : k ↦ n − k`.

So reversing the direction alone fixes the map, and the map exchanges the ends
(`reversal_exchanges_the_ends`), as the leg swap exchanges end and direction at once
(`TheLegsForceTheDoubling.legSwap_site`, re-exported). It is an involution (`reversal_involutive`). It
fixes a site exactly when the site is the middle, `2k = n` (`reversal_fixes_iff`): with one advance
nothing is fixed, with two the one interior site is (`the_two_legs_meet_at_the_middle`).

## §2 — readings on a passage

A reading assigns a count to each site; reversing the passage reverses it (`reverseReading`). It is an
involution, and a reading is fixed exactly when it is a palindrome (`reading_fixed_iff`); the middle
count is always kept (`the_middle_count_is_kept`).

## §3 — the dual is the reversal

A body's count record `⟨V, E, F⟩` is the reading `1, V, E, F, 1` on the four-advance passage
(`bodyReading`), each end counted once; the reading determines the record (`bodyReading_injective`).

  > **`the_dual_is_the_reversal`** — `bodyReading (dual p) = reverseReading (bodyReading p)`.

So the dual keeps the middle count, the edges (`the_dual_keeps_the_edges`); a body is self-dual exactly
when its reading is a palindrome (`selfDual_iff_palindrome`); and among the five Platonic records the
tetrahedron's reading is the only palindrome (`the_only_palindromic_solid_is_the_tetrahedron`). On the
closure cycle, the dual reverses each corner's reading and switches its leg
(`the_corner_dual_is_reversal_and_leg_switch`).

## §4 — on the doubling's cells, the reversal is the complement of every half

At depth `d` a position lies in one of `2^d` cells. Complementing every half carries the cell `c` to
`2^d − 1 − c` (`complement_reverses_the_cells`), which is `Fin.rev` on the cells
(`complement_is_the_reversal_of_cells`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheCornersAreTheLegPresentations
import RET.Convergence.TheLineAddsByTheCarry
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheDualIsThePassageReversed

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (End Dir Leg)
open RET.Convergence.TheLegsForceTheDoubling (otherEnd otherDir legSwap)
open RET.Convergence.JitterbugHalfSystolePassage
  (PolyCount dual SelfDual Platonic Corner dualOp count_dualOp unique_selfDual)

/-! ## §1 — the passage and its reversal -/

/-- The site of an end of the arrow on a passage of `n` advances. -/
def siteOf (n : ℕ) : End → Fin (n + 1)
  | .source => 0
  | .sink => Fin.last n

/-- **F — with one advance the sites are the arrow's two ends, valued at their degrees.** -/
theorem the_arrow_is_the_one_advance_passage :
    ((siteOf 1 .source : Fin 2) : ℕ) = Fintype.card RET.Philosophy.PriorityFromInitiality.Source.{0} ∧
    ((siteOf 1 .sink : Fin 2) : ℕ) = Fintype.card RET.Philosophy.PriorityFromInitiality.Sink.{0} := by
  rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.source_degree,
    RET.Philosophy.MinimalityIsTheArrowsTwoEnds.sink_degree]
  exact ⟨rfl, rfl⟩

/-- **F — THE REVERSAL IS FORCED.** A map of the sites that reverses every precedence is `Fin.rev`. -/
theorem the_reversal_is_forced {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (hf : ∀ k l : Fin (n + 1), k < l → f l < f k) : f = Fin.rev := by
  let F : ℕ → ℕ := fun i => if h : i < n + 1 then (f ⟨i, h⟩ : ℕ) else 0
  have hF : ∀ i (h : i < n + 1), F i = (f ⟨i, h⟩ : ℕ) := fun i h => dif_pos h
  have step : ∀ j i, i + j ≤ n → F (i + j) + j ≤ F i := by
    intro j
    induction j with
    | zero => intro i _; simp
    | succ j ih =>
      intro i hij
      have h1 := ih i (by omega)
      have h2 : F (i + (j + 1)) < F (i + j) := by
        rw [hF (i + (j + 1)) (by omega), hF (i + j) (by omega)]
        exact hf ⟨i + j, by omega⟩ ⟨i + (j + 1), by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      omega
  funext k
  apply Fin.ext
  have hk := k.isLt
  have a := step k 0 (by omega)
  have b := step (n - k) k (by omega)
  rw [zero_add] at a
  rw [show (k : ℕ) + (n - k) = n by omega] at b
  have h0 : F 0 ≤ n := by rw [hF 0 (by omega)]; have := (f ⟨0, by omega⟩).isLt; omega
  have hkk : F k = (f k : ℕ) := hF k hk
  rw [Fin.val_rev]
  omega

/-- **F — the reversal reverses every precedence.** -/
theorem reversal_reverses (n : ℕ) (k l : Fin (n + 1)) (h : k < l) : Fin.rev l < Fin.rev k :=
  Fin.rev_lt_rev.mpr h

/-- **F — it exchanges the arrow's two ends.** -/
theorem reversal_exchanges_the_ends (n : ℕ) (e : End) :
    Fin.rev (siteOf n e) = siteOf n (otherEnd e) := by
  cases e
  · exact Fin.rev_zero n
  · exact Fin.rev_last n

/-- **F (re-exported) — the leg swap exchanges end and direction at once.** -/
theorem the_leg_swap_exchanges_end_and_direction (l : Leg) :
    (legSwap l).site = (otherEnd l.site.1, otherDir l.site.2) :=
  RET.Convergence.TheLegsForceTheDoubling.legSwap_site l

/-- **F — the reversal is an involution.** -/
theorem reversal_involutive (n : ℕ) (k : Fin (n + 1)) : Fin.rev (Fin.rev k) = k := Fin.rev_rev k

/-- **F — it fixes a site exactly at the middle.** -/
theorem reversal_fixes_iff (n : ℕ) (k : Fin (n + 1)) : Fin.rev k = k ↔ 2 * (k : ℕ) = n := by
  rw [Fin.ext_iff, Fin.val_rev]
  have := k.isLt
  omega

/-- **F — with one advance nothing is fixed; with two the interior site is.** -/
theorem the_two_legs_meet_at_the_middle :
    (∀ k : Fin 2, Fin.rev k ≠ k) ∧ Fin.rev (1 : Fin 3) = 1 := by
  refine ⟨fun k h => ?_, rfl⟩
  have := (reversal_fixes_iff 1 k).mp h
  omega

/-! ## §2 — readings on a passage -/

/-- The reading of the reversed passage. -/
def reverseReading {n : ℕ} (c : Fin (n + 1) → ℕ) : Fin (n + 1) → ℕ := c ∘ Fin.rev

theorem reverseReading_involutive {n : ℕ} (c : Fin (n + 1) → ℕ) :
    reverseReading (reverseReading c) = c := by
  funext k; simp [reverseReading]

/-- **F — a reading is fixed by the reversal exactly when it is a palindrome.** -/
theorem reading_fixed_iff {n : ℕ} (c : Fin (n + 1) → ℕ) :
    reverseReading c = c ↔ ∀ k, c (Fin.rev k) = c k := by
  constructor
  · intro h k; exact congrFun h k
  · intro h; funext k; exact h k

/-- **F — the middle count is always kept.** -/
theorem the_middle_count_is_kept {n : ℕ} (c : Fin (n + 1) → ℕ) (k : Fin (n + 1))
    (hk : 2 * (k : ℕ) = n) : reverseReading c k = c k := by
  show c (Fin.rev k) = c k
  rw [(reversal_fixes_iff n k).mpr hk]

/-! ## §3 — the dual is the reversal -/

/-- A body's **reading** on the four-advance passage: each end once, and its vertices, edges and faces
between. -/
def bodyReading (p : PolyCount) : Fin 5 → ℕ := ![1, p.V, p.E, p.F, 1]

/-- **F — the reading determines the record.** -/
theorem bodyReading_injective : Function.Injective bodyReading := by
  intro p q h
  have hV := congrFun h 1
  have hE := congrFun h 2
  have hF := congrFun h 3
  simp [bodyReading] at hV hE hF
  cases p; cases q; simp_all

/-- **F — THE DUAL IS THE REVERSAL.** -/
theorem the_dual_is_the_reversal (p : PolyCount) :
    bodyReading (dual p) = reverseReading (bodyReading p) := by
  funext k
  fin_cases k <;> rfl

/-- **F — so the dual keeps the edges, the middle count.** -/
theorem the_dual_keeps_the_edges (p : PolyCount) : (dual p).E = p.E := by
  have h := congrFun (the_dual_is_the_reversal p) 2
  rw [the_middle_count_is_kept (bodyReading p) 2 rfl] at h
  exact h

/-- **F — a body is self-dual exactly when its reading is a palindrome.** -/
theorem selfDual_iff_palindrome (p : PolyCount) :
    SelfDual p ↔ reverseReading (bodyReading p) = bodyReading p := by
  rw [← the_dual_is_the_reversal]
  exact ⟨fun h => by unfold SelfDual at h; rw [h],
    fun h => bodyReading_injective h⟩

/-- **F — among the Platonic records the tetrahedron's reading is the only palindrome.** -/
theorem the_only_palindromic_solid_is_the_tetrahedron (q : Platonic) :
    reverseReading (bodyReading q.count) = bodyReading q.count ↔ q = Platonic.tetra := by
  rw [← selfDual_iff_palindrome]
  exact unique_selfDual q

/-- **F — on the closure cycle, the dual reverses each corner's reading and switches its leg.** -/
theorem the_corner_dual_is_reversal_and_leg_switch (c : Corner) :
    bodyReading (dualOp c).count = reverseReading (bodyReading c.count) ∧
    RET.Convergence.TheCornersAreTheLegPresentations.cornerLeg (dualOp c) =
      legSwap (RET.Convergence.TheCornersAreTheLegPresentations.cornerLeg c) := by
  refine ⟨?_, RET.Convergence.TheCornersAreTheLegPresentations.cornerLeg_dualOp c⟩
  rw [count_dualOp, the_dual_is_the_reversal]

/-! ## §4 — on the doubling's cells, the reversal is the complement of every half -/

open RET.Convergence.TheCarryAndTheGluingAreForced (Bits cellIndex cellIndex_lt)

/-- **F — complementing every half carries the cell `c` to `2^d − 1 − c`.** -/
theorem complement_reverses_the_cells (a : Bits) (d : ℕ) :
    cellIndex (fun i => !a i) d = 2 ^ d - 1 - cellIndex a d := by
  have h := RET.Convergence.TheLineAddsByTheCarry.cellIndex_not a d
  have h' : cellIndex (fun i => !a i) d + cellIndex a d + 1 = 2 ^ d := by exact_mod_cast h
  omega

/-- **F — which is the reversal of the cells.** -/
theorem complement_is_the_reversal_of_cells (a : Bits) (d : ℕ) :
    (⟨cellIndex (fun i => !a i) d, cellIndex_lt _ d⟩ : Fin (2 ^ d)) =
      Fin.rev ⟨cellIndex a d, cellIndex_lt a d⟩ := by
  apply Fin.ext
  show cellIndex (fun i => !a i) d = _
  rw [Fin.val_rev, complement_reverses_the_cells]
  have := cellIndex_lt a d
  show 2 ^ d - 1 - cellIndex a d = 2 ^ d - (cellIndex a d + 1)
  omega

/-! ## §5 — capstone -/

/-- **F (capstone) — the dual is the passage reversed.**

(i) With one advance the passage's sites are the arrow's ends at their degrees. On any passage, a map
reversing every precedence is `k ↦ n − k`; it exchanges the ends, is an involution, and fixes exactly
the middle site.
(ii) Reversing a reading is an involution; a reading is fixed exactly when it is a palindrome, and the
middle count is kept.
(iii) A body's record is a reading on the four-advance passage, and the dual is its reversal: the edges
are kept, self-dual is palindromic, the tetrahedron is the only palindromic Platonic record, and on the
corners the reversal comes with the leg switch.
(iv) On the doubling's cells, complementing every half is the reversal. -/
theorem the_dual_is_the_passage_reversed :
    (((siteOf 1 .source : Fin 2) : ℕ) = Fintype.card RET.Philosophy.PriorityFromInitiality.Source.{0} ∧
      ((siteOf 1 .sink : Fin 2) : ℕ) = Fintype.card RET.Philosophy.PriorityFromInitiality.Sink.{0}) ∧
    (∀ (n : ℕ) (f : Fin (n + 1) → Fin (n + 1)),
      (∀ k l : Fin (n + 1), k < l → f l < f k) → f = Fin.rev) ∧
    (∀ (n : ℕ) (e : End), Fin.rev (siteOf n e) = siteOf n (otherEnd e)) ∧
    (∀ (n : ℕ) (k : Fin (n + 1)), Fin.rev k = k ↔ 2 * (k : ℕ) = n) ∧
    (∀ p : PolyCount, bodyReading (dual p) = reverseReading (bodyReading p)) ∧
    (∀ p : PolyCount, SelfDual p ↔ reverseReading (bodyReading p) = bodyReading p) ∧
    (∀ q : Platonic, reverseReading (bodyReading q.count) = bodyReading q.count ↔
      q = Platonic.tetra) ∧
    (∀ c : Corner, bodyReading (dualOp c).count = reverseReading (bodyReading c.count) ∧
      RET.Convergence.TheCornersAreTheLegPresentations.cornerLeg (dualOp c) =
        legSwap (RET.Convergence.TheCornersAreTheLegPresentations.cornerLeg c)) ∧
    (∀ (a : Bits) (d : ℕ), cellIndex (fun i => !a i) d = 2 ^ d - 1 - cellIndex a d) :=
  ⟨the_arrow_is_the_one_advance_passage, fun _ f hf => the_reversal_is_forced f hf,
   reversal_exchanges_the_ends, reversal_fixes_iff, the_dual_is_the_reversal,
   selfDual_iff_palindrome, the_only_palindromic_solid_is_the_tetrahedron,
   the_corner_dual_is_reversal_and_leg_switch, complement_reverses_the_cells⟩

/-! ## Axiom footprint -/

#print axioms the_arrow_is_the_one_advance_passage
#print axioms the_reversal_is_forced
#print axioms reversal_exchanges_the_ends
#print axioms reversal_fixes_iff
#print axioms the_dual_is_the_reversal
#print axioms the_dual_keeps_the_edges
#print axioms selfDual_iff_palindrome
#print axioms the_only_palindromic_solid_is_the_tetrahedron
#print axioms the_corner_dual_is_reversal_and_leg_switch
#print axioms complement_reverses_the_cells
#print axioms the_dual_is_the_passage_reversed

end RET.Convergence.TheDualIsThePassageReversed
