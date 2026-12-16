/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStarsExchangesArrangeItsEdgeCycles — at an interior vertex that closes once, the edge cycles
  arrange themselves: built from the turn by exchanges across the faces, the passage is reached by
  merges that keep every orbit's word cancelling and then by splits that the count forces, and the
  splits leave one based loop per edge cycle whose concatenation cancels, each crossing against its own
  crossing back

## §1 — walks

A **visit** from a point lists the point and its next `n − 1` images (`visit`); a **walk** keeps the
visited points that are letters (`walk`). Visits and walks concatenate (`visit_add`, `walk_add`), and two
visits that pass through the same points are the same (`visit_congr`).

## §2 — the exchange on one orbit

Let `b = p^[m] a` with `0 < m < L`, `L` the period of `a` under `p`, and `q = p * swap a b`. Then `q`
sends `a` to what followed `b` and `b` to what followed `a`, and agrees with `p` elsewhere
(`q_apply_a`, `q_apply_b`, `q_apply_off`). Along the orbit:

  > **`orbit_from_a`** — `q^[j+1] a = p^[m+1+j] a` for `j < L − m`;
  > **`orbit_from_b`** — `q^[j+1] b = p^[1+j] a` for `j < m`;

so the periods are `L − m` and `m` (`period_a`, `period_b`).

## §3 — the split decomposition

With `a` and `b` not letters before the exchange and both letters after it:

  > **`walk_before`** — the walk round the orbit from `a` is `U ++ V`;
  > **`walk_after_a`** — the walk round the new orbit from `a` is `a :: V`;
  > **`walk_after_b`** — the walk round the new orbit from `b` is `b :: U`;

where `U` is the walk from `p a` for `m − 1` steps and `V` the walk from `p^[m+1] a` for `L − m − 1`
steps. With the old letters, the new orbits' walks are `V` and `U` (`walk_q_a`, `walk_q_b`); with the new
letters, the orbit through both reads `a :: (U ++ b :: V)` (`walk_merged`). A point off the orbit of `a`
has the same orbit and the same walk under `q` as under `p` (`iterate_off`, `walk_off`). The exchange
undone is the exchange again (`exchange_twice`).

## §4 — the cancellation

A crossing followed by its own crossing back is removed (`CancelStep`); two words **cancel to each other**
when such removals, taken either way, carry one to the other (`Cancels`). Cancelling inside a word cancels
the word (`cancels_append`). With the crossing back an involution, a word read back twice is itself
(`back_back`), and a path followed by its return cancels (`path_then_back`, `back_then_path`). A based
closed word may be rebased along itself (`rebase`, `rot_rebase`), a basing path distributes over a product
of closed words (`based_product`), and a closed word that cancels cancels however it is based
(`based_null`).

## §5 — the split and the merge, as words

With `σ a = p^[m] a`, the crossing back an involution, and neither point yet a letter:

  > **`split_identity`** — the walk round the orbit from `a` cancels to the walk round `σ a`'s new orbit,
  > started one crossing later, followed by the walk round `a`'s new orbit;
  > **`merge_identity`** — if the walks round the two orbits under `q` cancel, the walk round the merged
  > orbit under `p`, with both points letters, cancels.

## §6 — orbits on a finite carrier

Every point returns (`mem_periodicPts_perm`); the points of an orbit are its iterates before the period
(`sameCycle_iff_iterate`); an orbit's walk that cancels from one point cancels from every point
(`closed_null`); a permutation and its reverse have the same number of orbits (`cyc_inv'`).

## §7 — the merge

For `a`, `b` on two orbits of `P`, after `P * swap a b` the point `a` reaches `b` in `b`'s old period, the
merged orbit is longer than that (`merge_reaches`, `merge_period_gt`), and exchanging again gives `P`
back (`merge_back`). The merged orbit holds both old ones (`merged_contains_a`, `merged_contains_b`), so
**a merge keeps cycle-mates together** (`merge_keeps`) and lowers the orbits by one (`merge_count`).

## §8 — phase one

Letters are taken in pairs, a point with its crossing back; the permutation turns after crossing each
letter's face (`MergeInv.spec`). Starting from the turn with no letters (`mergeInv_start`), a non-letter off
its crossing back's orbit is taken with it (`mergeInv_step`): the orbits drop by one, every orbit's walk
still cancels (by `merge_identity`), letters stay on their crossing back's orbit and corners on one
orbit. While two orbits remain such a pair exists, because the turn and the crossing back connect the
carrier (`exists_merging_pair`). So merging reaches a single orbit (`phase_one`).

## §9 — the split, on orbits

The two new orbits lie in the old one and cover it (`split_a_within`, `split_b_within`, `split_cover`),
they are apart (`split_apart`), and every other orbit is kept (`sameCycle_off`, `period_off`). A closed walk
whose first point is a letter, started one point later, is the walk from the next point (`rot_closed`).

## §10 — phase two

From any state, the remaining pairs leave at most one more orbit each (`final_bound`). With
`2·(passage) + 2·(turn) = carrier + 4`, a remaining pair on two orbits would leave too few, so **every
remaining pair splits** (`forced_same`), raising the orbits by exactly one (`forced_count`). Phase two
starts where phase one ends, with one orbit and one based flag (`splitInv_start`).

## §11 — the word step

Splitting the orbit holding a listed flag: its loop is rebased to the split point, `split_identity` is
applied, the second part is started one point later, and the basing path is distributed over the two
(`words_step`). The listed flags stay one per orbit and their concatenated loops still cancel.

## §12 — the arrangement

Every remaining pair keeps the state (`splitInv_step`), so the passage `ρ * σ` is reached with every
point a letter (`phase_two`), and

  > **`the_arrangement`** — there is a list of based flags of the passage, every point on the orbit of
  > exactly one, whose based loops, concatenated, cancel.

## §13 — at an interior vertex that closes once

With the inverse turn and the crossing back, whose product is the passage (`inv_rho_sigma`), the count is
`closes_once_counts_two` with `N = 3C = 2F`, and with every point a letter a walk is the edge word
(`walk_all`, `visit_eq_range`):

  > **`the_star_arrangement`** — at an interior vertex that closes once, there is a list of based flags,
  > each edge cycle exactly once, whose loops — the basing path, the edge cycle's `faceWord` once round,
  > the return — concatenated, cancel.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheExchangesThatConnectMustReturn
import RET.Convergence.TheStarsClosingOnceCountsTwo
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles

open Function Equiv Equiv.Perm

/-! ## §1 — walks -/

section walks

variable {X : Type*}

/-- The **visit** from a point: the point and its next `n − 1` images. -/
def visit (f : X → X) (x : X) : ℕ → List X
  | 0 => []
  | n + 1 => x :: visit f (f x) n

/-- The **walk** from a point: the visited points that are letters. -/
def walk (f : X → X) (act : X → Bool) (x : X) (n : ℕ) : List X := (visit f x n).filter act

@[simp] theorem visit_zero (f : X → X) (x : X) : visit f x 0 = [] := rfl

@[simp] theorem visit_succ (f : X → X) (x : X) (n : ℕ) : visit f x (n + 1) = x :: visit f (f x) n :=
  rfl

/-- **F — visits concatenate.** -/
theorem visit_add (f : X → X) (x : X) (n k : ℕ) :
    visit f x (n + k) = visit f x n ++ visit f (f^[n] x) k := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_right_comm, visit_succ, ih, visit_succ, iterate_succ_apply]
      rfl

/-- **F — so do walks.** -/
theorem walk_add (f : X → X) (act : X → Bool) (x : X) (n k : ℕ) :
    walk f act x (n + k) = walk f act x n ++ walk f act (f^[n] x) k := by
  unfold walk; rw [visit_add, List.filter_append]

/-- **F — the visited points are the first `n` iterates.** -/
theorem mem_visit (f : X → X) (x y : X) (n : ℕ) : y ∈ visit f x n ↔ ∃ i < n, f^[i] x = y := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [visit_succ, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨0, Nat.succ_pos n, rfl⟩
        · exact ⟨i + 1, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ i => exact Or.inr ⟨i, by omega, rfl⟩

/-- **F — two visits passing through the same points are the same.** -/
theorem visit_congr (f g : X → X) (x y : X) (n : ℕ) (h : ∀ i < n, f^[i] x = g^[i] y) :
    visit f x n = visit g y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
      rw [visit_succ, visit_succ, ih (f x) (g y) (fun i hi => h (i + 1) (by omega))]
      congr 1
      exact h 0 (Nat.succ_pos n)

/-- **F — a walk read with two letter sets agreeing on the visited points is the same.** -/
theorem walk_congr_act (f : X → X) (act act' : X → Bool) (x : X) (n : ℕ)
    (h : ∀ i < n, act' (f^[i] x) = act (f^[i] x)) : walk f act' x n = walk f act x n := by
  unfold walk
  apply List.filter_congr
  intro y hy
  obtain ⟨i, hi, rfl⟩ := (mem_visit f x y n).mp hy
  exact h i hi

/-- A point returning at `n` and at no earlier positive step has period `n`. -/
theorem period_eq {f : X → X} {x : X} {n : ℕ} (hn : 0 < n) (hx : f^[n] x = x)
    (hne : ∀ j, 0 < j → j < n → f^[j] x ≠ x) : minimalPeriod f x = n := by
  have hp : IsPeriodicPt f n x := hx
  have hle := hp.minimalPeriod_le hn
  have hpos := minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts hn hp)
  by_contra hne'
  exact hne _ hpos (by omega) iterate_minimalPeriod

end walks

/-! ## §2 — the exchange on one orbit -/

section exchange

variable {X : Type*} [DecidableEq X] (p : Perm X) (a : X) (m : ℕ)

/-- The **exchange** of `a` with the point `m` steps after it. -/
def q : Perm X := p * swap a ((p : X → X)^[m] a)

variable {p a m}

/-- **F — distinct steps before the period are distinct points.** -/
theorem iterate_inj {i j : ℕ} (hi : i < minimalPeriod p a) (hj : j < minimalPeriod p a)
    (h : (p : X → X)^[i] a = (p : X → X)^[j] a) : i = j :=
  iterate_injOn_Iio_minimalPeriod hi hj h

/-- **F — a step strictly inside the period is not `a`.** -/
theorem iterate_ne_self {i : ℕ} (h0 : 0 < i) (hi : i < minimalPeriod p a) :
    (p : X → X)^[i] a ≠ a := by
  intro h
  have := iterate_inj (j := 0) hi (by omega) (by simpa using h)
  omega

/-- **F — a step before the period other than the `m`-th is not the exchanged point.** -/
theorem iterate_ne_b {i : ℕ} (hi : i < minimalPeriod p a) (hm : m < minimalPeriod p a) (him : i ≠ m) :
    (p : X → X)^[i] a ≠ (p : X → X)^[m] a := fun h => him (iterate_inj hi hm h)

theorem q_apply (x : X) : q p a m x = p (swap a ((p : X → X)^[m] a) x) := rfl

/-- **F — the exchange sends `a` to what followed the other point.** -/
theorem q_apply_a : q p a m a = (p : X → X)^[m + 1] a := by
  rw [q_apply, swap_apply_left, iterate_succ_apply']

/-- **F — and the other point to what followed `a`.** -/
theorem q_apply_b : q p a m ((p : X → X)^[m] a) = p a := by
  rw [q_apply, swap_apply_right]

/-- **F — elsewhere it agrees with `p`.** -/
theorem q_apply_off {y : X} (ha : y ≠ a) (hb : y ≠ (p : X → X)^[m] a) : q p a m y = p y := by
  rw [q_apply, swap_apply_of_ne_of_ne ha hb]

/-- **F — the exchange undone is the exchange again.** -/
theorem exchange_twice : q p a m * swap a ((p : X → X)^[m] a) = p := by
  unfold q; rw [mul_assoc, swap_mul_self, mul_one]

variable (hm0 : 0 < m) (hmL : m < minimalPeriod p a)
include hm0 hmL

/-- The far run: from what followed `b`, the exchange repeats `p` up to the return. -/
theorem along_far (j : ℕ) (hj : j < minimalPeriod p a - m) :
    (q p a m : X → X)^[j] ((p : X → X)^[m + 1] a) = (p : X → X)^[m + 1 + j] a := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [iterate_succ_apply', ih (by omega), q_apply_off (iterate_ne_self (by omega) (by omega))
        (iterate_ne_b (by omega) hmL (by omega)), ← iterate_succ_apply' (f := (p : X → X))]
      congr 1

/-- The near run: from what followed `a`, the exchange repeats `p` up to the other point. -/
theorem along_near (j : ℕ) (hj : j < m) :
    (q p a m : X → X)^[j] (p a) = (p : X → X)^[1 + j] a := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [iterate_succ_apply', ih (by omega), q_apply_off (iterate_ne_self (by omega) (by omega))
        (iterate_ne_b (by omega) hmL (by omega)), ← iterate_succ_apply' (f := (p : X → X))]
      congr 1

/-- **F — THE ORBIT FROM `a`**: after `a` come the points that followed `b`. -/
theorem orbit_from_a (j : ℕ) (hj : j < minimalPeriod p a - m) :
    (q p a m : X → X)^[j + 1] a = (p : X → X)^[m + 1 + j] a := by
  rw [iterate_succ_apply, q_apply_a]
  exact along_far hm0 hmL j hj

/-- **F — THE ORBIT FROM `b`**: after `b` come the points that followed `a`. -/
theorem orbit_from_b (j : ℕ) (hj : j < m) :
    (q p a m : X → X)^[j + 1] ((p : X → X)^[m] a) = (p : X → X)^[1 + j] a := by
  rw [iterate_succ_apply, q_apply_b]
  exact along_near hm0 hmL j hj

/-- **F — the new orbit through `a` has period `L − m`.** -/
theorem period_a : minimalPeriod (q p a m) a = minimalPeriod p a - m := by
  apply period_eq (by omega)
  · obtain ⟨k, hk⟩ : ∃ k, minimalPeriod p a - m = k + 1 := ⟨minimalPeriod p a - m - 1, by omega⟩
    rw [hk, orbit_from_a hm0 hmL k (by omega), show m + 1 + k = minimalPeriod p a by omega]
    exact iterate_minimalPeriod
  · intro j hj0 hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [orbit_from_a hm0 hmL k (by omega)]
    exact iterate_ne_self (by omega) (by omega)

/-- **F — the new orbit through `b` has period `m`.** -/
theorem period_b : minimalPeriod (q p a m) ((p : X → X)^[m] a) = m := by
  apply period_eq hm0
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [orbit_from_b hm0 hmL k (by omega), show 1 + k = k + 1 by omega]
  · intro j hj0 hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [orbit_from_b hm0 hmL k (by omega)]
    exact iterate_ne_b (by omega) hmL (by omega)

end exchange

/-! ## §3 — the split decomposition -/

section split

variable {X : Type*} [DecidableEq X] {p : Perm X} {a : X} {m : ℕ}

/-- The letters after the exchange: the letters before it, together with the two exchanged points. -/
def withPair (act : X → Bool) (a b : X) : X → Bool := fun x => act x || decide (x = a) || decide (x = b)

theorem withPair_off (act : X → Bool) {a b x : X} (ha : x ≠ a) (hb : x ≠ b) :
    withPair act a b x = act x := by
  simp [withPair, ha, hb]

variable (act : X → Bool) (hm0 : 0 < m) (hmL : m < minimalPeriod p a)
include hm0 hmL

/-- **F — THE WALK BEFORE THE EXCHANGE.** With neither exchanged point a letter, the walk round the
orbit from `a` is the near run's walk followed by the far run's. -/
theorem walk_before (ha : act a = false) (hb : act ((p : X → X)^[m] a) = false) :
    walk p act a (minimalPeriod p a) =
      walk p act (p a) (m - 1) ++ walk p act ((p : X → X)^[m + 1] a) (minimalPeriod p a - m - 1) := by
  obtain ⟨n₁, rfl⟩ : ∃ n₁, m = n₁ + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, minimalPeriod p a = (n₁ + 1) + (n₂ + 1) := ⟨minimalPeriod p a - n₁ - 2, by omega⟩
  rw [show n₁ + 1 - 1 = n₁ by omega, show minimalPeriod p a - (n₁ + 1) - 1 = n₂ by omega, hn₂, walk_add]
  unfold walk
  rw [visit_succ, List.filter_cons, if_neg (by rw [ha]; simp), visit_succ, List.filter_cons,
    if_neg (by rw [hb]; simp), ← iterate_succ_apply' (f := (p : X → X))]

/-- **F — THE WALK AFTER THE EXCHANGE, FROM `a`**: `a`, then the far run's walk. -/
theorem walk_after_a :
    walk (q p a m) (withPair act a ((p : X → X)^[m] a)) a (minimalPeriod p a - m) =
      a :: walk p act ((p : X → X)^[m + 1] a) (minimalPeriod p a - m - 1) := by
  rw [show minimalPeriod p a - m = (minimalPeriod p a - m - 1) + 1 by omega]
  unfold walk
  rw [visit_succ, List.filter_cons, if_pos (by simp [withPair]), q_apply_a,
    visit_congr _ (p : X → X) _ _ _ (fun i hi => by
      rw [along_far hm0 hmL i (by omega), Nat.add_comm (m + 1) i, iterate_add_apply])]
  congr 1
  apply List.filter_congr
  intro y hy
  obtain ⟨i, hi, rfl⟩ := (mem_visit _ _ _ _).mp hy
  rw [← iterate_add_apply, Nat.add_comm i (m + 1)]
  exact withPair_off act (iterate_ne_self (by omega) (by omega)) (iterate_ne_b (by omega) hmL (by omega))

/-- **F — THE WALK AFTER THE EXCHANGE, FROM `b`**: `b`, then the near run's walk. -/
theorem walk_after_b :
    walk (q p a m) (withPair act a ((p : X → X)^[m] a)) ((p : X → X)^[m] a) m =
      (p : X → X)^[m] a :: walk p act (p a) (m - 1) := by
  rw [show m = (m - 1) + 1 by omega]
  unfold walk
  rw [visit_succ, List.filter_cons, if_pos (by simp [withPair]), show (m - 1) + 1 = m by omega,
    q_apply_b, visit_congr _ (p : X → X) _ _ _ (fun i hi => by
      rw [along_near hm0 hmL i (by omega), Nat.add_comm 1 i, iterate_add_apply, iterate_one])]
  congr 1
  apply List.filter_congr
  intro y hy
  obtain ⟨i, hi, rfl⟩ := (mem_visit _ _ _ _).mp hy
  rw [show (p : X → X)^[i] (p a) = (p : X → X)^[1 + i] a by
    rw [Nat.add_comm, iterate_add_apply, iterate_one]]
  exact withPair_off act (iterate_ne_self (by omega) (by omega)) (iterate_ne_b (by omega) hmL (by omega))


/-! ### the walks the merge reads -/

/-- **F — with `a` not a letter, the walk round `a`'s new orbit is the far run's walk.** -/
theorem walk_q_a (ha : act a = false) :
    walk (q p a m) act a (minimalPeriod p a - m) =
      walk p act ((p : X → X)^[m + 1] a) (minimalPeriod p a - m - 1) := by
  rw [show minimalPeriod p a - m = (minimalPeriod p a - m - 1) + 1 by omega]
  unfold walk
  rw [visit_succ, List.filter_cons, if_neg (by rw [ha]; simp), q_apply_a,
    visit_congr _ (p : X → X) _ _ _ (fun i hi => by
      rw [along_far hm0 hmL i (by omega), Nat.add_comm (m + 1) i, iterate_add_apply]),
    Nat.add_sub_cancel]

/-- **F — with `b` not a letter, the walk round `b`'s new orbit is the near run's walk.** -/
theorem walk_q_b (hb : act ((p : X → X)^[m] a) = false) :
    walk (q p a m) act ((p : X → X)^[m] a) m = walk p act (p a) (m - 1) := by
  rw [show m = (m - 1) + 1 by omega]
  unfold walk
  rw [visit_succ, List.filter_cons, show (m - 1) + 1 = m by omega, if_neg (by rw [hb]; simp),
    q_apply_b, visit_congr _ (p : X → X) _ _ _ (fun i hi => by
      rw [along_near hm0 hmL i (by omega), Nat.add_comm 1 i, iterate_add_apply, iterate_one])]

/-- **F — THE MERGED WALK.** With both exchanged points letters, the walk round the orbit through them
reads `a`, the near run, `b`, the far run. -/
theorem walk_merged (ha : act a = false) (hb : act ((p : X → X)^[m] a) = false) :
    walk p (withPair act a ((p : X → X)^[m] a)) a (minimalPeriod p a) =
      a :: (walk p act (p a) (m - 1) ++
        (p : X → X)^[m] a :: walk p act ((p : X → X)^[m + 1] a) (minimalPeriod p a - m - 1)) := by
  obtain ⟨n₁, rfl⟩ : ∃ n₁, m = n₁ + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, minimalPeriod p a = (n₁ + 1) + (n₂ + 1) :=
    ⟨minimalPeriod p a - n₁ - 2, by omega⟩
  have hoff : ∀ i, 0 < i → i < minimalPeriod p a → i ≠ n₁ + 1 →
      withPair act a ((p : X → X)^[n₁ + 1] a) ((p : X → X)^[i] a) = act ((p : X → X)^[i] a) :=
    fun i h0 hi hm => withPair_off act (iterate_ne_self h0 hi) (iterate_ne_b hi hmL hm)
  rw [show n₁ + 1 - 1 = n₁ by omega, show minimalPeriod p a - (n₁ + 1) - 1 = n₂ by omega]
  conv_lhs => rw [hn₂, walk_add]
  unfold walk
  rw [visit_succ, List.filter_cons, if_pos (by simp [withPair]), visit_succ, List.filter_cons,
    if_pos (by simp [withPair]), ← iterate_succ_apply' (f := (p : X → X)), List.cons_append]
  congr 2
  · apply List.filter_congr
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (mem_visit _ _ _ _).mp hy
    rw [show (p : X → X)^[i] (p a) = (p : X → X)^[i + 1] a by rw [iterate_succ_apply]]
    exact hoff (i + 1) (by omega) (by omega) (by omega)
  · congr 1
    apply List.filter_congr
    intro y hy
    obtain ⟨i, hi, rfl⟩ := (mem_visit _ _ _ _).mp hy
    rw [← iterate_add_apply]
    exact hoff (i + (n₁ + 1 + 1)) (by omega) (by omega) (by omega)

omit hm0 hmL in
theorem sameCycle_of_iterate {x y : X} (n : ℕ) (h : (p : X → X)^[n] x = y) : SameCycle p x y :=
  ⟨(n : ℤ), by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact h⟩

omit hm0 hmL in
/-- **F — off the orbit of `a`, the exchange repeats `p`.** -/
theorem iterate_off {x : X} (hx : ¬ SameCycle p x a) (n : ℕ) :
    (q p a m : X → X)^[n] x = (p : X → X)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      apply q_apply_off
      · exact fun h => hx (sameCycle_of_iterate n h)
      · exact fun h => hx ((sameCycle_of_iterate n h).trans (sameCycle_of_iterate m rfl).symm)

omit hm0 hmL in
/-- **F — and a walk off the orbit of `a` reads the same letters as before**, both exchanged points
lying on that orbit. -/
theorem walk_off {x : X} (hx : ¬ SameCycle p x a) (n : ℕ) :
    walk (q p a m) (withPair act a ((p : X → X)^[m] a)) x n = walk p act x n := by
  rw [walk, visit_congr _ (p : X → X) x x n (fun i _ => iterate_off hx i)]
  exact walk_congr_act (p : X → X) act _ x n (fun i _ => withPair_off act
    (fun h => hx (sameCycle_of_iterate i h))
    (fun h => hx ((sameCycle_of_iterate i h).trans (sameCycle_of_iterate m rfl).symm)))

end split


/-! ## §4 — the cancellation -/

section cancellation

variable {X : Type*} (σ : X → X)

/-- **One cancellation**: a crossing followed by its own crossing back is removed. -/
inductive CancelStep : List X → List X → Prop
  | cancel (l₁ l₂ : List X) (x : X) : CancelStep (l₁ ++ x :: σ x :: l₂) (l₁ ++ l₂)

/-- Two words **cancel to each other** when cancellations, taken either way, carry one to the other. -/
def Cancels : List X → List X → Prop := Relation.EqvGen (CancelStep σ)

/-- A word **read back**: each crossing replaced by its crossing back, in reverse order. -/
def back (w : List X) : List X := (w.map σ).reverse

/-- A closed word **started one crossing later**: its first crossing moved to the end. -/
def rot : List X → List X
  | [] => []
  | x :: l => l ++ [x]

variable {σ}

theorem cancels_refl (w : List X) : Cancels σ w w := Relation.EqvGen.refl w

theorem cancels_symm {u w : List X} (h : Cancels σ u w) : Cancels σ w u := Relation.EqvGen.symm _ _ h

theorem cancels_trans {u v w : List X} (h₁ : Cancels σ u v) (h₂ : Cancels σ v w) : Cancels σ u w :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- **F — a crossing followed by its crossing back cancels, wherever it stands.** -/
theorem cancels_pair (l₁ l₂ : List X) (x : X) : Cancels σ (l₁ ++ x :: σ x :: l₂) (l₁ ++ l₂) :=
  Relation.EqvGen.rel _ _ (CancelStep.cancel l₁ l₂ x)

/-- **F — cancelling inside a word cancels the word**: on the left of what follows … -/
theorem cancels_append_right {u w : List X} (h : Cancels σ u w) (r : List X) :
    Cancels σ (u ++ r) (w ++ r) := by
  induction h with
  | rel u w hs =>
      obtain ⟨l₁, l₂, x⟩ := hs
      have e1 : l₁ ++ x :: σ x :: l₂ ++ r = l₁ ++ x :: σ x :: (l₂ ++ r) := by simp
      have e2 : l₁ ++ l₂ ++ r = l₁ ++ (l₂ ++ r) := by simp
      rw [e1, e2]; exact cancels_pair _ _ _
  | refl => exact cancels_refl _
  | symm _ _ _ ih => exact cancels_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact cancels_trans ih₁ ih₂

/-- … and on the right of what precedes. -/
theorem cancels_append_left (l : List X) {u w : List X} (h : Cancels σ u w) :
    Cancels σ (l ++ u) (l ++ w) := by
  induction h with
  | rel u w hs =>
      obtain ⟨l₁, l₂, x⟩ := hs
      have e1 : l ++ (l₁ ++ x :: σ x :: l₂) = (l ++ l₁) ++ x :: σ x :: l₂ := by simp
      have e2 : l ++ (l₁ ++ l₂) = (l ++ l₁) ++ l₂ := by simp
      rw [e1, e2]; exact cancels_pair _ _ _
  | refl => exact cancels_refl _
  | symm _ _ _ ih => exact cancels_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact cancels_trans ih₁ ih₂

/-- **F — words that cancel to each other may be concatenated.** -/
theorem cancels_append {u u' w w' : List X} (hu : Cancels σ u u') (hw : Cancels σ w w') :
    Cancels σ (u ++ w) (u' ++ w') :=
  cancels_trans (cancels_append_right hu w) (cancels_append_left u' hw)

theorem cancels_cons (x : X) {u w : List X} (h : Cancels σ u w) : Cancels σ (x :: u) (x :: w) :=
  cancels_append_left [x] h

theorem back_nil : back σ ([] : List X) = [] := rfl

theorem back_cons (x : X) (w : List X) : back σ (x :: w) = back σ w ++ [σ x] := by
  simp [back]

theorem back_append (u w : List X) : back σ (u ++ w) = back σ w ++ back σ u := by
  simp [back]

variable (hσ : ∀ x, σ (σ x) = x)
include hσ

/-- **F — read back twice, a word is itself.** -/
theorem back_back (w : List X) : back σ (back σ w) = w := by
  simp [back, List.map_reverse, List.map_map, Function.comp_def, hσ]

/-- **F — A PATH FOLLOWED BY ITS RETURN CANCELS.** -/
theorem path_then_back (w : List X) : Cancels σ (w ++ back σ w) [] := by
  induction w with
  | nil => exact cancels_refl _
  | cons x w ih =>
      rw [back_cons, List.cons_append, ← List.append_assoc]
      have h1 : Cancels σ (x :: (w ++ back σ w ++ [σ x])) (x :: ([] ++ [σ x])) :=
        cancels_cons x (cancels_append_right ih [σ x])
      refine cancels_trans h1 ?_
      have h2 := cancels_pair (σ := σ) [] [] x
      simpa using h2

/-- **F — and a return followed by its path.** -/
theorem back_then_path (w : List X) : Cancels σ (back σ w ++ w) [] := by
  have h := path_then_back hσ (back σ w)
  rwa [back_back hσ] at h

/-- **F — A BASED CLOSED WORD MAY BE REBASED ALONG ITSELF.** Reaching the closed word `s ++ t` by `P`
is reaching the closed word `t ++ s` by `P ++ s`. -/
theorem rebase (P s t : List X) :
    Cancels σ (P ++ (s ++ t) ++ back σ P) ((P ++ s) ++ (t ++ s) ++ back σ (P ++ s)) := by
  rw [back_append]
  have e : (P ++ s) ++ (t ++ s) ++ (back σ s ++ back σ P) =
      (P ++ s ++ t) ++ ((s ++ back σ s) ++ back σ P) := by simp
  rw [e]
  have h := cancels_append_left (P ++ s ++ t) (cancels_append_right (path_then_back hσ s) (back σ P))
  simp only [List.nil_append] at h
  exact cancels_symm (by simpa using h)

/-- **F — started one crossing later, a based closed word is the same word.** -/
theorem rot_rebase (P : List X) (x : X) (l : List X) :
    Cancels σ (P ++ (x :: l) ++ back σ P) ((P ++ [x]) ++ rot (x :: l) ++ back σ (P ++ [x])) :=
  rebase hσ P [x] l

/-- **F — A BASING PATH DISTRIBUTES OVER A PRODUCT OF CLOSED WORDS.** -/
theorem based_product (P u w : List X) :
    Cancels σ (P ++ (u ++ w) ++ back σ P) ((P ++ u ++ back σ P) ++ (P ++ w ++ back σ P)) := by
  have e : (P ++ u ++ back σ P) ++ (P ++ w ++ back σ P) =
      (P ++ u) ++ ((back σ P ++ P) ++ (w ++ back σ P)) := by simp
  rw [e]
  have h := cancels_append_left (P ++ u) (cancels_append_right (back_then_path hσ P) (w ++ back σ P))
  exact cancels_symm (by simpa using h)

/-- **F — a closed word that cancels, based anywhere, cancels.** -/
theorem based_null (P w : List X) (h : Cancels σ w []) : Cancels σ (P ++ w ++ back σ P) [] := by
  have h1 := cancels_append_right (cancels_append_left P h) (back σ P)
  simp only [List.append_nil] at h1
  exact cancels_trans h1 (path_then_back hσ P)

end cancellation

/-! ## §5 — the split and the merge, as words -/

section identities

variable {X : Type*} [DecidableEq X] {p : Perm X} {a : X} {m : ℕ} {σ : X → X}
variable (act : X → Bool) (hm0 : 0 < m) (hmL : m < minimalPeriod p a)
  (hσ : ∀ x, σ (σ x) = x) (hab : σ a = (p : X → X)^[m] a)
include hm0 hmL hσ hab

/-- **F — THE SPLIT IDENTITY.** The pair `a`, `σ a` lying on one orbit and neither yet a letter, the
walk round that orbit from `a` cancels to the walk round `σ a`'s new orbit, started one crossing later,
followed by the walk round `a`'s new orbit. -/
theorem split_identity (ha : act a = false) (hb : act ((p : X → X)^[m] a) = false) :
    Cancels σ (walk p act a (minimalPeriod p a))
      (rot (walk (q p a m) (withPair act a ((p : X → X)^[m] a)) ((p : X → X)^[m] a) m) ++
        walk (q p a m) (withPair act a ((p : X → X)^[m] a)) a (minimalPeriod p a - m)) := by
  rw [walk_before act hm0 hmL ha hb, walk_after_b act hm0 hmL, walk_after_a act hm0 hmL, rot]
  have hba : σ ((p : X → X)^[m] a) = a := by rw [← hab, hσ]
  have h := cancels_pair (σ := σ) (walk p act (p a) (m - 1))
    (walk p act ((p : X → X)^[m + 1] a) (minimalPeriod p a - m - 1)) ((p : X → X)^[m] a)
  rw [hba] at h
  exact cancels_symm (by simpa using h)

/-- **F — THE MERGE IDENTITY.** The pair `a`, `σ a` lying on two orbits, neither yet a letter, and the
walk round each cancelling, the walk round the merged orbit cancels. -/
theorem merge_identity (ha : act a = false) (hb : act ((p : X → X)^[m] a) = false)
    (hU : Cancels σ (walk (q p a m) act ((p : X → X)^[m] a) m) [])
    (hV : Cancels σ (walk (q p a m) act a (minimalPeriod p a - m)) []) :
    Cancels σ (walk p (withPair act a ((p : X → X)^[m] a)) a (minimalPeriod p a)) [] := by
  rw [walk_q_b act hm0 hmL hb] at hU
  rw [walk_q_a act hm0 hmL ha] at hV
  rw [walk_merged act hm0 hmL ha hb]
  have h1 : Cancels σ (a :: (walk p act (p a) (m - 1) ++ (p : X → X)^[m] a ::
      walk p act ((p : X → X)^[m + 1] a) (minimalPeriod p a - m - 1))) (a :: ([] ++ [(p : X → X)^[m] a])) :=
    cancels_cons a (cancels_append hU (by
      have := cancels_cons ((p : X → X)^[m] a) hV
      simpa using this))
  refine cancels_trans h1 ?_
  have h2 := cancels_pair (σ := σ) [] [] a
  rw [hab] at h2
  simpa using h2

end identities

/-! ## §6 — orbits on a finite carrier -/

section finite

open RET.Convergence.TheExchangesThatConnectMustReturn (cyc parts part mem_part)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **F — every point of a finite carrier returns under a permutation.** -/
theorem mem_periodicPts_perm (p : Perm X) (x : X) : x ∈ periodicPts p :=
  ⟨orderOf p, orderOf_pos p, by
    show (p : X → X)^[orderOf p] x = x
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl⟩

theorem period_pos (p : Perm X) (x : X) : 0 < minimalPeriod p x :=
  minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm p x)

/-- **F — the points on an orbit are its iterates before the period.** -/
theorem sameCycle_iff_iterate (p : Perm X) (x y : X) :
    SameCycle p x y ↔ ∃ i < minimalPeriod p x, (p : X → X)^[i] x = y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % minimalPeriod p x, Nat.mod_lt _ (period_pos p x), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]; exact hn
  · rintro ⟨i, -, hi⟩; exact sameCycle_of_iterate i hi

/-- **F — two maps with the same iterates at a point give it the same period.** -/
theorem period_of_iterate_eq {f g : X → X} {x : X} (h : ∀ n, f^[n] x = g^[n] x) :
    minimalPeriod f x = minimalPeriod g x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  show f^[n] x = x ↔ g^[n] x = x
  rw [h]

/-- **F — a closed walk started further on is the rest of the walk, then its beginning.** -/
theorem walk_from_iterate (p : Perm X) (act : X → Bool) (x : X) (i : ℕ) (hi : i ≤ minimalPeriod p x) :
    walk p act ((p : X → X)^[i] x) (minimalPeriod p x) =
      walk p act ((p : X → X)^[i] x) (minimalPeriod p x - i) ++ walk p act x i := by
  conv_lhs => rw [show minimalPeriod p x = (minimalPeriod p x - i) + i by omega]
  rw [walk_add, ← iterate_add_apply, show minimalPeriod p x - i + i = minimalPeriod p x by omega,
    iterate_minimalPeriod]

/-- **F — a closed word that cancels still cancels started anywhere along it.** -/
theorem null_swap {σ : X → X} (hσ : ∀ x, σ (σ x) = x) {s t : List X} (h : Cancels σ (s ++ t) []) :
    Cancels σ (t ++ s) [] := by
  have h1 := based_null hσ (back σ s) (s ++ t) h
  rw [back_back hσ] at h1
  have h2 : Cancels σ (back σ s ++ (s ++ t) ++ s) (t ++ s) := by
    have := cancels_append_right (back_then_path hσ s) (t ++ s)
    simpa [List.append_assoc] using this
  exact cancels_trans (cancels_symm h2) h1

/-- **F — AN ORBIT'S WALK CANCELS FROM EVERY POINT IF IT CANCELS FROM ONE.** -/
theorem closed_null {σ : X → X} (hσ : ∀ x, σ (σ x) = x) (p : Perm X) (act : X → Bool) (x : X)
    (h : Cancels σ (walk p act x (minimalPeriod p x)) []) (y : X) (hy : SameCycle p x y) :
    Cancels σ (walk p act y (minimalPeriod p y)) [] := by
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_iterate p x y).mp hy
  rw [minimalPeriod_apply_iterate (mem_periodicPts_perm p x), walk_from_iterate p act x i hi.le]
  have hsplit : walk p act x (minimalPeriod p x) =
      walk p act x i ++ walk p act ((p : X → X)^[i] x) (minimalPeriod p x - i) := by
    conv_lhs => rw [show minimalPeriod p x = i + (minimalPeriod p x - i) by omega]
    rw [walk_add]
  rw [hsplit] at h
  exact null_swap hσ h

/-- **F — off the orbits of the two exchanged points, the exchange repeats the permutation.** -/
theorem iterate_mul_swap_off (P : Perm X) {a b x : X} (ha : ¬ SameCycle P x a)
    (hb : ¬ SameCycle P x b) (n : ℕ) :
    ((P * swap a b : Perm X) : X → X)^[n] x = (P : X → X)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih, Perm.mul_apply,
        swap_apply_of_ne_of_ne (fun h => ha (sameCycle_of_iterate n h))
          (fun h => hb (sameCycle_of_iterate n h))]

/-- **F — a permutation and its reverse have the same number of orbits.** -/
theorem cyc_inv' (f : Perm X) : cyc f⁻¹ = cyc f := by
  unfold cyc parts
  exact congrArg Finset.card (Finset.image_congr fun x _ => by
    ext y; simp [part, sameCycle_inv])

/-- **F — a nonempty carrier has an orbit.** -/
theorem cyc_pos [Nonempty X] (p : Perm X) : 1 ≤ cyc p := by
  unfold cyc parts
  exact Finset.card_pos.mpr (Finset.univ_nonempty.image _)

end finite

/-! ## §7 — the merge -/

section merge

open RET.Convergence.TheExchangesThatConnectMustReturn (cyc)

variable {X : Type*} [Fintype X] [DecidableEq X] {P : Perm X} {a b : X}
  (hab : a ≠ b) (hn : ¬ SameCycle P a b)
include hab hn

/-- From what followed `b`, the exchange repeats `P` round `b`'s orbit. -/
theorem merge_run (j : ℕ) (hj : j < minimalPeriod P b) :
    ((P * swap a b : Perm X) : X → X)^[j] (P b) = (P : X → X)^[j + 1] b := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [iterate_succ_apply', ih (by omega), Perm.mul_apply, swap_apply_of_ne_of_ne,
        ← iterate_succ_apply' (f := (P : X → X))]
      · exact fun h => hn (sameCycle_of_iterate (j + 1) h).symm
      · exact iterate_ne_self (by omega) (by omega)

/-- **F — after the exchange, `a` reaches `b` in `b`'s old period.** -/
theorem merge_reaches : ((P * swap a b : Perm X) : X → X)^[minimalPeriod P b] a = b := by
  obtain ⟨k, hk⟩ : ∃ k, minimalPeriod P b = k + 1 :=
    ⟨minimalPeriod P b - 1, by have := period_pos P b; omega⟩
  rw [hk, iterate_succ_apply, Perm.mul_apply, swap_apply_left, merge_run hab hn k (by omega), ← hk]
  exact iterate_minimalPeriod

/-- **F — on the way it passes round `b`'s old orbit.** -/
theorem merge_early (j : ℕ) (hj0 : 0 < j) (hj : j ≤ minimalPeriod P b) :
    ((P * swap a b : Perm X) : X → X)^[j] a = (P : X → X)^[j] b := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [iterate_succ_apply, Perm.mul_apply, swap_apply_left, merge_run hab hn i (by omega)]

/-- **F — so the merged orbit is longer than `b`'s old one.** -/
theorem merge_period_gt : minimalPeriod P b < minimalPeriod (P * swap a b) a := by
  by_contra h
  push Not at h
  have h0 := period_pos (P * swap a b) a
  have := merge_early hab hn _ h0 h
  rw [iterate_minimalPeriod] at this
  exact hn (sameCycle_of_iterate _ this.symm).symm

/-- **F — exchanging again undoes the merge.** -/
theorem merge_back : q (P * swap a b) a (minimalPeriod P b) = P := by
  unfold q; rw [merge_reaches hab hn, mul_assoc, swap_mul_self, mul_one]

/-- **F — the merged orbit's period is the two old periods together.** -/
theorem merge_period : minimalPeriod P a = minimalPeriod (P * swap a b) a - minimalPeriod P b := by
  have := period_a (p := P * swap a b) (a := a) (period_pos P b) (merge_period_gt hab hn)
  rwa [merge_back hab hn] at this

/-- **F — the merged orbit holds `a`'s old orbit …** -/
theorem merged_contains_a {z : X} (hz : SameCycle P a z) : SameCycle (P * swap a b) a z := by
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_iterate P a z).mp hz
  have hper := merge_period hab hn
  cases i with
  | zero => exact SameCycle.refl _ _
  | succ j =>
      have h := orbit_from_a (p := P * swap a b) (a := a) (period_pos P b) (merge_period_gt hab hn) j
        (by omega)
      rw [merge_back hab hn] at h
      rw [h]; exact sameCycle_of_iterate _ rfl

/-- **F — … and `b`'s.** -/
theorem merged_contains_b {z : X} (hz : SameCycle P b z) : SameCycle (P * swap a b) a z := by
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_iterate P b z).mp hz
  cases i with
  | zero => exact sameCycle_of_iterate _ (merge_reaches hab hn)
  | succ j =>
      have h := orbit_from_b (p := P * swap a b) (a := a) (period_pos P b) (merge_period_gt hab hn) j
        (by omega)
      rw [merge_back hab hn, merge_reaches hab hn] at h
      rw [h]; exact sameCycle_of_iterate _ rfl

/-- **F — A MERGE KEEPS CYCLE-MATES TOGETHER.** -/
theorem merge_keeps {x y : X} (h : SameCycle P x y) : SameCycle (P * swap a b) x y := by
  by_cases ha : SameCycle P a x
  · exact (merged_contains_a hab hn ha).symm.trans (merged_contains_a hab hn (ha.trans h))
  · by_cases hb : SameCycle P b x
    · exact (merged_contains_b hab hn hb).symm.trans (merged_contains_b hab hn (hb.trans h))
    · obtain ⟨n, -, hy⟩ := (sameCycle_iff_iterate P x y).mp h
      exact sameCycle_of_iterate n
        (by rw [iterate_mul_swap_off P (fun h => ha h.symm) (fun h => hb h.symm)]; exact hy)

/-- **F — A MERGE LOWERS THE ORBITS BY ONE.** -/
theorem merge_count : cyc (P * swap a b) + 1 = cyc P := by
  have hq : ∀ w, (P * swap a b)⁻¹ w = swap a b (P⁻¹ w) := by
    intro w; rw [mul_inv_rev, swap_inv, Perm.mul_apply]
  have h := RET.Convergence.TheExchangesThatConnectMustReturn.merge hq
    (fun h => hn (sameCycle_inv.mp h))
  rwa [cyc_inv', cyc_inv'] at h

end merge

/-! ## §8 — phase one: merging until one orbit remains -/

section phaseOne

open RET.Convergence.TheExchangesThatConnectMustReturn (cyc parts parts_of_total)

variable {X : Type*} [Fintype X] [DecidableEq X] (ρ σ : Perm X)

/-- **The merging state**: the permutation turns at each corner after crossing each letter's face; the
letters are closed under the crossing back; each letter lies on its crossing back's orbit, and each
point on its turn's; twice the orbits and the letters together are twice the corners; and every orbit's
walk cancels. -/
structure MergeInv (P : Perm X) (act : X → Bool) : Prop where
  spec : ∀ x, P x = ρ (if act x then σ x else x)
  symm : ∀ x, act (σ x) = act x
  pairs : ∀ x, act x = true → SameCycle P x (σ x)
  corners : ∀ x, SameCycle P x (ρ x)
  count : 2 * cyc P + (Finset.univ.filter fun x => act x = true).card = 2 * cyc ρ
  null : ∀ x, Cancels (σ : X → X) (walk P act x (minimalPeriod P x)) []

/-- **F — with no letters, the state holds at the turn itself.** -/
theorem mergeInv_start : MergeInv ρ σ ρ (fun _ => false) where
  spec x := by simp
  symm x := rfl
  pairs x h := absurd h (by simp)
  corners x := sameCycle_of_iterate 1 rfl
  count := by simp
  null x := by
    have : walk (ρ : X → X) (fun _ => false) x (minimalPeriod ρ x) = [] := by
      unfold walk; simp
    rw [this]; exact cancels_refl _

variable {ρ σ}

/-- The number of letters. -/
def letters (act : X → Bool) : ℕ := (Finset.univ.filter fun x => act x = true).card

/-- **F — taking a pair as letters keeps the permutation turning after crossing each letter's face.** -/
theorem spec_step (hσ2 : ∀ x, σ (σ x) = x) {P : Perm X} {act : X → Bool}
    (hspec : ∀ x, P x = ρ (if act x then σ x else x)) {a : X} (ha : act a = false)
    (hb : act (σ a) = false) :
    ∀ x, (P * swap a (σ a)) x = ρ (if withPair act a (σ a) x then σ x else x) := by
  intro x
  rw [Perm.mul_apply, hspec]
  by_cases hxa : x = a
  · subst hxa; simp [withPair, swap_apply_left, hb]
  · by_cases hxb : x = σ a
    · rw [hxb, swap_apply_right]; simp [withPair, ha, hσ2]
    · rw [swap_apply_of_ne_of_ne hxa hxb, withPair_off act hxa hxb]

/-- **F — and keeps the letters closed under the crossing back.** -/
theorem symm_step (hσ2 : ∀ x, σ (σ x) = x) {act : X → Bool} (hsymm : ∀ x, act (σ x) = act x)
    (a : X) : ∀ x, withPair act a (σ a) (σ x) = withPair act a (σ a) x := by
  intro x
  have e1 : decide (σ x = a) = decide (x = σ a) :=
    decide_eq_decide.mpr ⟨fun h => by rw [← h, hσ2], fun h => by rw [h, hσ2]⟩
  have e2 : decide (σ x = σ a) = decide (x = a) := decide_eq_decide.mpr σ.injective.eq_iff
  unfold withPair
  rw [hsymm, e1, e2]
  generalize act x = u; generalize decide (x = a) = v; generalize decide (x = σ a) = w
  cases u <;> cases v <;> cases w <;> rfl

/-- **F — taking a pair of non-letters as letters adds two letters.** -/
theorem letters_step {act : X → Bool} {a : X} (ha : act a = false) (hb : act (σ a) = false)
    (hab : a ≠ σ a) : letters (withPair act a (σ a)) = letters act + 2 := by
  unfold letters
  have hcard : (Finset.univ.filter fun x => withPair act a (σ a) x = true) =
      insert a (insert (σ a) (Finset.univ.filter fun x => act x = true)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, withPair,
      Bool.or_eq_true, decide_eq_true_eq]
    tauto
  have h1 : σ a ∉ Finset.univ.filter fun x => act x = true := by simp [hb]
  have h2 : a ∉ insert (σ a) (Finset.univ.filter fun x => act x = true) := by simp [ha, hab]
  rw [hcard, Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1]

/-- **F — THE MERGE STEP.** Taking a non-letter `a` off its crossing back's orbit as a letter, with its
crossing back, keeps the state and lowers the orbits by one. -/
theorem mergeInv_step (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x) {P : Perm X} {act : X → Bool}
    (I : MergeInv ρ σ P act) {a : X} (ha : act a = false) (hn : ¬ SameCycle P a (σ a)) :
    MergeInv ρ σ (P * swap a (σ a)) (withPair act a (σ a)) ∧ cyc (P * swap a (σ a)) + 1 = cyc P := by
  have hab : a ≠ σ a := fun h => hσ1 a h.symm
  have hb : act (σ a) = false := by rw [I.symm]; exact ha
  have hreach := merge_reaches hab hn
  have hcount := merge_count hab hn
  refine ⟨⟨spec_step hσ2 I.spec ha hb, symm_step hσ2 I.symm a, ?_, ?_, ?_, ?_⟩, hcount⟩
  · intro x hx
    by_cases hxa : x = a
    · subst hxa; exact sameCycle_of_iterate _ hreach
    · by_cases hxb : x = σ a
      · rw [hxb, hσ2]; exact (sameCycle_of_iterate _ hreach).symm
      · rw [withPair_off act hxa hxb] at hx
        exact merge_keeps hab hn (I.pairs x hx)
  · intro x; exact merge_keeps hab hn (I.corners x)
  · have h := letters_step ha hb hab
    unfold letters at h
    rw [h]
    have := I.count
    omega
  · intro x
    by_cases hx : SameCycle (P * swap a (σ a)) a x
    · apply closed_null hσ2 _ _ a _ x hx
      have hk0 := period_pos P (σ a)
      have hkL := merge_period_gt hab hn
      have hback := merge_back hab hn
      have hper := merge_period hab hn
      have h := merge_identity (p := P * swap a (σ a)) (a := a) (σ := (σ : X → X)) act hk0 hkL hσ2
        hreach.symm ha (by rw [hreach]; exact hb)
        (by rw [hback, hreach]; exact I.null (σ a))
        (by rw [hback, ← hper]; exact I.null a)
      rwa [hreach] at h
    · have hxa : ¬ SameCycle P x a := fun h => hx (merged_contains_a hab hn h.symm)
      have hxb : ¬ SameCycle P x (σ a) := fun h => hx (merged_contains_b hab hn h.symm)
      have hit := iterate_mul_swap_off P hxa hxb
      rw [period_of_iterate_eq hit]
      unfold walk
      rw [visit_congr _ (P : X → X) x x _ (fun i _ => hit i)]
      have := walk_congr_act (P : X → X) act (withPair act a (σ a)) x (minimalPeriod P x)
        (fun i _ => withPair_off act (fun h => hxa (sameCycle_of_iterate i h))
          (fun h => hxb (sameCycle_of_iterate i h)))
      unfold walk at this
      rw [this]
      exact I.null x

/-- **F — while two orbits remain, a merging pair exists.** If every non-letter lay on its crossing
back's orbit, the turn and the crossing back would keep to one orbit, and they connect the carrier. -/
theorem exists_merging_pair [Nonempty X]
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y)
    {P : Perm X} {act : X → Bool} (I : MergeInv ρ σ P act) (h : 1 < cyc P) :
    ∃ a, act a = false ∧ ¬ SameCycle P a (σ a) := by
  by_contra hne
  push Not at hne
  have hs : ∀ x, SameCycle P x (σ x) := fun x => by
    cases hx : act x
    · exact hne x hx
    · exact I.pairs x hx
  have hall : ∀ x y, SameCycle P x y := by
    intro x y
    have hxy := hconn x y
    induction hxy with
    | rel u v huv =>
        rcases huv with rfl | rfl
        · exact I.corners u
        · exact hs u
    | refl => exact SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have := parts_of_total (r := SameCycle P) hall
  unfold cyc at h
  omega

/-- **F — PHASE ONE.** On a nonempty finite carrier connected by the turn and an involutive crossing
back with no fixed point, merging reaches a single orbit with the state kept: every orbit's walk
cancels, and twice the letters' pairs are twice the corners less two. -/
theorem phase_one [Nonempty X] (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x)
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y) :
    ∃ (P : Perm X) (act : X → Bool), MergeInv ρ σ P act ∧ cyc P = 1 := by
  suffices h : ∀ n, ∀ P act, MergeInv ρ σ P act → cyc P ≤ n + 1 →
      ∃ (P' : Perm X) (act' : X → Bool), MergeInv ρ σ P' act' ∧ cyc P' = 1 from
    h (cyc ρ) ρ _ (mergeInv_start ρ σ) (by omega)
  intro n
  induction n with
  | zero => intro P act I h; exact ⟨P, act, I, le_antisymm h (cyc_pos P)⟩
  | succ n ih =>
      intro P act I h
      by_cases h1 : cyc P ≤ 1
      · exact ⟨P, act, I, le_antisymm h1 (cyc_pos P)⟩
      · obtain ⟨a, ha, hn⟩ := exists_merging_pair hconn I (by omega)
        obtain ⟨I', hc⟩ := mergeInv_step hσ2 hσ1 I ha hn
        exact ih _ _ I' (by omega)

end phaseOne

/-! ## §9 — the split, on orbits -/

section splitOrbits

variable {X : Type*} [Fintype X] [DecidableEq X] {p : Perm X} {a : X} {m : ℕ}

/-- **F — off the orbit of `a`, the exchange keeps every orbit.** -/
theorem sameCycle_off {x z : X} (hx : ¬ SameCycle p x a) :
    SameCycle (q p a m) x z ↔ SameCycle p x z := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := (sameCycle_iff_iterate _ x z).mp h
    rw [iterate_off hx] at hi
    exact sameCycle_of_iterate i hi
  · intro h
    obtain ⟨i, -, hi⟩ := (sameCycle_iff_iterate _ x z).mp h
    rw [← iterate_off (m := m) hx] at hi
    exact sameCycle_of_iterate i hi

/-- **F — and its period.** -/
theorem period_off {x : X} (hx : ¬ SameCycle p x a) :
    minimalPeriod (q p a m) x = minimalPeriod p x :=
  period_of_iterate_eq (iterate_off hx)

/-- **F — a closed walk whose first point is a letter, started one point later, is the walk from the next
point.** -/
theorem rot_closed (P : Perm X) (act : X → Bool) (x : X) (hx : act x = true) :
    rot (walk P act x (minimalPeriod P x)) = walk P act (P x) (minimalPeriod P (P x)) := by
  rw [minimalPeriod_apply (mem_periodicPts_perm P x)]
  obtain ⟨k, hk⟩ : ∃ k, minimalPeriod P x = k + 1 :=
    ⟨minimalPeriod P x - 1, by have := period_pos P x; omega⟩
  have h1 := walk_from_iterate P act x 1 (by omega)
  rw [iterate_one] at h1
  rw [h1, hk]
  unfold walk
  rw [visit_succ, List.filter_cons, if_pos hx, rot, Nat.add_sub_cancel]
  simp [hx]

variable (hm0 : 0 < m) (hmL : m < minimalPeriod p a)
include hm0 hmL

/-- **F — the new orbit through `a` lies in the old one …** -/
theorem split_a_within {z : X} (hz : SameCycle (q p a m) a z) : SameCycle p a z := by
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_iterate _ a z).mp hz
  rw [period_a hm0 hmL] at hi
  cases i with
  | zero => exact SameCycle.refl _ _
  | succ j => rw [orbit_from_a hm0 hmL j (by omega)]; exact sameCycle_of_iterate _ rfl

/-- **F — … so does the new orbit through `b` …** -/
theorem split_b_within {z : X} (hz : SameCycle (q p a m) ((p : X → X)^[m] a) z) :
    SameCycle p a z := by
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_iterate _ _ z).mp hz
  rw [period_b hm0 hmL] at hi
  cases i with
  | zero => exact sameCycle_of_iterate _ rfl
  | succ j => rw [orbit_from_b hm0 hmL j (by omega)]; exact sameCycle_of_iterate _ rfl

/-- **F — … and together they cover it.** -/
theorem split_cover {z : X} (hz : SameCycle p a z) :
    SameCycle (q p a m) a z ∨ SameCycle (q p a m) ((p : X → X)^[m] a) z := by
  obtain ⟨i, hi, rfl⟩ := (sameCycle_iff_iterate p a z).mp hz
  rcases Nat.lt_or_ge m i with h | h
  · left
    obtain ⟨j, rfl⟩ : ∃ j, i = m + 1 + j := ⟨i - m - 1, by omega⟩
    rw [← orbit_from_a hm0 hmL j (by omega)]; exact sameCycle_of_iterate _ rfl
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · left; exact SameCycle.refl _ _
    · right
      obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
      rw [← orbit_from_b hm0 hmL j (by omega)]; exact sameCycle_of_iterate _ rfl

/-- **F — THE TWO NEW ORBITS ARE APART.** -/
theorem split_apart : ¬ SameCycle (q p a m) a ((p : X → X)^[m] a) := by
  intro h
  obtain ⟨i, hi, hia⟩ := (sameCycle_iff_iterate _ a _).mp h
  rw [period_a hm0 hmL] at hi
  cases i with
  | zero => exact iterate_ne_self hm0 hmL hia.symm
  | succ j =>
      rw [orbit_from_a hm0 hmL j (by omega)] at hia
      have := iterate_inj (by omega) hmL hia
      omega

end splitOrbits

/-! ## §10 — phase two: every remaining pair splits -/

section phaseTwo

open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc parts part part_eq_iff mem_part sameCycle_equivalence at_most_one_more)

variable {X : Type*} [Fintype X] [DecidableEq X] {ρ σ : Perm X}

/-- **F — an exchange raises the orbits by at most one.** -/
theorem at_most_one_more' (P : Perm X) (a b : X) : cyc (P * swap a b) ≤ cyc P + 1 := by
  have hq : ∀ w, (P * swap a b)⁻¹ w = swap a b (P⁻¹ w) := by
    intro w; rw [mul_inv_rev, swap_inv, Perm.mul_apply]
  have h := at_most_one_more hq
  rwa [cyc_inv', cyc_inv'] at h

/-- **F — with every point a letter, the permutation is the turn after the crossing back.** -/
theorem all_letters {P : Perm X} {act : X → Bool} (hspec : ∀ x, P x = ρ (if act x then σ x else x))
    (hall : letters act = Fintype.card X) : P = ρ * σ := by
  have hu : (Finset.univ.filter fun x => act x = true) = Finset.univ :=
    Finset.eq_univ_of_card _ hall
  ext x
  have hx : act x = true := by
    have : x ∈ Finset.univ.filter fun x => act x = true := by rw [hu]; exact Finset.mem_univ x
    simpa using this
  rw [hspec, if_pos hx]; rfl

/-- **F — THE BOUND.** From any state, taking the remaining pairs as letters leaves at most one more
orbit per pair. -/
theorem final_bound (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x) :
    ∀ n (P : Perm X) (act : X → Bool), (∀ x, P x = ρ (if act x then σ x else x)) →
      (∀ x, act (σ x) = act x) → Fintype.card X = letters act + 2 * n → cyc (ρ * σ) ≤ cyc P + n := by
  intro n
  induction n with
  | zero =>
      intro P act hspec _ hc
      rw [all_letters hspec (by omega)]; omega
  | succ n ih =>
      intro P act hspec hsymm hc
      obtain ⟨a, ha⟩ : ∃ a, act a = false := by
        by_contra hne
        push Not at hne
        have hu : (Finset.univ.filter fun x => act x = true) = Finset.univ := by
          ext x; simp [hne x]
        have : letters act = Fintype.card X := by unfold letters; rw [hu]; rfl
        omega
      have hab : a ≠ σ a := fun h => hσ1 a h.symm
      have hb : act (σ a) = false := by rw [hsymm]; exact ha
      have := ih _ _ (spec_step hσ2 hspec ha hb) (symm_step hσ2 hsymm a)
        (by rw [letters_step ha hb hab]; omega)
      have := at_most_one_more' P a (σ a)
      omega

/-- **The splitting state**: the permutation and the letters as in the merging state, the orbits and the
letters counted, and a list of based flags — every point on the orbit of exactly one listed flag, and the
based loops round the listed flags' orbits, concatenated, cancelling. -/
structure SplitInv (ρ σ : Perm X) (P : Perm X) (act : X → Bool) (xs : List (List X × X)) : Prop where
  spec : ∀ x, P x = ρ (if act x then σ x else x)
  symm : ∀ x, act (σ x) = act x
  count : 2 * cyc P + 2 * cyc ρ = letters act + 4
  apart : xs.Pairwise fun e f => ¬ SameCycle P e.2 f.2
  cover : ∀ z, ∃ e ∈ xs, SameCycle P e.2 z
  null : Cancels (σ : X → X)
    (xs.flatMap fun e => e.1 ++ walk P act e.2 (minimalPeriod P e.2) ++ back (σ : X → X) e.1) []

variable (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x)
  (hχ : 2 * cyc (ρ * σ) + 2 * cyc ρ = Fintype.card X + 4)

/-- **F — a single orbit holds every point.** -/
theorem one_orbit {P : Perm X} (h : cyc P = 1) (x z : X) : SameCycle P x z := by
  unfold cyc parts at h
  obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp h
  have hx : part (SameCycle P) x ∈ ({Q} : Finset (Finset X)) := by
    rw [← hQ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hz : part (SameCycle P) z ∈ ({Q} : Finset (Finset X)) := by
    rw [← hQ]; exact Finset.mem_image_of_mem _ (Finset.mem_univ z)
  rw [Finset.mem_singleton] at hx hz
  exact (part_eq_iff (sameCycle_equivalence P) x z).mp (hx.trans hz.symm)

include hσ2 hσ1 hχ

/-- **F — PHASE TWO BEGINS WHERE PHASE ONE ENDS**: one orbit, one based flag. -/
theorem splitInv_start [Nonempty X]
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y) :
    ∃ (P : Perm X) (act : X → Bool) (xs : List (List X × X)), SplitInv ρ σ P act xs := by
  obtain ⟨P, act, I, h1⟩ := phase_one hσ2 hσ1 hconn
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨P, act, [([], x₀)], I.spec, I.symm, ?_, List.pairwise_singleton _ _,
    fun z => ⟨([], x₀), List.mem_singleton_self _, one_orbit h1 x₀ z⟩, ?_⟩
  · have := I.count; unfold letters; omega
  · simpa [back] using I.null x₀

variable {P : Perm X} {act : X → Bool} {xs : List (List X × X)}

/-- **F — THE SPLIT IS FORCED.** Every remaining pair lies on one orbit: were it on two, the merge would
leave too few orbits for the count. -/
theorem forced_same (I : SplitInv ρ σ P act xs) {a : X} (ha : act a = false) :
    SameCycle P a (σ a) := by
  by_contra hn
  have hab : a ≠ σ a := fun h => hσ1 a h.symm
  have hb : act (σ a) = false := by rw [I.symm]; exact ha
  have hm := merge_count hab hn
  have hl := letters_step ha hb hab
  have hle : letters act + 2 ≤ Fintype.card X := by
    rw [← hl]; unfold letters; exact (Finset.card_filter_le _ _).trans (by simp)
  have heven : Even (Fintype.card X - letters (withPair act a (σ a))) := by
    have := I.count; rw [Nat.even_iff]; omega
  obtain ⟨n, hn'⟩ := heven
  have hfin := final_bound hσ2 hσ1 n (P * swap a (σ a)) (withPair act a (σ a))
    (spec_step hσ2 I.spec ha hb) (symm_step hσ2 I.symm a) (by omega)
  have := I.count
  omega

/-- **F — and it raises the orbits by exactly one.** -/
theorem forced_count (I : SplitInv ρ σ P act xs) {a : X} (ha : act a = false) :
    cyc (P * swap a (σ a)) = cyc P + 1 := by
  have hab : a ≠ σ a := fun h => hσ1 a h.symm
  have hb : act (σ a) = false := by rw [I.symm]; exact ha
  have hl := letters_step ha hb hab
  have hle : letters act + 2 ≤ Fintype.card X := by
    rw [← hl]; unfold letters; exact (Finset.card_filter_le _ _).trans (by simp)
  have heven : Even (Fintype.card X - letters (withPair act a (σ a))) := by
    have := I.count; rw [Nat.even_iff]; omega
  obtain ⟨n, hn'⟩ := heven
  have hfin := final_bound hσ2 hσ1 n (P * swap a (σ a)) (withPair act a (σ a))
    (spec_step hσ2 I.spec ha hb) (symm_step hσ2 I.symm a) (by omega)
  have := at_most_one_more' P a (σ a)
  have := I.count
  omega

end phaseTwo

/-! ## §11 — the word step -/

section wordStep

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Two lists of based flags whose members agree term by term concatenate to the same word. -/
theorem flatMap_congr_mem {α β : Type*} (l : List α) (f g : α → List β) (h : ∀ e ∈ l, f e = g e) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, h e List.mem_cons_self,
        ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]

/-- **F — THE WORD STEP.** Splitting the orbit of `a` at `a` and `σ a`: the listed flag on that orbit is
replaced by two flags based one stretch further, one on each new orbit; every other listed flag keeps its
orbit and its loop; and the concatenated loops still cancel. -/
theorem words_step {P : Perm X} {act : X → Bool} {xs : List (List X × X)} {a : X} {m : ℕ}
    {σ : X → X} (hσ : ∀ x, σ (σ x) = x) (hm0 : 0 < m) (hmL : m < minimalPeriod P a)
    (hab : σ a = (P : X → X)^[m] a) (ha : act a = false) (hb : act ((P : X → X)^[m] a) = false)
    (hapart : xs.Pairwise fun e f => ¬ SameCycle P e.2 f.2)
    (hcover : ∀ z, ∃ e ∈ xs, SameCycle P e.2 z)
    (hnull : Cancels σ (xs.flatMap fun e => e.1 ++ walk P act e.2 (minimalPeriod P e.2) ++ back σ e.1) []) :
    ∃ xs' : List (List X × X),
      (xs'.Pairwise fun e f => ¬ SameCycle (q P a m) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs', SameCycle (q P a m) e.2 z) ∧
      Cancels σ (xs'.flatMap fun e => e.1 ++
        walk (q P a m) (withPair act a ((P : X → X)^[m] a)) e.2 (minimalPeriod (q P a m) e.2) ++
          back σ e.1) [] := by
  obtain ⟨e, he, hea⟩ := hcover a
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  obtain ⟨Pp, x⟩ := e
  simp only at hea
  have hpw := hapart
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨hp₁, ⟨hpe, hp₂⟩, hp₁₂⟩ := hpw
  -- every other listed flag is off the orbit of `a`
  have hoff : ∀ f ∈ l₁ ++ l₂, ¬ SameCycle P f.2 a := by
    intro f hf hfa
    rcases List.mem_append.mp hf with hf | hf
    · exact hp₁₂ f hf (Pp, x) List.mem_cons_self (hfa.trans hea.symm)
    · exact hpe f hf (hea.trans hfa.symm)
  have hoff₁ : ∀ f ∈ l₁, ¬ SameCycle P f.2 a := fun f hf => hoff f (List.mem_append_left _ hf)
  have hoff₂ : ∀ f ∈ l₂, ¬ SameCycle P f.2 a := fun f hf => hoff f (List.mem_append_right _ hf)
  -- the two new orbits lie in the old one
  have hQb : SameCycle (q P a m) ((P : X → X)^[m] a) (q P a m ((P : X → X)^[m] a)) :=
    sameCycle_of_iterate 1 rfl
  have hinb : ∀ z, SameCycle (q P a m) (q P a m ((P : X → X)^[m] a)) z → SameCycle P a z :=
    fun z hz => split_b_within hm0 hmL (hQb.trans hz)
  have hina : ∀ z, SameCycle (q P a m) a z → SameCycle P a z := fun z hz => split_a_within hm0 hmL hz
  obtain ⟨i, hi, hxa⟩ := (sameCycle_iff_iterate P x a).mp hea
  refine ⟨l₁ ++ (Pp ++ walk P act x i, q P a m ((P : X → X)^[m] a)) ::
    (Pp ++ walk P act x i, a) :: l₂, ?_, ?_, ?_⟩
  · -- the listed flags stay apart
    rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact hp₁.imp_of_mem fun hf _ h h' => h ((sameCycle_off (hoff₁ _ hf)).mp h')
    · intro g hg h
      rcases List.mem_cons.mp hg with rfl | hg
      · exact split_apart hm0 hmL (hQb.trans h).symm
      · exact hoff₂ g hg (hinb _ h).symm
    · intro g hg h
      exact hoff₂ g hg (hina _ h).symm
    · exact hp₂.imp_of_mem fun hf _ h h' => h ((sameCycle_off (hoff₂ _ hf)).mp h')
    · intro f hf g hg h
      have h' := (sameCycle_off (hoff₁ f hf)).mp h
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hoff₁ f hf (h'.trans (hinb _ (SameCycle.refl _ _)).symm)
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact hoff₁ f hf h'
        · exact hp₁₂ f hf g (List.mem_cons_of_mem _ hg) h'
  · -- every point is still covered
    intro z
    obtain ⟨f, hf, hfz⟩ := hcover z
    rcases List.mem_append.mp hf with hf | hf
    · exact ⟨f, List.mem_append_left _ hf, (sameCycle_off (hoff₁ f hf)).mpr hfz⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · rcases split_cover hm0 hmL (hea.symm.trans hfz) with h | h
        · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
        · exact ⟨_, List.mem_append_right _ List.mem_cons_self, hQb.symm.trans h⟩
      · exact ⟨f, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)),
          (sameCycle_off (hoff₂ f hf)).mpr hfz⟩
  · -- the loops still cancel
    have hkeep : ∀ f ∈ l₁ ++ l₂,
        f.1 ++ walk (q P a m) (withPair act a ((P : X → X)^[m] a)) f.2
          (minimalPeriod (q P a m) f.2) ++ back σ f.1 =
        f.1 ++ walk P act f.2 (minimalPeriod P f.2) ++ back σ f.1 := by
      intro f hf
      rw [period_off (hoff f hf), walk_off act (hoff f hf)]
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
      flatMap_congr_mem l₁ _ _ (fun f hf => hkeep f (List.mem_append_left _ hf)),
      flatMap_congr_mem l₂ _ _ (fun f hf => hkeep f (List.mem_append_right _ hf))]
    rw [List.flatMap_append, List.flatMap_cons] at hnull
    -- the old loop through `a`
    set s := walk P act x i with hs
    have hL : minimalPeriod P a = minimalPeriod P x := by
      rw [← hxa]; exact minimalPeriod_apply_iterate (mem_periodicPts_perm P x) i
    have hwx : walk P act x (minimalPeriod P x) =
        s ++ walk P act ((P : X → X)^[i] x) (minimalPeriod P x - i) := by
      conv_lhs => rw [show minimalPeriod P x = i + (minimalPeriod P x - i) by omega]
      rw [walk_add]
    have hts : walk P act ((P : X → X)^[i] x) (minimalPeriod P x - i) ++ s =
        walk P act a (minimalPeriod P a) := by
      rw [hs, ← walk_from_iterate P act x i hi.le, hxa, hL]
    have hrot := rot_closed (q P a m) (withPair act a ((P : X → X)^[m] a)) ((P : X → X)^[m] a)
      (by simp [withPair])
    rw [period_b hm0 hmL] at hrot
    have hsplit := split_identity act hm0 hmL hσ hab ha hb
    rw [hrot, ← period_a hm0 hmL] at hsplit
    have hT : Cancels σ (Pp ++ walk P act x (minimalPeriod P x) ++ back σ Pp)
        ((Pp ++ s ++ walk (q P a m) (withPair act a ((P : X → X)^[m] a))
            (q P a m ((P : X → X)^[m] a)) (minimalPeriod (q P a m) (q P a m ((P : X → X)^[m] a))) ++
            back σ (Pp ++ s)) ++
          (Pp ++ s ++ walk (q P a m) (withPair act a ((P : X → X)^[m] a)) a
            (minimalPeriod (q P a m) a) ++ back σ (Pp ++ s))) := by
      rw [hwx]
      refine cancels_trans (rebase hσ Pp s _) ?_
      rw [hts]
      refine cancels_trans (cancels_append_right (cancels_append_left (Pp ++ s) hsplit) _) ?_
      exact based_product hσ (Pp ++ s) _ _
    refine cancels_trans ?_ hnull
    refine cancels_append_left _ ?_
    have := cancels_append_right (cancels_symm hT) (l₂.flatMap fun e =>
      e.1 ++ walk P act e.2 (minimalPeriod P e.2) ++ back σ e.1)
    simpa [List.append_assoc] using this

end wordStep

/-! ## §12 — phase two, and the arrangement -/

section arrangement

open RET.Convergence.TheExchangesThatConnectMustReturn (cyc)

variable {X : Type*} [Fintype X] [DecidableEq X] {ρ σ : Perm X}
  (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x)
  (hχ : 2 * cyc (ρ * σ) + 2 * cyc ρ = Fintype.card X + 4)
include hσ2 hσ1 hχ

/-- **F — THE SPLIT STEP.** Taking any remaining pair as letters keeps the splitting state. -/
theorem splitInv_step {P : Perm X} {act : X → Bool} {xs : List (List X × X)}
    (I : SplitInv ρ σ P act xs) {a : X} (ha : act a = false) :
    ∃ xs', SplitInv ρ σ (P * swap a (σ a)) (withPair act a (σ a)) xs' := by
  have hab : a ≠ σ a := fun h => hσ1 a h.symm
  have hb : act (σ a) = false := by rw [I.symm]; exact ha
  obtain ⟨m, hmL, hbm⟩ := (sameCycle_iff_iterate P a (σ a)).mp (forced_same hσ2 hσ1 hχ I ha)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact hab hbm)
  have hQ : P * swap a (σ a) = q P a m := by unfold q; rw [hbm]
  have hw : withPair act a (σ a) = withPair act a ((P : X → X)^[m] a) := by rw [hbm]
  obtain ⟨xs', h1, h2, h3⟩ := words_step (σ := (σ : X → X)) hσ2 hm0 hmL hbm.symm ha
    (by rw [hbm]; exact hb) I.apart I.cover I.null
  refine ⟨xs', spec_step hσ2 I.spec ha hb, symm_step hσ2 I.symm a, ?_, ?_, ?_, ?_⟩
  · rw [forced_count hσ2 hσ1 hχ I ha, letters_step ha hb hab]; have := I.count; omega
  · rw [hQ]; exact h1
  · rw [hQ]; exact h2
  · rw [hQ, hw]; exact h3

/-- **F — PHASE TWO.** From any splitting state, taking every remaining pair as letters reaches the turn
after the crossing back, with every point a letter, keeping the state. -/
theorem phase_two : ∀ n (P : Perm X) (act : X → Bool) (xs : List (List X × X)),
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
      obtain ⟨xs', I'⟩ := splitInv_step hσ2 hσ1 hχ I ha
      exact ih _ _ _ I' (by rw [letters_step ha hb hab]; omega)

/-- **F (capstone of the construction) — THE ARRANGEMENT.** On a nonempty finite carrier connected by the
turn and an involutive crossing back with no fixed point, whose orbits count
`2·(passage) + 2·(turn) = carrier + 4`, there is a list of based flags of the passage — the turn after
the crossing back — with every point on the orbit of exactly one listed flag, whose based loops round
the passage, concatenated, cancel: each crossing against its own crossing back. -/
theorem the_arrangement [Nonempty X]
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y) :
    ∃ xs : List (List X × X),
      (xs.Pairwise fun e f => ¬ SameCycle (ρ * σ) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (ρ * σ) e.2 z) ∧
      Cancels (σ : X → X) (xs.flatMap fun e =>
        e.1 ++ walk (ρ * σ) (fun _ => true) e.2 (minimalPeriod (ρ * σ) e.2) ++ back (σ : X → X) e.1) [] := by
  obtain ⟨P, act, xs, I⟩ := splitInv_start hσ2 hσ1 hχ hconn
  have hle : letters act ≤ Fintype.card X := by
    unfold letters; exact (Finset.card_filter_le _ _).trans (by simp)
  have hcount := I.count
  obtain ⟨xs', I'⟩ := phase_two hσ2 hσ1 hχ ((Fintype.card X - letters act) / 2) P act xs I (by omega)
  exact ⟨xs', I'.apart, I'.cover, I'.null⟩

end arrangement

/-! ## §13 — at an interior vertex that closes once -/

section star

open RET.Convergence.TheExchangesThatConnectMustReturn (cyc)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (StarFlag Interior rho sigma passS sigma_sigma sigma_ne connected star_nonempty the_star_count
   inv_rho_sigma)
open RET.Convergence.TheStarsLoopsReturnIntoTheAmbient (ClosesOnce faceWord)
open RET.Convergence.TheStarsClosingOnceCountsTwo (closes_once_counts_two)

/-- **F — a visit lists the first `n` iterates in order.** -/
theorem visit_eq_range {X : Type*} (f : X → X) (x : X) (n : ℕ) :
    visit f x n = (List.range n).map fun i => f^[i] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [visit_succ, ih, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl

/-- **F — with every point a letter, a walk is the visit.** -/
theorem walk_all {X : Type*} (f : X → X) (x : X) (n : ℕ) : walk f (fun _ => true) x n = visit f x n := by
  unfold walk; exact List.filter_true _

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-- **F — THE STAR'S ARRANGEMENT.** At an interior vertex that closes once, there is a list of based flags
with every flag of the vertex on the passage orbit of exactly one listed flag — each edge cycle once —
whose loops, each a basing path, the edge cycle's word once round, and the return, concatenated, cancel:
each crossing against its own crossing back. -/
theorem the_star_arrangement (hI : Interior G v) (hc : ClosesOnce hI) :
    ∃ xs : List (List (StarFlag G v) × StarFlag G v),
      (xs.Pairwise fun e f => ¬ SameCycle (passS hI) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (passS hI) e.2 z) ∧
      Cancels (sigma hI : StarFlag G v → StarFlag G v)
        (xs.flatMap fun e => e.1 ++ faceWord hI e.2 ++ back (sigma hI : StarFlag G v → StarFlag G v) e.1)
        [] := by
  haveI := star_nonempty (G := G) (v := v)
  obtain ⟨h3, h2, -⟩ := the_star_count hI
  have hc2 := closes_once_counts_two hI hc
  have hχ : 2 * cyc ((rho (G := G) v)⁻¹ * sigma hI) + 2 * cyc (rho (G := G) v)⁻¹ =
      Fintype.card (StarFlag G v) + 4 := by
    rw [inv_rho_sigma, cyc_inv']; omega
  obtain ⟨xs, h1, h2', h3'⟩ := the_arrangement (ρ := (rho (G := G) v)⁻¹) (σ := sigma hI)
    (sigma_sigma hI) (sigma_ne hI) hχ (connected hI)
  rw [inv_rho_sigma] at h1 h2' h3'
  refine ⟨xs, h1, h2', ?_⟩
  have heq : (xs.flatMap fun e => e.1 ++ walk (passS hI) (fun _ => true) e.2
        (minimalPeriod (passS hI) e.2) ++ back (sigma hI : StarFlag G v → StarFlag G v) e.1) =
      xs.flatMap fun e => e.1 ++ faceWord hI e.2 ++ back (sigma hI : StarFlag G v → StarFlag G v) e.1 :=
    flatMap_congr_mem xs _ _ (fun e _ => by rw [walk_all, visit_eq_range]; rfl)
  rwa [heq] at h3'

end star

/-! ## Axiom footprint -/

#print axioms visit_add
#print axioms walk_add
#print axioms mem_visit
#print axioms visit_congr
#print axioms walk_congr_act
#print axioms period_eq
#print axioms iterate_inj
#print axioms iterate_ne_self
#print axioms iterate_ne_b
#print axioms q_apply_a
#print axioms q_apply_b
#print axioms q_apply_off
#print axioms exchange_twice
#print axioms along_far
#print axioms along_near
#print axioms orbit_from_a
#print axioms orbit_from_b
#print axioms period_a
#print axioms period_b
#print axioms walk_before
#print axioms walk_after_a
#print axioms walk_after_b
#print axioms iterate_off
#print axioms walk_off
#print axioms walk_q_a
#print axioms walk_q_b
#print axioms walk_merged
#print axioms cancels_pair
#print axioms cancels_append
#print axioms back_back
#print axioms path_then_back
#print axioms back_then_path
#print axioms rebase
#print axioms rot_rebase
#print axioms based_product
#print axioms based_null
#print axioms split_identity
#print axioms merge_identity
#print axioms mem_periodicPts_perm
#print axioms sameCycle_iff_iterate
#print axioms period_of_iterate_eq
#print axioms walk_from_iterate
#print axioms null_swap
#print axioms closed_null
#print axioms iterate_mul_swap_off
#print axioms cyc_inv'
#print axioms cyc_pos
#print axioms merge_run
#print axioms merge_reaches
#print axioms merge_early
#print axioms merge_period_gt
#print axioms merge_back
#print axioms merge_period
#print axioms merged_contains_a
#print axioms merged_contains_b
#print axioms merge_keeps
#print axioms merge_count
#print axioms mergeInv_start
#print axioms mergeInv_step
#print axioms exists_merging_pair
#print axioms phase_one
#print axioms sameCycle_off
#print axioms period_off
#print axioms rot_closed
#print axioms split_a_within
#print axioms split_b_within
#print axioms split_cover
#print axioms split_apart
#print axioms at_most_one_more'
#print axioms all_letters
#print axioms final_bound
#print axioms one_orbit
#print axioms splitInv_start
#print axioms forced_same
#print axioms forced_count
#print axioms spec_step
#print axioms symm_step
#print axioms letters_step
#print axioms flatMap_congr_mem
#print axioms words_step
#print axioms splitInv_step
#print axioms phase_two
#print axioms the_arrangement
#print axioms visit_eq_range
#print axioms walk_all
#print axioms the_star_arrangement

end RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles
