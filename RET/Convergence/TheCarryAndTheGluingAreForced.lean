/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCarryAndTheGluingAreForced — the iterated doubling's finite stages, and the passage's advance
  through them: every cell is a passage of the two legs, so an advance traversing the legs reads two
  advances one depth down as one and is determined by its step on the rungs; with the rung built as the
  returns the traversal takes to reach a closure, it is the carry

## The tower's finite stages

A doubling adjoins one binary, over the previous level's null address
(`TrinaryIsTheDepthTwoBitAddress.the_step_sits_over_the_previous_ambient`), and each leg is half the
rung (`TheLegsForceTheDoubling.two_legs_are_one_rung`). Iterating it, a position within one rung is read
at every depth by one bit — which half it lies in at that depth — and the whole family of readings is a
stream `Bits := ℕ → Bool`. Its depth-`k` **cell** is counted by the doubling's own recursion,
`2 · index + bit` (`cellIndex`); two streams agree to depth `k` exactly when their cells agree
(`cellIndex_eq_iff`). A **stage** at depth `k` is a rung count with a cell `< 2^k` (`Stage`); its
**count** is `rung · 2^k + cell` (`count`, injective). `next` is the carry's step written by cells: the
next cell, and after a rung's sink end the next rung's bedrock; it adds one to the count (`count_next`).

## The halves of a cell are its legs

One depth down, a cell splits into two halves, one per leg (`legHalf`); the index a leg contributes is
`1` exactly when the leg arrives at an end of the arrow (`halfIndex`, from
`TheTwoLegsAreTheMinimalBinary.Leg.arrival`). The forward leg is on the half holding the cell's first
sub-cell, the half at the source end from which it departs
(`the_half_at_the_source_end_is_the_departing_legs`). This orientation is the traversal's own in its
forward presentation: the index a leg contributes is the number of legs the traversal takes from the
closure before it (`halfIndex_counts_the_legs_since_the_closure`, §5b), and run on the traversal leaves
the closure, at the source, on the forward leg. The stages use the forward presentation's coordinates. In
the backward presentation, built from the backward run, the return leg is on the lower half, and the two
presentations are exchanged by the leg reversal (`the_presentations_are_exchanged_by_the_reversal`). Every stage
one depth down is a half of its cell on one leg (`exists_legHalf`). The leg departing from where a leg
arrives within, and the leg departing from the source end after a leg arrives at the sink end, are the
reversals (`the_departing_legs_are_the_reversals`).

## The legs' traversal of the halving tower

`stepOver σ` advances a stage: at depth `0` a stage is a whole rung, moved by `σ`; one depth down, it
advances to the half on its leg's reversal — in the same cell when its leg arrives within, and in the
advanced cell when its leg arrives at an end. A passage takes one return: of its two legs exactly one
arrives at an end (`returnsPerPassage_eq_one`). The **passage step** moves a rung by the returns of a
passage (`passageStep`), and the **legs' advance** is `legStep := stepOver passageStep`. It adds one to
the count at every depth (`count_legStep`), so it is `next` (`legStep_eq_next`); two of its steps one
depth down are one step (`stepOver_doubling`); it commutes with the rung shift (`legStep_shift`).

## The rung is built as the return count

The traversal of the legs is indexed by position (`legAtZ`): the forward leg leaves the source at
position `0`, each leg is followed by its reversal, and by the reversal principle (no forward traversal
without a reverse one) it runs back as well as on. The **returns taken** to reach position `j` are the
legs passed that arrive at an end, counted along the traversal (`returnsTo`). A **closure** is a position
at which the traversal is back at the source (`Closes`, exactly the even positions); a rung is the name
for a self-relational closure (the maintainer's definition), and one passage on from a closure is the
next closure (`the_next_closure`). A **built stage** is a closure and a cell, its rung the returns taken
to reach the closure (`BuiltStage`, `BuiltStage.rung`). Presenting a built stage by that count reaches
every stage exactly once (`BuiltStage.present_bijective`), so the rung coordinate of `Stage` is the return
count. On the built stages the passage moves the rung by the returns it takes
(`BuiltStage.the_passage_takes_its_returns`); it is the legs' advance at depth `0`
(`BuiltStage.present_passage_eq_legStep`). At depth `1` the stage at position `j` has count `j` and rung
the returns taken to reach `j` (`count_present_atPosition`, `rung_atPosition`), its half on the leg the
traversal takes there (`legOf_present_atPosition`), and the legs' advance is the traversal's next leg
(`the_traversal_is_the_legs_advance`).

The traversal has two presentations of one content. Run on, it leaves each closure on the forward leg,
and the forward leg is on the lower half (`the_forward_leg_is_on_the_lower_half_forward`). The backward
presentation is built from the backward run itself (`legBack`, `returnsBack`, `ClosesBack`,
`presentBack`). Run back, the traversal leaves each closure on the return leg, its returns are counted as
it runs, and the return leg is on the lower half (`the_return_leg_is_on_the_lower_half_backward`); there
the legs' advance is the backward run's next leg (`the_legs_advance_is_the_backward_run`). A separate
theorem relates the two: under the reflection `b ↦ −1 − b` they present the same leg, on reversed halves,
with the count and the rung reflected (`legBack_eq_legAtZ`,
`the_presentations_are_exchanged_by_the_reversal`). The stages `Stage` use the forward presentation's
coordinates.

## The advance

The passage's **advance** at depth `k` takes a stage to an outcome in `Option (Stage k ⊕ E)`: it may stop
(`none`), produce something from a basis `E` outside the stages (`inr`), or produce a stage (`inl`).
`TraversesTheLegs` collects four clauses: it never stops; it never produces anything from outside the
stages; a stage on a leg arriving within its cell advances to the half of that cell on the leg departing
from where its leg arrives; a stage on a leg arriving at its cell's sink end advances to the half, on the
leg departing from the source end, of the cell its cell advances to. `ForcedAdvance` adds that at depth
`0` the advance runs each closure of the traversal to the next
(`ForcedAdvance.the_closure_runs_to_the_next_closure`).

  > **`the_legs_determine_the_advance`** — an advance traversing the legs, whose step on the rungs is
  > `σ`, is `stepOver σ` at every depth; conversely `stepOver σ` traverses the legs for every `σ`
  > (`stepOver_traverses_the_legs`).

Given the other clauses, the clause on a leg arriving at the sink is equivalent to the doubling together
with the forward leg's half as the landing after a return leg
(`the_sink_clause_iff_doubling_and_forward_landing`): it is the self-similarity of the cells, each a
passage of the two legs (by the maintainer's K2) whose successor cell is its own advance. So under an advance traversing the legs
two advances one depth down read as one advance (`TraversesTheLegs.doubling`). The closure clause names
no number and no rung coordinate. It is, for every advance, the step by the returns of a passage
(`the_closure_clause_iff_rung_clause`); since the rung is built as the return count, given the closure
clause that step is a theorem (`ForcedAdvance.the_rung_counts_the_returns`), and its value `1` is
computed (`returnsPerPassage_eq_one`, `the_rung_clause_iff_forward_leg`). Given the other clauses, the
closure clause follows from the traversal's next leg at depth `1` (`the_closure_clause_of_the_next_leg`).
The closure clause is definitional: a rung is the name for a self-relational closure (the maintainer's
definition), and the passage's advance at depth `0` is defined as the run from a closure to the next
(`passageAtZero`). The field says the advance is that passage there
(`the_closure_clause_iff_the_passage`). An advance that skips a closure, such as the step by two rungs,
traverses the legs but is not a passage (§7). A forced advance moves the
rung count by one at depth
`0` (`ForcedAdvance.forward_leg`) and is the legs' advance (`the_advance_is_the_carry`); the within-cell
step, the passage of every sink end to the next bedrock, and that no two contents advance to one stage
are theorems (`ForcedAdvance.within_cell`, `the_sink_end_passes_to_the_next_bedrock`,
`ForcedAdvance.no_destruction`); and the legs' advance is a forced advance
(`legAdvance_is_a_forced_advance`).

Each clause does work (§7; the stoppage clause in `NoIterationOfTheCycleIsPrivileged`): over the step by
two rungs the legs' traversal traverses the legs and a completed passage lands two rungs up
(`the_rung_clause_is_load_bearing`); the advance keeping every stage on a leg arriving within meets the
other clauses (`the_within_clause_is_load_bearing`); the advance sending a leg arriving at the sink to
the next cell's return half meets the other clauses (`the_sink_clause_is_load_bearing`); the advance
sending a leg arriving at the sink to the forward half of its own cell meets every clause except the sink
clause's cell part (`the_sinks_cell_part_is_load_bearing`).

## Separation

A placed position `(n, a)` is read at depth `k` as the stage of its rung and its depth-`k` cell (`read`).
Two readings are **separated** when they are neither equal nor one carry step apart (`Separated`); not
separated is counts at most one apart (`not_separated_iff`). Two placed positions are **indistinct**
when no finite reading separates them (`Indistinct`).

No domain term occurs in any statement, and no definition or theorem uses `ℝ`. 0-sorry, no
`native_decide`.
-/

import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCarryAndTheGluingAreForced

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg End reverse_traversal_closes_iff_even
  departure_eq_some_iff leg_card)

/-! ## §1 — streams and their cells -/

/-- A position read at every depth of the iterated doubling: bit `i` is the half it lies in at depth
`i + 1`. -/
abbrev Bits := ℕ → Bool

/-- The **depth-`n` cell** a stream lies in, counted by the doubling's own recursion. -/
def cellIndex (a : Bits) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * cellIndex a n + (a n).toNat

theorem cellIndex_succ (a : Bits) (n : ℕ) :
    cellIndex a (n + 1) = 2 * cellIndex a n + (a n).toNat := rfl

theorem toNat_le_one (e : Bool) : e.toNat ≤ 1 := by cases e <;> simp

theorem cellIndex_lt (a : Bits) (n : ℕ) : cellIndex a n < 2 ^ n := by
  induction n with
  | zero => simp [cellIndex]
  | succ n ih =>
    rw [cellIndex_succ, pow_succ]
    have := toNat_le_one (a n)
    omega

theorem cellIndex_div_two (a : Bits) (n : ℕ) : cellIndex a (n + 1) / 2 = cellIndex a n := by
  rw [cellIndex_succ]
  have := toNat_le_one (a n)
  omega

theorem two_mul_add_bit {x y : ℕ} {e f : Bool} :
    2 * x + e.toNat = 2 * y + f.toNat ↔ x = y ∧ e = f := by
  cases e <;> cases f <;> simp <;> omega

/-- **F — two streams agree to depth `n` exactly when they lie in the same depth-`n` cell.** -/
theorem cellIndex_eq_iff (a b : Bits) (n : ℕ) :
    cellIndex a n = cellIndex b n ↔ ∀ i < n, a i = b i := by
  induction n with
  | zero => simp [cellIndex]
  | succ n ih =>
    rw [cellIndex_succ, cellIndex_succ, two_mul_add_bit, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

/-- The rung's bedrock: every half the lower one. -/
def bedrockBits : Bits := fun _ => false

/-- The rung's sink end: every half the upper one. -/
def sinkBits : Bits := fun _ => true

theorem cellIndex_bedrock (k : ℕ) : cellIndex bedrockBits k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cellIndex_succ, ih]; simp [bedrockBits]

theorem cellIndex_sink (k : ℕ) : cellIndex sinkBits k + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cellIndex_succ, pow_succ]; simp [sinkBits]; omega

theorem eq_bedrock_of_cells {b : Bits} (h : ∀ k, cellIndex b k = 0) : b = bedrockBits := by
  funext i
  exact (cellIndex_eq_iff b bedrockBits (i + 1)).mp (by rw [h, cellIndex_bedrock]) i (by omega)

theorem eq_sink_of_cells {a : Bits} (h : ∀ k, cellIndex a k + 1 = 2 ^ k) : a = sinkBits := by
  funext i
  exact (cellIndex_eq_iff a sinkBits (i + 1)).mp
    (by have h1 := h (i + 1); have h2 := cellIndex_sink (i + 1); omega) i (by omega)

/-! ## §2 — stages, and the carry's step -/

/-- A **stage** at depth `k`: a rung count and a cell of that rung. -/
@[ext] structure Stage (k : ℕ) where
  rung : ℤ
  cell : ℕ
  lt : cell < 2 ^ k

/-- The bedrock of rung `n` at depth `k`. -/
def bedrockAt (k : ℕ) (n : ℤ) : Stage k := ⟨n, 0, Nat.two_pow_pos k⟩

/-- The sink end of rung `n` at depth `k`: its last cell. -/
def sinkEndAt (k : ℕ) (n : ℤ) : Stage k := ⟨n, 2 ^ k - 1, by have := Nat.two_pow_pos k; omega⟩

/-- A depth-`(k+1)` stage read one depth up: the cell it lies in there. -/
def trunc {k : ℕ} (x : Stage (k + 1)) : Stage k :=
  ⟨x.rung, x.cell / 2, by have := x.lt; rw [pow_succ] at this; omega⟩

/-- The **carry's step**: the next cell, and after a rung's sink end the next rung's bedrock. -/
def next {k : ℕ} (x : Stage k) : Stage k :=
  if h : x.cell + 1 < 2 ^ k then ⟨x.rung, x.cell + 1, h⟩ else bedrockAt k (x.rung + 1)

theorem next_of_lt {k : ℕ} (x : Stage k) (h : x.cell + 1 < 2 ^ k) :
    next x = ⟨x.rung, x.cell + 1, h⟩ := dif_pos h

theorem next_of_not_lt {k : ℕ} (x : Stage k) (h : ¬ x.cell + 1 < 2 ^ k) :
    next x = bedrockAt k (x.rung + 1) := dif_neg h

/-- **F — the carry's step is injective.** -/
theorem next_injective {k : ℕ} : Function.Injective (@next k) := by
  intro x y hxy
  have hx := x.lt
  have hy := y.lt
  by_cases h1 : x.cell + 1 < 2 ^ k <;> by_cases h2 : y.cell + 1 < 2 ^ k
  · rw [next_of_lt x h1, next_of_lt y h2] at hxy
    simp only [Stage.mk.injEq] at hxy
    ext
    · exact hxy.1
    · omega
  · rw [next_of_lt x h1, next_of_not_lt y h2] at hxy
    simp [bedrockAt, Stage.ext_iff] at hxy
  · rw [next_of_not_lt x h1, next_of_lt y h2] at hxy
    simp [bedrockAt, Stage.ext_iff] at hxy
  · rw [next_of_not_lt x h1, next_of_not_lt y h2] at hxy
    simp [bedrockAt, Stage.ext_iff] at hxy
    ext
    · exact hxy
    · omega

/-- **F — two carry steps one depth down are one carry step.** -/
theorem next_doubling {k : ℕ} (x : Stage (k + 1)) : trunc (next (next x)) = next (trunc x) := by
  have hx := x.lt
  have hP := Nat.two_pow_pos k
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  rcases (show x.cell + 2 < 2 ^ (k + 1) ∨ x.cell + 2 = 2 ^ (k + 1) ∨ x.cell + 1 = 2 ^ (k + 1) by
    omega) with h | h | h
  · rw [next_of_lt x (by omega), next_of_lt _ (by simp only; omega),
      next_of_lt (trunc x) (by simp only [trunc]; omega)]
    ext
    · rfl
    · simp only [trunc]; omega
  · rw [next_of_lt x (by omega), next_of_not_lt _ (by simp only; omega),
      next_of_not_lt (trunc x) (by simp only [trunc]; omega)]
    ext <;> simp [trunc, bedrockAt]
  · rw [next_of_not_lt x (by omega), next_of_lt _ (by simp [bedrockAt]),
      next_of_not_lt (trunc x) (by simp only [trunc]; omega)]
    ext <;> simp [trunc, bedrockAt]

/-! ## §3 — counts, and separation -/

/-- A stage's **count**: its rung's cells, and its own. -/
def count {k : ℕ} (s : Stage k) : ℤ := s.rung * 2 ^ k + s.cell

theorem count_next {k : ℕ} (s : Stage k) : count (next s) = count s + 1 := by
  have hs := s.lt
  by_cases h : s.cell + 1 < 2 ^ k
  · rw [next_of_lt s h]; unfold count; push_cast; ring
  · rw [next_of_not_lt s h]
    have hc : (s.cell : ℤ) + 1 = 2 ^ k := by exact_mod_cast (show s.cell + 1 = 2 ^ k by omega)
    unfold count bedrockAt
    push_cast
    linear_combination -hc

theorem count_injective {k : ℕ} : Function.Injective (@count k) := by
  intro s t h
  unfold count at h
  have hP : (0 : ℤ) < 2 ^ k := by positivity
  have hs : (s.cell : ℤ) < 2 ^ k := by exact_mod_cast s.lt
  have ht : (t.cell : ℤ) < 2 ^ k := by exact_mod_cast t.lt
  have hs0 : (0 : ℤ) ≤ s.cell := by positivity
  have ht0 : (0 : ℤ) ≤ t.cell := by positivity
  have hr : s.rung = t.rung := by
    rcases lt_trichotomy s.rung t.rung with h1 | h1 | h1
    · have := mul_le_mul_of_nonneg_right (show s.rung + 1 ≤ t.rung by omega) hP.le
      nlinarith
    · exact h1
    · have := mul_le_mul_of_nonneg_right (show t.rung + 1 ≤ s.rung by omega) hP.le
      nlinarith
  ext
  · exact hr
  · rw [hr] at h
    exact_mod_cast (by linarith : (s.cell : ℤ) = t.cell)

/-- Two readings are **separated** when they are neither equal nor one carry step apart. -/
def Separated {k : ℕ} (s t : Stage k) : Prop := s ≠ t ∧ next s ≠ t ∧ next t ≠ s

/-- **F — not separated is counts at most one apart.** -/
theorem not_separated_iff {k : ℕ} (s t : Stage k) :
    ¬ Separated s t ↔ count s - count t ≤ 1 ∧ count t - count s ≤ 1 := by
  unfold Separated
  constructor
  · intro h
    by_cases h1 : s = t
    · subst h1; constructor <;> linarith
    by_cases h2 : next s = t
    · subst h2; rw [count_next]; constructor <;> linarith
    by_cases h3 : next t = s
    · subst h3; rw [count_next]; constructor <;> linarith
    exact (h ⟨h1, h2, h3⟩).elim
  · rintro ⟨h1, h2⟩ ⟨n1, n2, n3⟩
    rcases (show count s = count t ∨ count t = count s + 1 ∨ count s = count t + 1 by omega)
      with e | e | e
    · exact n1 (count_injective e)
    · exact n2 (count_injective (by rw [count_next, e]))
    · exact n3 (count_injective (by rw [count_next, e]))

/-- A placed position's **reading** at depth `k`: its rung, and its depth-`k` cell. -/
def read (k : ℕ) (x : ℤ × Bits) : Stage k := ⟨x.1, cellIndex x.2 k, cellIndex_lt x.2 k⟩

theorem count_read (k : ℕ) (x : ℤ × Bits) : count (read k x) = x.1 * 2 ^ k + cellIndex x.2 k := rfl

/-- Two placed positions are **indistinct** when no finite reading separates them. -/
def Indistinct (x y : ℤ × Bits) : Prop := ∀ k, ¬ Separated (read k x) (read k y)

/-- **F — indistinct is counts at most one apart at every depth.** -/
theorem indistinct_iff (x y : ℤ × Bits) :
    Indistinct x y ↔ ∀ k, (x.1 * 2 ^ k + cellIndex x.2 k) - (y.1 * 2 ^ k + cellIndex y.2 k) ≤ 1 ∧
      (y.1 * 2 ^ k + cellIndex y.2 k) - (x.1 * 2 ^ k + cellIndex x.2 k) ≤ 1 := by
  unfold Indistinct
  simp only [not_separated_iff, count_read]

/-! ## §4 — the halves of a cell are its legs -/

/-- The index a leg contributes to its half of a cell: `1` when it arrives at an end of the arrow,
`0` when it arrives within. -/
def halfIndex (l : Leg) : ℕ := l.arrival.isSome.toNat

@[simp] theorem halfIndex_forward : halfIndex Leg.forward = 0 := rfl
@[simp] theorem halfIndex_back : halfIndex Leg.back = 1 := rfl

theorem halfIndex_le_one (l : Leg) : halfIndex l ≤ 1 := by cases l <;> simp

@[simp] theorem arrival_forward : Leg.forward.arrival = none := rfl
@[simp] theorem arrival_back : Leg.back.arrival = some End.sink := rfl
@[simp] theorem departure_forward : Leg.forward.departure = some End.source := rfl
@[simp] theorem departure_back : Leg.back.departure = none := rfl

/-- **The half of the cell `p` on the leg `l`**: index `2 · cell + halfIndex l`. -/
def legHalf {k : ℕ} (p : Stage k) (l : Leg) : Stage (k + 1) :=
  ⟨p.rung, 2 * p.cell + halfIndex l, by
    have := p.lt; have := halfIndex_le_one l; rw [pow_succ]; omega⟩

/-- The leg a stage lies on within its cell: the return leg on the half of odd index. -/
def legOf {k : ℕ} (x : Stage (k + 1)) : Leg := if x.cell % 2 = 0 then Leg.forward else Leg.back

@[simp] theorem trunc_legHalf {k : ℕ} (p : Stage k) (l : Leg) : trunc (legHalf p l) = p := by
  have := halfIndex_le_one l
  ext
  · rfl
  · simp only [trunc, legHalf]; omega

@[simp] theorem legOf_legHalf {k : ℕ} (p : Stage k) (l : Leg) : legOf (legHalf p l) = l := by
  cases l <;> simp [legOf, legHalf, Nat.add_mod]

theorem legHalf_trunc_legOf {k : ℕ} (x : Stage (k + 1)) : legHalf (trunc x) (legOf x) = x := by
  ext
  · rfl
  · unfold legOf
    split_ifs with h <;> simp [legHalf, trunc] <;> omega

theorem legHalf_injective {k : ℕ} {p q : Stage k} {l m : Leg} (h : legHalf p l = legHalf q m) :
    p = q ∧ l = m := by
  have h1 := congrArg trunc h
  have h2 := congrArg legOf h
  simp only [trunc_legHalf, legOf_legHalf] at h1 h2
  exact ⟨h1, h2⟩

/-- **F — every stage one depth down is a half of its cell, on one leg.** -/
theorem exists_legHalf {k : ℕ} (x : Stage (k + 1)) : ∃ p l, x = legHalf p l :=
  ⟨trunc x, legOf x, (legHalf_trunc_legOf x).symm⟩

/-- **F — the half holding its cell's first sub-cell is the half of the leg departing from the source
end.** -/
theorem the_half_at_the_source_end_is_the_departing_legs {k : ℕ} (p : Stage k) (l : Leg) :
    (legHalf p l).cell = 2 * p.cell ↔ l.departure = some End.source := by
  cases l <;> simp [legHalf]

theorem count_legHalf {k : ℕ} (p : Stage k) (l : Leg) :
    count (legHalf p l) = 2 * count p + halfIndex l := by
  unfold count legHalf
  simp only
  push_cast
  ring

/-- Two legs: a leg other than `l` is `l`'s reversal. -/
theorem eq_reverse_of_ne {l m : Leg} (h : m ≠ l) : m = l.reverse := by
  cases l <;> cases m <;> simp_all

/-- **F — the leg departing from where the forward leg arrives is its reversal**, and the leg departing
from the source end is the reversal of the leg arriving at the sink end. -/
theorem the_departing_legs_are_the_reversals (l l' : Leg) :
    (l.arrival = none → l'.departure = l.arrival → l' = l.reverse) ∧
    (l.arrival = some End.sink → l'.departure = some End.source → l' = l.reverse) := by
  cases l <;> cases l' <;> simp

/-! ## §5 — the legs' traversal of the halving tower -/

/-- **The returns of a passage**: the number of the two legs that arrive at an end of the arrow. -/
def returnsPerPassage : ℕ := (Finset.univ.filter (fun l : Leg => l.arrival ≠ none)).card

/-- **F — a passage takes one return.** -/
theorem returnsPerPassage_eq_one : returnsPerPassage = 1 := by decide

/-- **The legs' traversal of the halving tower, over a step `σ` on the rungs.** At depth `0` a stage is
a whole rung, moved by `σ`. One depth down, a stage is a half of its cell on one leg; it advances to the
half on the reversed leg, of the same cell when its leg arrives within (`Leg.arrival = none`), and of the
advanced cell when its leg arrives at an end. -/
def stepOver (σ : ℤ → ℤ) : (k : ℕ) → Stage k → Stage k
  | 0, x => ⟨σ x.rung, 0, Nat.two_pow_pos 0⟩
  | k + 1, x =>
      legHalf (if (legOf x).arrival = none then trunc x else stepOver σ k (trunc x)) (legOf x).reverse

/-- **The passage step**: the rung count moved by the returns of a passage. -/
def passageStep (n : ℤ) : ℤ := n + returnsPerPassage

theorem passageStep_eq (n : ℤ) : passageStep n = n + 1 := by
  rw [passageStep, returnsPerPassage_eq_one]; push_cast; ring

/-- **The legs' advance.** -/
def legStep : (k : ℕ) → Stage k → Stage k := stepOver passageStep

theorem stepOver_legHalf {σ : ℤ → ℤ} {k : ℕ} (p : Stage k) (l : Leg) :
    stepOver σ (k + 1) (legHalf p l) =
      legHalf (if l.arrival = none then p else stepOver σ k p) l.reverse := by
  show legHalf (if (legOf (legHalf p l)).arrival = none then trunc (legHalf p l)
      else stepOver σ k (trunc (legHalf p l))) (legOf (legHalf p l)).reverse = _
  rw [legOf_legHalf, trunc_legHalf]

/-- **F — the legs' advance adds one to a stage's count, at every depth.** -/
theorem count_legStep : ∀ (k : ℕ) (x : Stage k), count (legStep k x) = count x + 1
  | 0, x => by
    have hx : x.cell = 0 := by have := x.lt; simp at this; omega
    show (passageStep x.rung) * 2 ^ 0 + (0 : ℕ) = x.rung * 2 ^ 0 + x.cell + 1
    rw [hx, passageStep_eq]; push_cast; ring
  | k + 1, x => by
    obtain ⟨p, l, rfl⟩ := exists_legHalf x
    show count (stepOver passageStep (k + 1) (legHalf p l)) = _
    rw [stepOver_legHalf]
    cases l
    · simp [count_legHalf]
    · simp only [arrival_back, reduceCtorEq, if_false, Leg.reverse_back, count_legHalf,
        halfIndex_forward, halfIndex_back]
      have := count_legStep k p
      unfold legStep at this
      rw [this]; ring

/-- **F — so the legs' advance is the carry's step**: two presentations, one step. -/
theorem legStep_eq_next (k : ℕ) (x : Stage k) : legStep k x = next x :=
  count_injective (by rw [count_legStep, count_next])

/-- **F — of a leg and its reversal, exactly one arrives within**, the other at an end. -/
theorem exactly_one_of_two_consecutive_legs_arrives_within (l : Leg) :
    (l.arrival = none ∧ l.reverse.arrival ≠ none) ∨ (l.arrival ≠ none ∧ l.reverse.arrival = none) := by
  cases l <;> simp

/-- **F — two advances one depth down are one advance**, over every step on the rungs. -/
theorem stepOver_doubling (σ : ℤ → ℤ) {k : ℕ} (x : Stage (k + 1)) :
    trunc (stepOver σ (k + 1) (stepOver σ (k + 1) x)) = stepOver σ k (trunc x) := by
  obtain ⟨p, l, rfl⟩ := exists_legHalf x
  rw [stepOver_legHalf, stepOver_legHalf, trunc_legHalf, trunc_legHalf]
  cases l <;> simp

theorem legStep_injective (k : ℕ) : Function.Injective (legStep k) := by
  intro x y h
  apply count_injective
  have := congrArg count h
  rw [count_legStep, count_legStep] at this
  linarith

/-- One rung up, at depth `k`. -/
def shiftStage {k : ℕ} (x : Stage k) : Stage k := ⟨x.rung + 1, x.cell, x.lt⟩

/-- **F — the legs' advance commutes with the rung shift**, at every depth. -/
theorem legStep_shift (k : ℕ) (x : Stage k) : legStep k (shiftStage x) = shiftStage (legStep k x) := by
  apply count_injective
  have hs : ∀ y : Stage k, count (shiftStage y) = count y + 2 ^ k := fun y => by
    unfold count shiftStage; push_cast; ring
  rw [count_legStep, hs, hs, count_legStep]; ring

/-! ## §5b — the stages built from the traversal: the rung is the return count -/

/-- **The leg at position `j` of the traversal of the legs.** The traversal leaves the source on the
forward leg at position `0`, and each leg is followed by its reversal
(`TheLegsForceTheDoubling.successor_is_legSwap`, `legSwap_eq_reverse`); there is no forward traversal
without a reverse one, so it is run on from the bedrock (`j ≥ 0`) and back (`j < 0`). -/
def legAtZ (j : ℤ) : Leg := Leg.reverse^[j.natAbs] Leg.forward

/-- **F — the traversal is at the forward leg exactly at an even position**
(`TheTwoLegsAreTheMinimalBinary.reverse_traversal_closes_iff_even`). -/
theorem legAtZ_eq_forward_iff (j : ℤ) : legAtZ j = Leg.forward ↔ Even j := by
  unfold legAtZ
  rw [reverse_traversal_closes_iff_even, Int.natAbs_even]

theorem legAtZ_eq (j : ℤ) : legAtZ j = if Even j then Leg.forward else Leg.back := by
  split_ifs with h
  · exact (legAtZ_eq_forward_iff j).mpr h
  · have := mt (legAtZ_eq_forward_iff j).mp h
    cases hl : legAtZ j
    · exact absurd hl this
    · rfl

/-- **F — each leg of the traversal is followed by its reversal**, run on or back. -/
theorem legAtZ_succ (j : ℤ) : legAtZ (j + 1) = (legAtZ j).reverse := by
  rw [legAtZ_eq, legAtZ_eq j]
  by_cases h : Even j
  · have : ¬ Even (j + 1) := by rw [Int.even_add_one]; exact not_not.mpr h
    simp [h, this]
  · have : Even (j + 1) := by rw [Int.even_add_one]; exact h
    simp [h, this]

/-- **The returns taken from the bedrock to position `j`**: the legs passed that arrive at an end of the
arrow, counted along the traversal — those passed going on to `j`, less those passed going back to it. -/
noncomputable def returnsTo (j : ℤ) : ℤ :=
  ((Finset.Ico 0 j).filter (fun i => (legAtZ i).arrival ≠ none)).card -
    ((Finset.Ico j 0).filter (fun i => (legAtZ i).arrival ≠ none)).card

theorem returnsTo_zero : returnsTo 0 = 0 := by simp [returnsTo]

/-- **F — one leg further, the returns grow by one exactly when that leg is a return.** -/
theorem returnsTo_succ (j : ℤ) :
    returnsTo (j + 1) = returnsTo j + if (legAtZ j).arrival ≠ none then 1 else 0 := by
  unfold returnsTo
  rcases le_or_gt 0 j with hj | hj
  · have e1 : Finset.Ico (j + 1) 0 = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have e2 : Finset.Ico j 0 = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have e3 : Finset.Ico 0 (j + 1) = insert j (Finset.Ico 0 j) := by
      ext i; simp [Finset.mem_Ico]; omega
    rw [e1, e2, e3, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; simp
    · simp
  · have e1 : Finset.Ico 0 (j + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have e2 : Finset.Ico 0 j = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have e3 : Finset.Ico j 0 = insert j (Finset.Ico (j + 1) 0) := by
      ext i; simp [Finset.mem_Ico]; omega
    rw [e1, e2, e3, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; ring
    · simp

/-- **The legs of a passage**: each of the two legs once (by the maintainer's K2, every cell is a passage
of the two legs). -/
def legsPerPassage : ℕ := Fintype.card Leg

theorem legsPerPassage_eq_two : legsPerPassage = 2 := leg_card

/-- **F — over the legs of a passage the traversal takes the passage's returns**, from every position. -/
theorem returnsTo_add_legs (j : ℤ) :
    returnsTo (j + legsPerPassage) = returnsTo j + returnsPerPassage := by
  rw [legsPerPassage_eq_two, returnsPerPassage_eq_one,
    show j + ((2 : ℕ) : ℤ) = j + 1 + 1 by push_cast; ring, returnsTo_succ, returnsTo_succ, legAtZ_succ]
  cases legAtZ j <;> simp

/-- **A closure of the traversal**: a position at which it is back at the source, its next leg departing
from there. A rung is the name for a self-relational closure (the maintainer's definition). -/
def Closes (j : ℤ) : Prop := (legAtZ j).departure = some End.source

instance : DecidablePred Closes := fun j =>
  inferInstanceAs (Decidable ((legAtZ j).departure = some End.source))

theorem closes_iff_even (j : ℤ) : Closes j ↔ Even j := by
  rw [Closes, departure_eq_some_iff, legAtZ_eq_forward_iff, and_iff_left rfl]

/-- **F — from a closure, the next closure is one passage on**: the next position does not close, and
the position past the passage's legs does. -/
theorem the_next_closure {j : ℤ} (h : Closes j) :
    ¬ Closes (j + 1) ∧ Closes (j + legsPerPassage) := by
  rw [closes_iff_even] at h ⊢
  rw [closes_iff_even, legsPerPassage_eq_two, Int.even_add_one]
  refine ⟨not_not.mpr h, ?_⟩
  push_cast; exact h.add even_two

/-- **F — `m` passages on (or back) from the bedrock, the traversal has taken `m` returns.** -/
theorem returnsTo_two_mul (m : ℤ) : returnsTo (2 * m) = m := by
  induction m using Int.induction_on with
  | zero => simpa using returnsTo_zero
  | succ m ih =>
    have := returnsTo_add_legs (2 * m)
    rw [legsPerPassage_eq_two, returnsPerPassage_eq_one] at this
    push_cast at this
    rw [show 2 * ((m : ℤ) + 1) = 2 * m + 2 by ring, this, ih]
  | pred m ih =>
    have := returnsTo_add_legs (2 * (-(m : ℤ) - 1))
    rw [legsPerPassage_eq_two, returnsPerPassage_eq_one] at this
    push_cast at this
    rw [show 2 * (-(m : ℤ) - 1) + 2 = 2 * -(m : ℤ) by ring, ih] at this
    linarith

theorem returnsTo_two_mul_add_one (m : ℤ) : returnsTo (2 * m + 1) = m := by
  rw [returnsTo_succ, returnsTo_two_mul, legAtZ_eq, if_pos (even_two_mul m)]; simp

/-- **A built stage** at depth `k`: a closure of the traversal, and a cell of the rung that closure
begins. Its rung is not stored; it is the number of returns the traversal takes to reach the closure
(`BuiltStage.rung`). -/
@[ext] structure BuiltStage (k : ℕ) where
  closure : ℤ
  closes : Closes closure
  cell : ℕ
  lt : cell < 2 ^ k

/-- **The rung of a built stage: the returns taken to reach its closure.** -/
noncomputable def BuiltStage.rung {k : ℕ} (x : BuiltStage k) : ℤ := returnsTo x.closure

/-- A built stage presented as a stage: its rung coordinate is the return count. -/
noncomputable def BuiltStage.present {k : ℕ} (x : BuiltStage k) : Stage k := ⟨x.rung, x.cell, x.lt⟩

theorem BuiltStage.closure_eq_two_mul_rung {k : ℕ} (x : BuiltStage k) : x.closure = 2 * x.rung := by
  obtain ⟨m, hm⟩ := (closes_iff_even _).mp x.closes
  rw [BuiltStage.rung, hm, ← two_mul, returnsTo_two_mul]

/-- The built stage of a stage: the closure `2 · rung` legs from the bedrock. -/
noncomputable def BuiltStage.ofStage {k : ℕ} (s : Stage k) : BuiltStage k :=
  ⟨2 * s.rung, (closes_iff_even _).mpr (even_two_mul _), s.cell, s.lt⟩

theorem BuiltStage.present_ofStage {k : ℕ} (s : Stage k) : (BuiltStage.ofStage s).present = s := by
  ext
  · show returnsTo (2 * s.rung) = s.rung; exact returnsTo_two_mul _
  · rfl

/-- **F — THE STAGES ARE THE BUILT STAGES**: presenting a built stage by its return count is one to one
and reaches every stage, so the rung coordinate of `Stage` is the return count of the traversal. -/
theorem BuiltStage.present_bijective (k : ℕ) : Function.Bijective (@BuiltStage.present k) := by
  refine ⟨fun x y h => ?_, fun s => ⟨BuiltStage.ofStage s, BuiltStage.present_ofStage s⟩⟩
  have hr : x.rung = y.rung := congrArg Stage.rung h
  have hc : x.cell = y.cell := congrArg Stage.cell h
  ext
  · rw [BuiltStage.closure_eq_two_mul_rung, BuiltStage.closure_eq_two_mul_rung, hr]
  · exact hc

/-- **The passage on the built stages**: the traversal run from a closure to its next closure
(`the_next_closure`), the cell kept. -/
def BuiltStage.passage {k : ℕ} (x : BuiltStage k) : BuiltStage k :=
  ⟨x.closure + legsPerPassage, (the_next_closure x.closes).2, x.cell, x.lt⟩

/-- **F — ON THE BUILT STAGES THE RUNG CLAUSE IS A THEOREM**: a passage moves the rung by the returns it
takes. -/
theorem BuiltStage.the_passage_takes_its_returns {k : ℕ} (x : BuiltStage k) :
    x.passage.rung = x.rung + returnsPerPassage :=
  returnsTo_add_legs x.closure

theorem BuiltStage.present_passage_zero (x : BuiltStage 0) :
    x.passage.present = bedrockAt 0 (x.present.rung + returnsPerPassage) := by
  have h0 : x.cell = 0 := by have := x.lt; simp at this; omega
  ext
  · exact x.the_passage_takes_its_returns
  · exact h0

/-- **F — the passage step is the built passage**: at depth `0`, the legs' advance is the traversal run
to its next closure. -/
theorem BuiltStage.present_passage_eq_legStep (x : BuiltStage 0) :
    x.passage.present = legStep 0 x.present := by
  rw [BuiltStage.present_passage_zero]; rfl

/-- **The depth-`1` built stage at position `j`**: the closure the leg at `j` belongs to, and the number
of legs taken since that closure. -/
noncomputable def atPosition (j : ℤ) : BuiltStage 1 :=
  if h : Closes j then ⟨j, h, 0, by norm_num⟩
  else ⟨j - 1, by
    rw [closes_iff_even] at h ⊢
    rw [Int.even_sub_one]; exact h, 1, by norm_num⟩

/-- **F — the count of the stage at position `j` is `j`.** -/
theorem count_present_atPosition (j : ℤ) : count (atPosition j).present = j := by
  unfold atPosition
  split_ifs with h
  · show returnsTo j * 2 ^ 1 + ((0 : ℕ) : ℤ) = j
    obtain ⟨m, rfl⟩ := (closes_iff_even _).mp h
    rw [← two_mul, returnsTo_two_mul]; push_cast; ring
  · show returnsTo (j - 1) * 2 ^ 1 + ((1 : ℕ) : ℤ) = j
    have h' : Even (j - 1) := by rw [closes_iff_even] at h; rw [Int.even_sub_one]; exact h
    obtain ⟨m, hm⟩ := h'
    rw [hm, ← two_mul, returnsTo_two_mul]; push_cast; omega

/-- **F — the rung of the stage at position `j` is the number of returns taken to reach `j`.** -/
theorem rung_atPosition (j : ℤ) : (atPosition j).rung = returnsTo j := by
  unfold atPosition
  split_ifs with h
  · rfl
  · show returnsTo (j - 1) = returnsTo j
    have h' : Even (j - 1) := by rw [closes_iff_even] at h; rw [Int.even_sub_one]; exact h
    obtain ⟨m, hm⟩ := h'
    rw [hm, ← two_mul, returnsTo_two_mul, show j = 2 * m + 1 by omega, returnsTo_two_mul_add_one]

/-- **F — every depth-`1` stage is the stage at one position of the traversal.** -/
theorem atPosition_surjective (s : Stage 1) : ∃ j, (atPosition j).present = s :=
  ⟨count s, count_injective (count_present_atPosition _)⟩

/-- **F — the half of the stage at position `j` is on the leg the traversal takes there.** -/
theorem legOf_present_atPosition (j : ℤ) : legOf (atPosition j).present = legAtZ j := by
  unfold atPosition
  split_ifs with h
  · rw [(legAtZ_eq_forward_iff j).mpr ((closes_iff_even j).mp h)]; rfl
  · have : legAtZ j = Leg.back := by
      rw [legAtZ_eq, if_neg (by rwa [closes_iff_even] at h)]
    rw [this]; rfl

/-- **F — THE ORIENTATION IS THE TRAVERSAL'S, IN THE FORWARD PRESENTATION**: the index a leg contributes
(`halfIndex`) is the number of legs the traversal takes from the closure before it. There the forward
leg's half is the lower one, because the traversal run on leaves the closure, at the source, on the
forward leg; run back it leaves on the return leg, and the mirror statement holds in the backward
presentation (`presentBack_cell`). -/
theorem halfIndex_counts_the_legs_since_the_closure (j : ℤ) :
    halfIndex (legAtZ j) = (atPosition j).cell := by
  rw [← legOf_present_atPosition]
  unfold atPosition
  split_ifs with h <;> rfl

/-- **F — the legs' advance at depth `1` is the traversal's next leg.** -/
theorem the_traversal_is_the_legs_advance (j : ℤ) :
    legStep 1 (atPosition j).present = (atPosition (j + 1)).present :=
  count_injective (by rw [count_legStep, count_present_atPosition, count_present_atPosition])

/-- **F — in the forward presentation the forward leg is on the lower half.** -/
theorem the_forward_leg_is_on_the_lower_half_forward (j : ℤ) :
    (atPosition j).cell = 0 ↔ legAtZ j = Leg.forward := by
  rw [← halfIndex_counts_the_legs_since_the_closure]
  cases legAtZ j <;> simp

/-- **F — reflecting a position reverses its leg**: the leg at `−1 − j` is the reversal of the leg at
`j`. -/
theorem legAtZ_reflect (j : ℤ) : legAtZ (-1 - j) = (legAtZ j).reverse := by
  have he : Even (-1 - j) ↔ ¬ Even j := by
    rw [Int.even_sub]; simp [Int.not_even_iff_odd]
  rw [legAtZ_eq, legAtZ_eq j]
  by_cases h : Even j
  · rw [if_neg (by rwa [he, not_not]), if_pos h]; rfl
  · rw [if_pos (he.mpr h), if_neg h]; rfl

/-- **F — reflecting a position reflects the returns taken**: `n ↦ −1 − n`. -/
theorem returnsTo_reflect (j : ℤ) : returnsTo (-1 - j) = -1 - returnsTo j := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' j
  · rw [show -1 - 2 * m = 2 * (-m - 1) + 1 by ring, returnsTo_two_mul_add_one, returnsTo_two_mul]; ring
  · rw [show -1 - (2 * m + 1) = 2 * (-m - 1) by ring, returnsTo_two_mul, returnsTo_two_mul_add_one]; ring

/-- **The backward run**: the leg at position `b` of the traversal run backward from the bedrock. Run
back, it leaves the closure on the return leg, and each leg is followed by its reversal. -/
def legBack (b : ℤ) : Leg := Leg.reverse^[b.natAbs] Leg.back

theorem legBack_eq (b : ℤ) : legBack b = if Even b then Leg.back else Leg.forward := by
  split_ifs with h
  · unfold legBack; rw [(reverse_traversal_closes_iff_even _ _).mpr (Int.natAbs_even.mpr h)]
  · have h' : Leg.reverse^[b.natAbs] Leg.back ≠ Leg.back :=
      mt (reverse_traversal_closes_iff_even _ _).mp (by rwa [Int.natAbs_even])
    unfold legBack
    cases hl : Leg.reverse^[b.natAbs] Leg.back
    · rfl
    · exact absurd hl h'

theorem legBack_succ (b : ℤ) : legBack (b + 1) = (legBack b).reverse := by
  rw [legBack_eq, legBack_eq b]
  by_cases h : Even b
  · have : ¬ Even (b + 1) := by rw [Int.even_add_one]; exact not_not.mpr h
    simp [h, this]
  · have : Even (b + 1) := by rw [Int.even_add_one]; exact h
    simp [h, this]

/-- **The returns taken by the backward run** to position `b`: the legs it passes that arrive at an end of
the arrow, counted as it runs. -/
noncomputable def returnsBack (b : ℤ) : ℤ :=
  ((Finset.Ico 0 b).filter (fun i => (legBack i).arrival ≠ none)).card -
    ((Finset.Ico b 0).filter (fun i => (legBack i).arrival ≠ none)).card

theorem returnsBack_succ (b : ℤ) :
    returnsBack (b + 1) = returnsBack b + if (legBack b).arrival ≠ none then 1 else 0 := by
  unfold returnsBack
  rcases le_or_gt 0 b with hj | hj
  · have e1 : Finset.Ico (b + 1) 0 = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have e2 : Finset.Ico b 0 = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have e3 : Finset.Ico 0 (b + 1) = insert b (Finset.Ico 0 b) := by
      ext i; simp [Finset.mem_Ico]; omega
    rw [e1, e2, e3, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; simp
    · simp
  · have e1 : Finset.Ico 0 (b + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have e2 : Finset.Ico 0 b = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have e3 : Finset.Ico b 0 = insert b (Finset.Ico (b + 1) 0) := by
      ext i; simp [Finset.mem_Ico]; omega
    rw [e1, e2, e3, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; ring
    · simp

theorem returnsBack_add_legs (b : ℤ) :
    returnsBack (b + legsPerPassage) = returnsBack b + returnsPerPassage := by
  rw [legsPerPassage_eq_two, returnsPerPassage_eq_one,
    show b + ((2 : ℕ) : ℤ) = b + 1 + 1 by push_cast; ring, returnsBack_succ, returnsBack_succ, legBack_succ]
  cases legBack b <;> simp

/-- **F — `m` passages into the backward run, it has taken `m` returns.** -/
theorem returnsBack_two_mul (m : ℤ) : returnsBack (2 * m) = m := by
  induction m using Int.induction_on with
  | zero => simp [returnsBack]
  | succ m ih =>
    have := returnsBack_add_legs (2 * m)
    rw [legsPerPassage_eq_two, returnsPerPassage_eq_one] at this
    push_cast at this
    rw [show 2 * ((m : ℤ) + 1) = 2 * m + 2 by ring, this, ih]
  | pred m ih =>
    have := returnsBack_add_legs (2 * (-(m : ℤ) - 1))
    rw [legsPerPassage_eq_two, returnsPerPassage_eq_one] at this
    push_cast at this
    rw [show 2 * (-(m : ℤ) - 1) + 2 = 2 * -(m : ℤ) by ring, ih] at this
    linarith

/-- **A closure of the backward run**: a position from which it leaves on the leg arriving at the sink,
run back from there. -/
def ClosesBack (b : ℤ) : Prop := (legBack b).arrival = some End.sink

instance : DecidablePred ClosesBack := fun b =>
  inferInstanceAs (Decidable ((legBack b).arrival = some End.sink))

theorem closesBack_iff_even (b : ℤ) : ClosesBack b ↔ Even b := by
  rw [ClosesBack, legBack_eq]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **The backward presentation** at depth `1`: the stage of backward position `b`, its rung the returns
the backward run takes to reach the closure before `b`, its cell the legs taken since that closure. -/
noncomputable def presentBack (b : ℤ) : Stage 1 :=
  if ClosesBack b then ⟨returnsBack b, 0, by norm_num⟩ else ⟨returnsBack (b - 1), 1, by norm_num⟩

/-- **F — in its own coordinates the backward presentation counts the backward run.** -/
theorem count_presentBack (b : ℤ) : count (presentBack b) = b := by
  unfold presentBack
  split_ifs with h
  · show returnsBack b * 2 ^ 1 + ((0 : ℕ) : ℤ) = b
    obtain ⟨m, rfl⟩ := (closesBack_iff_even _).mp h
    rw [← two_mul, returnsBack_two_mul]; push_cast; ring
  · show returnsBack (b - 1) * 2 ^ 1 + ((1 : ℕ) : ℤ) = b
    have h' : Even (b - 1) := by rw [closesBack_iff_even] at h; rw [Int.even_sub_one]; exact h
    obtain ⟨m, hm⟩ := h'
    rw [hm, ← two_mul, returnsBack_two_mul]; push_cast; omega

/-- **F — THE ORIENTATION IN THE BACKWARD PRESENTATION**: there the index of a leg is the index its
reversal contributes in the forward one. -/
theorem presentBack_cell (b : ℤ) : (presentBack b).cell = halfIndex (legBack b).reverse := by
  unfold presentBack
  split_ifs with h
  · rw [legBack_eq, if_pos ((closesBack_iff_even b).mp h)]; rfl
  · rw [legBack_eq, if_neg (by rwa [closesBack_iff_even] at h)]; rfl

/-- **F — in the backward presentation the return leg is on the lower half.** -/
theorem the_return_leg_is_on_the_lower_half_backward (b : ℤ) :
    (presentBack b).cell = 0 ↔ legBack b = Leg.back := by
  rw [presentBack_cell]; cases legBack b <;> simp

theorem legOf_presentBack (b : ℤ) : legOf (presentBack b) = (legBack b).reverse := by
  unfold legOf
  rw [presentBack_cell]; cases legBack b <;> simp

/-- **F — in the backward presentation the legs' advance is the backward run's next leg.** -/
theorem the_legs_advance_is_the_backward_run (b : ℤ) :
    legStep 1 (presentBack b) = presentBack (b + 1) :=
  count_injective (by rw [count_legStep, count_presentBack, count_presentBack])

/-- **F — the reflection relates the runs**: the backward run's leg at `b` is the forward traversal's leg
at `−1 − b`. -/
theorem legBack_eq_legAtZ (b : ℤ) : legBack b = legAtZ (-1 - b) := by
  rw [legAtZ_reflect]
  rw [legBack_eq, legAtZ_eq]
  by_cases h : Even b <;> simp [h]

theorem rung_presentBack (b : ℤ) : (presentBack b).rung = -1 - (atPosition (-1 - b)).rung := by
  rw [rung_atPosition]
  unfold presentBack
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' b
  · rw [if_pos ((closesBack_iff_even _).mpr (even_two_mul m))]
    show returnsBack (2 * m) = _
    rw [returnsBack_two_mul, show -1 - 2 * m = 2 * (-m - 1) + 1 by ring, returnsTo_two_mul_add_one]; ring
  · rw [if_neg (by rw [closesBack_iff_even, Int.even_add_one, not_not]; exact even_two_mul m)]
    show returnsBack (2 * m + 1 - 1) = _
    rw [show 2 * m + 1 - 1 = 2 * m by ring, returnsBack_two_mul,
      show -1 - (2 * m + 1) = 2 * (-m - 1) by ring, returnsTo_two_mul]; ring

/-- **F — THE TWO PRESENTATIONS ARE EXCHANGED BY THE REVERSAL.** The two views are built separately. Under
the reflection `b ↦ −1 − b` they present the same leg, on reversed halves, with the count and the rung
reflected (`c ↦ −1 − c`, `n ↦ −1 − n`). -/
theorem the_presentations_are_exchanged_by_the_reversal (b : ℤ) :
    legBack b = legAtZ (-1 - b) ∧
    legOf (presentBack b) = (legOf (atPosition (-1 - b)).present).reverse ∧
    count (presentBack b) = -1 - count (atPosition (-1 - b)).present ∧
    (presentBack b).rung = -1 - (atPosition (-1 - b)).rung := by
  refine ⟨legBack_eq_legAtZ b, ?_, ?_, rung_presentBack b⟩
  · rw [legOf_presentBack, legOf_present_atPosition, legBack_eq_legAtZ]
  · rw [count_presentBack, count_present_atPosition]; ring

theorem BuiltStage.ofStage_present {k : ℕ} (x : BuiltStage k) : BuiltStage.ofStage x.present = x :=
  (BuiltStage.present_bijective k).1 (BuiltStage.present_ofStage _)

/-- **The passage's advance at depth `0`, by definition.** A rung is the name for a self-relational
closure (the maintainer's definition), and a passage runs a closure to the next: at depth `0` the
passage's advance takes the stage of a closure to the stage of the next closure. -/
noncomputable def passageAtZero (s : Stage 0) : Stage 0 := (BuiltStage.ofStage s).passage.present

theorem passageAtZero_present (x : BuiltStage 0) : passageAtZero x.present = x.passage.present := by
  rw [passageAtZero, BuiltStage.ofStage_present]

/-- **F — the passage's advance at depth `0` is the legs' advance there.** -/
theorem passageAtZero_eq_legStep (s : Stage 0) : passageAtZero s = legStep 0 s := by
  rw [passageAtZero, BuiltStage.present_passage_eq_legStep, BuiltStage.present_ofStage]

/-! ## §6 — the advance -/

/-- **An advance traversing the legs through the halving tower.** -/
structure TraversesTheLegs (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) : Prop where
  /-- it never stops -/
  no_stoppage : ∀ k x, adv k x ≠ none
  /-- it never produces anything from outside the stages -/
  no_external_basis : ∀ k x e, adv k x ≠ some (Sum.inr e)
  /-- a stage on a leg arriving within its cell advances to the half of that cell on the leg departing
  from where its leg arrives -/
  the_leg_after_arriving_within : ∀ k (p : Stage k) (l l' : Leg), l.arrival = none →
    l'.departure = l.arrival → adv (k + 1) (legHalf p l) = some (Sum.inl (legHalf p l'))
  /-- a stage on a leg arriving at its cell's sink end advances to the half, on the leg departing from
  the source end, of the cell its cell advances to -/
  the_leg_after_arriving_at_the_sink : ∀ k (p q : Stage k) (l l' : Leg) (s : Stage (k + 1)),
    l.arrival = some End.sink → l'.departure = some End.source → adv k p = some (Sum.inl q) →
    adv (k + 1) (legHalf p l) = some (Sum.inl s) → s = legHalf q l'

/-- **A forced advance**: it traverses the legs, and at depth `0` it is the passage's advance, which by
definition runs each closure of the traversal to the next (`passageAtZero`). -/
structure ForcedAdvance (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) : Prop
    extends TraversesTheLegs E adv where
  /-- at depth `0` the advance is the passage: a stage is a whole rung, a rung is the name for a
  self-relational closure (the maintainer's definition), and the passage is defined as the run to the
  next closure (`passageAtZero`). This field says the advance is that passage
  (`the_closure_clause_iff_the_passage`). This is definitional: an advance that skips a
  closure, such as the step by two rungs (`the_rung_clause_is_load_bearing`), is not a passage. No number
  and no rung coordinate occur: the rung reached is the return count, so given the closure clause the
  step by the returns is a theorem (`ForcedAdvance.the_rung_counts_the_returns`). Given the other clauses
  it follows from the traversal's next leg at depth `1` (`the_closure_clause_of_the_next_leg`). -/
  the_closure_runs_to_the_next_closure : ∀ x : BuiltStage 0,
    adv 0 x.present = some (Sum.inl x.passage.present)

/-- **F — an advance traversing the legs always lands on a stage.** -/
theorem lands {E : Type} {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (h : TraversesTheLegs E adv) (k : ℕ) (x : Stage k) : ∃ s, adv k x = some (Sum.inl s) := by
  rcases hv : adv k x with _ | (s | e)
  · exact (h.no_stoppage k x hv).elim
  · exact ⟨s, rfl⟩
  · exact (h.no_external_basis k x e hv).elim

theorem stage_zero_eq (x : Stage 0) : x = bedrockAt 0 x.rung := by
  have := x.lt
  ext
  · rfl
  · simp only [bedrockAt]; simp at this; omega

/-- **F — the closure clause is the rung clause**, for every advance: running each closure to the next is
moving each rung by the returns of a passage. -/
theorem the_closure_clause_iff_rung_clause {E : Type}
    (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) :
    (∀ x : BuiltStage 0, adv 0 x.present = some (Sum.inl x.passage.present)) ↔
    (∀ n, adv 0 (bedrockAt 0 n) = some (Sum.inl (bedrockAt 0 (n + returnsPerPassage)))) := by
  constructor
  · intro h n
    have := h (BuiltStage.ofStage (bedrockAt 0 n))
    rwa [BuiltStage.present_passage_zero, BuiltStage.present_ofStage] at this
  · intro h x
    rw [BuiltStage.present_passage_zero, stage_zero_eq x.present]
    exact h _

/-- **F — the closure clause is the passage's advance at depth `0`**, for every advance. -/
theorem the_closure_clause_iff_the_passage {E : Type}
    (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) :
    (∀ x : BuiltStage 0, adv 0 x.present = some (Sum.inl x.passage.present)) ↔
    (∀ s : Stage 0, adv 0 s = some (Sum.inl (passageAtZero s))) := by
  constructor
  · intro h s
    rw [← BuiltStage.present_ofStage s, passageAtZero_present]; exact h _
  · intro h x
    rw [h, passageAtZero_present]

/-- **F — THE RUNG STEP IS THE RETURN COUNT**: under a forced advance, given the closure clause, at depth
`0` a completed passage moves the rung by the returns it takes. The rung reached is built as the return count
(`BuiltStage.the_passage_takes_its_returns`). -/
theorem ForcedAdvance.the_rung_counts_the_returns {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)} (h : ForcedAdvance E adv) (n : ℤ) :
    adv 0 (bedrockAt 0 n) = some (Sum.inl (bedrockAt 0 (n + returnsPerPassage))) :=
  (the_closure_clause_iff_rung_clause adv).mp h.the_closure_runs_to_the_next_closure n

/-- **F — the closure clause follows from the traversal's next leg.** For an advance traversing the legs, if at
depth `1` it takes each stage to the stage of the traversal's next leg, then at depth `0` it runs each
closure to the next. -/
theorem the_closure_clause_of_the_next_leg {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)} (h : TraversesTheLegs E adv)
    (hnext : ∀ j, adv 1 (atPosition j).present = some (Sum.inl (atPosition (j + 1)).present)) :
    ∀ x : BuiltStage 0, adv 0 x.present = some (Sum.inl x.passage.present) := by
  intro x
  obtain ⟨q, hq⟩ := lands h 0 x.present
  have h0 : x.cell = 0 := by have := x.lt; simp at this; omega
  have hb : legHalf x.present Leg.back = (atPosition (x.closure + 1)).present := by
    apply count_injective
    rw [count_legHalf, count_present_atPosition, x.closure_eq_two_mul_rung]
    simp [count, BuiltStage.present, h0]
  have hf : legHalf x.passage.present Leg.forward =
      (atPosition (x.closure + 1 + 1)).present := by
    apply count_injective
    rw [count_legHalf, count_present_atPosition, x.closure_eq_two_mul_rung]
    have := x.the_passage_takes_its_returns
    rw [returnsPerPassage_eq_one] at this
    simp only [count, BuiltStage.present, halfIndex_forward, pow_zero, mul_one]
    rw [this]; push_cast
    have h0' : x.passage.cell = 0 := h0
    rw [h0']; push_cast; ring
  have hs := h.the_leg_after_arriving_at_the_sink 0 x.present q Leg.back Leg.forward
    (atPosition (x.closure + 1 + 1)).present rfl rfl hq (by rw [hb]; exact hnext _)
  rw [← hf] at hs
  rw [hq, (legHalf_injective hs).1]

/-- **F — THE LEGS DETERMINE THE ADVANCE FROM ITS STEP ON THE RUNGS.** An advance traversing the legs
whose step on the rungs is `σ` is `stepOver σ` at every depth. -/
theorem the_legs_determine_the_advance {E : Type} {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (h : TraversesTheLegs E adv) (σ : ℤ → ℤ)
    (hσ : ∀ n, adv 0 (bedrockAt 0 n) = some (Sum.inl (bedrockAt 0 (σ n)))) :
    ∀ k (x : Stage k), adv k x = some (Sum.inl (stepOver σ k x)) := by
  intro k
  induction k with
  | zero =>
    intro x
    rw [stage_zero_eq x, hσ]
    rfl
  | succ k ih =>
    intro x
    obtain ⟨p, l, rfl⟩ := exists_legHalf x
    rw [stepOver_legHalf]
    cases l
    · rw [if_pos arrival_forward, Leg.reverse_forward]
      exact h.the_leg_after_arriving_within k p Leg.forward Leg.back rfl rfl
    · rw [if_neg (by simp), Leg.reverse_back]
      obtain ⟨t, ht⟩ := lands h (k + 1) (legHalf p Leg.back)
      rw [ht, h.the_leg_after_arriving_at_the_sink k p _ Leg.back Leg.forward t rfl rfl (ih p) ht]

/-- **F — every advance traversing the legs has a step on the rungs.** -/
theorem exists_rung_step {E : Type} {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (h : TraversesTheLegs E adv) :
    ∃ σ : ℤ → ℤ, ∀ n, adv 0 (bedrockAt 0 n) = some (Sum.inl (bedrockAt 0 (σ n))) := by
  choose s hs using fun n => lands h 0 (bedrockAt 0 n)
  exact ⟨fun n => (s n).rung, fun n => by rw [hs n, ← stage_zero_eq]⟩

/-- **F — over an injective step on the rungs, the legs' traversal is injective at every depth.** -/
theorem stepOver_injective {σ : ℤ → ℤ} (hinj : Function.Injective σ) :
    ∀ k, Function.Injective (stepOver σ k)
  | 0 => fun x y hxy => by
    rw [stage_zero_eq x, stage_zero_eq y, hinj (congrArg Stage.rung hxy)]
  | k + 1 => fun x y hxy => by
    obtain ⟨p, l, rfl⟩ := exists_legHalf x
    obtain ⟨q, m, rfl⟩ := exists_legHalf y
    rw [stepOver_legHalf, stepOver_legHalf] at hxy
    obtain ⟨h1, h2⟩ := legHalf_injective hxy
    have hlm : l = m := by rw [← Leg.reverse_involutive l, h2, Leg.reverse_involutive]
    subst hlm
    by_cases hl : l.arrival = none
    · rw [if_pos hl, if_pos hl] at h1; rw [h1]
    · rw [if_neg hl, if_neg hl] at h1; rw [stepOver_injective hinj k h1]

/-- **F — CONVERSELY, over every step on the rungs, the legs' traversal traverses the legs.** -/
theorem stepOver_traverses_the_legs (σ : ℤ → ℤ) :
    TraversesTheLegs Empty (fun k x => some (Sum.inl (stepOver σ k x))) where
  no_stoppage k x := Option.some_ne_none _
  no_external_basis k x e := e.elim
  the_leg_after_arriving_within k p l l' hl hl' := by
    rw [(the_departing_legs_are_the_reversals l l').1 hl hl', stepOver_legHalf, if_pos hl]
  the_leg_after_arriving_at_the_sink k p q l l' s hl hl' hq hs := by
    simp only [Option.some.injEq, Sum.inl.injEq] at hq hs
    rw [← hs, ← hq, stepOver_legHalf, if_neg (by rw [hl]; simp),
      (the_departing_legs_are_the_reversals l l').2 hl hl']

/-- **F — the doubling follows from the self-similarity clause**: under an advance traversing the legs,
two advances one depth down read one depth up are one advance. Given the other clauses, the clause on a
leg arriving at the sink is equivalent to this doubling plus the forward-leg landing
(`the_sink_clause_iff_doubling_and_forward_landing`). -/
theorem TraversesTheLegs.doubling {E : Type} {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (h : TraversesTheLegs E adv) (k : ℕ) (x : Stage (k + 1)) (s t : Stage (k + 1))
    (hs : adv (k + 1) x = some (Sum.inl s)) (ht : adv (k + 1) s = some (Sum.inl t)) :
    adv k (trunc x) = some (Sum.inl (trunc t)) := by
  obtain ⟨σ, hσ⟩ := exists_rung_step h
  have hd := the_legs_determine_the_advance h σ hσ
  rw [hd] at hs ht ⊢
  have hs' := Sum.inl.inj (Option.some.inj hs)
  have ht' := Sum.inl.inj (Option.some.inj ht)
  rw [← ht', ← hs', stepOver_doubling]

/-- **F — the rung step's value is the return count**: under the rung clause a completed passage moves the
rung by one. The rung clause is equivalent to this step for every advance
(`the_rung_clause_iff_forward_leg`); for the legs' advance it holds by construction, and it agrees with
`ThePassageCountIsTheReturnCount`'s count
(`TheCarryBetweenLevelsHasModulusOneRung.the_rung_reached_is_the_carried_depth`). -/
theorem ForcedAdvance.forward_leg {E : Type} {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (h : ForcedAdvance E adv) (n : ℤ) :
    adv 0 (bedrockAt 0 n) = some (Sum.inl (bedrockAt 0 (n + 1))) := by
  rw [h.the_rung_counts_the_returns n, returnsPerPassage_eq_one]; rfl

/-- **F — the rung clause is the step by one**, for every advance: only the value of the passage's return
count is computed. -/
theorem the_rung_clause_iff_forward_leg {E : Type} (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)) :
    (∀ n, adv 0 (bedrockAt 0 n) = some (Sum.inl (bedrockAt 0 (n + returnsPerPassage)))) ↔
    (∀ n, adv 0 (bedrockAt 0 n) = some (Sum.inl (bedrockAt 0 (n + 1)))) := by
  rw [returnsPerPassage_eq_one]; rfl

/-- **F — THE SINK CLAUSE IS THE DOUBLING WITH THE FORWARD LANDING.** Given no stoppage, no external basis
and the clause on a leg arriving within, the clause on a leg arriving at the sink holds exactly when two
advances one depth down read as one advance and, after the return leg's half, the advance lands on a
forward leg's half. -/
theorem the_sink_clause_iff_doubling_and_forward_landing {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)} (hstop : ∀ k x, adv k x ≠ none)
    (hext : ∀ k x e, adv k x ≠ some (Sum.inr e))
    (hwl : ∀ k (p : Stage k) (l l' : Leg), l.arrival = none →
      l'.departure = l.arrival → adv (k + 1) (legHalf p l) = some (Sum.inl (legHalf p l'))) :
    (∀ k (p q : Stage k) (l l' : Leg) (s : Stage (k + 1)),
      l.arrival = some End.sink → l'.departure = some End.source → adv k p = some (Sum.inl q) →
      adv (k + 1) (legHalf p l) = some (Sum.inl s) → s = legHalf q l') ↔
    ((∀ k (x : Stage (k + 1)) s t, adv (k + 1) x = some (Sum.inl s) →
      adv (k + 1) s = some (Sum.inl t) → adv k (trunc x) = some (Sum.inl (trunc t))) ∧
     (∀ k (p : Stage k) s, adv (k + 1) (legHalf p Leg.back) = some (Sum.inl s) →
      legOf s = Leg.forward)) := by
  constructor
  · intro hsink
    let h : TraversesTheLegs E adv := ⟨hstop, hext, hwl, hsink⟩
    refine ⟨fun k x s t hs ht => h.doubling k x s t hs ht, fun k p s hs => ?_⟩
    obtain ⟨q, hq⟩ := lands h k p
    rw [hsink k p q Leg.back Leg.forward s rfl rfl hq hs, legOf_legHalf]
  · rintro ⟨hdbl, hland⟩ k p q l l' s hl hl' hq hs
    have hb : l = Leg.back := by cases l <;> simp_all
    have hf : l' = Leg.forward := by cases l' <;> simp_all
    subst hb hf
    have hd := hdbl k (legHalf p Leg.forward) _ s (hwl k p Leg.forward Leg.back rfl rfl) hs
    rw [trunc_legHalf, hq] at hd
    have hts : trunc s = q := (Sum.inl.inj (Option.some.inj hd)).symm
    rw [← legHalf_trunc_legOf s, hts, hland k p s hs]

/-- **F — SO THE ADVANCE IS THE CARRY, at every stage**: a forced advance is the legs' advance, which is
the carry's step. -/
theorem the_advance_is_the_carry {E : Type} {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (h : ForcedAdvance E adv) (k : ℕ) (x : Stage k) : adv k x = some (Sum.inl (next x)) := by
  rw [← legStep_eq_next]
  exact the_legs_determine_the_advance h.toTraversesTheLegs passageStep
    (fun n => h.the_rung_counts_the_returns n) k x

/-- **F — a forced advance reads two advances one depth down as one advance.** -/
theorem ForcedAdvance.doubling {E : Type} {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (h : ForcedAdvance E adv) (k : ℕ) (x : Stage (k + 1)) (s t : Stage (k + 1))
    (hs : adv (k + 1) x = some (Sum.inl s)) (ht : adv (k + 1) s = some (Sum.inl t)) :
    adv k (trunc x) = some (Sum.inl (trunc t)) :=
  h.toTraversesTheLegs.doubling k x s t hs ht

/-- **F — a forced advance sends no two contents to one stage.** -/
theorem ForcedAdvance.no_destruction {E : Type} {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (h : ForcedAdvance E adv) (k : ℕ) (x y s : Stage k) (hx : adv k x = some (Sum.inl s))
    (hy : adv k y = some (Sum.inl s)) : x = y := by
  rw [the_advance_is_the_carry h] at hx hy
  exact next_injective (Sum.inl.inj (Option.some.inj (hx.trans hy.symm)))

/-- **F — a forced advance steps to the next cell within a cell.** -/
theorem ForcedAdvance.within_cell {E : Type} {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)}
    (h : ForcedAdvance E adv) (k : ℕ) (x : Stage k) (hc : x.cell + 1 < 2 ^ k) :
    adv k x = some (Sum.inl ⟨x.rung, x.cell + 1, hc⟩) := by
  rw [the_advance_is_the_carry h, next_of_lt x hc]

/-- **F — THE SINK END PASSES TO THE NEXT BEDROCK.** Under a forced advance, at every depth, the sink
end of every rung advances to the next rung's bedrock. -/
theorem the_sink_end_passes_to_the_next_bedrock {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)} (h : ForcedAdvance E adv) :
    ∀ k n, adv k (sinkEndAt k n) = some (Sum.inl (bedrockAt k (n + 1))) := by
  intro k n
  rw [the_advance_is_the_carry h, next_of_not_lt]
  · rfl
  · simp only [sinkEndAt]; have := Nat.two_pow_pos k; omega

/-- The legs' advance, as an advance. -/
def legAdvance (k : ℕ) (x : Stage k) : Option (Stage k ⊕ Empty) := some (Sum.inl (legStep k x))

/-- **F — THE LEGS' ADVANCE IS A FORCED ADVANCE.** -/
theorem legAdvance_is_a_forced_advance : ForcedAdvance Empty legAdvance where
  toTraversesTheLegs := stepOver_traverses_the_legs passageStep
  the_closure_runs_to_the_next_closure x := by
    show some (Sum.inl (legStep 0 x.present)) = some (Sum.inl x.passage.present)
    rw [BuiltStage.present_passage_eq_legStep]

/-- The carry, as an advance. -/
def carryAdvance (k : ℕ) (x : Stage k) : Option (Stage k ⊕ Empty) := some (Sum.inl (next x))

/-- **F — the carry, written by cells, is a forced advance**: it is the legs' advance. -/
theorem next_is_a_forced_advance : ForcedAdvance Empty carryAdvance := by
  have h : carryAdvance = legAdvance := by
    funext k x; simp only [carryAdvance, legAdvance, legStep_eq_next]
  rw [h]; exact legAdvance_is_a_forced_advance

/-! ## §7 — each clause does work -/

/-- **F — the rung clause does work**: over the step by two rungs the legs' traversal traverses the
legs, and a completed passage from rung `0` lands on rung `2`, past the next closure: it skips a
closure, so it is not a passage. -/
theorem the_rung_clause_is_load_bearing :
    TraversesTheLegs Empty (fun k x => some (Sum.inl (stepOver (· + 2) k x))) ∧
    stepOver (· + 2) 0 (bedrockAt 0 0) = bedrockAt 0 2 :=
  ⟨stepOver_traverses_the_legs (· + 2), rfl⟩

/-- The advance keeping every stage on a leg arriving within, and otherwise the legs' advance. -/
def keepingStep : (k : ℕ) → Stage k → Stage k
  | 0, x => legStep 0 x
  | k + 1, x => if (legOf x).arrival = none then x else legHalf (keepingStep k (trunc x)) Leg.forward

/-- **F — the clause on a leg arriving within does work**: the advance keeping every stage on a leg
arriving within meets the clause on a leg arriving at the sink and the rung clause, and keeps the
forward leg's half of rung `0`'s cell. -/
theorem the_within_clause_is_load_bearing :
    (∀ k (p q : Stage k) (l l' : Leg) (s : Stage (k + 1)),
      l.arrival = some End.sink → l'.departure = some End.source → keepingStep k p = q →
      keepingStep (k + 1) (legHalf p l) = s → s = legHalf q l') ∧
    (∀ n, keepingStep 0 (bedrockAt 0 n) = bedrockAt 0 (n + returnsPerPassage)) ∧
    keepingStep 1 (legHalf (bedrockAt 0 0) Leg.forward) = legHalf (bedrockAt 0 0) Leg.forward ∧
    legHalf (bedrockAt 0 0) Leg.forward ≠ legHalf (bedrockAt 0 0) Leg.back := by
  refine ⟨fun k p q l l' s hl hl' hq hs => ?_, fun n => rfl, ?_, ?_⟩
  · have hb : l = Leg.back := by cases l <;> simp_all
    have hf : l' = Leg.forward := by cases l' <;> simp_all
    subst hb hf
    rw [← hs, ← hq]
    show (if (legOf (legHalf p Leg.back)).arrival = none then legHalf p Leg.back
      else legHalf (keepingStep k (trunc (legHalf p Leg.back))) Leg.forward) = _
    rw [legOf_legHalf, trunc_legHalf, if_neg (by simp)]
  · show (if (legOf (legHalf (bedrockAt 0 0) Leg.forward)).arrival = none then _ else _) = _
    rw [legOf_legHalf, if_pos arrival_forward]
  · intro h; exact Leg.forward_ne_back (legHalf_injective h).2

/-- The advance sending a stage on a leg arriving at the sink to the return leg's half of the next
cell, and otherwise the legs' advance. -/
def returningStep : (k : ℕ) → Stage k → Stage k
  | 0, x => legStep 0 x
  | k + 1, x => if (legOf x).arrival = none then legHalf (trunc x) Leg.back
      else legHalf (returningStep k (trunc x)) Leg.back

/-- **F — the clause on a leg arriving at the sink does work**: this advance meets the clause on a leg
arriving within and the rung clause, and from the return leg's half of rung `0`'s cell it lands on the
return leg's half of rung `1`'s. -/
theorem the_sink_clause_is_load_bearing :
    (∀ k (p : Stage k) (l l' : Leg), l.arrival = none → l'.departure = l.arrival →
      returningStep (k + 1) (legHalf p l) = legHalf p l') ∧
    (∀ n, returningStep 0 (bedrockAt 0 n) = bedrockAt 0 (n + returnsPerPassage)) ∧
    returningStep 1 (legHalf (bedrockAt 0 0) Leg.back) = legHalf (bedrockAt 0 1) Leg.back := by
  refine ⟨fun k p l l' hl hl' => ?_, fun n => rfl, ?_⟩
  · have hf : l = Leg.forward := by cases l <;> simp_all
    subst hf
    have hb : l' = Leg.back := by cases l' <;> simp_all
    subst hb
    show (if (legOf (legHalf p Leg.forward)).arrival = none then legHalf (trunc (legHalf p Leg.forward))
      Leg.back else _) = _
    rw [legOf_legHalf, if_pos arrival_forward, trunc_legHalf]
  · show (if (legOf (legHalf (bedrockAt 0 0) Leg.back)).arrival = none then _
      else legHalf (returningStep 0 (trunc (legHalf (bedrockAt 0 0) Leg.back))) Leg.back) = _
    rw [legOf_legHalf, if_neg (by simp), trunc_legHalf]
    congr 1

/-- The advance sending a stage on a leg arriving at the sink to the forward leg's half of its own cell,
and otherwise the legs' advance. -/
def wrappingStep : (k : ℕ) → Stage k → Stage k
  | 0, x => legStep 0 x
  | k + 1, x => if (legOf x).arrival = none then legHalf (trunc x) Leg.back
      else legHalf (trunc x) Leg.forward

/-- **F — the sink clause's cell part does work**: the advance wrapping back to its own cell meets the
clause on a leg arriving within, lands on a forward leg's half after a return leg, and meets the rung
clause; from the return leg's half of rung `0`'s cell it lands on the forward half of that cell, while
rung `0`'s cell advances to rung `1`'s. -/
theorem the_sinks_cell_part_is_load_bearing :
    (∀ k (p : Stage k) (l l' : Leg), l.arrival = none → l'.departure = l.arrival →
      wrappingStep (k + 1) (legHalf p l) = legHalf p l') ∧
    (∀ k (p : Stage k), legOf (wrappingStep (k + 1) (legHalf p Leg.back)) = Leg.forward) ∧
    (∀ n, wrappingStep 0 (bedrockAt 0 n) = bedrockAt 0 (n + returnsPerPassage)) ∧
    wrappingStep 1 (legHalf (bedrockAt 0 0) Leg.back) = legHalf (bedrockAt 0 0) Leg.forward ∧
    wrappingStep 0 (bedrockAt 0 0) = bedrockAt 0 1 ∧
    legHalf (bedrockAt 0 0) Leg.forward ≠ legHalf (bedrockAt 0 1) Leg.forward := by
  refine ⟨fun k p l l' hl hl' => ?_, fun k p => ?_, fun n => rfl, ?_, rfl, ?_⟩
  · have hf : l = Leg.forward := by cases l <;> simp_all
    subst hf
    have hb : l' = Leg.back := by cases l' <;> simp_all
    subst hb
    show (if (legOf (legHalf p Leg.forward)).arrival = none then
      legHalf (trunc (legHalf p Leg.forward)) Leg.back else _) = _
    rw [legOf_legHalf, if_pos arrival_forward, trunc_legHalf]
  · show legOf (if (legOf (legHalf p Leg.back)).arrival = none then
      legHalf (trunc (legHalf p Leg.back)) Leg.back
      else legHalf (trunc (legHalf p Leg.back)) Leg.forward) = _
    rw [legOf_legHalf, if_neg (by simp), legOf_legHalf]
  · show (if (legOf (legHalf (bedrockAt 0 0) Leg.back)).arrival = none then
      legHalf (trunc (legHalf (bedrockAt 0 0) Leg.back)) Leg.back
      else legHalf (trunc (legHalf (bedrockAt 0 0) Leg.back)) Leg.forward) = _
    rw [legOf_legHalf, if_neg (by simp), trunc_legHalf]
  · intro h
    have := congrArg Stage.rung (legHalf_injective h).1
    simp [bedrockAt] at this

/-! ## §8 — capstone -/

/-- **F (capstone) — the carry is forced, under the clauses.**
(i) An advance traversing the legs, whose step on the rungs is `σ`, is the legs' traversal over `σ` at
every depth, and reads two advances one depth down as one; over every step, the legs' traversal
traverses the legs.
(ii) A forced advance moves the rung count by one at depth `0` (the rung built as the return count),
passes every rung's sink end to the next
rung's bedrock, is the carry's step everywhere, and sends no two contents to one stage.
(iii) The legs' advance is a forced advance, and it is the carry's step.
(iv) Two readings are not separated exactly when their counts are at most one apart.
(v) The stages are the built stages, their rung the returns the traversal takes to reach a closure, and
a passage moves that rung by the returns it takes. -/
theorem the_carry_is_forced :
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)), TraversesTheLegs E adv →
      ∀ σ : ℤ → ℤ, (∀ n, adv 0 (bedrockAt 0 n) = some (Sum.inl (bedrockAt 0 (σ n)))) →
      ∀ k (x : Stage k), adv k x = some (Sum.inl (stepOver σ k x))) ∧
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)), TraversesTheLegs E adv →
      ∀ k (x : Stage (k + 1)) s t, adv (k + 1) x = some (Sum.inl s) →
      adv (k + 1) s = some (Sum.inl t) → adv k (trunc x) = some (Sum.inl (trunc t))) ∧
    (∀ σ : ℤ → ℤ, TraversesTheLegs Empty (fun k x => some (Sum.inl (stepOver σ k x)))) ∧
    (∀ (E : Type) (adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)), ForcedAdvance E adv →
      (∀ n, adv 0 (bedrockAt 0 n) = some (Sum.inl (bedrockAt 0 (n + 1)))) ∧
      (∀ k n, adv k (sinkEndAt k n) = some (Sum.inl (bedrockAt k (n + 1)))) ∧
      (∀ k (x : Stage k), adv k x = some (Sum.inl (next x))) ∧
      (∀ k (x y s : Stage k), adv k x = some (Sum.inl s) → adv k y = some (Sum.inl s) → x = y)) ∧
    ForcedAdvance Empty legAdvance ∧ (∀ k (x : Stage k), legStep k x = next x) ∧
    (∀ k (s t : Stage k), ¬ Separated s t ↔ count s - count t ≤ 1 ∧ count t - count s ≤ 1) ∧
    (∀ k, Function.Bijective (@BuiltStage.present k)) ∧
    (∀ k (x : BuiltStage k), x.passage.rung = x.rung + returnsPerPassage) :=
  ⟨fun _ _ h σ hσ => the_legs_determine_the_advance h σ hσ,
   fun _ _ h k x s t hs ht => h.doubling k x s t hs ht,
   stepOver_traverses_the_legs,
   fun _ _ h => ⟨h.forward_leg, the_sink_end_passes_to_the_next_bedrock h, the_advance_is_the_carry h,
     h.no_destruction⟩,
   legAdvance_is_a_forced_advance, legStep_eq_next, fun _ => not_separated_iff,
   BuiltStage.present_bijective, fun _ x => x.the_passage_takes_its_returns⟩

/-! ## Axiom footprint -/

#print axioms cellIndex_eq_iff
#print axioms the_half_at_the_source_end_is_the_departing_legs
#print axioms count_legHalf
#print axioms the_departing_legs_are_the_reversals
#print axioms returnsPerPassage_eq_one
#print axioms count_legStep
#print axioms legStep_eq_next
#print axioms exactly_one_of_two_consecutive_legs_arrives_within
#print axioms stepOver_doubling
#print axioms legStep_shift
#print axioms the_legs_determine_the_advance
#print axioms exists_rung_step
#print axioms stepOver_injective
#print axioms stepOver_traverses_the_legs
#print axioms TraversesTheLegs.doubling
#print axioms ForcedAdvance.forward_leg
#print axioms the_rung_clause_iff_forward_leg
#print axioms the_sink_clause_iff_doubling_and_forward_landing
#print axioms the_advance_is_the_carry
#print axioms returnsTo_add_legs
#print axioms returnsTo_two_mul
#print axioms the_next_closure
#print axioms BuiltStage.present_bijective
#print axioms BuiltStage.the_passage_takes_its_returns
#print axioms BuiltStage.present_passage_eq_legStep
#print axioms count_present_atPosition
#print axioms rung_atPosition
#print axioms halfIndex_counts_the_legs_since_the_closure
#print axioms the_traversal_is_the_legs_advance
#print axioms the_forward_leg_is_on_the_lower_half_forward
#print axioms the_return_leg_is_on_the_lower_half_backward
#print axioms presentBack_cell
#print axioms count_presentBack
#print axioms legBack_eq_legAtZ
#print axioms the_presentations_are_exchanged_by_the_reversal
#print axioms the_legs_advance_is_the_backward_run
#print axioms passageAtZero_eq_legStep
#print axioms the_closure_clause_iff_the_passage
#print axioms the_closure_clause_iff_rung_clause
#print axioms ForcedAdvance.the_rung_counts_the_returns
#print axioms the_closure_clause_of_the_next_leg
#print axioms ForcedAdvance.doubling
#print axioms ForcedAdvance.no_destruction
#print axioms ForcedAdvance.within_cell
#print axioms the_sink_end_passes_to_the_next_bedrock
#print axioms legAdvance_is_a_forced_advance
#print axioms next_is_a_forced_advance
#print axioms the_rung_clause_is_load_bearing
#print axioms the_within_clause_is_load_bearing
#print axioms the_sink_clause_is_load_bearing
#print axioms the_sinks_cell_part_is_load_bearing
#print axioms not_separated_iff
#print axioms indistinct_iff
#print axioms the_carry_is_forced

end RET.Convergence.TheCarryAndTheGluingAreForced
