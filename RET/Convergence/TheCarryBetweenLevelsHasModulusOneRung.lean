/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCarryBetweenLevelsHasModulusOneRung — the three non-reinforcing cells of a rung are two half-spans
  and a point, and one passage meets all three and carries once; a natural modulus `m` fires once per
  `m` completed passages, and among natural moduli (the domain, taken as the moduli counting closures) a
  modulus-`m` carry marks the closures at which it fires by a predicate on the rungs that is derived
  exactly when `m = 1`, and among positive real moduli exactly when `m ≤ 1`; below the rung, one depth
  up halves a stage's count

## Which reading each section uses

No section here reads a level as a count of rungs:

* §1 is about the positions **within one rung** (the cells on the rung's ruler);
* §2 is about **the rungs themselves**: the closure counts;
* §3 is about the **depths of the doubling below the rung** (the stages of
  `TheCarryAndTheGluingAreForced`).

## §1 — within the rung

At every carrier depth the bridge cell spans one point and has no extent (`bridge_span_is_a_point`,
`bridge_has_no_extent`; both by the definition of `span`). At the depth `½` — where cell reversal is the
ruler's ends' exchange (`TheThreeLivesWithinTheRung.reversal_is_the_ends_exchange_iff_half`) — the two leg
cells are the rung's halves and the three extents add to the rung's
(`the_cells_are_two_halves_and_a_point`); no depth makes the three non-reinforcing cells three pieces of
one positive extent (`no_depth_gives_three_equal_subclosures`). On rung `n` the within-rung position meets
every non-reinforcing cell while the carried count stays `n`, and at the sink end the count becomes
`n + 1` and the position rebases to `0` (`a_passage_traverses_the_three_cells_and_carries_once`).

## §2 — across rungs

`CarryFires m n`: the modulus-`m` carry (`WeldIsCarryNotErasure.carried`) changes at the closure from
rung `n` to rung `n + 1`; it is a predicate on the rungs, and `DerivedOnRungs` is
`NoClosureOfTheTowerIsTheLast`'s: carried by every map of the rungs commuting with the rung shift.

**Moduli that count closures.** Completed passages are counted by the returns the traversal takes
(`ThePassageCountIsTheReturnCount`). A passage takes one return, and that count is the returns taken by
the two-leg traversal from the source, the carried part of its depth
(`returnsPerPassage_is_the_return_count`); `j` advances of the legs' advance one depth down from rung
`0`'s forward half reach the rung `returnsTaken j`, the carried part of the traversal's depth
(`the_legs_advance_counts_the_returns`, `the_rung_reached_is_the_carried_depth`). The rung of the
stages is built as the returns the traversal takes (`TheCarryAndTheGluingAreForced.BuiltStage`), and
that count is this one: the two traversals take the same legs and count the same returns
(`legAtZ_eq_legAt`, `returnsTo_eq_returnsTaken`, `the_built_rung_is_the_carried_depth`). For a modulus `m : ℕ`,
`m > 0`, the modulus-`m` carried part of the depth after `k` legs is the number of returns taken divided
by `m` (`the_modulus_counts_the_returns`), and the modulus-`m` carry fires at the closure from rung `n`
exactly when `m` divides the returns taken by `n + 1` passages
(`carryFires_iff_the_returns_reach_a_multiple`). At `m = 1` the carry fires
at every closure (`carry_fires_at_every_rung`); at `m ≥ 2` it fires at the closure from rung `m − 1` and
not at the bedrock's (`carry_fires_at_the_last`, `carry_does_not_fire_at_the_bedrock`). So among natural
moduli, `CarryFires m` is derived exactly when `m = 1` (`derivedOnRungs_carryFires_iff`). That a natural
modulus fires once per `m` completed passages is proved; that the moduli counting closures are exactly
the natural ones is taken as the domain, not proved here.

**Real moduli.** For a real modulus `m > 0` the firing is derived exactly when `m ≤ 1`
(`derivedOnRungs_carryFires_real_iff`): below one rung the carry fires at every closure
(`carry_fires_at_every_rung_of_le_one`), past it not at the bedrock's and at the closure from rung
`⌈m⌉ − 1` (`carry_fires_at_the_ceiling_less_one`).

The stages below the rung are a different carrier: there the forced advance carries to the next rung at
the rung's last cell (`TheCarryAndTheGluingAreForced.the_advance_is_the_carry`).

## §3 — below the rung

One depth up, a stage's count is halved (`count_trunc`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheThreeLivesWithinTheRung
import RET.Convergence.NoClosureOfTheTowerIsTheLast
import RET.Convergence.ThePassageCountIsTheReturnCount

set_option linter.unusedVariables false

namespace RET.Convergence.TheCarryBetweenLevelsHasModulusOneRung

open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell ambientCell sourceCell sinkCell bridgeCell closureAt the_four_cells)
open RET.Convergence.TheThreeLivesWithinTheRung
  (span inRead outRead source_span sink_span bridge_span the_sink_end_is_the_next_bedrock)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)
open RET.Convergence.NoClosureOfTheTowerIsTheLast (DerivedOnRungs derivedOnRungs_iff_constant)

/-! ## §1 — within the rung: the cells' spans and extents -/

/-- **F — at every carrier depth the bridge cell spans a single point.** -/
theorem bridge_span_is_a_point (p : ℝ) : span p bridgeCell = {p} := by
  simp [span, bridgeCell, closureAt]

/-- The extent of a cell's span on the rung's ruler. -/
noncomputable def spanLength (p : ℝ) (c : Cell) : ℝ := outRead p c.2 - inRead p c.1

/-- **F — the bridge cell has no extent, at every depth.** -/
theorem bridge_has_no_extent (p : ℝ) : spanLength p bridgeCell = 0 := by
  simp [spanLength, bridgeCell, closureAt]

/-- **F — at the forced depth `½` the two leg cells are the rung's two halves and the bridge a
point; the three extents add to the rung's.** -/
theorem the_cells_are_two_halves_and_a_point :
    spanLength (1 / 2) sourceCell = 1 / 2 ∧ spanLength (1 / 2) sinkCell = 1 / 2 ∧
    spanLength (1 / 2) bridgeCell = 0 ∧ spanLength (1 / 2) ambientCell = 1 ∧
    spanLength (1 / 2) sourceCell + spanLength (1 / 2) bridgeCell + spanLength (1 / 2) sinkCell
      = spanLength (1 / 2) ambientCell := by
  simp [spanLength, sourceCell, sinkCell, bridgeCell, ambientCell, closureAt]
  norm_num

/-- **F — no carrier depth makes the three non-reinforcing cells three sub-closures of one positive
extent**: the bridge cell has none. -/
theorem no_depth_gives_three_equal_subclosures (p : ℝ) :
    ¬ (spanLength p sourceCell = spanLength p bridgeCell ∧
       spanLength p sinkCell = spanLength p bridgeCell ∧ 0 < spanLength p bridgeCell) := by
  rintro ⟨-, -, h⟩
  rw [bridge_has_no_extent] at h
  exact lt_irrefl 0 h

/-- **F — the position and count of the depth `n + x`, `0 ≤ x < 1`.** -/
theorem residue_carried_of_mem (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℤ) :
    residue 1 ((n : ℝ) + x) = x ∧ carried 1 ((n : ℝ) + x) = n := by
  have hf : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  have hfl : ⌊(n : ℝ) + x⌋ = n := by rw [Int.floor_intCast_add, hf, add_zero]
  constructor
  · unfold residue
    rw [div_one, hfl]; ring
  · unfold carried
    rw [div_one, hfl]

/-- **F — on rung `n` the carried count is `n` throughout the passage.** -/
theorem carried_on_the_rung (n : ℤ) (d : ℝ) (h0 : (n : ℝ) ≤ d) (h1 : d < n + 1) :
    carried 1 d = n := by
  unfold carried
  rw [div_one, Int.floor_eq_iff]
  exact ⟨h0, h1⟩

/-- **F — ONE PASSAGE MEETS EVERY NON-REINFORCING CELL.** Within rung `n`, before the carry, the
depth's within-rung position lies in each non-reinforcing cell's span somewhere. -/
theorem one_passage_meets_every_non_reinforcing_cell (n : ℤ) (c : Cell) (hc : c ≠ ambientCell) :
    ∃ d : ℝ, (n : ℝ) ≤ d ∧ d < n + 1 ∧ carried 1 d = n ∧ residue 1 d ∈ span (1 / 2) c := by
  rcases the_four_cells c with rfl | rfl | rfl | rfl
  · exact absurd rfl hc
  · obtain ⟨hr, hc'⟩ := residue_carried_of_mem (1 / 4) (by norm_num) (by norm_num) n
    refine ⟨n + 1 / 4, by linarith, by linarith, hc', ?_⟩
    rw [hr, source_span]; constructor <;> norm_num
  · obtain ⟨hr, hc'⟩ := residue_carried_of_mem (3 / 4) (by norm_num) (by norm_num) n
    refine ⟨n + 3 / 4, by linarith, by linarith, hc', ?_⟩
    rw [hr, sink_span]; constructor <;> norm_num
  · obtain ⟨hr, hc'⟩ := residue_carried_of_mem (1 / 2) (by norm_num) (by norm_num) n
    refine ⟨n + 1 / 2, by linarith, by linarith, hc', ?_⟩
    rw [hr, bridge_span]; rfl

/-- **F (assembled) — A PASSAGE IS A TRAVERSAL OF THE THREE CELLS AND ONE CARRY.** On rung `n` the
position meets every non-reinforcing cell while the carried count stays `n`; at the sink end the count
becomes `n + 1` and the position rebases to `0`. -/
theorem a_passage_traverses_the_three_cells_and_carries_once (n : ℤ) :
    (∀ c : Cell, c ≠ ambientCell →
      ∃ d : ℝ, (n : ℝ) ≤ d ∧ d < n + 1 ∧ carried 1 d = n ∧ residue 1 d ∈ span (1 / 2) c) ∧
    (∀ d : ℝ, (n : ℝ) ≤ d → d < n + 1 → carried 1 d = n) ∧
    carried 1 ((n : ℝ) + 1) = n + 1 ∧ residue 1 ((n : ℝ) + 1) = 0 := by
  refine ⟨one_passage_meets_every_non_reinforcing_cell n, carried_on_the_rung n, ?_, ?_⟩
  · exact (the_sink_end_is_the_next_bedrock n).2.1
  · have h := (the_sink_end_is_the_next_bedrock n).1
    rw [h]; simp

/-! ## §2 — across rungs: which moduli fire on a derived marking -/

/-- The carry **fires** at the closure from rung `n` to rung `n + 1`, at modulus `m`. -/
def CarryFires (m : ℝ) (n : ℤ) : Prop := carried m ((n : ℝ) + 1) ≠ carried m (n : ℝ)

/-- **F — at modulus one the carry fires at every closure.** -/
theorem carry_fires_at_every_rung (n : ℤ) : CarryFires 1 n := by
  unfold CarryFires carried
  rw [div_one, div_one, Int.floor_add_one, Int.floor_intCast]
  omega

/-- **F — at a modulus `m ≥ 2` it does not fire at the bedrock's closure.** -/
theorem carry_does_not_fire_at_the_bedrock (m : ℕ) (hm : 2 ≤ m) : ¬ CarryFires m 0 := by
  unfold CarryFires carried
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h1 : ⌊((0 : ℤ) + 1 : ℝ) / m⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hmpos]; push_cast; exact_mod_cast (by omega : 1 < m)
  have h0 : ⌊(((0 : ℤ) : ℝ)) / m⌋ = 0 := by simp
  rw [h1, h0]
  exact fun h => h rfl

/-- **F — and it fires at the closure from rung `m − 1`.** -/
theorem carry_fires_at_the_last (m : ℕ) (hm : 2 ≤ m) : CarryFires m ((m : ℤ) - 1) := by
  unfold CarryFires carried
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have e1 : ⌊((((m : ℤ) - 1 : ℤ) : ℝ) + 1) / m⌋ = 1 := by
    push_cast
    rw [show (m : ℝ) - 1 + 1 = m by ring, div_self hmpos.ne']
    simp
  have e2 : ⌊((((m : ℤ) - 1 : ℤ) : ℝ)) / m⌋ = 0 := by
    push_cast
    rw [Int.floor_eq_zero_iff]
    refine ⟨div_nonneg (by linarith) hmpos.le, ?_⟩
    rw [div_lt_one hmpos]; linarith
  rw [e1, e2]
  exact one_ne_zero

/-- **F — AMONG NATURAL MODULI, ONLY ONE RUNG FIRES ON A DERIVED MARKING.** For a modulus `m : ℕ`,
`m > 0` (each firing once per `m` completed passages, `carryFires_iff_the_returns_reach_a_multiple`; the
naturals as the moduli counting closures is the domain, not proved here), the marking of the closures
at which the modulus-`m` carry fires is carried by
every map of the rungs commuting with the rung shift exactly when `m = 1`. -/
theorem derivedOnRungs_carryFires_iff (m : ℕ) (hm : 0 < m) :
    DerivedOnRungs (CarryFires m) ↔ m = 1 := by
  rw [derivedOnRungs_iff_constant]
  constructor
  · intro h
    by_contra hne
    have h2 : 2 ≤ m := by omega
    exact carry_does_not_fire_at_the_bedrock m h2
      ((h ((m : ℤ) - 1) 0).mp (carry_fires_at_the_last m h2))
  · rintro rfl a b
    have e : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [e]
    exact ⟨fun _ => carry_fires_at_every_rung b, fun _ => carry_fires_at_every_rung a⟩

/-- **F — at a real modulus `0 < m ≤ 1` the carry fires at every closure.** -/
theorem carry_fires_at_every_rung_of_le_one (m : ℝ) (h0 : 0 < m) (h1 : m ≤ 1) (n : ℤ) :
    CarryFires m n := by
  unfold CarryFires carried
  intro heq
  have hk := Int.floor_le ((n : ℝ) / m)
  have hk2 := Int.lt_floor_add_one (((n : ℝ) + 1) / m)
  rw [heq] at hk2
  have e : ((n : ℝ) + 1) / m - (n : ℝ) / m = 1 / m := by field_simp; ring
  have : 1 ≤ 1 / m := by rw [le_div_iff₀ h0]; linarith
  linarith

/-- **F — at a real modulus `m > 1` the carry does not fire at the bedrock's closure and fires at the
closure from rung `⌈m⌉ − 1`.** -/
theorem carry_fires_at_the_ceiling_less_one (m : ℝ) (hm : 1 < m) :
    ¬ CarryFires m 0 ∧ CarryFires m (⌈m⌉ - 1) := by
  have hmpos : (0 : ℝ) < m := by linarith
  refine ⟨?_, ?_⟩
  · unfold CarryFires carried
    have h1 : ⌊((0 : ℤ) + 1 : ℝ) / m⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hmpos]; push_cast; linarith
    have h0 : ⌊(((0 : ℤ) : ℝ)) / m⌋ = 0 := by simp
    rw [h1, h0]
    exact fun h => h rfl
  · unfold CarryFires carried
    have hc1 : m ≤ (⌈m⌉ : ℝ) := Int.le_ceil m
    have hc2 : (⌈m⌉ : ℝ) < m + 1 := Int.ceil_lt_add_one m
    have e2 : ⌊((((⌈m⌉ - 1 : ℤ)) : ℝ)) / m⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      push_cast
      refine ⟨div_nonneg (by linarith) hmpos.le, ?_⟩
      rw [div_lt_one hmpos]; linarith
    have e1 : 1 ≤ ⌊((((⌈m⌉ - 1 : ℤ)) : ℝ) + 1) / m⌋ := by
      rw [Int.le_floor]
      push_cast
      rw [show ((⌈m⌉ : ℝ) - 1 + 1) = (⌈m⌉ : ℝ) by ring, le_div_iff₀ hmpos]
      linarith
    rw [e2]
    omega

/-- **F — AMONG POSITIVE REAL MODULI, THE FIRING IS DERIVED EXACTLY AT AND BELOW ONE RUNG.** -/
theorem derivedOnRungs_carryFires_real_iff (m : ℝ) (hm : 0 < m) :
    DerivedOnRungs (CarryFires m) ↔ m ≤ 1 := by
  rw [derivedOnRungs_iff_constant]
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    obtain ⟨h0, hl⟩ := carry_fires_at_the_ceiling_less_one m hne
    exact h0 ((h (⌈m⌉ - 1) 0).mp hl)
  · intro h1 a b
    exact ⟨fun _ => carry_fires_at_every_rung_of_le_one m hm h1 b,
      fun _ => carry_fires_at_every_rung_of_le_one m hm h1 a⟩

/-! ## §3 — below the rung: one depth up halves a stage's count -/

open RET.Convergence.TheCarryAndTheGluingAreForced (Stage count trunc)

/-- **F — one depth up, a stage's count is halved** (integer division by `2`). -/
theorem count_trunc {k : ℕ} (x : Stage (k + 1)) : count (trunc x) = count x / 2 := by
  unfold count trunc
  simp only
  rw [pow_succ, show x.rung * (2 ^ k * 2) = x.rung * 2 ^ k * 2 by ring]
  generalize x.rung * 2 ^ k = A
  omega

open RET.Convergence.TheCarryAndTheGluingAreForced
  (legStep legHalf bedrockAt returnsPerPassage returnsPerPassage_eq_one stepOver_legHalf arrival_forward)
open RET.Convergence.ThePassageCountIsTheReturnCount
  (legAt legAt_succ returnsTaken returnsTaken_even depth the_passage_count_is_the_return_count)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)

/-! ## §3b — the passage count is the return count -/

/-- **F — the returns of a passage are the returns taken by the two-leg traversal from the source,
which is the carried part of its depth.** -/
theorem returnsPerPassage_is_the_return_count :
    returnsPerPassage = returnsTaken 2 ∧ (returnsTaken 2 : ℤ) = carried 1 (depth 2) := by
  refine ⟨?_, (the_passage_count_is_the_return_count 2).symm⟩
  rw [returnsPerPassage_eq_one, show (2 : ℕ) = 2 * 1 from rfl, returnsTaken_even]

theorem returnsTaken_succ (j : ℕ) :
    returnsTaken (j + 1) = returnsTaken j + if legAt j = Leg.back then 1 else 0 := by
  unfold returnsTaken; rw [Finset.sum_range_succ]

/-- **F — THE LEGS' ADVANCE TRAVERSES THE PASSAGE, COUNTING ITS RETURNS.** From the forward leg's half
of rung `0`'s cell, `j` advances one depth down reach the half of rung `returnsTaken j` on the
traversal's `j`-th leg. -/
theorem the_legs_advance_counts_the_returns (j : ℕ) :
    (legStep 1)^[j] (legHalf (bedrockAt 0 0) Leg.forward) =
      legHalf (bedrockAt 0 (returnsTaken j)) (legAt j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, returnsTaken_succ, legAt_succ,
      RET.Convergence.TheLegsForceTheDoubling.legSwap_eq_reverse]
    show RET.Convergence.TheCarryAndTheGluingAreForced.stepOver _ (0 + 1) _ = _
    rw [stepOver_legHalf]
    generalize legAt j = l
    cases l
    · rw [if_pos arrival_forward]; simp
    · rw [if_neg (by simp), if_pos rfl]
      congr 1

/-- **F — so the rung the legs' advance reaches is the carried part of the traversal's depth.** -/
theorem the_rung_reached_is_the_carried_depth (j : ℕ) :
    ((legStep 1)^[j] (legHalf (bedrockAt 0 0) Leg.forward)).rung = carried 1 (depth j) := by
  rw [the_legs_advance_counts_the_returns, the_passage_count_is_the_return_count]; rfl

/-- **F — the two traversals take the same legs**: from the bedrock, the position-indexed traversal
building the rung (`TheCarryAndTheGluingAreForced.legAtZ`) takes the `j`-th leg of the traversal from the
source (`ThePassageCountIsTheReturnCount.legAt`). -/
theorem legAtZ_eq_legAt (j : ℕ) : RET.Convergence.TheCarryAndTheGluingAreForced.legAtZ j = legAt j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring,
      RET.Convergence.TheCarryAndTheGluingAreForced.legAtZ_succ, ih, legAt_succ,
      RET.Convergence.TheLegsForceTheDoubling.legSwap_eq_reverse]

/-- **F — the returns the built rung counts are the returns taken**, at every count of legs from the
bedrock. -/
theorem returnsTo_eq_returnsTaken (j : ℕ) :
    RET.Convergence.TheCarryAndTheGluingAreForced.returnsTo j = returnsTaken j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring,
      RET.Convergence.TheCarryAndTheGluingAreForced.returnsTo_succ, ih, returnsTaken_succ,
      legAtZ_eq_legAt]
    generalize legAt j = l
    cases l <;> simp

/-- **F — THE BUILT RUNG IS THE CARRIED DEPTH**: the rung of the depth-`1` stage at the `j`-th leg of the
traversal, built as the returns taken to reach it, is the carried part of the traversal's depth. -/
theorem the_built_rung_is_the_carried_depth (j : ℕ) :
    (RET.Convergence.TheCarryAndTheGluingAreForced.atPosition j).rung = carried 1 (depth j) := by
  rw [RET.Convergence.TheCarryAndTheGluingAreForced.rung_atPosition, returnsTo_eq_returnsTaken,
    the_passage_count_is_the_return_count]

/-! ## §3c — the modulus counts closures -/

theorem floor_add_div_natCast (r m : ℕ) (hm : 0 < m) (h : ℝ) (h0 : 0 ≤ h) (h1 : h < 1) :
    ⌊((r : ℝ) + h) / m⌋ = ((r / m : ℕ) : ℤ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hd := Nat.div_add_mod r m
  have ht := Nat.mod_lt r hm
  rw [Int.floor_eq_iff]
  simp only [Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ hmR]
    have : ((r / m : ℕ) : ℝ) * m ≤ r := by exact_mod_cast (by nlinarith [Nat.div_mul_le_self r m] :
      r / m * m ≤ r)
    linarith
  · rw [div_lt_iff₀ hmR]
    have : (r : ℝ) + 1 ≤ ((r / m : ℕ) + 1 : ℝ) * m := by
      have : r + 1 ≤ (r / m + 1) * m := by nlinarith
      exact_mod_cast this
    linarith

/-- **F — THE MODULUS-`m` CARRY COUNTS COMPLETED PASSAGES IN UNITS OF `m`.** At every count of legs from
the bedrock, the modulus-`m` carried part of the depth is the number of returns taken, divided by `m`. -/
theorem the_modulus_counts_the_returns (m : ℕ) (hm : 0 < m) (k : ℕ) :
    carried (m : ℝ) (depth k) = ((returnsTaken k / m : ℕ) : ℤ) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hd : depth (2 * n) = (n : ℝ) + 0 := by
      rw [RET.Convergence.ThePassageCountIsTheReturnCount.depth_even]; ring
    rw [returnsTaken_even]; unfold carried; rw [hd]
    exact floor_add_div_natCast n m hm 0 le_rfl one_pos
  · rw [RET.Convergence.ThePassageCountIsTheReturnCount.returnsTaken_odd]; unfold carried
    rw [RET.Convergence.ThePassageCountIsTheReturnCount.depth_odd]
    exact floor_add_div_natCast n m hm (1 / 2) (by norm_num) (by norm_num)

/-- **F — THE MODULUS-`m` CARRY FIRES EXACTLY WHEN THE COMPLETED PASSAGES REACH A MULTIPLE OF `m`.** At the
closure from rung `n` to rung `n + 1`, the modulus-`m` carry fires exactly when `m` divides the number of
returns taken by the traversal of `n + 1` passages. -/
theorem carryFires_iff_the_returns_reach_a_multiple (m : ℕ) (hm : 0 < m) (n : ℕ) :
    CarryFires m n ↔ m ∣ returnsTaken (2 * (n + 1)) := by
  have h1 : carried (m : ℝ) (((n : ℤ) : ℝ) + 1) = (((n + 1) / m : ℕ) : ℤ) := by
    have := the_modulus_counts_the_returns m hm (2 * (n + 1))
    rw [RET.Convergence.ThePassageCountIsTheReturnCount.depth_even, returnsTaken_even] at this
    push_cast at this ⊢; exact this
  have h0 : carried (m : ℝ) (((n : ℤ) : ℝ)) = ((n / m : ℕ) : ℤ) := by
    have := the_modulus_counts_the_returns m hm (2 * n)
    rw [RET.Convergence.ThePassageCountIsTheReturnCount.depth_even, returnsTaken_even] at this
    push_cast at this ⊢; exact this
  unfold CarryFires
  rw [h1, h0, returnsTaken_even, Ne, Nat.cast_inj]
  constructor
  · intro h
    by_contra hd
    apply h
    exact (Nat.succ_div_of_not_dvd hd)
  · intro hd h
    rw [Nat.succ_div_of_dvd hd] at h
    omega

/-! ## §4 — capstone -/

/-- **F (capstone) — the cells within a rung, the carry's modulus across rungs, the depths below.**
(i) At every depth the bridge cell spans one point; at `½` the cells are two half-rungs and a point.
(ii) On every rung the position meets each non-reinforcing cell while the count stays, and at the sink
end the count steps by one and the position rebases.
(iii) For a modulus `m : ℕ`, `m > 0`, the modulus-`m` carry fires at the closure from rung `n` exactly when
`m` divides the returns taken by `n + 1` passages, and its firing on the rungs is derived exactly when
`m = 1`; among positive real moduli, exactly when `m ≤ 1`.
(iv) One depth up, a stage's count is halved. -/
theorem the_carry_between_levels_has_modulus_one_rung :
    (∀ p : ℝ, span p bridgeCell = {p}) ∧
    (spanLength (1 / 2) sourceCell = 1 / 2 ∧ spanLength (1 / 2) sinkCell = 1 / 2 ∧
      spanLength (1 / 2) bridgeCell = 0) ∧
    (∀ n : ℤ, (∀ c : Cell, c ≠ ambientCell →
        ∃ d : ℝ, (n : ℝ) ≤ d ∧ d < n + 1 ∧ carried 1 d = n ∧ residue 1 d ∈ span (1 / 2) c) ∧
      carried 1 ((n : ℝ) + 1) = n + 1 ∧ residue 1 ((n : ℝ) + 1) = 0) ∧
    (∀ m : ℕ, 0 < m → ∀ n : ℕ, CarryFires m n ↔ m ∣ returnsTaken (2 * (n + 1))) ∧
    (∀ m : ℕ, 0 < m → (DerivedOnRungs (CarryFires m) ↔ m = 1)) ∧
    (∀ m : ℝ, 0 < m → (DerivedOnRungs (CarryFires m) ↔ m ≤ 1)) ∧
    (∀ (k : ℕ) (x : Stage (k + 1)), count (trunc x) = count x / 2) :=
  ⟨bridge_span_is_a_point,
   ⟨the_cells_are_two_halves_and_a_point.1, the_cells_are_two_halves_and_a_point.2.1,
    the_cells_are_two_halves_and_a_point.2.2.1⟩,
   fun n => ⟨(a_passage_traverses_the_three_cells_and_carries_once n).1,
     (a_passage_traverses_the_three_cells_and_carries_once n).2.2⟩,
   carryFires_iff_the_returns_reach_a_multiple, derivedOnRungs_carryFires_iff,
   derivedOnRungs_carryFires_real_iff,
   fun _ x => count_trunc x⟩

/-! ## Axiom footprint -/

#print axioms bridge_span_is_a_point
#print axioms bridge_has_no_extent
#print axioms the_cells_are_two_halves_and_a_point
#print axioms no_depth_gives_three_equal_subclosures
#print axioms residue_carried_of_mem
#print axioms carried_on_the_rung
#print axioms one_passage_meets_every_non_reinforcing_cell
#print axioms a_passage_traverses_the_three_cells_and_carries_once
#print axioms carry_fires_at_every_rung
#print axioms carry_does_not_fire_at_the_bedrock
#print axioms carry_fires_at_the_last
#print axioms derivedOnRungs_carryFires_iff
#print axioms carry_fires_at_every_rung_of_le_one
#print axioms carry_fires_at_the_ceiling_less_one
#print axioms derivedOnRungs_carryFires_real_iff
#print axioms count_trunc
#print axioms returnsPerPassage_is_the_return_count
#print axioms legAtZ_eq_legAt
#print axioms returnsTo_eq_returnsTaken
#print axioms the_built_rung_is_the_carried_depth
#print axioms the_legs_advance_counts_the_returns
#print axioms the_rung_reached_is_the_carried_depth
#print axioms the_modulus_counts_the_returns
#print axioms carryFires_iff_the_returns_reach_a_multiple
#print axioms the_carry_between_levels_has_modulus_one_rung

end RET.Convergence.TheCarryBetweenLevelsHasModulusOneRung
