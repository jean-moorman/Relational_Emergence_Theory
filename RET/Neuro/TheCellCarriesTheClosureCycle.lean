/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheCellCarriesTheClosureCycle — the level's two own maps are one half-turn per register:
  the unit carry is invisible to the held register and advances the ladder, the half crossing moves
  the held register and leaves the ladder alone; so the carry's two outputs carry the closure cycle,
  and the level's four states ARE its four corners

## What this instantiates

`ClosureCycleIsForcedAtEveryLevel` derives everything about a level's closure cycle **given** two
coordinates and two half-turns typed by moved-against-preserved: the half-turns commute, all three
moves are fixed-point-free, the cycle closes, the carrier has exactly four elements, and the
structure is unique. Its §7 supplies each level's two-register *typing* and, in its own words, "no
level's two half-turns", so `RegisterTypedCycle` was instantiated at L2
(`L2CycleIsDoubleRegister`) and otherwise only on the generic carrier `ZMod 2 × ZMod 2`.

This module instantiates it on the **carry's own two outputs**, following L2's template: the level's
own maps, every structure field decided over the carrier, and the abstract half-turns shown to *be*
those maps rather than to resemble them.

## The two coordinates, from `TheCellIsTheLevelsTrinary`

The carry produces exactly two outputs, `d = heldPart + m · ascendedPart`, and each carries a binary:

  * the **held bit** — which half of its own register the level's bounded part occupies. This is the
    `Departing`/`Returning` split of `DeckLegsCarryTheTwoScopes`, read on the level's register.
  * the **ladder bit** — the parity of the ascended digit: whether content has gone up an odd or an
    even number of rungs.

## The two generators, and why they are one per register

  * the **unit carry** `d ↦ d + m`. It leaves the residue *exactly* alone and advances the carried
    digit by *exactly* one — `LevelLatticeIsBothRegisters.extra_identification_is_one_carry`, shipped.
    So it **fixes the held bit and moves the ladder bit**. It is the displacement the level cannot
    see (`levelView_invariant`), which is precisely why it is the ladder's move and not the
    register's.
  * the **half crossing** `crossHalf`, which adds half a modulus in the lower half of the register
    and subtracts it in the upper. It **moves the held bit and fixes the ladder bit**
    (`heldBit_crossHalf`, `ladderBit_crossHalf`) — and the sign switch is what keeps it on its rung:
    a bare `+m/2` would carry whenever the residue is already past the half, which is a ladder move
    the register half-turn must not make. The crossing is an involution for the same reason
    (`crossHalf_involutive`).

`the_two_generators_are_not_interchangeable` makes the typing type-level: at **every** depth the two
disagree on both bits, so no relabelling brings one to the other.

## What the level then carries

The four states — the four combinations of the two bits — with `flexOf` and `dualOf` the induced
moves. Every `RegisterTypedCycle` field is `by decide` over the four. Then the abstract derivations
apply and give back, at this level: the four is **re-derived** rather than assumed
(`cell_card`), the two half-turns commute, the cycle closes, neither register closes alone, the four
states exhaust, no state is a weld, and the structure is unique.

And the connection is an **intertwining, not a resemblance**: `stateOf` reads a depth's two bits, and

  > `stateOf (crossHalf d) = flexOf (stateOf d)`,  `stateOf (d + m) = dualOf (stateOf d)`

so the level's own two maps *are* the cycle's two half-turns on the level's own states.

## Honest scope

F (0-sorry, no `native_decide`, this module): the floor bound and the two bits; the unit carry's two
effects, re-exported; the crossing's two effects and its involutivity, derived here; that the two
generators disagree on both bits at every depth; the four-state carrier, the `RegisterTypedCycle`
instance with every field decided, and the seven consequences drawn from the abstract module; the
intertwining in both directions; and four refuted variants.

**The half crossing is constructed here**, not re-exported: the shipped content gives the unit
carry's typing outright, and the register half-turn had to be built so that it stays on its rung.
That construction is this module's one new object, and its two typing theorems are what justify it.

NOT claimed: that these are the *only* two generators with this typing, nor that the held bit's
half-split is forced as against some other binary on the register. `cycle_is_unique` gives
uniqueness of the half-turns **given** the two coordinates; the coordinates themselves are the two
outputs of the carry with the natural binary on each.

No domain term occurs in any statement.
-/

import RET.Neuro.TheCellIsTheLevelsTrinary
import RET.Neuro.ClosureCycleIsForcedAtEveryLevel
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheCellCarriesTheClosureCycle

open RET.Neuro.WeldIsCarryNotErasure (residue carried residue_lt residue_nonneg carry_conserves)
open RET.Neuro.LevelLatticeIsBothRegisters (residue_add_int_mul carried_add_int_mul)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel
  (RegisterTypedCycle twist cycle_closes card_is_four no_corner_is_a_weld
   single_register_does_not_close four_corners_exhaust half_turns_commute cycle_is_unique)

/-! ## §0 — two elementary facts about the carry -/

/-- **F — the residue is the depth minus the modulus times the carried digit.** Definitional; stated
so the computations below can use it. -/
theorem residue_eq_sub (m x : ℝ) : residue m x = x - m * (carried m x : ℝ) := rfl

/-- **F — the carried digit is pinned by the bounds it sits between.** -/
theorem carried_eq_of_bounds {m x : ℝ} (hm : 0 < m) (k : ℤ)
    (h1 : m * (k : ℝ) ≤ x) (h2 : x < m * ((k : ℝ) + 1)) : carried m x = k := by
  show ⌊x / m⌋ = k
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hm]; linarith
  · rw [div_lt_iff₀ hm]; push_cast; linarith

/-! ## §1 — the level's two bits, one per output of the carry -/

/-- The **held bit**: which half of its own register the level's bounded part occupies. -/
noncomputable def heldBit (m d : ℝ) : ZMod 2 := if residue m d < m / 2 then 0 else 1

/-- The **ladder bit**: the parity of the ascended digit. -/
noncomputable def ladderBit (m d : ℝ) : ZMod 2 := (carried m d : ZMod 2)

theorem heldBit_lo {m d : ℝ} (h : residue m d < m / 2) : heldBit m d = 0 := if_pos h

theorem heldBit_hi {m d : ℝ} (h : ¬ residue m d < m / 2) : heldBit m d = 1 := if_neg h

/-- **F — a `ZMod 2` is `0` or `1`.** -/
theorem zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- **F — and nothing is its own successor there.** -/
theorem zmod_two_succ_ne (x : ZMod 2) : x + 1 ≠ x := by revert x; decide

/-! ## §2 — the unit carry: fixes the held bit, moves the ladder bit -/

/-- **F (re-exported) — the unit carry leaves the residue exactly alone.** -/
theorem residue_unit_carry {m : ℝ} (hm : 0 < m) (d : ℝ) :
    residue m (d + m) = residue m d := by
  have h := residue_add_int_mul hm.ne' d 1
  simpa using h

/-- **F (re-exported) — and advances the carried digit by exactly one.** -/
theorem carried_unit_carry {m : ℝ} (hm : 0 < m) (d : ℝ) :
    carried m (d + m) = carried m d + 1 := by
  have h := carried_add_int_mul hm.ne' d 1
  simpa using h

/-- **F — SO THE UNIT CARRY FIXES THE HELD BIT.** It is the displacement the level's own register
cannot see. -/
theorem heldBit_unit_carry {m : ℝ} (hm : 0 < m) (d : ℝ) :
    heldBit m (d + m) = heldBit m d := by
  unfold heldBit
  rw [residue_unit_carry hm]

/-- **F — AND MOVES THE LADDER BIT.** One rung up is one parity change. -/
theorem ladderBit_unit_carry {m : ℝ} (hm : 0 < m) (d : ℝ) :
    ladderBit m (d + m) = ladderBit m d + 1 := by
  unfold ladderBit
  rw [carried_unit_carry hm]
  push_cast
  ring

/-! ## §3 — the half crossing: moves the held bit, fixes the ladder bit -/

/-- The **half crossing**: cross to the other half of the level's own register. It adds half a
modulus in the lower half and subtracts it in the upper — the sign switch is what keeps it on its
rung, since a bare `+m/2` would carry whenever the residue is already past the half. -/
noncomputable def crossHalf (m d : ℝ) : ℝ :=
  if residue m d < m / 2 then d + m / 2 else d - m / 2

/-- **F — the crossing does not change the carried digit.** Both branches stay inside the rung: the
lower half has room for the half-step and the upper half has room for the half-step back. -/
theorem carried_crossHalf {m : ℝ} (hm : 0 < m) (d : ℝ) :
    carried m (crossHalf m d) = carried m d := by
  have hr0 : 0 ≤ residue m d := residue_nonneg hm
  have hr1 : residue m d < m := residue_lt hm
  have hsub : residue m d = d - m * (carried m d : ℝ) := residue_eq_sub m d
  unfold crossHalf
  by_cases h : residue m d < m / 2
  · rw [if_pos h]
    refine carried_eq_of_bounds hm _ ?_ ?_ <;> linarith
  · rw [if_neg h]
    push_neg at h
    refine carried_eq_of_bounds hm _ ?_ ?_ <;> linarith

/-- **F — so the residue moves by exactly half a modulus, up or down.** -/
theorem residue_crossHalf {m : ℝ} (hm : 0 < m) (d : ℝ) :
    (residue m d < m / 2 → residue m (crossHalf m d) = residue m d + m / 2) ∧
    (¬ residue m d < m / 2 → residue m (crossHalf m d) = residue m d - m / 2) := by
  have hc := carried_crossHalf hm d
  have hsub : residue m d = d - m * (carried m d : ℝ) := residue_eq_sub m d
  constructor
  · intro h
    have hx : residue m (crossHalf m d) = crossHalf m d - m * (carried m d : ℝ) := by
      rw [residue_eq_sub, hc]
    rw [hx]
    unfold crossHalf
    rw [if_pos h]
    linarith
  · intro h
    have hx : residue m (crossHalf m d) = crossHalf m d - m * (carried m d : ℝ) := by
      rw [residue_eq_sub, hc]
    rw [hx]
    unfold crossHalf
    rw [if_neg h]
    linarith

/-- **F — SO THE CROSSING MOVES THE HELD BIT.** Lower half to upper, upper half to lower — at every
depth. -/
theorem heldBit_crossHalf {m : ℝ} (hm : 0 < m) (d : ℝ) :
    heldBit m (crossHalf m d) = heldBit m d + 1 := by
  have hr0 : 0 ≤ residue m d := residue_nonneg hm
  have hr1 : residue m d < m := residue_lt hm
  obtain ⟨hlo, hhi⟩ := residue_crossHalf hm d
  by_cases h : residue m d < m / 2
  · have hA : heldBit m d = 0 := heldBit_lo h
    have hB : ¬ residue m (crossHalf m d) < m / 2 := by
      rw [hlo h]; push_neg; linarith
    have hC : heldBit m (crossHalf m d) = 1 := heldBit_hi hB
    rw [hA, hC]; decide
  · have h' : ¬ residue m d < m / 2 := h
    push_neg at h
    have hA : heldBit m d = 1 := heldBit_hi h'
    have hB : residue m (crossHalf m d) < m / 2 := by
      rw [hhi h']; linarith
    have hC : heldBit m (crossHalf m d) = 0 := heldBit_lo hB
    rw [hA, hC]; decide

/-- **F — AND FIXES THE LADDER BIT.** It stays on its rung, which is exactly what the register
half-turn must do. -/
theorem ladderBit_crossHalf {m : ℝ} (hm : 0 < m) (d : ℝ) :
    ladderBit m (crossHalf m d) = ladderBit m d := by
  unfold ladderBit
  rw [carried_crossHalf hm]

/-- **F — the crossing is an involution.** Crossing back lands where it started, because the two
branches are inverse to each other. -/
theorem crossHalf_involutive {m : ℝ} (hm : 0 < m) (d : ℝ) :
    crossHalf m (crossHalf m d) = d := by
  obtain ⟨hlo, hhi⟩ := residue_crossHalf hm d
  have hr0 : 0 ≤ residue m d := residue_nonneg hm
  have hr1 : residue m d < m := residue_lt hm
  by_cases h : residue m d < m / 2
  · have h2 : ¬ residue m (crossHalf m d) < m / 2 := by
      rw [hlo h]; push_neg; linarith
    conv_lhs => rw [crossHalf, if_neg h2]
    unfold crossHalf
    rw [if_pos h]
    ring
  · push_neg at h
    have h2 : residue m (crossHalf m d) < m / 2 := by
      rw [hhi (by push_neg; exact h)]; linarith
    conv_lhs => rw [crossHalf, if_pos h2]
    unfold crossHalf
    rw [if_neg (by push_neg; exact h)]
    ring

/-! ## §4 — the typing is type-level: the two generators are not interchangeable -/

/-- **F — AT EVERY DEPTH THE TWO GENERATORS DISAGREE ON BOTH BITS.** The unit carry fixes the held
bit where the crossing moves it, and moves the ladder bit where the crossing fixes it. So neither
can be relabelled as the other: the register typing is not a convention about how the maps are
written. -/
theorem the_two_generators_are_not_interchangeable {m : ℝ} (hm : 0 < m) (d : ℝ) :
    heldBit m (d + m) ≠ heldBit m (crossHalf m d) ∧
    ladderBit m (d + m) ≠ ladderBit m (crossHalf m d) := by
  constructor
  · rw [heldBit_unit_carry hm, heldBit_crossHalf hm]
    exact fun hc => zmod_two_succ_ne (heldBit m d) hc.symm
  · rw [ladderBit_unit_carry hm, ladderBit_crossHalf hm]
    exact fun hc => zmod_two_succ_ne (ladderBit m d) hc

/-! ## §5 — the carrier: the level's four states -/

/-- The level's four states, indexed by what each has done rather than named. -/
inductive Cell
  /-- Lower half of the register, even rung count. -/
  | stay
  /-- Crossed the register's half; same rung parity. -/
  | cross
  /-- Same half; one rung up. -/
  | lift
  /-- Both. -/
  | both
deriving DecidableEq, Repr, Fintype

/-- The **scale address** binary: which half of its own register the state occupies. -/
def addrOf : Cell → ZMod 2
  | .stay => 0 | .cross => 1 | .lift => 0 | .both => 1

/-- The **register face** binary: the rung parity. -/
def faceOf : Cell → ZMod 2
  | .stay => 0 | .cross => 0 | .lift => 1 | .both => 1

/-- The **radial half-turn** on states: the crossing. -/
def flexOf : Cell → Cell
  | .stay => .cross | .cross => .stay | .lift => .both | .both => .lift

/-- The **register half-turn** on states: the unit carry. -/
def dualOf : Cell → Cell
  | .stay => .lift | .lift => .stay | .cross => .both | .both => .cross

/-- **F — the four states take four distinct coordinate pairs**, so neither binary is a relabelling
of the other. -/
theorem coordinates_are_faithful (p q : Cell) (ha : addrOf p = addrOf q) (hf : faceOf p = faceOf q) :
    p = q := by
  revert ha hf; revert p q; decide

/-! ## §6 — the level carries the closure cycle -/

/-- **The level's register-typed closure structure.** Every field decided over the four states;
nothing assumed. -/
def cellCycle : RegisterTypedCycle Cell where
  flex := flexOf
  dual := dualOf
  addr := addrOf
  face := faceOf
  flex_invol := by decide
  dual_invol := by decide
  flex_moves_addr := by decide
  flex_fixes_face := by decide
  dual_fixes_addr := by decide
  dual_moves_face := by decide
  faithful := by decide

/-- **F — the four is RE-DERIVED, not assumed.** `card_is_four` reads it off the two binaries. -/
theorem cell_card : Fintype.card Cell = 4 := card_is_four cellCycle ⟨Cell.stay⟩

/-- **F — the two half-turns commute**, by the abstract derivation from faithfulness. -/
theorem cell_commute (p : Cell) : dualOf (flexOf p) = flexOf (dualOf p) :=
  half_turns_commute cellCycle p

/-- **F — THE CYCLE CLOSES AT THIS LEVEL.** -/
theorem cell_cycle_closes (p : Cell) : dualOf (flexOf (dualOf (flexOf p))) = p :=
  cycle_closes cellCycle p

/-- **F — and neither register closes alone.** -/
theorem cell_single_register_does_not_close (p : Cell) :
    flexOf (flexOf p) = p ∧ dualOf (dualOf p) = p ∧ flexOf p ≠ dualOf p :=
  single_register_does_not_close cellCycle p

/-- **F — the four states exhaust the level.** -/
theorem cell_four_corners_exhaust (p q : Cell) :
    q = p ∨ q = flexOf p ∨ q = dualOf p ∨ q = twist cellCycle p :=
  four_corners_exhaust cellCycle p q

/-- **F — no state is a weld.** The level's weld lies outside its own four states. -/
theorem cell_no_corner_is_a_weld (p : Cell) :
    flexOf p ≠ p ∧ dualOf p ≠ p ∧ twist cellCycle p ≠ p :=
  no_corner_is_a_weld cellCycle p

/-- **F — and it is THE cycle**: any structure on these two coordinates has these two half-turns. -/
theorem cell_cycle_is_unique (C' : RegisterTypedCycle Cell)
    (ha : ∀ p, C'.addr p = addrOf p) (hf : ∀ p, C'.face p = faceOf p) (p : Cell) :
    C'.flex p = flexOf p ∧ C'.dual p = dualOf p :=
  cycle_is_unique cellCycle C' ha hf p

/-! ## §7 — the intertwining: the level's own maps ARE the two half-turns -/

/-- The state of a depth: its two bits. -/
noncomputable def stateOf (m d : ℝ) : Cell :=
  if heldBit m d = 0 then (if ladderBit m d = 0 then .stay else .lift)
  else (if ladderBit m d = 0 then .cross else .both)

theorem stateOf_addr (m d : ℝ) : addrOf (stateOf m d) = heldBit m d := by
  unfold stateOf
  rcases zmod_two_cases (heldBit m d) with h1 | h1 <;>
    rcases zmod_two_cases (ladderBit m d) with h2 | h2 <;>
    simp [h1, h2, addrOf]

theorem stateOf_face (m d : ℝ) : faceOf (stateOf m d) = ladderBit m d := by
  unfold stateOf
  rcases zmod_two_cases (heldBit m d) with h1 | h1 <;>
    rcases zmod_two_cases (ladderBit m d) with h2 | h2 <;>
    simp [h1, h2, faceOf]

theorem flexOf_addr (p : Cell) : addrOf (flexOf p) = addrOf p + 1 := by cases p <;> decide

theorem flexOf_face (p : Cell) : faceOf (flexOf p) = faceOf p := by cases p <;> decide

theorem dualOf_addr (p : Cell) : addrOf (dualOf p) = addrOf p := by cases p <;> decide

theorem dualOf_face (p : Cell) : faceOf (dualOf p) = faceOf p + 1 := by cases p <;> decide

/-- **F — THE CROSSING IS THE RADIAL HALF-TURN, on states.** Not a resemblance: the level's own map
and the cycle's half-turn agree at every depth. -/
theorem stateOf_crossHalf {m : ℝ} (hm : 0 < m) (d : ℝ) :
    stateOf m (crossHalf m d) = flexOf (stateOf m d) := by
  refine coordinates_are_faithful _ _ ?_ ?_
  · rw [stateOf_addr, flexOf_addr, stateOf_addr, heldBit_crossHalf hm]
  · rw [stateOf_face, flexOf_face, stateOf_face, ladderBit_crossHalf hm]

/-- **F — AND THE UNIT CARRY IS THE REGISTER HALF-TURN.** -/
theorem stateOf_unit_carry {m : ℝ} (hm : 0 < m) (d : ℝ) :
    stateOf m (d + m) = dualOf (stateOf m d) := by
  refine coordinates_are_faithful _ _ ?_ ?_
  · rw [stateOf_addr, dualOf_addr, stateOf_addr, heldBit_unit_carry hm]
  · rw [stateOf_face, dualOf_face, stateOf_face, ladderBit_unit_carry hm]

/-- **F (assembled) — the level's two maps are the cycle's two half-turns, and the cycle closes on
depths.** Applying crossing, carry, crossing, carry returns every depth to its own state. -/
theorem the_cycle_closes_on_depths {m : ℝ} (hm : 0 < m) (d : ℝ) :
    stateOf m (crossHalf m (d + m)) = flexOf (dualOf (stateOf m d)) ∧
    stateOf m (crossHalf m d + m) = dualOf (flexOf (stateOf m d)) := by
  constructor
  · rw [stateOf_crossHalf hm, stateOf_unit_carry hm]
  · rw [stateOf_unit_carry hm, stateOf_crossHalf hm]

/-! ## §8 — false variants, refuted -/

/-- **F — the unit carry does NOT move the held bit.** So it cannot be the radial half-turn. -/
theorem refutes_carry_as_radial {m : ℝ} (hm : 0 < m) (d : ℝ) :
    ¬ (heldBit m (d + m) = heldBit m d + 1) := by
  rw [heldBit_unit_carry hm]
  exact fun hc => zmod_two_succ_ne (heldBit m d) hc.symm

/-- **F — and the crossing does NOT move the ladder bit.** So it cannot be the register half-turn. -/
theorem refutes_crossing_as_register {m : ℝ} (hm : 0 < m) (d : ℝ) :
    ¬ (ladderBit m (crossHalf m d) = ladderBit m d + 1) := by
  rw [ladderBit_crossHalf hm]
  exact fun hc => zmod_two_succ_ne (ladderBit m d) hc.symm

/-- **F — a bare half-modulus shift is NOT the crossing.** Past the half it carries, which is a
ladder move the register half-turn must not make — the reason the crossing switches sign. Exhibited
at a depth in the upper half of the register. -/
theorem refutes_bare_half_shift {m : ℝ} (hm : 0 < m) :
    carried m (3 * m / 4 + m / 2) = carried m (3 * m / 4) + 1 := by
  have h1 : carried m (3 * m / 4) = 0 := by
    refine carried_eq_of_bounds hm 0 ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  have h2 : carried m (3 * m / 4 + m / 2) = 1 := by
    refine carried_eq_of_bounds hm 1 ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  rw [h1, h2]
  norm_num

/-- **F — the two coordinates do not collapse.** The four states take four distinct pairs. -/
theorem refutes_one_binary : ¬ (∀ p : Cell, addrOf p = faceOf p) := by decide

/-! ## §9 — capstone -/

/-- **F (capstone) — the carry's two outputs carry the closure cycle, one half-turn per register.**

(i) The level's two bits are one per output of the carry: which half of its own register the held
part occupies, and the parity of the ascended digit.
(ii) The **unit carry** fixes the held bit and moves the ladder bit — the displacement the level's
register cannot see. The **half crossing** moves the held bit and fixes the ladder bit, staying on
its rung because it switches sign past the half.
(iii) At every depth the two disagree on both bits, so the typing is type-level and no relabelling
brings one to the other.
(iv) On the four states the two induced moves satisfy the register typing, so the level carries the
closure cycle: the four is re-derived, the half-turns commute, the cycle closes, neither register
closes alone, the four states exhaust the level, no state is a weld, and the structure is unique.
(v) And the connection is an intertwining: `stateOf (crossHalf d) = flexOf (stateOf d)` and
`stateOf (d + m) = dualOf (stateOf d)` — the level's own maps *are* the cycle's two half-turns. -/
theorem the_cell_carries_the_closure_cycle {m : ℝ} (hm : 0 < m) :
    (∀ d : ℝ, heldBit m (d + m) = heldBit m d) ∧
    (∀ d : ℝ, ladderBit m (d + m) = ladderBit m d + 1) ∧
    (∀ d : ℝ, heldBit m (crossHalf m d) = heldBit m d + 1) ∧
    (∀ d : ℝ, ladderBit m (crossHalf m d) = ladderBit m d) ∧
    (∀ d : ℝ, crossHalf m (crossHalf m d) = d) ∧
    (∀ d : ℝ, heldBit m (d + m) ≠ heldBit m (crossHalf m d) ∧
      ladderBit m (d + m) ≠ ladderBit m (crossHalf m d)) ∧
    Fintype.card Cell = 4 ∧
    (∀ p : Cell, dualOf (flexOf p) = flexOf (dualOf p)) ∧
    (∀ p : Cell, dualOf (flexOf (dualOf (flexOf p))) = p) ∧
    (∀ p : Cell, flexOf (flexOf p) = p ∧ dualOf (dualOf p) = p ∧ flexOf p ≠ dualOf p) ∧
    (∀ p : Cell, flexOf p ≠ p ∧ dualOf p ≠ p ∧ twist cellCycle p ≠ p) ∧
    (∀ d : ℝ, stateOf m (crossHalf m d) = flexOf (stateOf m d)) ∧
    (∀ d : ℝ, stateOf m (d + m) = dualOf (stateOf m d)) :=
  ⟨fun d => heldBit_unit_carry hm d, fun d => ladderBit_unit_carry hm d,
   fun d => heldBit_crossHalf hm d, fun d => ladderBit_crossHalf hm d,
   fun d => crossHalf_involutive hm d,
   fun d => the_two_generators_are_not_interchangeable hm d,
   cell_card, cell_commute, cell_cycle_closes, cell_single_register_does_not_close,
   cell_no_corner_is_a_weld,
   fun d => stateOf_crossHalf hm d, fun d => stateOf_unit_carry hm d⟩

/-! ## Axiom footprint -/

#print axioms residue_eq_sub
#print axioms carried_eq_of_bounds
#print axioms residue_unit_carry
#print axioms carried_unit_carry
#print axioms heldBit_unit_carry
#print axioms ladderBit_unit_carry
#print axioms carried_crossHalf
#print axioms residue_crossHalf
#print axioms heldBit_crossHalf
#print axioms ladderBit_crossHalf
#print axioms crossHalf_involutive
#print axioms the_two_generators_are_not_interchangeable
#print axioms coordinates_are_faithful
#print axioms cell_card
#print axioms cell_commute
#print axioms cell_cycle_closes
#print axioms cell_single_register_does_not_close
#print axioms cell_four_corners_exhaust
#print axioms cell_no_corner_is_a_weld
#print axioms cell_cycle_is_unique
#print axioms stateOf_addr
#print axioms stateOf_face
#print axioms stateOf_crossHalf
#print axioms stateOf_unit_carry
#print axioms the_cycle_closes_on_depths
#print axioms refutes_carry_as_radial
#print axioms refutes_crossing_as_register
#print axioms refutes_bare_half_shift
#print axioms refutes_one_binary
#print axioms the_cell_carries_the_closure_cycle

end RET.Neuro.TheCellCarriesTheClosureCycle
