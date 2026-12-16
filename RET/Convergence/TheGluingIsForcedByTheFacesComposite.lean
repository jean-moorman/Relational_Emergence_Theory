/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGluingIsForcedByTheFacesComposite — two cells meeting at a face read it as two signed steps; the
  composite of the two face units is at the ambient exactly when they are one step's two legs, and
  otherwise is the quarter-turn about the third step; the transition is that quarter-turn on its
  square, the square's centre fixed; it carries the one reading onto the other's other leg, agrees on the
  square with conjugation by the composite's lift; and the transitions are seven

## §0 — the doubling's unit, and the steps' products

The real unit is the doubling's unit on both sides, for every element (`one_mul'`, `mul_one'`). A step
squares to the real unit's negative and distinct steps anticommute (`step_sq`, `step_anticomm`); with
the flexible and alternative laws (`TheGluingFloorHoldsForEveryPair`) these carry every computation
below. Facts decided here range over the three steps or the six signed steps alone.

## §1 — the composite of two face readings

Two face readings `a`, `b` compose to `sunit a * sunit b`. The composite is at the ambient — the real
unit or its negative — exactly when they are readings of one step (`composite_at_ambient_iff`); a face
and its other leg compose to the real unit (`a_face_and_its_other_leg`); otherwise the composite is
`±` the quarter-turn about the third step (`composite_is_a_quarter_turn`). Its lift `1 + a·b`
(`liftOf`) is zero exactly when `b = a` (`liftOf_eq_zero_iff`).

## §2 — the transition

The **transition** (`transition`) is the identity when the readings are one step's, and otherwise turns
the square around the composite's third step by the composite — each signed step there to the one whose
unit is its unit times `−(a·b)` — leaving the square's centre fixed. It carries `b` onto `a`'s other leg
(`the_transition_carries_the_face_onto_its_other_side`), agrees on the square with conjugation by the
lift (`the_transition_is_the_lifts_conjugation`), is a bijection (`transition_bijective`), keeps
composing within (`transition_keeps_composing_within`) and commutes with the leg swap
(`transition_commutes_with_the_leg_swap`).

Every derivation runs on the two units `A`, `B`: `B(AB) = (BA)B = −(AB)B = −A(BB) = A` carries the one
reading onto the other's other leg; the composite anticommutes with both units by flexibility, so
`(1 + w)X = (X·(−w))(1 + w)` by right alternativity and `w² = −1` (`lift_conj`); and the transition back
undoes the transition (`transition_back`), which is its bijectivity.

## §3 — seven transitions

The **transition about a step** in the sense of a leg (`aboutStep`) runs from the step's forward
successor to its back successor read on that leg. It sends the forward successor to that reading
(`aboutStep_forward`, by left alternativity), fixes its step and moves every other
(`aboutStep_moves`). Every transition between readings of two steps is one of these
(`transition_is_about`), they are distinct (`aboutStep_injective`), and with the identity they are all
the transitions: seven (`transitions_eq`, `card_transitions`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
import RET.Convergence.TheGluingFloorHoldsForEveryPair
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheGluingIsForcedByTheFacesComposite

open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
open RET.Convergence.TheLegsForceTheDoubling (legSwap)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (CC HH CD StarConj)
open RET.Convergence.TheGluingFloorHoldsForEveryPair (left_alternative right_alternative flexible)

abbrev OO := RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO

/-! ## §0 — the doubling's unit, and the steps' products -/

section unit
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator

theorem cc_one_mul (x : CC) : (⟨1, 0⟩ : CC) * x = x := by ext <;> simp [StarConj.conj]
theorem cc_mul_one (x : CC) : x * (⟨1, 0⟩ : CC) = x := by ext <;> simp [StarConj.conj]
theorem cc_conj_one : StarConj.conj (⟨1, 0⟩ : CC) = ⟨1, 0⟩ := by ext <;> simp [StarConj.conj]
theorem hh_one_mul (x : HH) : (⟨⟨1, 0⟩, 0⟩ : HH) * x = x := by
  ext <;> simp [cc_one_mul, cc_mul_one]
theorem hh_mul_one (x : HH) : x * (⟨⟨1, 0⟩, 0⟩ : HH) = x := by
  ext <;> simp [cc_mul_one, cc_conj_one, StarConj.conj_zero]
theorem hh_conj_one : StarConj.conj (⟨⟨1, 0⟩, 0⟩ : HH) = ⟨⟨1, 0⟩, 0⟩ := by ext <;> simp [StarConj.conj]

/-- **F — the real unit is the doubling's unit on the left**, for every element. -/
theorem one_mul' (x : OO) : one * x = x := by
  show (⟨⟨⟨1, 0⟩, 0⟩, 0⟩ : OO) * x = x
  ext <;> simp [hh_one_mul, hh_mul_one]

/-- **F — and on the right.** -/
theorem mul_one' (x : OO) : x * one = x := by
  show x * (⟨⟨⟨1, 0⟩, 0⟩, 0⟩ : OO) = x
  ext <;> simp [hh_mul_one, hh_conj_one, StarConj.conj_zero]

end unit

/-- **F — a step squared is the real unit's negative.** -/
theorem step_sq : ∀ k : Fin 3, step k * step k = -one := by decide

/-- **F — distinct steps anticommute.** -/
theorem step_anticomm : ∀ i j : Fin 3, i ≠ j → step j * step i = -(step i * step j) := by decide

/-- **F — two distinct steps are the third's two successors, in one order or the other.** -/
theorem the_two_successors : ∀ i j : Fin 3, i ≠ j →
    (i = next .forward (third i j) ∧ j = next .back (third i j)) ∨
    (j = next .forward (third i j) ∧ i = next .back (third i j)) := by decide

/-- **F — the third of two distinct steps is neither, and does not depend on their order.** -/
theorem third_spec : ∀ i j : Fin 3, i ≠ j → i ≠ third i j ∧ j ≠ third i j ∧ third j i = third i j := by
  decide

/-- **F — a step other than the third of two is one of the two.** -/
theorem off_third : ∀ i j k : Fin 3, i ≠ j → k ≠ third i j → k = i ∨ k = j := by decide

/-- **F — two signed steps of one step are equal or each other's other leg.** -/
theorem same_step_iff (a b : SignedStep) : a.1 = b.1 ↔ b = a ∨ b = (a.1, legSwap a.2) := by
  revert a b; decide

/-- **F — six signed steps, six units.** -/
theorem sunit_injective : Function.Injective sunit := by decide

/-- **F — the real unit and its negative are two.** -/
theorem one_add_one_ne_zero : one + one ≠ 0 := by decide

/-- **F — a signed step on its other leg has the negated unit.** -/
theorem sunit_legSwap (k : Fin 3) (l : Leg) : sunit (k, legSwap l) = -sunit (k, l) := by
  cases l <;> simp [sunit, legSwap]

/-- **F — a signed step's unit squares to the real unit's negative.** -/
theorem sunit_sq (a : SignedStep) : sunit a * sunit a = -one := by
  obtain ⟨k, l⟩ := a
  cases l <;> simp [sunit, step_sq]

/-- **F — a product of signed steps is the steps' product, or its negative.** -/
theorem sunit_mul (a b : SignedStep) :
    sunit a * sunit b = step a.1 * step b.1 ∨ sunit a * sunit b = -(step a.1 * step b.1) := by
  obtain ⟨i, l⟩ := a; obtain ⟨j, m⟩ := b
  cases l <;> cases m <;> simp [sunit]

/-- **F — signed steps of distinct steps anticommute.** -/
theorem sunit_anticomm (a b : SignedStep) (h : a.1 ≠ b.1) :
    sunit b * sunit a = -(sunit a * sunit b) := by
  obtain ⟨i, l⟩ := a; obtain ⟨j, m⟩ := b
  have e := step_anticomm i j h
  cases l <;> cases m <;> simp [sunit, e]

/-! ## §1 — the composite of two face readings -/

/-- **F — a face and its other leg compose to the real unit.** -/
theorem a_face_and_its_other_leg (a : SignedStep) : sunit a * sunit (a.1, legSwap a.2) = one := by
  rw [sunit_legSwap, mul_neg, sunit_sq, neg_neg]

/-- **F — readings of two steps compose to `±` the quarter-turn about the third.** The two steps are the
third's two successors, and in the other order the product is negated. -/
theorem composite_is_a_quarter_turn (a b : SignedStep) (h : a.1 ≠ b.1) :
    sunit a * sunit b = quarter (third a.1 b.1) ∨ sunit a * sunit b = -quarter (third a.1 b.1) := by
  have hq : quarter (third a.1 b.1) = step a.1 * step b.1 ∨
      quarter (third a.1 b.1) = -(step a.1 * step b.1) := by
    unfold quarter
    rcases the_two_successors a.1 b.1 h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · left; rw [← hi, ← hj]
    · right; rw [← hi, ← hj]; exact step_anticomm _ _ h
  rcases sunit_mul a b with hp | hp <;> rcases hq with hq | hq
  · left; rw [hp, hq]
  · right; rw [hp, hq, neg_neg]
  · right; rw [hp, hq]
  · left; rw [hp, hq]

/-- **F — the quarter-turn is not at the ambient.** -/
theorem quarter_ne (k : Fin 3) : quarter k ≠ one ∧ quarter k ≠ -one :=
  ⟨(quarter_sq k).2.1, (quarter_sq k).2.2.1⟩

/-- **F — the composite is at the ambient exactly when the two readings are of one step.** -/
theorem composite_at_ambient_iff (a b : SignedStep) : AtAmbient (sunit a * sunit b) ↔ a.1 = b.1 := by
  constructor
  · intro hA
    by_contra h
    obtain ⟨h1, h2⟩ := quarter_ne (third a.1 b.1)
    rcases composite_is_a_quarter_turn a b h with hw | hw <;> rw [hw] at hA <;> rcases hA with hA | hA
    · exact h1 hA
    · exact h2 hA
    · exact h2 (by rw [← hA, neg_neg])
    · exact h1 (neg_injective hA)
  · intro h
    rcases (same_step_iff a b).mp h with rfl | rfl
    · right; exact sunit_sq b
    · left; exact a_face_and_its_other_leg a

/-- **F — so two readings compose within exactly when they are of two steps.** -/
theorem composeWithin_iff_two_steps (a b : SignedStep) : ComposeWithin a b ↔ a.1 ≠ b.1 :=
  not_congr (composite_at_ambient_iff a b)

/-- **F — the composite of two readings of two steps squares to the real unit's negative.** -/
theorem composite_sq (a b : SignedStep) (h : a.1 ≠ b.1) :
    (sunit a * sunit b) * (sunit a * sunit b) = -one := by
  rcases composite_is_a_quarter_turn a b h with hw | hw <;> rw [hw]
  · exact (quarter_sq _).1
  · rw [neg_mul_neg]; exact (quarter_sq _).1

/-- The composite's **lift**. -/
def liftOf (a b : SignedStep) : OO := one + sunit a * sunit b

/-- **F — the lift vanishes exactly when the two readings coincide.** Of one step, the readings coincide
or compose to the real unit; of two, they compose to `±` a quarter-turn, which is not at the ambient. -/
theorem liftOf_eq_zero_iff (a b : SignedStep) : liftOf a b = 0 ↔ b = a := by
  unfold liftOf
  constructor
  · intro h
    by_cases hs : a.1 = b.1
    · rcases (same_step_iff a b).mp hs with e | e
      · exact e
      · rw [e, a_face_and_its_other_leg] at h; exact absurd h one_add_one_ne_zero
    · obtain ⟨h1, h2⟩ := quarter_ne (third a.1 b.1)
      have hw : sunit a * sunit b = -one := by
        rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h
      rcases composite_is_a_quarter_turn a b hs with hq | hq <;> rw [hq] at hw
      · exact absurd hw h2
      · exact absurd (neg_injective hw) h1
  · rintro rfl; rw [sunit_sq, add_neg_cancel]

/-! ## §2 — the transition -/

/-- The signed steps, listed. -/
def allSigned : List SignedStep :=
  [(0, .forward), (0, .back), (1, .forward), (1, .back), (2, .forward), (2, .back)]

theorem mem_allSigned (y : SignedStep) : y ∈ allSigned := by revert y; decide

/-- Turning a signed step by a composite: the signed step whose unit is its unit times `−w`. -/
def onSquare (w : OO) (x : SignedStep) : SignedStep :=
  (allSigned.find? (fun y => decide (sunit y = sunit x * (-w)))).getD x

/-- **F — turning by a composite lands on the signed step whose unit is the turned unit.** -/
theorem onSquare_eq (w : OO) (x y : SignedStep) (h : sunit y = sunit x * (-w)) : onSquare w x = y := by
  unfold onSquare
  cases hf : allSigned.find? (fun z => decide (sunit z = sunit x * (-w))) with
  | none =>
      have := List.find?_eq_none.mp hf y (mem_allSigned y)
      simp [h] at this
  | some z =>
      have hz := List.find?_some hf
      simp only [decide_eq_true_eq] at hz
      exact sunit_injective (hz.trans h.symm)

/-- The **transition** across a face read as `a` by one cell and `b` by the other. -/
def transition (a b : SignedStep) (x : SignedStep) : SignedStep :=
  if a.1 = b.1 then x else if x.1 = third a.1 b.1 then x else onSquare (sunit a * sunit b) x

theorem transition_of_one_step (a b x : SignedStep) (h : a.1 = b.1) : transition a b x = x := by
  unfold transition; rw [if_pos h]

theorem transition_at_centre (a b x : SignedStep) (hab : a.1 ≠ b.1) (hx : x.1 = third a.1 b.1) :
    transition a b x = x := by
  unfold transition; rw [if_neg hab, if_pos hx]

/-- **F — OFF THE CENTRE THE TRANSITION TURNS BY THE COMPOSITE.** The turned unit is again a signed step
off the centre: the quarter-turn keeps the square. -/
theorem transition_off_centre (a b x : SignedStep) (hab : a.1 ≠ b.1) (hx : x.1 ≠ third a.1 b.1) :
    (transition a b x).1 ≠ third a.1 b.1 ∧
      sunit (transition a b x) = sunit x * -(sunit a * sunit b) := by
  have hmem : sunit x * quarter (third a.1 b.1) ∈ link (third a.1 b.1) := by
    rw [← the_quarter_turn_keeps_the_link]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem sunit (by simpa using hx))
  obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hmem
  have hyc : y.1 ≠ third a.1 b.1 := (Finset.mem_filter.mp hy).2
  have key : ∃ z : SignedStep, z.1 ≠ third a.1 b.1 ∧ sunit z = sunit x * -(sunit a * sunit b) := by
    rcases composite_is_a_quarter_turn a b hab with hw | hw <;> rw [hw]
    · exact ⟨(y.1, legSwap y.2), hyc, by rw [sunit_legSwap, mul_neg, hyq]⟩
    · exact ⟨y, hyc, by rw [neg_neg, hyq]⟩
  obtain ⟨z, hz, hzs⟩ := key
  have e : transition a b x = z := by
    unfold transition; rw [if_neg hab, if_neg hx]; exact onSquare_eq _ _ _ hzs
  rw [e]; exact ⟨hz, hzs⟩

/-- **F — THE TRANSITION CARRIES THE ONE READING ONTO THE OTHER'S OTHER LEG.** With `A`, `B` the two
units, `B(AB) = (BA)B = −(AB)B = −A(BB) = A`, by flexibility, anticommutation and right alternativity. -/
theorem the_transition_carries_the_face_onto_its_other_side (a b : SignedStep) (h : b ≠ a) :
    transition a b b = (a.1, legSwap a.2) := by
  by_cases hab : a.1 = b.1
  · rw [transition_of_one_step a b b hab]
    rcases (same_step_iff a b).mp hab with e | e
    · exact absurd e h
    · exact e
  · obtain ⟨hb, -⟩ := third_spec a.1 b.1 hab
    have hbc := (third_spec a.1 b.1 hab).2.1
    apply sunit_injective
    rw [(transition_off_centre a b b hab hbc).2, sunit_legSwap, mul_neg]
    congr 1
    calc sunit b * (sunit a * sunit b) = (sunit b * sunit a) * sunit b := (flexible _ _).symm
      _ = -((sunit a * sunit b) * sunit b) := by rw [sunit_anticomm a b hab, neg_mul]
      _ = -(sunit a * (sunit b * sunit b)) := by rw [right_alternative]
      _ = sunit a := by rw [sunit_sq, mul_neg, mul_one', neg_neg]

/-- **F — the composite anticommutes with each of its two readings' units.** By flexibility. -/
theorem composite_anticomm (a b : SignedStep) (hab : a.1 ≠ b.1) :
    (sunit a * sunit b) * sunit a = -(sunit a * (sunit a * sunit b)) ∧
    (sunit a * sunit b) * sunit b = -(sunit b * (sunit a * sunit b)) := by
  constructor
  · rw [flexible, sunit_anticomm a b hab, mul_neg]
  · rw [← flexible, sunit_anticomm a b hab, neg_mul, neg_neg]

/-- **F — a unit with its lift's conjugation.** If `w² = −1` and `w` anticommutes with `X`, then
`(1 + w)X = (X·(−w))(1 + w)`, by right alternativity. -/
theorem lift_conj (X w : OO) (hww : w * w = -one) (hanti : w * X = -(X * w)) :
    (one + w) * X = (X * -w) * (one + w) := by
  rw [add_mul, one_mul', mul_add, mul_one', mul_neg, neg_mul, right_alternative, hww, mul_neg,
    mul_one', hanti]
  abel

/-- **F — on the square it is conjugation by the composite's lift.** -/
theorem the_transition_is_the_lifts_conjugation (a b : SignedStep) (h : a.1 ≠ b.1) (x : SignedStep)
    (hx : x.1 ≠ third a.1 b.1) :
    liftOf a b * sunit x = sunit (transition a b x) * liftOf a b := by
  unfold liftOf
  rw [(transition_off_centre a b x h hx).2]
  apply lift_conj _ _ (composite_sq a b h)
  obtain ⟨hA, hB⟩ := composite_anticomm a b h
  rcases off_third a.1 b.1 x.1 h hx with e | e
  · rcases (same_step_iff a x).mp e.symm with rfl | rfl
    · exact hA
    · rw [sunit_legSwap, mul_neg, neg_mul, hA, neg_neg]
  · rcases (same_step_iff b x).mp e.symm with rfl | rfl
    · exact hB
    · rw [sunit_legSwap, mul_neg, neg_mul, hB, neg_neg]

/-- **F — the transition back undoes the transition.** -/
theorem transition_back (a b x : SignedStep) : transition b a (transition a b x) = x := by
  by_cases hab : a.1 = b.1
  · rw [transition_of_one_step a b x hab, transition_of_one_step b a x hab.symm]
  · have hsym := (third_spec a.1 b.1 hab).2.2
    by_cases hx : x.1 = third a.1 b.1
    · rw [transition_at_centre a b x hab hx,
        transition_at_centre b a x (Ne.symm hab) (hx.trans hsym.symm)]
    · obtain ⟨hy, hys⟩ := transition_off_centre a b x hab hx
      apply sunit_injective
      rw [(transition_off_centre b a _ (Ne.symm hab) (by rw [hsym]; exact hy)).2, hys,
        sunit_anticomm a b hab, neg_neg, mul_neg, neg_mul, right_alternative, composite_sq a b hab,
        mul_neg, mul_one', neg_neg]

/-- **F — it is a bijection**: the transition back is its inverse on both sides. -/
theorem transition_bijective (a b : SignedStep) : Function.Bijective (transition a b) :=
  ⟨Function.LeftInverse.injective (g := transition b a) (fun x => transition_back a b x),
   Function.LeftInverse.surjective (g := transition b a) (fun x => transition_back b a x)⟩

/-- **F — it is the identity exactly when the readings are of one step.** -/
theorem transition_eq_id_iff (a b : SignedStep) : transition a b = id ↔ a.1 = b.1 := by
  constructor
  · intro h
    by_contra hab
    have e := congrFun h b
    rw [the_transition_carries_the_face_onto_its_other_side a b (fun e' => hab (by rw [e']))] at e
    exact hab (by simpa using congrArg Prod.fst e)
  · intro h; funext x; exact transition_of_one_step a b x h

/-- **F — it commutes with the leg swap.** The negated unit turns to the negated unit. -/
theorem transition_commutes_with_the_leg_swap (a b x : SignedStep) :
    transition a b (x.1, legSwap x.2) = ((transition a b x).1, legSwap (transition a b x).2) := by
  by_cases hab : a.1 = b.1
  · rw [transition_of_one_step a b (x.1, legSwap x.2) hab, transition_of_one_step a b x hab]
  · by_cases hx : x.1 = third a.1 b.1
    · rw [transition_at_centre a b (x.1, legSwap x.2) hab hx, transition_at_centre a b x hab hx]
    · apply sunit_injective
      rw [(transition_off_centre a b (x.1, legSwap x.2) hab hx).2, sunit_legSwap, sunit_legSwap,
        (transition_off_centre a b x hab hx).2, neg_mul]

/-- **F — it keeps composing within.** Two signed steps are of one step exactly when their images are:
one step's two legs go to one step's two legs, and the transition is injective. -/
theorem transition_keeps_composing_within (a b x y : SignedStep) :
    ComposeWithin x y ↔ ComposeWithin (transition a b x) (transition a b y) := by
  rw [composeWithin_iff_two_steps, composeWithin_iff_two_steps]
  apply not_congr
  constructor
  · intro h
    rcases (same_step_iff x y).mp h with rfl | rfl
    · rfl
    · rw [transition_commutes_with_the_leg_swap]
  · intro h
    rcases (same_step_iff _ _).mp h with e | e
    · rw [(transition_bijective a b).1 e]
    · rw [← transition_commutes_with_the_leg_swap] at e
      rw [(transition_bijective a b).1 e]

/-! ## §3 — seven transitions -/

/-- **F — a step's two successors are distinct, neither is the step, and the step is their third.** -/
theorem successors_spec : ∀ c : Fin 3,
    next .forward c ≠ next .back c ∧ next .forward c ≠ c ∧ next .back c ≠ c ∧
    third (next .forward c) (next .back c) = c := by decide

/-- **F — two legs differ exactly when the one is the other's swap.** -/
theorem leg_ne_iff (l m : Leg) : l ≠ m ↔ l = legSwap m := by cases l <;> cases m <;> decide

/-- The **transition about a step**, in the sense of a leg: from the step's forward successor to its back
successor read on that leg. -/
def aboutStep (c : Fin 3) (l : Leg) : SignedStep → SignedStep :=
  transition (next .forward c, .forward) (next .back c, l)

/-- **F — about a step, the forward successor goes to the back successor's reading.** With `A`, `B` the
two units, `A·(−(AB)) = −(AA)B = B`, by left alternativity. -/
theorem aboutStep_forward (c : Fin 3) (l : Leg) :
    aboutStep c l (next .forward c, .forward) = (next .back c, l) := by
  obtain ⟨hfg, hf, -, h3⟩ := successors_spec c
  apply sunit_injective
  unfold aboutStep
  rw [(transition_off_centre _ _ _ hfg (by rw [h3]; exact hf)).2, mul_neg, ← left_alternative,
    sunit_sq, neg_mul, one_mul', neg_neg]

/-- **F — and the back successor's reading goes to the forward successor's other leg.** -/
theorem aboutStep_back (c : Fin 3) (l : Leg) :
    aboutStep c l (next .back c, l) = (next .forward c, .back) :=
  the_transition_carries_the_face_onto_its_other_side _ _
    (fun e => (successors_spec c).1 (congrArg Prod.fst e).symm)

/-- **F — the step itself is fixed.** -/
theorem aboutStep_centre (c : Fin 3) (l : Leg) (x : SignedStep) (hx : x.1 = c) : aboutStep c l x = x :=
  transition_at_centre _ _ x (successors_spec c).1 (by rw [(successors_spec c).2.2.2]; exact hx)

theorem aboutStep_legSwap (c : Fin 3) (l : Leg) (k : Fin 3) (m : Leg) :
    (aboutStep c l (k, legSwap m)).1 = (aboutStep c l (k, m)).1 := by
  unfold aboutStep
  rw [show ((k, legSwap m) : SignedStep) = ((k, m).1, legSwap (k, m).2) from rfl,
    transition_commutes_with_the_leg_swap]

/-- **F — every other signed step changes its step.** -/
theorem aboutStep_moves (c : Fin 3) (l : Leg) (x : SignedStep) (hx : x.1 ≠ c) :
    (aboutStep c l x).1 ≠ x.1 := by
  obtain ⟨hfg, -, -, h3⟩ := successors_spec c
  rcases off_third _ _ x.1 hfg (by rw [h3]; exact hx) with e | e
  · rcases (same_step_iff (next .forward c, .forward) x).mp e.symm with rfl | rfl
    · rw [aboutStep_forward]; exact hfg.symm
    · rw [aboutStep_legSwap, aboutStep_forward]; exact hfg.symm
  · rcases (same_step_iff (next .back c, l) x).mp e.symm with rfl | rfl
    · rw [aboutStep_back]; exact hfg
    · rw [aboutStep_legSwap, aboutStep_back]; exact hfg

/-- **F — EVERY TRANSITION BETWEEN READINGS OF TWO STEPS IS THE TRANSITION ABOUT THE THIRD**, in the
sense of the composite's sign: it depends only on the third step and the composite, and the composite is
`±` that step's quarter-turn. -/
theorem transition_is_about (a b : SignedStep) (hab : a.1 ≠ b.1) :
    ∃ l : Leg, transition a b = aboutStep (third a.1 b.1) l := by
  obtain ⟨hfg, -, -, h3⟩ := successors_spec (third a.1 b.1)
  have key : ∀ l : Leg, sunit (next .forward (third a.1 b.1), .forward) *
      sunit (next .back (third a.1 b.1), l) = sunit a * sunit b → transition a b = aboutStep (third a.1 b.1) l := by
    intro l hw
    funext x
    unfold aboutStep transition
    rw [if_neg hab, if_neg hfg, h3, hw]
  rcases composite_is_a_quarter_turn a b hab with hw | hw
  · exact ⟨.forward, key _ (by rw [hw]; rfl)⟩
  · exact ⟨.back, key _ (by rw [hw]; show _ * -_ = _; rw [mul_neg]; rfl)⟩

/-- The transitions. -/
def transitions : Finset (SignedStep → SignedStep) :=
  (Finset.univ : Finset (SignedStep × SignedStep)).image (fun p => transition p.1 p.2)

/-- **F — the transitions about the steps are distinct.** A transition fixes its own step and moves every
other, and about one step the two senses send the back successor's reading to the forward successor's two
legs. -/
theorem aboutStep_injective : Function.Injective (fun p : Fin 3 × Leg => aboutStep p.1 p.2) := by
  rintro ⟨c, l⟩ ⟨c', l'⟩ h
  simp only at h
  by_cases hc : c = c'
  · subst hc
    by_contra hl
    have hl' : l ≠ l' := fun e => hl (by rw [e])
    have e := congrFun h (next .back c, l)
    rw [aboutStep_back, (leg_ne_iff l l').mp hl'] at e
    have e2 := transition_commutes_with_the_leg_swap (next .forward c, .forward)
      (next .back c, l') (next .back c, l')
    have e3 : aboutStep c l' (next .back c, legSwap l') = (next .forward c, .forward) := by
      unfold aboutStep; rw [e2]; exact congrArg (fun y => (y.1, legSwap y.2)) (aboutStep_back c l')
    rw [e3] at e
    exact absurd (congrArg Prod.snd e) (by simp)
  · have e := congrFun h (c, .forward)
    rw [aboutStep_centre c l _ rfl] at e
    exact (aboutStep_moves c' l' (c, .forward) hc (congrArg Prod.fst e.symm)).elim

/-- **F — THE TRANSITIONS ARE SEVEN**: the identity, and the transition about each of the three steps in
each of the two senses. -/
theorem transitions_eq :
    transitions = insert id ((Finset.univ : Finset (Fin 3 × Leg)).image (fun p => aboutStep p.1 p.2)) := by
  ext R
  rw [Finset.mem_insert, transitions, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, -, rfl⟩
    by_cases hab : a.1 = b.1
    · left; exact (transition_eq_id_iff a b).mpr hab
    · right
      obtain ⟨l, hl⟩ := transition_is_about a b hab
      exact ⟨(third a.1 b.1, l), Finset.mem_univ _, hl.symm⟩
  · rintro (rfl | ⟨⟨c, l⟩, -, rfl⟩)
    · exact ⟨(((0 : Fin 3), Leg.forward), ((0 : Fin 3), Leg.forward)), Finset.mem_univ _,
        (transition_eq_id_iff _ _).mpr rfl⟩
    · exact ⟨((next Leg.forward c, Leg.forward), (next Leg.back c, l)), Finset.mem_univ _, rfl⟩

theorem card_transitions : transitions.card = 7 := by
  rw [transitions_eq, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ aboutStep_injective]
  · rfl
  · rw [Finset.mem_image]
    rintro ⟨⟨c, l⟩, -, hp⟩
    have e := congrFun hp (next .forward c, .forward)
    exact aboutStep_moves c l _ (successors_spec c).2.1 (congrArg Prod.fst e)

/-! ## Capstone -/

/-- **F (capstone) — the gluing is forced by the faces' composite.**

(i) Two face readings compose to a unit at the ambient exactly when they are of one step, and otherwise to
`±` the quarter-turn about the third step; the composite's lift vanishes exactly when they coincide.
(ii) The transition is the identity in the first case and the quarter-turn on the third step's square
otherwise; it carries the one reading onto the other's other leg, agrees on the square with
conjugation by the lift, is a bijection, keeps composing within and commutes with the leg swap.
(iii) The transitions are seven: the identity, and the transition about each step in each sense. -/
theorem the_gluing_is_forced_by_the_faces_composite :
    (∀ a b : SignedStep, AtAmbient (sunit a * sunit b) ↔ a.1 = b.1) ∧
    (∀ a b : SignedStep, a.1 ≠ b.1 → sunit a * sunit b = quarter (third a.1 b.1) ∨
      sunit a * sunit b = -quarter (third a.1 b.1)) ∧
    (∀ a b : SignedStep, liftOf a b = 0 ↔ b = a) ∧
    (∀ a b : SignedStep, b ≠ a → transition a b b = (a.1, legSwap a.2)) ∧
    (∀ a b : SignedStep, a.1 ≠ b.1 → ∀ x : SignedStep, x.1 ≠ third a.1 b.1 →
      liftOf a b * sunit x = sunit (transition a b x) * liftOf a b) ∧
    (∀ a b : SignedStep, transition a b = id ↔ a.1 = b.1) ∧
    (∀ a b : SignedStep, Function.Bijective (transition a b)) ∧
    (∀ a b x : SignedStep,
      transition a b (x.1, legSwap x.2) = ((transition a b x).1, legSwap (transition a b x).2)) ∧
    (∀ a b x y : SignedStep,
      ComposeWithin x y ↔ ComposeWithin (transition a b x) (transition a b y)) ∧
    transitions = insert id ((Finset.univ : Finset (Fin 3 × Leg)).image (fun p => aboutStep p.1 p.2)) ∧
    transitions.card = 7 :=
  ⟨composite_at_ambient_iff, composite_is_a_quarter_turn, liftOf_eq_zero_iff,
   the_transition_carries_the_face_onto_its_other_side, the_transition_is_the_lifts_conjugation,
   transition_eq_id_iff, transition_bijective, transition_commutes_with_the_leg_swap,
   transition_keeps_composing_within, transitions_eq, card_transitions⟩

/-! ## Axiom footprint -/

#print axioms one_mul'
#print axioms mul_one'
#print axioms composite_at_ambient_iff
#print axioms composite_is_a_quarter_turn
#print axioms composite_sq
#print axioms liftOf_eq_zero_iff
#print axioms onSquare_eq
#print axioms transition_off_centre
#print axioms the_transition_carries_the_face_onto_its_other_side
#print axioms lift_conj
#print axioms the_transition_is_the_lifts_conjugation
#print axioms transition_back
#print axioms transition_bijective
#print axioms transition_eq_id_iff
#print axioms transition_commutes_with_the_leg_swap
#print axioms transition_keeps_composing_within
#print axioms aboutStep_forward
#print axioms aboutStep_moves
#print axioms transition_is_about
#print axioms aboutStep_injective
#print axioms transitions_eq
#print axioms card_transitions
#print axioms the_gluing_is_forced_by_the_faces_composite

end RET.Convergence.TheGluingIsForcedByTheFacesComposite
