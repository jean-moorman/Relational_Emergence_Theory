/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCascadeIsTheIteratedPassage — generated content is the legs the traversal has taken and the
  stage reached; a step goes to the stage the forced order steps into, or, from the stage that steps
  into none, takes the return leg into the ambient as sink and the forward leg out of it as source;
  the passage count, the carried part of the depth after the legs, steps by one exactly at
  `integration`; after `k` steps the stage's rank is `k % 7`; generated content sits at residue `½`;
  and the cover advances one pitch exactly at the return

## §1 — the forced order's steps between stages

A coupling's position sends within exactly when it steps into another coupling's
(`sendsWithin_iff_steps`); that stage is unique (`step_target_unique`) and has rank one more
(`rank_of_step`). The ambient steps into exactly one stage, of rank `0` (`the_bedrock_stage_exists`,
`the_ambients_step_target_unique`); `bedrockStage` is defined as that stage. A stage that steps into
none has rank `6` (`rank_of_no_step`).

## §2 — the ambient is the arrow's ends

`placeOf e` is defined to send every coupling's position to the carrier, `none`, and the ambient,
which is no coupling's position, to an end `some e`. A leg departing from the ambient's place and
arriving within is the forward leg and `e` is the source; a leg departing from within and arriving
at the ambient's place is the return leg and `e` is the sink
(`the_ambient_is_the_source_when_left_and_the_sink_when_entered`). The ambient steps into the
bedrock stage, and a stage deposits outside exactly when it steps into no position other than the
ambient or its own (`the_passages_boundary_steps`).

## §3 — the native cascade, counted off the traversal

`Generated` is defined as the legs taken and the stage reached; `start` as one leg, the forward leg,
and the bedrock stage; `legsPerPassage` as the number of legs, which is `closingLength`
(`legsPerPassage_eq_closingLength`); `advance` as the step to the stage the forced order steps into,
taking no leg, or, from a stage that steps into none, `legsPerPassage` more legs and the bedrock
stage; `passages g` as the carried part of the depth after `g.legs`. The legs grow by
`legsPerPassage` exactly at a stage that deposits outside (`advance_legs`), so the passage count
steps by one exactly at `integration` (`the_count_steps_exactly_at_the_return`, from
`OnlyTheCascadeGenerates.deposit_alone_is_decisive`). Within a passage a step raises the stage's
rank by one and at its end the next stage has rank `0` (`rank_advance`). After `k` steps from
`start` the legs are `1 + legsPerPassage · (k / 7)` and the stage's rank is `k % 7`, `7` being the
number of couplings (`reach_eq`); the residue of the depth after the legs is `½`
(`generated_content_sits_at_the_weld`); the last leg taken is the forward leg and the next two are
the return leg and the forward leg (`the_legs_at_generated_content`); after `7n` steps the passage
count is `n`
(`the_passage_count_after_n_passages`).

## §4 — the cover

`coverPosition g` is defined as the passage count in pitches; one step advances it by one pitch
exactly at `integration` and by nothing elsewhere (`coverPosition_advance`), and times `i` it is
`deckHom` of the passage count (`coverPosition_eq_deckHom`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.OnlyTheCascadeGenerates
import RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
import RET.Convergence.ThePassageCountIsTheReturnCount
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct

namespace RET.Convergence.TheCascadeIsTheIteratedPassage

open RET.Convergence.CanonicalCouplingOrder (Coupling Position site Step SendsWithin rank)
open RET.Convergence.OnlyTheCascadeGenerates (DepositsOutside deposit_alone_is_decisive)
open RET.Convergence.ThePassageCountIsTheReturnCount
  (depth depth_eq the_carry_after_the_forward_leg legAt legAt_even legAt_odd)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg End leg_card)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure (closingLength closingLength_eq_two)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch deckHom)

/-! ## §1 — the forced order's steps between stages -/

/-- **F — a coupling's position sends within exactly when it steps into another coupling's.** -/
theorem sendsWithin_iff_steps (c : Coupling) :
    SendsWithin (site c) ↔ ∃ d : Coupling, Step (site c) (site d) := by
  revert c; decide

/-- **F — the stage a coupling's position steps into is unique.** -/
theorem step_target_unique (c d d' : Coupling) (h : Step (site c) (site d))
    (h' : Step (site c) (site d')) : d = d' := by
  revert c d d'; decide

/-- **F — a step between stages raises the rank by one.** -/
theorem rank_of_step (c d : Coupling) (h : Step (site c) (site d)) : rank d = rank c + 1 := by
  revert c d; decide

/-- **F — the ambient steps into a stage, and it has rank `0`.** -/
theorem the_bedrock_stage_exists :
    ∃ c : Coupling, Step Position.ambient (site c) ∧ rank c = 0 := by
  decide

/-- **F — the stage the ambient steps into is unique.** -/
theorem the_ambients_step_target_unique (c c' : Coupling) (h : Step Position.ambient (site c))
    (h' : Step Position.ambient (site c')) : c = c' := by
  revert c c'; decide

/-- **Definition — the bedrock stage**: the stage the ambient steps into
(`the_bedrock_stage_exists`, unique by `the_ambients_step_target_unique`). -/
noncomputable def bedrockStage : Coupling := Classical.choose the_bedrock_stage_exists

theorem rank_bedrockStage : rank bedrockStage = 0 :=
  (Classical.choose_spec the_bedrock_stage_exists).2

theorem the_ambient_steps_into_the_bedrock : Step Position.ambient (site bedrockStage) :=
  (Classical.choose_spec the_bedrock_stage_exists).1

/-- **F — a stage that steps into no other stage has the top rank, `6`.** -/
theorem rank_of_no_step (c : Coupling) (h : ¬ SendsWithin (site c)) : rank c = 6 := by
  revert c; decide

/-! ## §2 — the ambient is the arrow's ends -/

/-- **Definition — the place of a position**: a coupling's position is within the passage, the
carrier (`none`); the ambient, which is no coupling's position (`ambient_is_not_a_coupling`), is at
an end of the arrow, `some e`. -/
def placeOf (e : End) : Position → Option End
  | .ambient => some e
  | _ => none

/-- **F — a coupling's position is within, and the ambient is at an end.** -/
theorem placeOf_site (e : End) (c : Coupling) : placeOf e (site c) = none := by
  cases c <;> rfl

/-- **F — THE AMBIENT IS THE SOURCE WHEN LEFT AND THE SINK WHEN ENTERED.** A leg departing from the
ambient's place and arriving within is the forward leg, and the ambient's end there is the source;
a leg departing from within and arriving at the ambient's place is the return leg, and the
ambient's end there is the sink. -/
theorem the_ambient_is_the_source_when_left_and_the_sink_when_entered (e : End) (c : Coupling)
    (l : Leg) :
    (l.departure = placeOf e Position.ambient → l.arrival = placeOf e (site c) →
      l = Leg.forward ∧ e = End.source) ∧
    (l.departure = placeOf e (site c) → l.arrival = placeOf e Position.ambient →
      l = Leg.back ∧ e = End.sink) := by
  rw [placeOf_site]
  cases l <;> cases e <;> decide

/-- **F — the passage's entry is a step from the ambient into a coupling's position, and its exit a
coupling's position that steps into no other**: the ambient steps into the bedrock stage, and the
stage that deposits outside sends within to no position. -/
theorem the_passages_boundary_steps :
    Step Position.ambient (site bedrockStage) ∧
    (∀ c : Coupling,
      DepositsOutside c ↔ ∀ q, Step (site c) q → q = Position.ambient ∨ q = site c) := by
  refine ⟨the_ambient_steps_into_the_bedrock, fun c => ?_⟩
  unfold DepositsOutside SendsWithin
  constructor
  · intro h q hq
    by_contra hn
    push Not at hn
    exact h ⟨q, hn.1, hn.2, hq⟩
  · rintro h ⟨q, h1, h2, h3⟩
    rcases h q h3 with h4 | h4 <;> contradiction

/-! ## §3 — the native cascade, counted off the traversal -/

/-- **Definition — generated content**: the legs the traversal has taken and the stage reached. -/
structure Generated where
  legs : ℕ
  stage : Coupling

/-- **Definition — the start**: one leg taken, and the stage the ambient steps into. The leg taken
is the forward leg (`the_legs_at_generated_content`), whose departure is the ambient as source
(`the_ambient_is_the_source_when_left_and_the_sink_when_entered`). -/
noncomputable def start : Generated := ⟨1, bedrockStage⟩

/-- **Definition — the legs a passage takes**: its two boundary steps, as many as the legs. (The
same definition is `TheCarryAndTheGluingAreForced.legsPerPassage`.) -/
def legsPerPassage : ℕ := Fintype.card Leg

/-- **Definition — one step of generation**: from a stage that steps into another, to that stage,
taking no leg; from a stage that steps into none, `legsPerPassage` more legs, into the stage the
ambient steps into. The two legs taken there are the return leg and then the forward leg
(`the_legs_at_generated_content`). -/
noncomputable def advance (g : Generated) : Generated :=
  if h : ∃ d : Coupling, Step (site g.stage) (site d) then ⟨g.legs, Classical.choose h⟩
  else ⟨g.legs + legsPerPassage, bedrockStage⟩

/-- **Definition — the passage count of generated content**: the carried part of the depth after its
legs. -/
noncomputable def passages (g : Generated) : ℤ := carried 1 (depth g.legs)

/-- **Definition — the content after `k` steps from the start.** -/
noncomputable def reach (k : ℕ) : Generated := advance^[k] start

theorem legsPerPassage_eq_two : legsPerPassage = 2 := leg_card

/-- **F — the legs a passage takes are the closing length.** -/
theorem legsPerPassage_eq_closingLength : legsPerPassage = closingLength := by
  rw [legsPerPassage_eq_two, closingLength_eq_two]

/-- **F — the legs grow by the passage's legs exactly at a stage that deposits outside.** -/
theorem advance_legs (g : Generated) :
    (advance g).legs = g.legs + if DepositsOutside g.stage then legsPerPassage else 0 := by
  unfold advance
  by_cases h : ∃ d : Coupling, Step (site g.stage) (site d)
  · have hs : ¬ DepositsOutside g.stage := fun hd => hd ((sendsWithin_iff_steps _).mpr h)
    simp [h, hs]
  · have hs : DepositsOutside g.stage := fun hw => h ((sendsWithin_iff_steps _).mp hw)
    simp [h, hs]

theorem carried_depth_add_two (L : ℕ) : carried 1 (depth (L + 2)) = carried 1 (depth L) + 1 := by
  unfold carried
  rw [depth_eq, depth_eq, div_one, div_one]
  rw [show ((L + 2 : ℕ) : ℝ) * (1 / 2) = (L : ℝ) * (1 / 2) + 1 by push_cast; ring]
  exact Int.floor_add_one _

/-- **F — THE PASSAGE COUNT, READ OFF THE DEPTH, STEPS BY ONE EXACTLY AT THE RETURN.** -/
theorem the_count_steps_exactly_at_the_return (g : Generated) :
    passages (advance g) = passages g + if g.stage = Coupling.integration then 1 else 0 := by
  unfold passages
  rw [advance_legs]
  by_cases hi : g.stage = Coupling.integration
  · have hd : DepositsOutside g.stage := (deposit_alone_is_decisive _).mpr hi
    rw [if_pos hd, if_pos hi, legsPerPassage_eq_two, carried_depth_add_two]
  · have hd : ¬ DepositsOutside g.stage := fun h => hi ((deposit_alone_is_decisive _).mp h)
    rw [if_neg hd, if_neg hi]; simp

/-- **F — within a passage a step raises the stage's rank by one; at its end the next stage has
rank `0`.** -/
theorem rank_advance (g : Generated) :
    rank (advance g).stage = if DepositsOutside g.stage then 0 else rank g.stage + 1 := by
  unfold advance
  by_cases h : ∃ d : Coupling, Step (site g.stage) (site d)
  · have hs : ¬ DepositsOutside g.stage := fun hd => hd ((sendsWithin_iff_steps _).mpr h)
    simp only [h, hs, dite_true, if_false]
    exact rank_of_step _ _ (Classical.choose_spec h)
  · have hs : DepositsOutside g.stage := fun hw => h ((sendsWithin_iff_steps _).mp hw)
    simp only [h, hs, dite_false, if_true]
    exact rank_bedrockStage

/-- **F — a stage deposits outside exactly when its rank is `6`.** -/
theorem depositsOutside_iff_rank (c : Coupling) : DepositsOutside c ↔ rank c = 6 := by
  revert c; decide

/-- **F — THE CASCADE IS THE ITERATED PASSAGE**: after `k` steps from the start, the traversal has
taken `1 + legsPerPassage · (k / 7)` legs and the stage's rank is `k % 7`, `7` being the number of
couplings. -/
theorem reach_eq (k : ℕ) :
    (reach k).legs = 1 + legsPerPassage * (k / Fintype.card Coupling) ∧
      rank (reach k).stage = k % Fintype.card Coupling := by
  have hc : Fintype.card Coupling = 7 := rfl
  rw [hc, legsPerPassage_eq_two]
  induction k with
  | zero => exact ⟨rfl, rank_bedrockStage⟩
  | succ k ih =>
    have hr : reach (k + 1) = advance (reach k) := by
      unfold reach; rw [Function.iterate_succ_apply']
    obtain ⟨hp, hs⟩ := ih
    rw [hr, advance_legs, rank_advance, legsPerPassage_eq_two]
    have := Nat.mod_lt k (by norm_num : 0 < 7)
    by_cases h6 : k % 7 = 6
    · have hd : DepositsOutside (reach k).stage := (depositsOutside_iff_rank _).mpr (by rw [hs, h6])
      rw [if_pos hd, if_pos hd, hp]; omega
    · have hd : ¬ DepositsOutside (reach k).stage := fun h => h6 (by
        rw [← hs]; exact (depositsOutside_iff_rank _).mp h)
      rw [if_neg hd, if_neg hd, hp, hs]; omega

/-- **F — generated content sits within its rung at the weld**: after any number of steps the
residue of the depth after its legs is `½`, the residue the ends' exchange fixes
(`ThePassageCountIsTheReturnCount.the_carry_after_the_forward_leg`). -/
theorem generated_content_sits_at_the_weld (k : ℕ) : residue 1 (depth (reach k).legs) = 1 / 2 := by
  rw [(reach_eq k).1, legsPerPassage_eq_two, show 1 + 2 * (k / Fintype.card Coupling) =
    2 * (k / Fintype.card Coupling) + 1 by ring]
  exact (the_carry_after_the_forward_leg _).1

/-- **F — after `7n` steps the passage count is `n`**, the number of return legs among the legs
taken (`ThePassageCountIsTheReturnCount.the_passage_count_is_the_return_count`). -/
theorem the_passage_count_after_n_passages (n : ℕ) :
    passages (reach (Fintype.card Coupling * n)) = n := by
  unfold passages
  rw [(reach_eq _).1, legsPerPassage_eq_two]
  have hc : Fintype.card Coupling = 7 := rfl
  rw [hc, Nat.mul_div_cancel_left n (by norm_num), show 1 + 2 * n = 2 * n + 1 by ring]
  exact (the_carry_after_the_forward_leg n).2.1

/-- **F — THE LEGS AT GENERATED CONTENT**: after any number of steps, the last leg the traversal has
taken is the forward leg, the next is the return leg, and the one after it the forward leg again —
so `start` has taken the forward leg, and a step from the stage that deposits outside takes the
return leg and then the forward leg. -/
theorem the_legs_at_generated_content (k : ℕ) :
    legAt ((reach k).legs - 1) = Leg.forward ∧ legAt (reach k).legs = Leg.back ∧
      legAt ((reach k).legs + 1) = Leg.forward := by
  rw [(reach_eq k).1, legsPerPassage_eq_two]
  set m := k / Fintype.card Coupling
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1 + 2 * m - 1 = 2 * m by omega]; exact legAt_even m
  · rw [show 1 + 2 * m = 2 * m + 1 by ring]; exact legAt_odd m
  · rw [show 1 + 2 * m + 1 = 2 * (m + 1) by ring]; exact legAt_even (m + 1)

/-! ## §4 — the cover -/

/-- **Definition — the cover position of generated content**: its passage count in pitches. -/
noncomputable def coverPosition (g : Generated) : ℝ := (passages g : ℝ) * pitch

/-- **F — ONE STEP ADVANCES THE COVER BY ONE PITCH EXACTLY AT THE RETURN, AND BY NOTHING
ELSEWHERE.** -/
theorem coverPosition_advance (g : Generated) :
    coverPosition (advance g) - coverPosition g =
      if g.stage = Coupling.integration then pitch else 0 := by
  unfold coverPosition
  rw [the_count_steps_exactly_at_the_return]
  split_ifs <;> push_cast <;> ring

/-- **F — the cover position of generated content is `deckHom` of its passage count.** -/
theorem coverPosition_eq_deckHom (g : Generated) :
    ((coverPosition g : ℝ) : ℂ) * Complex.I = deckHom (passages g) := by
  simp [coverPosition, deckHom]; ring

/-! ## §5 — capstone -/

/-- **F (capstone) — the cascade is the iterated passage.**
(i) The ambient is the source when left and the sink when entered.
(ii) The passage count steps by one exactly at `integration`, and the cover by one pitch exactly
there.
(iii) After `k` steps the legs are `1 + legsPerPassage · (k / 7)`, the stage's rank is `k % 7`, and
the residue of the depth after the legs is `½`; after `7n` steps the passage count is `n`.
(iv) `legsPerPassage = closingLength`. -/
theorem the_cascade_is_the_iterated_passage :
    (∀ (e : End) (c : Coupling) (l : Leg),
      (l.departure = placeOf e Position.ambient → l.arrival = placeOf e (site c) →
        l = Leg.forward ∧ e = End.source) ∧
      (l.departure = placeOf e (site c) → l.arrival = placeOf e Position.ambient →
        l = Leg.back ∧ e = End.sink)) ∧
    (∀ g : Generated,
      passages (advance g) = passages g + if g.stage = Coupling.integration then 1 else 0) ∧
    (∀ g : Generated, coverPosition (advance g) - coverPosition g =
      if g.stage = Coupling.integration then pitch else 0) ∧
    (∀ k : ℕ, (reach k).legs = 1 + legsPerPassage * (k / Fintype.card Coupling) ∧
      rank (reach k).stage = k % Fintype.card Coupling) ∧
    (∀ k : ℕ, residue 1 (depth (reach k).legs) = 1 / 2) ∧
    (∀ n : ℕ, passages (reach (Fintype.card Coupling * n)) = n) ∧
    legsPerPassage = closingLength :=
  ⟨the_ambient_is_the_source_when_left_and_the_sink_when_entered,
   the_count_steps_exactly_at_the_return, coverPosition_advance, reach_eq,
   generated_content_sits_at_the_weld, the_passage_count_after_n_passages,
   legsPerPassage_eq_closingLength⟩

/-! ## Axiom footprint -/

#print axioms sendsWithin_iff_steps
#print axioms step_target_unique
#print axioms rank_of_step
#print axioms the_bedrock_stage_exists
#print axioms the_ambients_step_target_unique
#print axioms rank_bedrockStage
#print axioms the_ambient_steps_into_the_bedrock
#print axioms rank_of_no_step
#print axioms placeOf_site
#print axioms the_ambient_is_the_source_when_left_and_the_sink_when_entered
#print axioms the_passages_boundary_steps
#print axioms legsPerPassage_eq_two
#print axioms legsPerPassage_eq_closingLength
#print axioms advance_legs
#print axioms carried_depth_add_two
#print axioms the_count_steps_exactly_at_the_return
#print axioms rank_advance
#print axioms depositsOutside_iff_rank
#print axioms reach_eq
#print axioms generated_content_sits_at_the_weld
#print axioms the_passage_count_after_n_passages
#print axioms coverPosition_advance
#print axioms the_legs_at_generated_content
#print axioms coverPosition_eq_deckHom
#print axioms the_cascade_is_the_iterated_passage

end RET.Convergence.TheCascadeIsTheIteratedPassage
