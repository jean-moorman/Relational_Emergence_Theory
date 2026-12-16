/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTransitionsGenerateTheTwentyFourRotations — the forced transitions are rotations of the signed
  steps; rotations act on the native cube's corner flags, commuting with its turn and its crossing and
  acting freely; a crossing between two closures is the star's crossing after the transition; and the
  transitions generate exactly the rotations, twenty-four of them

## §0 — carrying corner flags

A corner flag's face, as a signed step (`faceRd`); where a map of the signed steps sends a step
(`stepMap`, `stepPre`); a signed triple carried by it (`carry`); and the crossing of a corner flag from a
face read `a` to one read `b`, by the transition (`crossLocal`).

## §1 — the three steps

Facts about the three steps alone, decided over them: a bijection of the steps either keeps or reverses
the successor (`next_rev`), commutes with taking the third step (`third_comm`); flipping legs of a triple
flips its orientation leg by the flips' parity (`legC_flips`); reversal and flip parity compose
(`rev_comp`, `xor3_comp`).

## §2 — rotations

A map of the signed steps is a **rotation** (`Rotation`) when it commutes with the leg swap, moves the
steps bijectively, and reverses the successor exactly when it flips an odd number of legs. Then it sends
`(i, l)` to its step image with `l` flipped or not (`Rotation.apply`); rotations compose
(`Rotation.comp`); the identity is one (`Rotation.id`).

Every forced transition is one (`transition_rotation`). Readings of one step give the identity. Readings
of two steps compose to `±` the quarter-turn about the third (`composite_is_a_quarter_turn`), and the
transition fixes that step and turns its square by the composite. The quarter-turn's orbit on the square
carries the forward successor onto the back successor's line, and that onto the forward successor's other
leg (`the_quarter_turn_carries_the_square`). A map commuting with the leg swap that fixes a step and turns
its square so exchanges the two successors, flipping exactly one, and is a rotation
(`rotation_of_square`).

## §3 — rotations act on the corner flags

A rotation **acts on a corner flag** by carrying its signed triple and moving its step (`actF`). The action
composes (`actF_comp`), moves a flag's successor and face by the step map (`succ_actF`, `faceGap_actF`),
commutes with the turn and the crossing (`actF_turn`, `actF_cross`), sends a flag's signed edge and its face
reading to their images (`edgeOf_actF`, `faceRd_actF`), and is free: a rotation fixing one flag is the
identity (`rotation_free`).

## §4 — the crossing is the star's crossing after the transition

A crossing from a face read `a` to one read `b` is the star's crossing after `transition b a` acts
(`crossLocal_eq`). So across one step's two legs it is the star's crossing (`crossLocal_of_one_step`); it
carries a flag on `a` to a flag on `b`, the transition carrying `a` onto `b`'s other leg and the star's
crossing reading the face from its other leg (`crossLocal_face`); and the crossing back undoes it, the
transition back undoing the transition (`crossLocal_back`).

## §5 — the twenty-four

The transitions, as permutations, generate a group (`generated`). Every element is a rotation, and a
rotation is fixed by its step bijection and its flips, of which the matching pairs number twenty-four
(`card_codes`); so the rotations number at most twenty-four (`card_rotations_le`). The generated group moves
every signed step to every other (`the_orbit_is_everything`), and the transition about a step fixes it
and has four distinct powers (`four_in_the_stabilizer`); so the group has at least `6 · 4` elements. Hence
**the transitions generate exactly the rotations, twenty-four of them**
(`the_transitions_generate_the_rotations`, `card_generated`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheGluingIsForcedByTheFacesComposite
import RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations

open Function Equiv Equiv.Perm
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap legSwap_involutive)
open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
  (SignedStep Triple next third next_spec sunit step quarter link the_square_is_the_quarter_turns_orbit)
open RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange
  (SFlag succ faceGap turnF crossF flipAt legC nextC next_eq tripleLeg_eq crossF_eq turnF_eq)
open RET.Convergence.TheGluingIsForcedByTheFacesComposite
  (OO transition transition_eq_id_iff transition_commutes_with_the_leg_swap transition_back
   the_transition_carries_the_face_onto_its_other_side onSquare allSigned composite_is_a_quarter_turn
   sunit_injective sunit_legSwap mem_allSigned onSquare_eq aboutStep aboutStep_forward aboutStep_back
   aboutStep_centre successors_spec)

/-! ## §0 — carrying corner flags -/

/-- A corner flag's face, as a signed step. -/
def faceRd (x : SFlag) : SignedStep := (faceGap x, x.1 (faceGap x))

/-- Where a transition sends a step. -/
def stepMap (R : SignedStep → SignedStep) (i : Fin 3) : Fin 3 := (R (i, .forward)).1

/-- The step a transition sends to `j`. -/
def stepPre (R : SignedStep → SignedStep) (j : Fin 3) : Fin 3 :=
  if stepMap R 0 = j then 0 else if stepMap R 1 = j then 1 else 2

/-- A signed triple carried by a transition. -/
def carry (R : SignedStep → SignedStep) (V : Triple) : Triple :=
  fun j => (R (stepPre R j, V (stepPre R j))).2

/-- The **crossing** of a corner flag from a face read `a` to one read `b`. -/
def crossLocal (a b : SignedStep) (x : SFlag) : SFlag :=
  (flipAt (carry (transition b a) x.1) b.1, stepMap (transition b a) (succ x))

/-! ## §1 — the three steps -/

/-- A leg, flipped or not. -/
def xorLeg (b : Bool) (l : Leg) : Leg := if b then legSwap l else l

/-- The parity of three flips. -/
def xor3 (g : Fin 3 → Bool) : Bool := xor (xor (g 0) (g 1)) (g 2)

/-- The step a step map sends to `j`. -/
def pre (p : Fin 3 → Fin 3) (j : Fin 3) : Fin 3 := if p 0 = j then 0 else if p 1 = j then 1 else 2

/-- A step map **reverses** when it does not carry the successor of the first step to the successor of
its image. -/
def rev (p : Fin 3 → Fin 3) : Bool := decide (p 1 ≠ p 0 + 1)

theorem xorLeg_xorLeg (b : Bool) (l : Leg) : xorLeg b (xorLeg b l) = l := by
  cases b <;> cases l <;> rfl

theorem xorLeg_legSwap (b : Bool) (l : Leg) : xorLeg b (legSwap l) = legSwap (xorLeg b l) := by
  cases b <;> cases l <;> rfl

theorem xorLeg_xor (b c : Bool) (l : Leg) : xorLeg (xor b c) l = xorLeg c (xorLeg b l) := by
  cases b <;> cases c <;> cases l <;> rfl

theorem xorLeg_false (l : Leg) : xorLeg false l = l := rfl

theorem xorLeg_eq_self (b : Bool) (l : Leg) : xorLeg b l = l ↔ b = false := by
  cases b <;> cases l <;> decide

theorem xorLeg_forward (b : Bool) : decide (xorLeg b Leg.forward = Leg.back) = b := by
  cases b <;> rfl

theorem flip_of_flips (b c : Bool) :
    decide (xorLeg c (xorLeg b Leg.forward) = Leg.back) = xor b c := by
  cases b <;> cases c <;> rfl

theorem pre_spec : ∀ p : Fin 3 → Fin 3, Bijective p → ∀ j, p (pre p j) = j := by decide

theorem pre_apply : ∀ p : Fin 3 → Fin 3, Bijective p → ∀ i, pre p (p i) = i := by decide

theorem pre_bijective : ∀ p : Fin 3 → Fin 3, Bijective p → Bijective (pre p) := by decide

theorem pre_id : ∀ j : Fin 3, pre (fun i => i) j = j := by decide

theorem nextC_rev : ∀ p : Fin 3 → Fin 3, Bijective p → ∀ (o : Leg) (k : Fin 3),
    nextC o (p k) = p (nextC (xorLeg (rev p) o) k) := by decide

/-- **F — a bijection of the steps keeps the successor or reverses it.** -/
theorem next_rev (p : Fin 3 → Fin 3) (hp : Bijective p) (o : Leg) (k : Fin 3) :
    next o (p k) = p (next (xorLeg (rev p) o) k) := by
  rw [next_eq, next_eq]; exact nextC_rev p hp o k

/-- **F — it commutes with taking the third step.** -/
theorem third_comm : ∀ p : Fin 3 → Fin 3, Bijective p → ∀ a b : Fin 3, a ≠ b →
    third (p a) (p b) = p (third a b) := by decide

/-- **F — flipping legs of a triple flips its orientation leg by the flips' parity.** -/
theorem legC_flips : ∀ q : Fin 3 → Fin 3, Bijective q → ∀ (g : Fin 3 → Bool) (T : Triple),
    legC (fun j => xorLeg (g (q j)) (T (q j))) = xorLeg (xor3 g) (legC T) := by decide

/-- **F — reversal composes.** -/
theorem rev_comp : ∀ p q : Fin 3 → Fin 3, Bijective p → Bijective q →
    rev (p ∘ q) = xor (rev p) (rev q) := by decide

/-- **F — and so does the flips' parity.** -/
theorem xor3_comp : ∀ p : Fin 3 → Fin 3, Bijective p → ∀ g h : Fin 3 → Bool,
    xor3 (fun i => xor (g i) (h (p i))) = xor (xor3 g) (xor3 h) := by decide

/-! ## §2 — rotations -/

/-- Whether a map flips the leg of a step. -/
def flipOf (R : SignedStep → SignedStep) (i : Fin 3) : Bool := decide ((R (i, .forward)).2 = .back)

/-- The parity of its flips. -/
def flipPar (R : SignedStep → SignedStep) : Bool := xor3 (flipOf R)

/-- A **rotation** of the signed steps: it commutes with the leg swap, moves the steps bijectively, and
reverses the successor exactly when it flips an odd number of legs. -/
structure Rotation (R : SignedStep → SignedStep) : Prop where
  swap : ∀ (i : Fin 3) (l : Leg), R (i, legSwap l) = ((R (i, l)).1, legSwap (R (i, l)).2)
  bij : Bijective (stepMap R)
  orient : rev (stepMap R) = flipPar R

theorem apply_forward (R : SignedStep → SignedStep) (i : Fin 3) :
    R (i, .forward) = (stepMap R i, xorLeg (flipOf R i) .forward) := by
  unfold stepMap flipOf
  generalize R (i, .forward) = p
  obtain ⟨j, l⟩ := p
  cases l <;> rfl

/-- **F — a rotation sends `(i, l)` to its step image, the leg flipped or not.** -/
theorem Rotation.apply {R : SignedStep → SignedStep} (h : Rotation R) (i : Fin 3) (l : Leg) :
    R (i, l) = (stepMap R i, xorLeg (flipOf R i) l) := by
  cases l with
  | forward => exact apply_forward R i
  | back =>
      have hs := h.swap i .forward
      rw [show legSwap Leg.forward = Leg.back from rfl, apply_forward R i] at hs
      rw [hs, ← xorLeg_legSwap]
      rfl

theorem stepPre_eq (R : SignedStep → SignedStep) : stepPre R = pre (stepMap R) := rfl

/-- **F — a rotation carries a triple by its step map, flipping legs.** -/
theorem Rotation.carry_apply {R : SignedStep → SignedStep} (h : Rotation R) (T : Triple) (j : Fin 3) :
    carry R T j = xorLeg (flipOf R (pre (stepMap R) j)) (T (pre (stepMap R) j)) := by
  unfold carry; rw [h.apply]; rfl

/-- **F — the identity is a rotation.** -/
theorem Rotation.id : Rotation (_root_.id : SignedStep → SignedStep) where
  swap := fun _ _ => rfl
  bij := by
    have : stepMap (_root_.id : SignedStep → SignedStep) = fun i => i := rfl
    rw [this]; exact Function.bijective_id
  orient := by decide

theorem stepMap_comp {f g : SignedStep → SignedStep} (hf : Rotation f) (hg : Rotation g) :
    stepMap (f ∘ g) = stepMap f ∘ stepMap g := by
  funext i
  show (f (g (i, .forward))).1 = stepMap f (stepMap g i)
  rw [hg.apply, hf.apply]

theorem flipOf_comp {f g : SignedStep → SignedStep} (hf : Rotation f) (hg : Rotation g) (i : Fin 3) :
    flipOf (f ∘ g) i = xor (flipOf g i) (flipOf f (stepMap g i)) := by
  have e : (f ∘ g) (i, .forward) = (stepMap f (stepMap g i),
      xorLeg (flipOf f (stepMap g i)) (xorLeg (flipOf g i) .forward)) := by
    show f (g (i, .forward)) = _
    rw [hg.apply, hf.apply]
  show decide (((f ∘ g) (i, .forward)).2 = .back) = _
  rw [e]
  exact flip_of_flips _ _

/-- **F — ROTATIONS COMPOSE.** -/
theorem Rotation.comp {f g : SignedStep → SignedStep} (hf : Rotation f) (hg : Rotation g) :
    Rotation (f ∘ g) where
  swap := by
    intro i l
    show f (g (i, legSwap l)) = _
    rw [hg.swap]
    exact hf.swap _ _
  bij := by rw [stepMap_comp hf hg]; exact hf.bij.comp hg.bij
  orient := by
    rw [stepMap_comp hf hg, rev_comp _ _ hf.bij hg.bij, hf.orient, hg.orient]
    unfold flipPar
    rw [show flipOf (f ∘ g) = fun i => xor (flipOf g i) (flipOf f (stepMap g i)) from
      funext (flipOf_comp hf hg), xor3_comp _ hg.bij]
    exact Bool.xor_comm _ _

/-! ### a transition is a rotation: it fixes the centre and turns the square -/

/-- **F — besides a step and its forward successor, the remaining step is its back successor.** -/
theorem the_remaining_step (c k : Fin 3) (hc : k ≠ c) (hf : k ≠ next .forward c) :
    k = next .back c := by
  rw [next_eq] at hf ⊢; revert c k; decide

/-- **F — THE QUARTER-TURN CARRIES THE SQUARE.** The quarter-turn about `c` carries the forward successor
onto the back successor's line, and that onto the forward successor's other leg. From the quarter-turn's
orbit on the square: its image lies on the square and is neither leg of the forward successor, since two
quarter-turns negate. -/
theorem the_quarter_turn_carries_the_square (c : Fin 3) :
    ∃ l : Leg, step (next .forward c) * quarter c = sunit (next .back c, l) ∧
      sunit (next .back c, l) * quarter c = sunit (next .forward c, .back) := by
  obtain ⟨hset, hsq, -⟩ := the_square_is_the_quarter_turns_orbit c
  have hmem : step (next .forward c) * quarter c ∈ link c := by rw [← hset]; simp
  obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp hmem
  have hac : a.1 ≠ c := (Finset.mem_filter.mp ha).2
  have hneg : ∀ k : Fin 3, step k ≠ -step k := by decide
  have haf : a.1 ≠ next .forward c := by
    obtain ⟨k, l⟩ := a
    intro e
    simp only at e
    subst e
    cases l with
    | forward =>
        have h1 : step (next .forward c) * quarter c = step (next .forward c) := hau.symm
        rw [h1, h1] at hsq
        exact hneg _ hsq
    | back =>
        have h1 : step (next .forward c) * quarter c = -step (next .forward c) := hau.symm
        rw [h1, neg_mul, h1, neg_neg] at hsq
        exact hneg _ hsq
  have hag := the_remaining_step c a.1 hac haf
  have h1 : step (next .forward c) * quarter c = sunit (next .back c, a.2) := by
    rw [← hag]; exact hau.symm
  refine ⟨a.2, h1, ?_⟩
  rw [← h1]
  exact hsq

/-- **F — a map of the steps fixing one step and exchanging its two successors is a bijection that
reverses the successor.** -/
theorem exchange_of_successors : ∀ (c : Fin 3) (p : Fin 3 → Fin 3), p c = c →
    p (nextC .forward c) = nextC .back c → p (nextC .back c) = nextC .forward c →
    Bijective p ∧ rev p = true := by decide

/-- **F — flips fixing one step and flipping exactly one of its two successors have odd parity.** -/
theorem one_successor_flipped : ∀ (c : Fin 3) (h : Fin 3 → Bool), h c = false →
    h (nextC .forward c) = !h (nextC .back c) → xor3 h = true := by decide

/-- **F — A MAP COMMUTING WITH THE LEG SWAP THAT FIXES A STEP AND TURNS ITS SQUARE IS A ROTATION.** It
carries the forward successor onto the back successor's line and that onto the forward successor's other
leg; so it exchanges the two successors, flipping exactly one, and keeps the orientation. -/
theorem rotation_of_square (R : SignedStep → SignedStep) (c : Fin 3)
    (hswap : ∀ (i : Fin 3) (l : Leg), R (i, legSwap l) = ((R (i, l)).1, legSwap (R (i, l)).2))
    (hc : R (c, .forward) = (c, .forward)) (l₀ : Leg)
    (hf : R (next .forward c, .forward) = (next .back c, l₀))
    (hg : R (next .back c, l₀) = (next .forward c, .back)) : Rotation R := by
  have hgf : R (next .back c, .forward) =
      (next .forward c, if l₀ = .forward then .back else .forward) := by
    cases l₀ with
    | forward => exact hg
    | back =>
        have e := hswap (next .back c) .back
        rw [hg] at e
        exact e
  have sc : stepMap R c = c := by unfold stepMap; rw [hc]
  have sf : stepMap R (next .forward c) = next .back c := by unfold stepMap; rw [hf]
  have sg : stepMap R (next .back c) = next .forward c := by unfold stepMap; rw [hgf]
  have fc : flipOf R c = false := by unfold flipOf; rw [hc]; rfl
  have ff : flipOf R (next .forward c) = !flipOf R (next .back c) := by
    unfold flipOf; rw [hf, hgf]; cases l₀ <;> rfl
  rw [next_eq, next_eq] at sf sg ff
  obtain ⟨hbij, hrev⟩ := exchange_of_successors c _ sc sf sg
  exact ⟨hswap, hbij, by rw [hrev, flipPar, one_successor_flipped c _ fc ff]⟩

/-- **F — EVERY FORCED TRANSITION IS A ROTATION.** Readings of one step give the identity; readings of two
steps compose to `±` the quarter-turn about the third, and the transition fixes that step and turns its
square by the composite. -/
theorem transition_rotation (a b : SignedStep) : Rotation (transition a b) := by
  by_cases hab : a.1 = b.1
  · rw [(transition_eq_id_iff a b).mpr hab]; exact Rotation.id
  · obtain ⟨l₀, h1, h2⟩ := the_quarter_turn_carries_the_square (third a.1 b.1)
    have hsucc := RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld.the_legs_successors_are_the_other_two
      .forward (third a.1 b.1)
    have hT : ∀ x : SignedStep, x.1 ≠ third a.1 b.1 →
        transition a b x = onSquare (sunit a * sunit b) x := by
      intro x hx; unfold transition; rw [if_neg hab, if_neg hx]
    have hC : transition a b (third a.1 b.1, .forward) = (third a.1 b.1, .forward) := by
      unfold transition; rw [if_neg hab, if_pos rfl]
    have hswap : ∀ (i : Fin 3) (l : Leg), transition a b (i, legSwap l) =
        ((transition a b (i, l)).1, legSwap (transition a b (i, l)).2) :=
      fun i l => transition_commutes_with_the_leg_swap a b (i, l)
    have hf : next .forward (third a.1 b.1) ≠ third a.1 b.1 := hsucc.2.2
    have hg : next .back (third a.1 b.1) ≠ third a.1 b.1 := hsucc.2.1
    rcases composite_is_a_quarter_turn a b hab with hw | hw
    · -- the composite is the quarter-turn: the transition turns the square by its negative
      refine rotation_of_square _ (third a.1 b.1) hswap hC (legSwap l₀) ?_ ?_
      · rw [hT _ hf, hw]
        apply onSquare_eq
        show sunit _ = step (next .forward (third a.1 b.1)) * -quarter (third a.1 b.1)
        rw [mul_neg, h1, sunit_legSwap]
      · rw [hT _ hg, hw]
        apply onSquare_eq
        rw [sunit_legSwap, neg_mul, mul_neg, neg_neg, h2]
    · -- the composite is the quarter-turn's negative: the transition turns the square by it
      refine rotation_of_square _ (third a.1 b.1) hswap hC l₀ ?_ ?_
      · rw [hT _ hf, hw]
        apply onSquare_eq
        show sunit _ = step (next .forward (third a.1 b.1)) * -(-quarter (third a.1 b.1))
        rw [neg_neg, h1]
      · rw [hT _ hg, hw]
        apply onSquare_eq
        rw [neg_neg, h2]

/-! ## §3 — rotations act on the corner flags -/

/-- A map of the signed steps **acts on a corner flag**: it carries the signed triple and moves the
step. -/
def actF (R : SignedStep → SignedStep) (F : SFlag) : SFlag := (carry R F.1, stepMap R F.2)

/-- A flag's **signed edge**: its step, on the leg its triple carries it. -/
def edgeOf (F : SFlag) : SignedStep := (F.2, F.1 F.2)

theorem actF_id (F : SFlag) : actF id F = F := by
  refine Prod.ext ?_ rfl
  funext j
  show (id (stepPre id j, F.1 (stepPre id j))).2 = F.1 j
  rw [stepPre_eq]
  exact congrArg F.1 (pre_id j)

/-- **F — THE ACTION COMPOSES.** -/
theorem actF_comp {f g : SignedStep → SignedStep} (hf : Rotation f) (hg : Rotation g) (F : SFlag) :
    actF (f ∘ g) F = actF f (actF g F) := by
  apply Prod.ext
  · funext j
    show carry (f ∘ g) F.1 j = carry f (carry g F.1) j
    rw [(hf.comp hg).carry_apply, hf.carry_apply, hg.carry_apply]
    set i := pre (stepMap g) (pre (stepMap f) j)
    have hi : pre (stepMap (f ∘ g)) j = i := by
      have hfg : stepMap (f ∘ g) i = j := by
        rw [stepMap_comp hf hg]
        show stepMap f (stepMap g i) = j
        rw [pre_spec _ hg.bij, pre_spec _ hf.bij]
      rw [← hfg, pre_apply _ (hf.comp hg).bij]
    have hgi : stepMap g i = pre (stepMap f) j := pre_spec _ hg.bij _
    rw [hi, flipOf_comp hf hg, hgi, xorLeg_xor]
  · show stepMap (f ∘ g) F.2 = stepMap f (stepMap g F.2)
    rw [stepMap_comp hf hg]; rfl

theorem tripleLeg_carry {R : SignedStep → SignedStep} (h : Rotation R) (T : Triple) :
    RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.tripleLeg (carry R T) =
      xorLeg (flipPar R)
        (RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.tripleLeg T) := by
  rw [tripleLeg_eq, tripleLeg_eq,
    show carry R T = fun j => xorLeg (flipOf R (pre (stepMap R) j)) (T (pre (stepMap R) j)) from
      funext (h.carry_apply T),
    legC_flips _ (pre_bijective _ h.bij)]
  rfl

/-- **F — A ROTATION MOVES A FLAG'S SUCCESSOR BY ITS STEP MAP.** -/
theorem succ_actF {R : SignedStep → SignedStep} (h : Rotation R) (F : SFlag) :
    succ (actF R F) = stepMap R (succ F) := by
  show next (RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.tripleLeg (carry R F.1))
    (stepMap R F.2) = stepMap R (next
      (RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.tripleLeg F.1) F.2)
  rw [tripleLeg_carry h, next_rev _ h.bij, h.orient, xorLeg_xorLeg]

/-- **F — and its face.** -/
theorem faceGap_actF {R : SignedStep → SignedStep} (h : Rotation R) (F : SFlag) :
    faceGap (actF R F) = stepMap R (faceGap F) := by
  show third (stepMap R F.2) (succ (actF R F)) = stepMap R (third F.2 (succ F))
  rw [succ_actF h]
  exact third_comm _ h.bij _ _ (fun e => (next_spec _ _).1 e.symm)

theorem carry_flipAt {R : SignedStep → SignedStep} (h : Rotation R) (T : Triple) (m : Fin 3) :
    carry R (flipAt T m) = flipAt (carry R T) (stepMap R m) := by
  funext j
  unfold flipAt
  simp only [h.carry_apply, Function.update_apply]
  by_cases hj : j = stepMap R m
  · have hq : pre (stepMap R) j = m := by rw [hj, pre_apply _ h.bij]
    rw [if_pos hq, if_pos hj, hq, pre_apply _ h.bij, xorLeg_legSwap]
  · have hq : pre (stepMap R) j ≠ m := fun e => hj (by rw [← e, pre_spec _ h.bij])
    rw [if_neg hq, if_neg hj]

/-- **F — A ROTATION COMMUTES WITH THE TURN.** -/
theorem actF_turn {R : SignedStep → SignedStep} (h : Rotation R) (F : SFlag) :
    actF R (turnF F) = turnF (actF R F) := by
  show (carry R F.1, stepMap R (succ F)) = (carry R F.1, succ (actF R F))
  rw [succ_actF h]

/-- **F — AND WITH THE CROSSING.** -/
theorem actF_cross {R : SignedStep → SignedStep} (h : Rotation R) (F : SFlag) :
    actF R (crossF F) = crossF (actF R F) := by
  show (carry R (flipAt F.1 (faceGap F)), stepMap R (succ F)) =
    (flipAt (carry R F.1) (faceGap (actF R F)), succ (actF R F))
  rw [succ_actF h, faceGap_actF h, carry_flipAt h]

/-- **F — a rotation sends a flag's signed edge to its image.** -/
theorem edgeOf_actF {R : SignedStep → SignedStep} (h : Rotation R) (F : SFlag) :
    edgeOf (actF R F) = R (edgeOf F) := by
  show (stepMap R F.2, carry R F.1 (stepMap R F.2)) = R (F.2, F.1 F.2)
  rw [h.carry_apply, pre_apply _ h.bij, h.apply]

/-- **F — A ROTATION FIXING ONE CORNER FLAG IS THE IDENTITY.** The turn and the crossing connect the
flags and the rotation commutes with both, so it fixes every flag; a flag carries every signed step as
its edge. -/
theorem rotation_free {R : SignedStep → SignedStep} (h : Rotation R) (F : SFlag)
    (hF : actF R F = F) : R = id := by
  have key : ∀ x y : SFlag, Relation.EqvGen (fun u v => v =
      RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.turn u ∨
      v = RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.cross u) x y →
      (actF R x = x ↔ actF R y = y) := by
    intro x y hxy
    induction hxy with
    | rel u v huv =>
        rcases huv with rfl | rfl
        · show actF R u = u ↔ actF R (turnF u) = turnF u
          rw [actF_turn h]
          exact ⟨fun e => by rw [e], fun e =>
            RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.turn.injective e⟩
        · show actF R u = u ↔ actF R (crossF u) = crossF u
          rw [actF_cross h]
          exact ⟨fun e => by rw [e], fun e =>
            RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.cross.injective e⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hall : ∀ G : SFlag, actF R G = G := fun G =>
    (key F G (RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.connected F G)).mp hF
  funext ⟨i, l⟩
  have hG := hall (fun _ => l, i)
  have hs : stepMap R i = i := congrArg Prod.snd hG
  have hc : carry R (fun _ => l) i = l := congrFun (congrArg Prod.fst hG) i
  rw [h.carry_apply, show pre (stepMap R) i = i by
    conv_lhs => rw [← hs]
    exact pre_apply _ h.bij i] at hc
  rw [h.apply, hs, (xorLeg_eq_self _ _).mp hc]
  rfl

/-! ## §4 — the crossing is the star's crossing after the transition -/

/-- **F — A CROSSING BETWEEN TWO CLOSURES IS THE STAR'S CROSSING AFTER THE TRANSITION.** The transition
carries the face onto the other's other leg, so the carried flag's face is the other's step. -/
theorem crossLocal_eq (a b : SignedStep) (hab : b ≠ a) (F : SFlag) (hF : faceRd F = a) :
    crossLocal a b F = crossF (actF (transition b a) F) := by
  have hR := transition_rotation b a
  have hface : faceGap F = a.1 := congrArg Prod.fst hF
  have hstep : stepMap (transition b a) a.1 = b.1 := by
    have e := the_transition_carries_the_face_onto_its_other_side b a (Ne.symm hab)
    have e1 : transition b a a = transition b a (a.1, a.2) := rfl
    rw [e1, hR.apply] at e
    exact (Prod.ext_iff.mp e).1
  show (flipAt (carry (transition b a) F.1) b.1, stepMap (transition b a) (succ F)) =
    (flipAt (carry (transition b a) F.1) (faceGap (actF (transition b a) F)),
      succ (actF (transition b a) F))
  rw [faceGap_actF hR, succ_actF hR, hface, hstep]

/-! ### the three crossing facts, from `crossLocal_eq` -/

theorem legSwap_ne (l : Leg) : legSwap l ≠ l := by cases l <;> decide

/-- **F — a rotation sends a flag's face reading to its image.** -/
theorem faceRd_actF {R : SignedStep → SignedStep} (h : Rotation R) (F : SFlag) :
    faceRd (actF R F) = R (faceRd F) := by
  show (faceGap (actF R F), carry R F.1 (faceGap (actF R F))) = R (faceGap F, F.1 (faceGap F))
  rw [faceGap_actF h, h.carry_apply, pre_apply _ h.bij, h.apply]

/-- **F — the star's crossing reads the face from its other leg.** -/
theorem faceRd_crossF (y : SFlag) : faceRd (crossF y) = ((faceRd y).1, legSwap (faceRd y).2) := by
  simp only [faceRd, faceGap, succ, crossF_eq, tripleLeg_eq, next_eq]
  revert y; decide

theorem crossF_crossF (y : SFlag) : crossF (crossF y) = y :=
  RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.cross_involutive y

/-- **F — ACROSS ONE STEP'S TWO LEGS THE CROSSING IS THE STAR'S**: the transition between them is the
identity. -/
theorem crossLocal_of_one_step (x : SFlag) :
    crossLocal (faceRd x) ((faceRd x).1, legSwap (faceRd x).2) x = crossF x := by
  have hne : ((faceRd x).1, legSwap (faceRd x).2) ≠ faceRd x :=
    fun e => legSwap_ne _ (congrArg Prod.snd e)
  rw [crossLocal_eq _ _ hne x rfl,
    (transition_eq_id_iff ((faceRd x).1, legSwap (faceRd x).2) (faceRd x)).mpr rfl, actF_id]

/-- **F — IT CARRIES A FLAG ON `a` TO A FLAG ON `b`.** The transition carries `a` onto `b`'s other leg,
and the star's crossing reads the face from its other leg. -/
theorem crossLocal_face (a b : SignedStep) (h : b ≠ a) (x : SFlag) (hx : faceRd x = a) :
    faceRd (crossLocal a b x) = b := by
  rw [crossLocal_eq a b h x hx, faceRd_crossF, faceRd_actF (transition_rotation b a), hx,
    the_transition_carries_the_face_onto_its_other_side b a (Ne.symm h)]
  show (b.1, legSwap (legSwap b.2)) = b
  rw [legSwap_involutive]

/-- **F — AND BACK.** The crossing back is the star's crossing after the transition back, which undoes
the transition. -/
theorem crossLocal_back (a b : SignedStep) (h : b ≠ a) (x : SFlag) (hx : faceRd x = a) :
    crossLocal b a (crossLocal a b x) = x := by
  rw [crossLocal_eq b a (Ne.symm h) _ (crossLocal_face a b h x hx), crossLocal_eq a b h x hx,
    actF_cross (transition_rotation a b), crossF_crossF,
    ← actF_comp (transition_rotation a b) (transition_rotation b a),
    show transition a b ∘ transition b a = id from funext (transition_back b a), actF_id]

/-! ## §5 — the twenty-four -/

/-- A transition, as a permutation: the transition back is its inverse. -/
def transPerm (a b : SignedStep) : Perm SignedStep :=
  ⟨transition a b, transition b a, transition_back a b, transition_back b a⟩

/-- The group the transitions **generate**. -/
def generated : Subgroup (Perm SignedStep) :=
  Subgroup.closure (Set.range fun p : SignedStep × SignedStep => transPerm p.1 p.2)

theorem transPerm_mem (a b : SignedStep) : transPerm a b ∈ generated :=
  Subgroup.subset_closure ⟨(a, b), rfl⟩

theorem rotation_pow {g : Perm SignedStep} (hg : Rotation g) (n : ℕ) : Rotation ⇑(g ^ n) := by
  induction n with
  | zero => rw [pow_zero, Equiv.Perm.coe_one]; exact Rotation.id
  | succ n ih => rw [pow_succ, Equiv.Perm.coe_mul]; exact ih.comp hg

/-- **The rotations**, as a group: the identity is one, they compose, and in a finite group an inverse is a
power. -/
def rotations : Subgroup (Perm SignedStep) where
  carrier := {g | Rotation g}
  one_mem' := by show Rotation ⇑(1 : Perm SignedStep); rw [Equiv.Perm.coe_one]; exact Rotation.id
  mul_mem' := by
    intro f g hf hg
    show Rotation ⇑(f * g); rw [Equiv.Perm.coe_mul]; exact Rotation.comp hf hg
  inv_mem' := by
    intro g hg
    have hN : 0 < Fintype.card (Perm SignedStep) := Fintype.card_pos
    have e : g⁻¹ = g ^ (Fintype.card (Perm SignedStep) - 1) := by
      symm; apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hN, pow_card_eq_one]
    show Rotation ⇑g⁻¹; rw [e]; exact rotation_pow hg _

/-- **F — the transitions generate only rotations.** -/
theorem generated_le_rotations : generated ≤ rotations := by
  rw [generated, Subgroup.closure_le]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact transition_rotation a b

/-- The **code** of a map of the signed steps: its step map and its flips. -/
def code (R : SignedStep → SignedStep) : (Fin 3 → Fin 3) × (Fin 3 → Bool) := (stepMap R, flipOf R)

/-- The codes a rotation can have: a bijection of the steps, flips of matching parity. -/
abbrev Code : Type := {c : (Fin 3 → Fin 3) × (Fin 3 → Bool) // Bijective c.1 ∧ rev c.1 = xor3 c.2}

/-- **F — there are twenty-four.** -/
theorem card_codes : Fintype.card Code = 24 := by decide

/-- **F — a rotation is fixed by its code.** -/
theorem rotation_eq_of_code {R S : SignedStep → SignedStep} (hR : Rotation R) (hS : Rotation S)
    (h : code R = code S) : R = S := by
  have h1 : stepMap R = stepMap S := congrArg Prod.fst h
  have h2 : flipOf R = flipOf S := congrArg Prod.snd h
  funext ⟨i, l⟩
  rw [hR.apply, hS.apply, h1, h2]

/-- **F — SO THE ROTATIONS NUMBER AT MOST TWENTY-FOUR.** -/
theorem card_rotations_le : Nat.card rotations ≤ 24 := by
  have hinj : Injective (fun g : rotations => (⟨code g.1, g.2.bij, g.2.orient⟩ : Code)) := by
    intro g h e
    exact Subtype.ext (Equiv.ext (congrFun (rotation_eq_of_code g.2 h.2 (congrArg Subtype.val e))))
  have := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card (α := Code), card_codes] at this

/-- **F — a transition carries any signed step to any other not on the first's line reversed.** The
transition from `y`'s other leg carries the reading `x` onto `y`. -/
theorem one_transition_carries (x y : SignedStep) (h : x ≠ (y.1, legSwap y.2)) :
    transPerm (y.1, legSwap y.2) x x = y := by
  show transition (y.1, legSwap y.2) x x = y
  rw [the_transition_carries_the_face_onto_its_other_side _ _ h]
  show (y.1, legSwap (legSwap y.2)) = y
  rw [legSwap_involutive]

/-- **F — THE GENERATED GROUP CARRIES EVERY SIGNED STEP TO EVERY OTHER**, by at most two transitions. -/
theorem the_orbit_is_everything (x y : SignedStep) : ∃ g ∈ generated, g x = y := by
  by_cases h : x = (y.1, legSwap y.2)
  · set z : SignedStep := (x.1 + 1, .forward)
    have hz1 : z.1 ≠ x.1 := by simp [z]
    have hxz : x ≠ (z.1, legSwap z.2) := fun e => hz1 (congrArg Prod.fst e).symm
    have hzy : z ≠ (y.1, legSwap y.2) :=
      fun e => hz1 ((congrArg Prod.fst e).trans (congrArg Prod.fst h).symm)
    refine ⟨transPerm (y.1, legSwap y.2) z * transPerm (z.1, legSwap z.2) x,
      mul_mem (transPerm_mem _ _) (transPerm_mem _ _), ?_⟩
    rw [Equiv.Perm.mul_apply, one_transition_carries x z hxz, one_transition_carries z y hzy]
  · exact ⟨_, transPerm_mem _ _, one_transition_carries x y h⟩

/-- The base signed step. -/
def base : SignedStep := (0, .forward)

/-- The transition about the base step, as a permutation. -/
def quarterAtBase : Perm SignedStep :=
  transPerm (next .forward 0, .forward) (next .back 0, .forward)

theorem quarterAtBase_apply (x : SignedStep) : quarterAtBase x = aboutStep 0 .forward x := rfl

/-- **F — its powers carry the base's forward successor round its square.** -/
theorem quarterAtBase_pow :
    (quarterAtBase ^ 0) (next .forward 0, .forward) = (next .forward 0, .forward) ∧
    (quarterAtBase ^ 1) (next .forward 0, .forward) = (next .back 0, .forward) ∧
    (quarterAtBase ^ 2) (next .forward 0, .forward) = (next .forward 0, .back) ∧
    (quarterAtBase ^ 3) (next .forward 0, .forward) = (next .back 0, .back) := by
  have h1 : quarterAtBase (next .forward 0, .forward) = (next .back 0, .forward) := by
    rw [quarterAtBase_apply, aboutStep_forward]
  have h2 : quarterAtBase (next .back 0, .forward) = (next .forward 0, .back) := by
    rw [quarterAtBase_apply, aboutStep_back]
  have h3 : quarterAtBase (next .forward 0, .back) = (next .back 0, .back) := by
    rw [quarterAtBase_apply]
    have e := transition_commutes_with_the_leg_swap (next .forward 0, .forward)
      (next .back 0, .forward) (next .forward 0, .forward)
    unfold aboutStep
    exact e.trans (by rw [show transition (next .forward 0, .forward) (next .back 0, .forward)
      (next .forward 0, .forward) = (next .back 0, .forward) from aboutStep_forward 0 .forward]; rfl)
  refine ⟨rfl, by rw [pow_one]; exact h1, ?_, ?_⟩
  · rw [pow_succ, Equiv.Perm.mul_apply, pow_one, h1, h2]
  · rw [pow_succ, Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply, pow_one, h1, h2, h3]

/-- **F — FOUR ELEMENTS OF THE GENERATED GROUP FIX THE BASE**: the powers of the transition about it. -/
theorem four_in_the_stabilizer :
    4 ≤ Nat.card (MulAction.stabilizer generated base) := by
  have hq : quarterAtBase ∈ generated := transPerm_mem _ _
  have hfix : ∀ n : ℕ, (quarterAtBase ^ n) base = base := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ, Equiv.Perm.mul_apply, quarterAtBase_apply, aboutStep_centre 0 _ _ rfl, ih]
  let f : Fin 4 → MulAction.stabilizer generated base :=
    fun i => ⟨⟨quarterAtBase ^ (i : ℕ), pow_mem hq _⟩, hfix i⟩
  have hv : ∀ i : Fin 4, (quarterAtBase ^ (i : ℕ)) (next .forward 0, .forward) =
      ![(next .forward 0, .forward), (next .back 0, .forward), (next .forward 0, .back),
        (next .back 0, .back)] i := by
    obtain ⟨p0, p1, p2, p3⟩ := quarterAtBase_pow
    intro i; fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact p3
  have hvinj : Injective (![(next .forward 0, Leg.forward), (next .back 0, Leg.forward),
      (next .forward 0, Leg.back), (next .back 0, Leg.back)] : Fin 4 → SignedStep) := by decide
  have hinj : Injective f := by
    intro i j e
    have e' : (quarterAtBase ^ (i : ℕ)) (next .forward 0, .forward) =
        (quarterAtBase ^ (j : ℕ)) (next .forward 0, .forward) := by
      have := congrArg (fun g : MulAction.stabilizer generated base => (g.1.1 : Perm SignedStep)) e
      simp only [f] at this
      rw [this]
    apply hvinj
    rw [← hv i, ← hv j]
    exact e'
  have := Nat.card_le_card_of_injective f hinj
  simpa using this

/-- **F — the generated group has at least twenty-four elements**: its orbit through the base is all six
signed steps, and its stabilizer there has at least four. -/
theorem card_generated_ge : 24 ≤ Nat.card generated := by
  have horb : MulAction.orbit generated base = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨g, hg, hgy⟩ := the_orbit_is_everything base y
    exact ⟨⟨g, hg⟩, hgy⟩
  have hidx : (MulAction.stabilizer generated base).index = 6 := by
    rw [MulAction.index_stabilizer, horb, Set.ncard_univ, Nat.card_eq_fintype_card]; rfl
  have hmul := (MulAction.stabilizer generated base).card_mul_index
  rw [hidx] at hmul
  have h4 := four_in_the_stabilizer
  omega

/-- **F — THE TRANSITIONS GENERATE EXACTLY THE ROTATIONS.** -/
theorem the_transitions_generate_the_rotations : generated = rotations :=
  Subgroup.eq_of_le_of_card_ge generated_le_rotations (card_rotations_le.trans card_generated_ge)

/-- **F — AND THEY ARE TWENTY-FOUR.** -/
theorem card_generated : Nat.card generated = 24 :=
  le_antisymm ((Subgroup.card_le_of_le generated_le_rotations).trans card_rotations_le) card_generated_ge

/-! ## Capstone -/

/-- **F (capstone) — the transitions generate the twenty-four rotations.**

(i) Every forced transition is a rotation; rotations compose, act on the corner flags commuting with the
turn and the crossing, and a rotation fixing one flag is the identity.
(ii) A crossing between two closures is the star's crossing after the transition; across one step's two
legs it is the star's crossing, it carries a flag on the one reading to a flag on the other, and back.
(iii) The transitions generate exactly the rotations, and they are twenty-four. -/
theorem the_transitions_generate_the_twenty_four_rotations :
    (∀ a b : SignedStep, Rotation (transition a b)) ∧
    (∀ {f g : SignedStep → SignedStep}, Rotation f → Rotation g → Rotation (f ∘ g)) ∧
    (∀ {R : SignedStep → SignedStep}, Rotation R → ∀ F : SFlag,
      actF R (turnF F) = turnF (actF R F) ∧ actF R (crossF F) = crossF (actF R F)) ∧
    (∀ {R : SignedStep → SignedStep}, Rotation R → ∀ F : SFlag, actF R F = F → R = id) ∧
    (∀ a b : SignedStep, b ≠ a → ∀ F : SFlag, faceRd F = a →
      crossLocal a b F = crossF (actF (transition b a) F)) ∧
    (∀ x : SFlag, crossLocal (faceRd x) ((faceRd x).1, legSwap (faceRd x).2) x = crossF x) ∧
    (∀ a b : SignedStep, b ≠ a → ∀ x : SFlag, faceRd x = a →
      faceRd (crossLocal a b x) = b ∧ crossLocal b a (crossLocal a b x) = x) ∧
    generated = rotations ∧ Nat.card generated = 24 :=
  ⟨transition_rotation, fun hf hg => hf.comp hg, fun h F => ⟨actF_turn h F, actF_cross h F⟩,
   fun h F hF => rotation_free h F hF, crossLocal_eq, crossLocal_of_one_step,
   fun a b h x hx => ⟨crossLocal_face a b h x hx, crossLocal_back a b h x hx⟩,
   the_transitions_generate_the_rotations, card_generated⟩

/-! ## Axiom footprint -/

#print axioms the_quarter_turn_carries_the_square
#print axioms rotation_of_square
#print axioms transition_rotation
#print axioms Rotation.comp
#print axioms actF_comp
#print axioms actF_turn
#print axioms actF_cross
#print axioms rotation_free
#print axioms crossLocal_eq
#print axioms faceRd_actF
#print axioms faceRd_crossF
#print axioms crossLocal_of_one_step
#print axioms crossLocal_face
#print axioms crossLocal_back
#print axioms card_codes
#print axioms card_rotations_le
#print axioms the_orbit_is_everything
#print axioms four_in_the_stabilizer
#print axioms card_generated_ge
#print axioms the_transitions_generate_the_rotations
#print axioms card_generated
#print axioms the_transitions_generate_the_twenty_four_rotations

end RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations
