/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheHopfLiftCarriesTheMinimalBinary — every rotation of the signed steps lifts to the even part, acting
  on the signed quarters by conjugation; the lift's reinforcing coordinate carries the minimal binary: a
  half-turn's lift has none and squares to minus its norm, an order-three rotation's lift cubes to `−8a³`
  and an order-four rotation's lift to the fourth to `−4a⁴`, with `a` the reinforcing coordinate; so the
  lift whose reinforcing component is positive returns with the half-turn's sign after a full turn

## §1 — lifting a rotation

A rotation moves the signed steps; a signed step's quarter is the quarter-turn about its step, signed by
its leg (`squC`). An even element **lifts** a map of the signed steps when it carries each signed quarter
to the image's quarter by conjugation: `L · q(x) = q(R x) · L` (`Lifts`). Lifts compose (`lifts_comp`),
the conjugate lifts the inverse (`lifts_inv`), the real unit lifts the identity (`lifts_id`), and a real
lift lifts only the identity (`real_lift_is_identity`).

## §2 — every rotation lifts

A transition about a step in the sense of a leg is lifted by the real unit plus the signed quarter-turn
about that step (`aboutStep_lifts`): the quarter-turn about the step commutes with it, and the two
successors' quarters turn into each other. A transition between readings of one step is the identity. So
every transition lifts (`transition_lifts`), and by induction over the group they generate, which is all
the rotations, every rotation has a lift of nonzero norm (`every_rotation_lifts`).

## §3 — the binary in the lift

Write a lift as its reinforcing coordinate `a` and its non-reinforcing part `v`. Its square is
`(a² − |v|², 2av)` and its cube `(a³ − 3a|v|², (3a² − |v|²)v)` (`sq_coords`, `cube_coords`).

  > **`half_turn_lift`** — a lift of a half-turn has no reinforcing component and squares to minus its
  > norm;
  > **`order_three_lift`** — a lift of an order-three rotation has `|v|² = 3a²`, `a ≠ 0`, and cubes to
  > `−8a³`;
  > **`order_four_lift`** — a lift of an order-four rotation whose square is a half-turn has `|v|² = a²`,
  > `a ≠ 0`, and its fourth power is `−4a⁴`.

## §4 — the flags

The rotations act freely on the flags and are as many, so they act regularly (`regular`): a flag's turn,
crossing and passage are each realized by one rotation at the flag (`turnRot`, `crossRot`, `passRot`).
Since every rotation commutes with the turn, the crossing and the passage, these have orders three, two and
four, the passage's square a half-turn (`turnRot_order`, `crossRot_order`, `passRot_order`), and the
passage is the crossing after the turn (`passRot_eq`).

## §5 — the lifts at a flag

The crossing's lift has no reinforcing component and squares to minus its norm (`crossing_lift`); the
turn's lift cubes to `−8a³` (`turn_lift`); the passage's lift to the fourth is `−4a⁴` (`passage_lift`);
and the passage's lift times the turn's conjugate, which lifts the crossing, has no reinforcing component
and squares to minus its norm (`the_defect`), for any lifts.

## §6 — the forced lifts, and the reinforcing mode

The lift of the transition about a step is the gluing's forced lift, read from the reversed side
(`aboutStep_lift_is_forced`). In the reinforcing mode, positive reinforcing coordinate, the turn returns
after three turns with the half-turn's sign (`turn_lift_reinforcing`); the passage does after four in
either mode (`passage_lift_sign`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheEvenPartIsAQuaternionAlgebra
import RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheHopfLiftCarriesTheMinimalBinary

open Function Equiv Equiv.Perm
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheLegsForceTheDoubling (legSwap legSwap_involutive)
open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld (SignedStep next third legSign)
open RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange (nextC next_eq)
open RET.Convergence.TheGluingIsForcedByTheFacesComposite
  (transition transition_eq_id_iff transition_is_about aboutStep aboutStep_forward aboutStep_back
   aboutStep_centre transition_commutes_with_the_leg_swap same_step_iff off_third successors_spec)
open RET.Convergence.TheEvenPartIsAQuaternionAlgebra
  (mulC mulC_assoc conjC normC normC_mulC scal oneC quarterC liftC)
open RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations
  (generated rotations transPerm the_transitions_generate_the_rotations)

/-- Even coordinates. -/
abbrev E : Type := Fin 4 → ℤ

/-! ## §1 — lifting a rotation -/

/-- A signed step's **quarter**: the quarter-turn about its step, signed by its leg. -/
def squC (x : SignedStep) : E := quarterC x.1 (legSign x.2)

/-- An even element **lifts** a map of the signed steps when conjugating by it carries each signed
quarter to the image's quarter. -/
def Lifts (L : E) (R : SignedStep → SignedStep) : Prop := ∀ x, mulC L (squC x) = mulC (squC (R x)) L

/-- **F — lifts compose.** By associativity of the even part. -/
theorem lifts_comp {L M : E} {R S : SignedStep → SignedStep} (hL : Lifts L R) (hM : Lifts M S) :
    Lifts (mulC L M) (R ∘ S) := by
  intro x
  rw [mulC_assoc, hM x, ← mulC_assoc, hL (S x), mulC_assoc]
  rfl

theorem mulC_scal_left (n : ℤ) (u : E) : mulC (scal n) u = n • u := by
  funext i; fin_cases i <;> simp [mulC, scal]

theorem mulC_scal_right (n : ℤ) (u : E) : mulC u (scal n) = n • u := by
  funext i; fin_cases i <;> simp [mulC, scal] <;> ring

theorem mulC_smul_left (n : ℤ) (u v : E) : mulC (n • u) v = n • mulC u v := by
  funext i; fin_cases i <;> simp [mulC] <;> ring

theorem mulC_smul_right (n : ℤ) (u v : E) : mulC u (n • v) = n • mulC u v := by
  funext i; fin_cases i <;> simp [mulC] <;> ring

theorem mulC_conj_self (L : E) : mulC L (conjC L) = scal (normC L) := by
  funext i; fin_cases i <;> simp [mulC, conjC, normC, scal] <;> ring

theorem mulC_conj_self' (L : E) : mulC (conjC L) L = scal (normC L) := by
  funext i; fin_cases i <;> simp [mulC, conjC, normC, scal] <;> ring

theorem smul_cancel {n : ℤ} (hn : n ≠ 0) {u v : E} (h : n • u = n • v) : u = v := by
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hn this

/-- **F — the conjugate lifts the inverse.** -/
theorem lifts_inv {L : E} (hN : normC L ≠ 0) {g : Perm SignedStep} (hL : Lifts L g) :
    Lifts (conjC L) ⇑g⁻¹ := by
  intro y
  have h := hL (g⁻¹ y)
  rw [show g (g⁻¹ y) = y from by simp] at h
  -- L X = Y L, so L̄ (L X) L̄ = L̄ (Y L) L̄, i.e. N · X L̄ = N · L̄ Y
  have e : mulC (mulC (conjC L) (mulC L (squC (g⁻¹ y)))) (conjC L) =
      mulC (mulC (conjC L) (mulC (squC y) L)) (conjC L) := by rw [h]
  rw [← mulC_assoc, mulC_conj_self', mulC_scal_left, mulC_assoc, mulC_assoc, mulC_conj_self,
    mulC_scal_right] at e
  -- e : N • (X L̄) = N • (L̄ Y)
  have e' : normC L • mulC (squC (g⁻¹ y)) (conjC L) = normC L • mulC (conjC L) (squC y) := by
    rw [mulC_smul_left, mulC_smul_right] at e; exact e
  exact (smul_cancel hN e').symm

/-- **F — the real unit lifts the identity.** -/
theorem lifts_id : Lifts oneC id := by
  intro x; rw [oneC, mulC_scal_left, mulC_scal_right]; rfl

/-- An even element is **real** when its non-reinforcing coordinates vanish. -/
def IsReal (L : E) : Prop := L 1 = 0 ∧ L 2 = 0 ∧ L 3 = 0

theorem real_eq_scal {L : E} (h : IsReal L) : L = scal (L 0) := by
  funext i; fin_cases i <;> simp [scal, h.1, h.2.1, h.2.2]

/-- **F — an even element commuting with the three quarter-turns is real.** -/
theorem commutes_is_real (L : E) (h : ∀ k : Fin 3, mulC L (quarterC k 1) = mulC (quarterC k 1) L) :
    IsReal L := by
  have a2 := congrFun (h 0) 2; have a3 := congrFun (h 0) 3
  have b1 := congrFun (h 1) 1; have b3 := congrFun (h 1) 3
  have c1 := congrFun (h 2) 1; have c2 := congrFun (h 2) 2
  simp [mulC, quarterC, Fin.succ] at a2 a3 b1 b3 c1 c2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem squC_eq (k : Fin 3) : squC (k, .forward) = quarterC k 1 := rfl

/-- **F — a lift of a map that fixes every signed step is real.** -/
theorem lift_of_identity_is_real {L : E} {R : SignedStep → SignedStep} (hL : Lifts L R)
    (hR : ∀ x, R x = x) : IsReal L :=
  commutes_is_real L fun k => by have := hL (k, .forward); rwa [hR] at this

/-- **F — six signed steps, six signed quarters.** -/
theorem squC_injective : Injective squC := by
  intro x y h
  revert x y; decide

/-- **F — A REAL LIFT OF NONZERO NORM LIFTS ONLY THE IDENTITY.** -/
theorem real_lift_is_identity {L : E} {R : SignedStep → SignedStep} (hL : Lifts L R)
    (hN : normC L ≠ 0) (hr : IsReal L) : ∀ x, R x = x := by
  have ha : L 0 ≠ 0 := by
    intro h0; apply hN; simp [normC, h0, hr.1, hr.2.1, hr.2.2]
  intro x
  have h := hL x
  rw [real_eq_scal hr, mulC_scal_left, mulC_scal_right] at h
  exact squC_injective (smul_cancel ha h).symm

/-! ## §2 — every rotation lifts -/

/-- **F — the quarter-turns about one step commute with its lifts.** -/
theorem centre_commutes : ∀ (c : Fin 3) (e s : ℤ),
    mulC (liftC (quarterC c e)) (quarterC c s) = mulC (quarterC c s) (liftC (quarterC c e)) := by
  intro c e s; funext i; fin_cases c <;> fin_cases i <;> simp [mulC, liftC, quarterC, Fin.succ] <;> ring

/-- **F — the lift `1 + e·q_c` turns the forward successor's quarter into the back successor's, with the
sign `−e`.** -/
theorem forward_successor_turns (c : Fin 3) (e s : ℤ) (he : e = 1 ∨ e = -1) :
    mulC (liftC (quarterC c e)) (quarterC (nextC .forward c) s) =
      mulC (quarterC (nextC .back c) (-e * s)) (liftC (quarterC c e)) := by
  funext i
  rcases he with rfl | rfl <;> fin_cases c <;> fin_cases i <;>
    simp [mulC, liftC, quarterC, Fin.succ, nextC]

/-- **F — and the back successor's into the forward successor's, with the sign `e`.** -/
theorem back_successor_turns (c : Fin 3) (e s : ℤ) (he : e = 1 ∨ e = -1) :
    mulC (liftC (quarterC c e)) (quarterC (nextC .back c) s) =
      mulC (quarterC (nextC .forward c) (e * s)) (liftC (quarterC c e)) := by
  funext i
  rcases he with rfl | rfl <;> fin_cases c <;> fin_cases i <;>
    simp [mulC, liftC, quarterC, Fin.succ, nextC]

theorem legSign_sq (l : Leg) : legSign l * legSign l = 1 := by cases l <;> rfl
theorem legSign_legSwap (l : Leg) : legSign (legSwap l) = -legSign l := by cases l <;> rfl

/-- **F — THE TRANSITION ABOUT A STEP IS LIFTED BY THE REAL UNIT PLUS ITS SIGNED QUARTER-TURN.** -/
theorem aboutStep_lifts (c : Fin 3) (l : Leg) :
    Lifts (liftC (quarterC c (-legSign l))) (aboutStep c l) := by
  have hsq : -legSign l * -legSign l - 1 = 0 := by rw [neg_mul_neg, legSign_sq]; ring
  obtain ⟨hfg, hf, hg, h3⟩ := successors_spec c
  have hfwd : aboutStep c l (next .forward c, .back) = (next .back c, legSwap l) := by
    have e := transition_commutes_with_the_leg_swap (next .forward c, .forward) (next .back c, l)
      (next .forward c, .forward)
    unfold aboutStep
    rw [show ((next .forward c, Leg.back) : SignedStep) =
      ((next .forward c, Leg.forward).1, legSwap (next .forward c, Leg.forward).2) from rfl, e]
    have := aboutStep_forward c l
    unfold aboutStep at this
    rw [this]
  have hbk : aboutStep c l (next .back c, legSwap l) = (next .forward c, .forward) := by
    have e := transition_commutes_with_the_leg_swap (next .forward c, .forward) (next .back c, l)
      (next .back c, l)
    unfold aboutStep
    rw [e]
    have := aboutStep_back c l
    unfold aboutStep at this
    rw [this]; rfl
  have he : -legSign l = 1 ∨ -legSign l = -1 := by cases l <;> simp [legSign]
  intro x
  obtain ⟨k, m⟩ := x
  by_cases hk : k = c
  · subst hk
    rw [aboutStep_centre k l _ rfl]
    exact centre_commutes k _ _
  · rcases off_third _ _ k hfg (by rw [h3]; exact hk) with rfl | rfl
    · have key := forward_successor_turns c (-legSign l) (legSign m) he
      rw [← next_eq, ← next_eq] at key
      cases m with
      | forward =>
          rw [aboutStep_forward]; simp only [squC]; rw [key]; congr 2; simp [legSign]
      | back =>
          rw [hfwd]; simp only [squC]; rw [key, legSign_legSwap]; congr 2; simp [legSign]
    · have key := back_successor_turns c (-legSign l) (legSign m) he
      rw [← next_eq, ← next_eq] at key
      by_cases hm : m = l
      · subst hm
        rw [aboutStep_back]; simp only [squC]; rw [key]; congr 2
        rw [neg_mul, legSign_sq]; rfl
      · have hm' : m = legSwap l := by cases m <;> cases l <;> simp_all [legSwap]
        subst hm'
        rw [hbk]; simp only [squC]; rw [key, legSign_legSwap, neg_mul_neg, legSign_sq]; rfl

theorem normC_liftC_quarter (c : Fin 3) (l : Leg) : normC (liftC (quarterC c (-legSign l))) ≠ 0 := by
  rw [RET.Convergence.TheEvenPartIsAQuaternionAlgebra.the_quarter_turns_lift c _
    (by cases l <;> simp [legSign])]
  norm_num

/-- **F — EVERY TRANSITION LIFTS**, with nonzero norm. -/
theorem transition_lifts (a b : SignedStep) :
    ∃ L : E, normC L ≠ 0 ∧ Lifts L (transition a b) := by
  by_cases hab : a.1 = b.1
  · refine ⟨oneC, by decide, ?_⟩
    rw [(transition_eq_id_iff a b).mpr hab]
    exact lifts_id
  · obtain ⟨l, hl⟩ := transition_is_about a b hab
    rw [hl]
    exact ⟨_, normC_liftC_quarter _ l, aboutStep_lifts _ l⟩

/-- **F — EVERY ROTATION LIFTS**, with nonzero norm: by induction over the group the transitions
generate, which is all the rotations. -/
theorem every_rotation_lifts (g : Perm SignedStep) (hg : g ∈ rotations) :
    ∃ L : E, normC L ≠ 0 ∧ Lifts L g := by
  rw [← the_transitions_generate_the_rotations] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      exact transition_lifts a b
  | one => exact ⟨oneC, by decide, lifts_id⟩
  | mul x y _ _ hx hy =>
      obtain ⟨L, hL, hLx⟩ := hx
      obtain ⟨M, hM, hMy⟩ := hy
      refine ⟨mulC L M, by rw [normC_mulC]; exact mul_ne_zero hL hM, ?_⟩
      rw [Equiv.Perm.coe_mul]; exact lifts_comp hLx hMy
  | inv x _ hx =>
      obtain ⟨L, hL, hLx⟩ := hx
      refine ⟨conjC L, ?_, lifts_inv hL hLx⟩
      have : normC (conjC L) = normC L := by simp [normC, conjC]
      rw [this]; exact hL

/-! ## §3 — the binary in the lift -/

/-- The squared norm of the non-reinforcing part. -/
def imNorm (L : E) : ℤ := L 1 ^ 2 + L 2 ^ 2 + L 3 ^ 2

theorem normC_split (L : E) : normC L = L 0 ^ 2 + imNorm L := by simp [normC, imNorm]; ring

/-- **F — the square: `(a² − |v|², 2av)`.** -/
theorem sq_coords (L : E) :
    mulC L L = ![L 0 ^ 2 - imNorm L, 2 * L 0 * L 1, 2 * L 0 * L 2, 2 * L 0 * L 3] := by
  funext i; fin_cases i <;> simp [mulC, imNorm] <;> ring

/-- **F — the cube: `(a³ − 3a|v|², (3a² − |v|²)v)`.** -/
theorem cube_coords (L : E) :
    mulC (mulC L L) L = ![L 0 ^ 3 - 3 * L 0 * imNorm L, (3 * L 0 ^ 2 - imNorm L) * L 1,
      (3 * L 0 ^ 2 - imNorm L) * L 2, (3 * L 0 ^ 2 - imNorm L) * L 3] := by
  funext i; fin_cases i <;> simp [mulC, imNorm] <;> ring

theorem imNorm_eq_zero {L : E} (h : imNorm L = 0) : IsReal L := by
  unfold imNorm at h
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (L 1), sq_nonneg (L 2), sq_nonneg (L 3)]

/-- **F — A LIFT OF A HALF-TURN HAS NO REINFORCING COMPONENT, AND SQUARES TO MINUS ITS NORM.** Its square
lifts the identity, so is real: `2av = 0`. Were `v = 0` the lift would be real and the half-turn the
identity. -/
theorem half_turn_lift {L : E} {R : SignedStep → SignedStep} (hL : Lifts L R) (hN : normC L ≠ 0)
    (h2 : ∀ x, R (R x) = x) (hne : ∃ x, R x ≠ x) :
    L 0 = 0 ∧ mulC L L = scal (-normC L) := by
  have hsq : IsReal (mulC L L) := lift_of_identity_is_real (lifts_comp hL hL) (fun x => h2 x)
  rw [sq_coords] at hsq
  simp only [IsReal, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hsq
  have ha : L 0 = 0 := by
    by_contra ha
    have hv : IsReal L := ⟨by
        have := hsq.1; simp at this; tauto, by have := hsq.2.1; simp at this; tauto,
        by have := hsq.2.2; simp at this; tauto⟩
    obtain ⟨x, hx⟩ := hne
    exact hx (real_lift_is_identity hL hN hv x)
  refine ⟨ha, ?_⟩
  rw [sq_coords, normC_split, ha]
  funext i; fin_cases i <;> simp [scal]

/-- **F — A LIFT OF AN ORDER-THREE ROTATION HAS `|v|² = 3a²`, `a ≠ 0`, AND CUBES TO `−8a³`.** Its cube
lifts the identity, so `(3a² − |v|²)v = 0`, and `v ≠ 0`. -/
theorem order_three_lift {L : E} {R : SignedStep → SignedStep} (hL : Lifts L R) (hN : normC L ≠ 0)
    (h3 : ∀ x, R (R (R x)) = x) (hne : ∃ x, R x ≠ x) :
    imNorm L = 3 * L 0 ^ 2 ∧ L 0 ≠ 0 ∧ mulC (mulC L L) L = scal (-8 * L 0 ^ 3) := by
  have hcube : IsReal (mulC (mulC L L) L) :=
    lift_of_identity_is_real (lifts_comp (lifts_comp hL hL) hL) (fun x => h3 x)
  rw [cube_coords] at hcube
  simp only [IsReal, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hcube
  have hv : ¬ IsReal L := by
    intro hr; obtain ⟨x, hx⟩ := hne; exact hx (real_lift_is_identity hL hN hr x)
  have h3a : imNorm L = 3 * L 0 ^ 2 := by
    by_contra hne3
    have hc : 3 * L 0 ^ 2 - imNorm L ≠ 0 := fun e => hne3 (by linarith)
    exact hv ⟨(mul_eq_zero.mp (by simpa using hcube.1)).resolve_left hc,
      (mul_eq_zero.mp (by simpa using hcube.2.1)).resolve_left hc,
      (mul_eq_zero.mp (by simpa using hcube.2.2)).resolve_left hc⟩
  have ha : L 0 ≠ 0 := by
    intro h0; rw [h0] at h3a; exact hv (imNorm_eq_zero (by simpa using h3a))
  refine ⟨h3a, ha, ?_⟩
  rw [cube_coords, h3a]
  funext i; fin_cases i <;> simp [scal] <;> ring

/-- **F — A LIFT OF AN ORDER-FOUR ROTATION WHOSE SQUARE IS A HALF-TURN HAS `|v|² = a²`, `a ≠ 0`, AND ITS
FOURTH POWER IS `−4a⁴`.** Its square lifts a half-turn. -/
theorem order_four_lift {L : E} {R : SignedStep → SignedStep} (hL : Lifts L R) (hN : normC L ≠ 0)
    (h4 : ∀ x, R (R (R (R x))) = x) (hne : ∃ x, R (R x) ≠ x) :
    imNorm L = L 0 ^ 2 ∧ L 0 ≠ 0 ∧ mulC (mulC L L) (mulC L L) = scal (-4 * L 0 ^ 4) := by
  have hL2 : Lifts (mulC L L) (R ∘ R) := lifts_comp hL hL
  have hN2 : normC (mulC L L) ≠ 0 := by rw [normC_mulC]; exact mul_ne_zero hN hN
  obtain ⟨h0, hsq⟩ := half_turn_lift hL2 hN2 (fun x => h4 x) hne
  rw [sq_coords] at h0
  simp only [Matrix.cons_val_zero] at h0
  have him : imNorm L = L 0 ^ 2 := by linarith
  have ha : L 0 ≠ 0 := by
    intro e; rw [e] at him; apply hN
    rw [normC_split, e, him]; ring
  refine ⟨him, ha, ?_⟩
  rw [hsq, normC_mulC, normC_split, him]
  funext i; fin_cases i <;> simp [scal] <;> ring

/-! ## §4 — the flags: the turn, the crossing and the passage are rotations -/

open RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange (SFlag turnF crossF card_sflag)
open RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations
  (actF actF_comp actF_turn actF_cross rotation_free card_generated)

theorem rot_of_mem {g : Perm SignedStep} (hg : g ∈ rotations) :
    RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations.Rotation ⇑g := hg

theorem actF_mul {g h : Perm SignedStep} (hg : g ∈ rotations) (hh : h ∈ rotations) (F : SFlag) :
    actF ⇑(g * h) F = actF ⇑g (actF ⇑h F) := by
  rw [Equiv.Perm.coe_mul]; exact actF_comp hg hh F

/-- **F — a rotation is fixed by where it sends one flag.** -/
theorem rotation_determined {g h : Perm SignedStep} (hg : g ∈ rotations) (hh : h ∈ rotations)
    (F : SFlag) (e : actF ⇑g F = actF ⇑h F) : g = h := by
  have hi : h⁻¹ ∈ rotations := rotations.inv_mem hh
  have hfix : actF ⇑(h⁻¹ * g) F = F := by
    rw [actF_mul hi hg, e, ← actF_mul hi hh, inv_mul_cancel, Equiv.Perm.coe_one]
    exact RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations.actF_id F
  have hid := rotation_free (rot_of_mem (rotations.mul_mem hi hg)) F hfix
  have : h⁻¹ * g = 1 := Equiv.ext (fun x => congrFun hid x)
  rw [← mul_inv_cancel_left h g, this, mul_one]

theorem card_rotations : Nat.card rotations = 24 := by
  rw [← the_transitions_generate_the_rotations]; exact card_generated

/-- **F — THE ROTATIONS ACT REGULARLY ON THE FLAGS.** They act freely and are as many as the flags, so
every flag is carried to every other by exactly one rotation. -/
theorem regular (F G : SFlag) : ∃ g ∈ rotations, actF ⇑g F = G := by
  have hinj : Injective (fun g : rotations => actF ⇑(g : Perm SignedStep) F) :=
    fun g h e => Subtype.ext (rotation_determined g.2 h.2 F e)
  have hbij := hinj.bijective_of_nat_card_le (by
    rw [card_rotations, Nat.card_eq_fintype_card, card_sflag])
  obtain ⟨g, hg⟩ := hbij.2 G
  exact ⟨g, g.2, hg⟩

theorem actF_pow {g : Perm SignedStep} (hg : g ∈ rotations) (n : ℕ) (X : SFlag) :
    actF ⇑(g ^ n) X = (actF ⇑g)^[n] X := by
  induction n generalizing X with
  | zero => rw [pow_zero, Equiv.Perm.coe_one]; exact
      RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations.actF_id X
  | succ n ih => rw [pow_succ, actF_mul (rotations.pow_mem hg n) hg, ih, iterate_succ_apply]

/-- **F — a rotation carrying a flag to its image under a map commuting with every rotation carries it
`n` times to the map's `n`-th iterate.** -/
theorem actF_pow_of_commute {g : Perm SignedStep} (hg : g ∈ rotations) {φ : SFlag → SFlag}
    (hφ : Function.Commute (actF ⇑g) φ) (F : SFlag) (hF : actF ⇑g F = φ F) (n : ℕ) :
    actF ⇑(g ^ n) F = φ^[n] F := by
  rw [actF_pow hg]
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply', ih, (hφ.iterate_right n) F, hF, ← iterate_succ_apply]

/-- **F — a rotation sending one flag where the `n`-th iterate of such a map does, and fixing it after
`n`, is of order dividing `n`.** -/
theorem pow_eq_one_of_iterate {g : Perm SignedStep} (hg : g ∈ rotations) {φ : SFlag → SFlag}
    (hφ : Function.Commute (actF ⇑g) φ) (F : SFlag) (hF : actF ⇑g F = φ F) (n : ℕ) (hn : φ^[n] F = F) :
    g ^ n = 1 := by
  apply rotation_determined (rotations.pow_mem hg n) rotations.one_mem F
  rw [actF_pow_of_commute hg hφ F hF, hn, Equiv.Perm.coe_one]
  exact (RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations.actF_id F).symm

/-- **F — and it is not the identity when the map moves the flag.** -/
theorem ne_one_of_moves {g : Perm SignedStep} (hg : g ∈ rotations) {φ : SFlag → SFlag}
    (F : SFlag) (hF : actF ⇑g F = φ F) (hmv : φ F ≠ F) : g ≠ 1 := by
  rintro rfl
  rw [Equiv.Perm.coe_one, RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations.actF_id] at hF
  exact hmv hF.symm

theorem turn_commute {g : Perm SignedStep} (hg : g ∈ rotations) : Function.Commute (actF ⇑g) turnF :=
  fun X => actF_turn (rot_of_mem hg) X

theorem cross_commute {g : Perm SignedStep} (hg : g ∈ rotations) : Function.Commute (actF ⇑g) crossF :=
  fun X => actF_cross (rot_of_mem hg) X

/-- The star's passage on the corner flags. -/
def passF (X : SFlag) : SFlag := turnF (crossF X)

theorem pass_commute {g : Perm SignedStep} (hg : g ∈ rotations) : Function.Commute (actF ⇑g) passF :=
  fun X => by unfold passF; rw [actF_turn (rot_of_mem hg), actF_cross (rot_of_mem hg)]

theorem turn_cube (X : SFlag) : turnF^[3] X = X :=
  RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.turn_cube X

theorem turn_moves (X : SFlag) : turnF X ≠ X :=
  (RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.turn_no_fixed_point X).1

theorem cross_twice (X : SFlag) : crossF^[2] X = X :=
  RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.cross_involutive X

theorem cross_moves (X : SFlag) : crossF X ≠ X :=
  RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.cross_no_fixed_point X

theorem pass_four (X : SFlag) : passF^[4] X = X :=
  (RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.the_passage_has_period_four X).1

theorem pass_twice_moves (X : SFlag) : passF^[2] X ≠ X :=
  (RET.Convergence.TheVertexStarIsTheAmbientsTwistedExchange.the_passage_has_period_four X).2.2

/-- The **turn at a flag**: the rotation carrying it to its turn. -/
noncomputable def turnRot (F : SFlag) : Perm SignedStep := (regular F (turnF F)).choose
/-- The **crossing at a flag**. -/
noncomputable def crossRot (F : SFlag) : Perm SignedStep := (regular F (crossF F)).choose
/-- The **passage at a flag**. -/
noncomputable def passRot (F : SFlag) : Perm SignedStep := (regular F (passF F)).choose

theorem turnRot_spec (F : SFlag) : turnRot F ∈ rotations ∧ actF ⇑(turnRot F) F = turnF F :=
  (regular F (turnF F)).choose_spec
theorem crossRot_spec (F : SFlag) : crossRot F ∈ rotations ∧ actF ⇑(crossRot F) F = crossF F :=
  (regular F (crossF F)).choose_spec
theorem passRot_spec (F : SFlag) : passRot F ∈ rotations ∧ actF ⇑(passRot F) F = passF F :=
  (regular F (passF F)).choose_spec

/-- **F — the turn at a flag has order three.** -/
theorem turnRot_order (F : SFlag) : turnRot F ^ 3 = 1 ∧ turnRot F ≠ 1 :=
  ⟨pow_eq_one_of_iterate (turnRot_spec F).1 (turn_commute (turnRot_spec F).1) F (turnRot_spec F).2 3
    (turn_cube F), ne_one_of_moves (turnRot_spec F).1 F (turnRot_spec F).2 (turn_moves F)⟩

/-- **F — the crossing at a flag is a half-turn.** -/
theorem crossRot_order (F : SFlag) : crossRot F ^ 2 = 1 ∧ crossRot F ≠ 1 :=
  ⟨pow_eq_one_of_iterate (crossRot_spec F).1 (cross_commute (crossRot_spec F).1) F (crossRot_spec F).2 2
    (cross_twice F), ne_one_of_moves (crossRot_spec F).1 F (crossRot_spec F).2 (cross_moves F)⟩

/-- **F — the passage at a flag has order four, and its square is a half-turn.** -/
theorem passRot_order (F : SFlag) : passRot F ^ 4 = 1 ∧ passRot F ^ 2 ≠ 1 := by
  obtain ⟨hm, hF⟩ := passRot_spec F
  refine ⟨pow_eq_one_of_iterate hm (pass_commute hm) F hF 4 (pass_four F), ?_⟩
  intro h2
  apply pass_twice_moves F
  rw [← actF_pow_of_commute hm (pass_commute hm) F hF 2, h2, Equiv.Perm.coe_one]
  exact RET.Convergence.TheTransitionsGenerateTheTwentyFourRotations.actF_id F

/-- **F — THE PASSAGE IS THE CROSSING AFTER THE TURN**, as rotations at a flag. -/
theorem passRot_eq (F : SFlag) : passRot F = crossRot F * turnRot F := by
  obtain ⟨hc, hcF⟩ := crossRot_spec F
  obtain ⟨ht, htF⟩ := turnRot_spec F
  apply rotation_determined (passRot_spec F).1 (rotations.mul_mem hc ht) F
  rw [(passRot_spec F).2, actF_mul hc ht, htF, actF_turn (rot_of_mem hc), hcF]
  rfl

/-! ## §5 — the lifts at a flag -/

theorem fun_of_pow {g : Perm SignedStep} {n : ℕ} (h : g ^ n = 1) (x : SignedStep) :
    (⇑g)^[n] x = x := by
  rw [← Equiv.Perm.coe_pow, h]; rfl

theorem moves_of_ne_one {g : Perm SignedStep} (h : g ≠ 1) : ∃ x, g x ≠ x := by
  by_contra hno
  push Not at hno
  exact h (Equiv.ext hno)

/-- **F — THE CROSSING'S LIFT HAS NO REINFORCING COMPONENT, AND SQUARES TO MINUS ITS NORM.** -/
theorem crossing_lift (F : SFlag) {L : E} (hN : normC L ≠ 0) (hL : Lifts L ⇑(crossRot F)) :
    L 0 = 0 ∧ mulC L L = scal (-normC L) :=
  half_turn_lift hL hN (fun x => fun_of_pow (crossRot_order F).1 x)
    (moves_of_ne_one (crossRot_order F).2)

/-- **F — THE TURN'S LIFT CUBES TO `−8a³`**, `a` its nonzero reinforcing coordinate: the lift whose
reinforcing component is positive returns after three turns with the half-turn's sign. -/
theorem turn_lift (F : SFlag) {L : E} (hN : normC L ≠ 0) (hL : Lifts L ⇑(turnRot F)) :
    imNorm L = 3 * L 0 ^ 2 ∧ L 0 ≠ 0 ∧ mulC (mulC L L) L = scal (-8 * L 0 ^ 3) :=
  order_three_lift hL hN (fun x => fun_of_pow (turnRot_order F).1 x)
    (moves_of_ne_one (turnRot_order F).2)

/-- **F — THE PASSAGE'S LIFT TO THE FOURTH IS `−4a⁴`.** -/
theorem passage_lift (F : SFlag) {L : E} (hN : normC L ≠ 0) (hL : Lifts L ⇑(passRot F)) :
    imNorm L = L 0 ^ 2 ∧ L 0 ≠ 0 ∧ mulC (mulC L L) (mulC L L) = scal (-4 * L 0 ^ 4) := by
  refine order_four_lift hL hN (fun x => fun_of_pow (passRot_order F).1 x) ?_
  obtain ⟨x, hx⟩ := moves_of_ne_one (passRot_order F).2
  exact ⟨x, by rwa [sq, Equiv.Perm.mul_apply] at hx⟩

/-- **F — THE CROSS-CHECK: `Π·Ω̄` HAS NO REINFORCING COMPONENT AND SQUARES TO MINUS ITS NORM**, for any
lifts `Π` of the passage and `Ω` of the turn at a flag: it lifts the passage after the turn back, which is
the crossing. -/
theorem the_defect (F : SFlag) {P W : E} (hP : normC P ≠ 0) (hW : normC W ≠ 0)
    (hLP : Lifts P ⇑(passRot F)) (hLW : Lifts W ⇑(turnRot F)) :
    mulC P (conjC W) 0 = 0 ∧
      mulC (mulC P (conjC W)) (mulC P (conjC W)) = scal (-(normC P * normC W)) := by
  have hc : crossRot F = passRot F * (turnRot F)⁻¹ := by rw [passRot_eq, mul_inv_cancel_right]
  have hN : normC (mulC P (conjC W)) ≠ 0 := by
    rw [normC_mulC, show normC (conjC W) = normC W by simp [normC, conjC]]; exact mul_ne_zero hP hW
  have hL : Lifts (mulC P (conjC W)) ⇑(crossRot F) := by
    rw [hc, Equiv.Perm.coe_mul]; exact lifts_comp hLP (lifts_inv hW hLW)
  have := crossing_lift F hN hL
  rw [normC_mulC, show normC (conjC W) = normC W by simp [normC, conjC]] at this
  exact this

/-! ## §6 — the forced lifts, and the reinforcing mode -/

open RET.Convergence.TheGluingIsForcedByTheFacesComposite (liftOf)
open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld (one sunit step quarter)
open RET.Convergence.TheEvenPartIsAQuaternionAlgebra (evalE evalE_liftC evalE_quarterC)

/-- **F — THE LIFT OF THE TRANSITION ABOUT A STEP IS THE GLUING'S FORCED LIFT**: the real unit plus the
composite of the back successor's reading with the forward successor, read from the reversed side. -/
theorem aboutStep_lift_is_forced (c : Fin 3) (l : Leg) :
    evalE (liftC (quarterC c (-legSign l))) = liftOf (next .back c, l) (next .forward c, .forward) := by
  rw [evalE_liftC, evalE_quarterC]
  unfold liftOf
  congr 1
  have e : step (next .back c) * step (next .forward c) = -quarter c := by
    have := RET.Convergence.TheGluingIsForcedByTheFacesComposite.step_anticomm
      (next .forward c) (next .back c) (successors_spec c).1
    rw [this]; rfl
  cases l with
  | forward => show (-1 : ℤ) • quarter c = step (next .back c) * step (next .forward c); rw [e]; simp
  | back => show (1 : ℤ) • quarter c = -step (next .back c) * step (next .forward c); rw [neg_mul, e]; simp

/-- **F — IN THE REINFORCING MODE THE TURN RETURNS WITH THE HALF-TURN'S SIGN**: a lift of the turn whose
reinforcing coordinate is positive cubes to a negative reinforcing coordinate. -/
theorem turn_lift_reinforcing (F : SFlag) {L : E} (hN : normC L ≠ 0) (hL : Lifts L ⇑(turnRot F))
    (hpos : 0 < L 0) : mulC (mulC L L) L 0 < 0 ∧ IsReal (mulC (mulC L L) L) := by
  rw [(turn_lift F hN hL).2.2]
  refine ⟨by simp [scal]; positivity, by simp [IsReal, scal]⟩

/-- **F — and the passage does in either mode**: its lift to the fourth has a negative reinforcing
coordinate. -/
theorem passage_lift_sign (F : SFlag) {L : E} (hN : normC L ≠ 0) (hL : Lifts L ⇑(passRot F)) :
    mulC (mulC L L) (mulC L L) 0 < 0 := by
  obtain ⟨-, ha, h4⟩ := passage_lift F hN hL
  rw [h4]; simp [scal]; positivity

/-! ## Capstone -/

/-- **F (capstone) — the Hopf lift carries the minimal binary.**

(i) Every rotation lifts to the even part with nonzero norm, lifts composing and the conjugate lifting the
inverse; the transition about a step lifts to the gluing's forced lift.
(ii) The rotations act regularly on the flags; the turn, the crossing and the passage at a flag are
rotations of orders three, two and four, and the passage is the crossing after the turn.
(iii) The crossing's lift has no reinforcing component and squares to minus its norm; the turn's lift
cubes to `−8a³` and the passage's to the fourth is `−4a⁴`, `a` the nonzero reinforcing coordinate; and the
passage's lift times the turn's conjugate has no reinforcing component and squares to minus its norm. -/
theorem the_hopf_lift_carries_the_minimal_binary :
    (∀ g ∈ rotations, ∃ L : E, normC L ≠ 0 ∧ Lifts L ⇑g) ∧
    (∀ (c : Fin 3) (l : Leg), Lifts (liftC (quarterC c (-legSign l))) (aboutStep c l) ∧
      evalE (liftC (quarterC c (-legSign l))) = liftOf (next .back c, l) (next .forward c, .forward)) ∧
    (∀ F G : SFlag, ∃ g ∈ rotations, actF ⇑g F = G) ∧
    (∀ F : SFlag, (turnRot F ^ 3 = 1 ∧ turnRot F ≠ 1) ∧ (crossRot F ^ 2 = 1 ∧ crossRot F ≠ 1) ∧
      (passRot F ^ 4 = 1 ∧ passRot F ^ 2 ≠ 1) ∧ passRot F = crossRot F * turnRot F) ∧
    (∀ (F : SFlag) (L : E), normC L ≠ 0 → Lifts L ⇑(crossRot F) →
      L 0 = 0 ∧ mulC L L = scal (-normC L)) ∧
    (∀ (F : SFlag) (L : E), normC L ≠ 0 → Lifts L ⇑(turnRot F) →
      L 0 ≠ 0 ∧ mulC (mulC L L) L = scal (-8 * L 0 ^ 3)) ∧
    (∀ (F : SFlag) (L : E), normC L ≠ 0 → Lifts L ⇑(passRot F) →
      L 0 ≠ 0 ∧ mulC (mulC L L) (mulC L L) = scal (-4 * L 0 ^ 4)) ∧
    (∀ (F : SFlag) (P W : E), normC P ≠ 0 → normC W ≠ 0 → Lifts P ⇑(passRot F) →
      Lifts W ⇑(turnRot F) → mulC P (conjC W) 0 = 0 ∧
        mulC (mulC P (conjC W)) (mulC P (conjC W)) = scal (-(normC P * normC W))) :=
  ⟨every_rotation_lifts, fun c l => ⟨aboutStep_lifts c l, aboutStep_lift_is_forced c l⟩, regular,
   fun F => ⟨turnRot_order F, crossRot_order F, passRot_order F, passRot_eq F⟩,
   fun F L hN hL => crossing_lift F hN hL,
   fun F L hN hL => ⟨(turn_lift F hN hL).2.1, (turn_lift F hN hL).2.2⟩,
   fun F L hN hL => ⟨(passage_lift F hN hL).2.1, (passage_lift F hN hL).2.2⟩,
   fun F P W hP hW hLP hLW => the_defect F hP hW hLP hLW⟩

/-! ## Axiom footprint -/

#print axioms lifts_comp
#print axioms lifts_inv
#print axioms real_lift_is_identity
#print axioms aboutStep_lifts
#print axioms every_rotation_lifts
#print axioms half_turn_lift
#print axioms order_three_lift
#print axioms order_four_lift
#print axioms regular
#print axioms turnRot_order
#print axioms crossRot_order
#print axioms passRot_order
#print axioms passRot_eq
#print axioms crossing_lift
#print axioms turn_lift
#print axioms passage_lift
#print axioms the_defect
#print axioms aboutStep_lift_is_forced
#print axioms turn_lift_reinforcing
#print axioms passage_lift_sign
#print axioms the_hopf_lift_carries_the_minimal_binary

end RET.Convergence.TheHopfLiftCarriesTheMinimalBinary
