/-
Copyright (c) 2026 RET program. GPL-3.0.

# MinimalBinaryIsTheOrientationCharacter — the orientation character's own value group is Move 5's
  group, by Move 5's own forcing; its identity element acts reinforcingly and its other element
  non-reinforcingly; and the isomorphism carrying it to `ℤ/2` is unique

## Move 5's two modes

Q3 makes the undifferentiated self-relation the identity, which relates the self to itself
(`PriorityFromInitiality.nothing_self_relation_is_identity`). On the minimal binary the self-relations
are the identity and the swap, and the group law is forced: three cells are the identity law and the
fourth is the swap composed with itself returning to the identity (`TheMinimalGroupLawIsTheReturn`).
The **reinforcing** mode is the identity element; the **non-reinforcing** mode is the other element.

## The orientation character's own value group

`orientU k := (−1)^k : ℤˣ`, with `(orientU k : ℤ) = orient k` (`orientU_val`). `ℤˣ` is built with no
reference to `ZMod 2`. The two legs separate onto it and exhaust it (`the_legs_separate_onto_the_units`),
so `ℤˣ` is minimal separating (`orientation_group_is_minimal_separating`) and Move 5's forcing gives
`card ℤˣ = 2` and `ℤˣ ≃* Multiplicative (ZMod 2)` (`move5_forces_the_orientation_group`). No cardinality is supplied, and no leg is assigned to either
unit: the separation is stated as an existential.

## The identity element acts reinforcingly

The `k`-fold return acts on the phase by multiplication by its half-turn character, and that action is
the identity exactly when the return closes (`action_is_identity_iff_closes`), which is exactly when
its unit is the identity element (`the_identity_unit_acts_reinforcingly`). So the orientation
character's identity element acts as Move 5's reinforcing self-relation and its other element as the
non-reinforcing one.

On both registers, separately, the return's non-reinforcing locus is empty exactly when the return
closes (`base_reinforces_everywhere_iff_closes`, `phase_reinforces_everywhere_iff_closes`): on the
discrete base `ℤ`, where the return acts by `orient k`, and on the spectral phase, where it acts by its
half-turn. At the half-return the base's non-reinforcing locus is inhabited, and at the full return it
is empty.

## The actions are derived

On the phase, the `k`-fold return is the shipped deck half-turn iterated, and its effect on the
fundamental character is multiplication by `orient k` (`deckIter_character`); the deck action is the
identity at even depth and moves every point at odd depth (`return_is_identity_or_fixed_point_free`).
On the base, a determinant scales the area form (`areaForm_scales`), so the return acts by `orient k`
on every area.

## The sources are not selections

The half-turn is the unique non-trivial half-period of the closing loop (`half_turn_is_unique`). The
orientation character depends on the generator only through `det = −1`
(`orient_is_the_generic_character`), and a generator whose one-step character is the half-turn's has
`det = −1` (`character_at_one_forces_det`).

## Uniqueness

Any two isomorphisms `ℤˣ ≃* Multiplicative (ZMod 2)` are equal (`orientation_iso_unique`): an
isomorphism of two-element groups sends the identity to the identity and the other element to the
other. And any two injective two-valued classifications differ by a constant (`no_second_binary`).

No domain term occurs in any theorem.
-/

import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import RET.Convergence.OrientationBinaryAndSystoleDoubling
import RET.Convergence.PhaseCircleDoubleCoverSqrt
import RET.Convergence.PhaseCircleUniversalCover
import RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.MinimalBinaryIsTheOrientationCharacter

open RET.Convergence.OrientationBinaryAndSystoleDoubling
  (orient orient_eq_neg_one_pow orient_half orient_full orient_two_valued reinforcing_iff_even
   halfTurn halfTurn_eq_orient not_reinforcing_one)
open RET.Philosophy.PriorityFromInitiality (Nothing nothing_self_relation_is_identity)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds
  (Exhausts MinimalSeparating exhausting_forces_z2 exhausting_is_minimal)
open RET.Convergence.TheCollapseReinforcesExactlyOnTheWeld
  (NonReinforcingLocus nonReinforcingLocus_empty_iff_identity)

/-! ## §1 — the orientation character's closing condition -/

/-- **The `k`-fold return closes**: it lands on itself rather than on its mirror.
(`OrientationBinaryAndSystoleDoubling.Reinforcing`.) -/
abbrev ClosesAt (k : ℕ) : Prop :=
  RET.Convergence.OrientationBinaryAndSystoleDoubling.Reinforcing k

/-- **F (re-exported) — the return closes exactly at even depth.** -/
theorem closesAt_iff_even (k : ℕ) : ClosesAt k ↔ Even k :=
  reinforcing_iff_even k

/-- **F — both values are realized**: the full return closes and the half-return does not. -/
theorem closing_is_two_valued : ClosesAt 2 ∧ ¬ ClosesAt 1 :=
  ⟨orient_full, not_reinforcing_one⟩

/-! ## §2 — the orientation character's OWN value group -/

/-- The orientation character as an element of the integers' unit group. -/
def orientU (k : ℕ) : ℤˣ := (-1) ^ k

/-- **F — its value IS the orientation character.** -/
theorem orientU_val (k : ℕ) : ((orientU k : ℤˣ) : ℤ) = orient k := by
  unfold orientU
  rw [orient_eq_neg_one_pow]
  norm_cast

/-- **F — it is the identity element exactly when the return closes.** -/
theorem orientU_eq_one_iff_closes (k : ℕ) : orientU k = 1 ↔ ClosesAt k := by
  constructor
  · intro h
    show orient k = 1
    rw [← orientU_val, h]
    rfl
  · intro h
    have hv : ((orientU k : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) := by
      rw [orientU_val]; exact h
    exact Units.ext hv

/-- **F — the character separates**: the closing return and the half-return take different units. -/
theorem orientU_separates : orientU 0 ≠ orientU 1 := by decide

/-- **F — the character genuinely lands in the group**: every value of `orient` is `1` or `−1`. -/
theorem orient_lands_in_the_group (k : ℕ) : orient k = 1 ∨ orient k = -1 :=
  orient_two_valued k

/-! ## §3 — THE FORCING: Move 5 acts on the orientation character's group -/

/-- **F — the two legs separate onto the units and exhaust them.** Stated as an existential: the
forcing below needs a separation, not an assignment of a leg to either unit. -/
theorem the_legs_separate_onto_the_units :
    ∃ m : Leg → ℤˣ, m .forward ≠ m .back ∧ Exhausts m := by
  refine ⟨fun l => match l with | .forward => 1 | .back => -1, by decide, ?_⟩
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨.forward, rfl⟩
  · exact ⟨.back, rfl⟩

/-- **F — THE BRIDGE. Move 5's forcing, applied to the orientation character's own value group,
forces it to be the minimal binary's group**, with no cardinality supplied. -/
theorem move5_forces_the_orientation_group :
    Fintype.card ℤˣ = 2 ∧ Nonempty (ℤˣ ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨m, hsep, hs⟩ := the_legs_separate_onto_the_units
  exact exhausting_forces_z2 ℤˣ m hsep hs

/-- **F — and `ℤˣ` is minimal separating**: least among the carriers separating the two legs, by the
exhausting separation. -/
theorem orientation_group_is_minimal_separating : MinimalSeparating ℤˣ := by
  obtain ⟨m, hsep, hs⟩ := the_legs_separate_onto_the_units
  exact exhausting_is_minimal ℤˣ m hsep hs

/-- **F — so the group has at most two elements**, as a consequence of the forcing. -/
theorem orientation_group_card_le_two : Fintype.card ℤˣ ≤ 2 :=
  le_of_eq move5_forces_the_orientation_group.1

/-! ## §4 — the identity element acts reinforcingly -/

/-- The action of the `k`-fold return on the phase: multiplication by its half-turn character. -/
noncomputable def phaseAction (k : ℕ) : ℂ → ℂ := fun z => halfTurn k * z

/-- **F — the `k`-fold return's action on the phase is the identity exactly when the return
closes.** -/
theorem action_is_identity_iff_closes (k : ℕ) : phaseAction k = id ↔ ClosesAt k := by
  constructor
  · intro h
    have h1 : halfTurn k * 1 = (1 : ℂ) := congrFun h 1
    rw [mul_one] at h1
    rw [halfTurn_eq_orient] at h1
    have : orient k = 1 := by exact_mod_cast h1
    exact this
  · intro h
    have h1 : halfTurn k = 1 := by
      rw [halfTurn_eq_orient, show orient k = 1 from h]
      norm_num
    funext z
    show halfTurn k * z = z
    rw [h1, one_mul]

/-- **F — THE PIN: the orientation character's identity element is the one whose action is the
identity.** The return's unit is `1` exactly when its action on the phase is `id`. -/
theorem the_identity_unit_acts_reinforcingly (k : ℕ) : orientU k = 1 ↔ phaseAction k = id :=
  (orientU_eq_one_iff_closes k).trans (action_is_identity_iff_closes k).symm

/-- **F (re-exported) — and the reinforcing self-relation is the identity** (Q3, at Nothing). -/
theorem the_reinforcing_self_relation_is_the_identity :
    ∀ f : Nothing.{0} → Nothing.{0}, f = id :=
  nothing_self_relation_is_identity

/-! ## §5 — on both registers, the return reinforces everywhere exactly when it closes -/

/-- The `k`-fold return on the discrete base: multiplication by its orientation. -/
def baseAction (k : ℕ) : ℤ → ℤ := fun n => orient k * n

/-- **F — on the base, the return's non-reinforcing locus is empty exactly when it closes.** -/
theorem base_reinforces_everywhere_iff_closes (k : ℕ) :
    IsEmpty (NonReinforcingLocus (baseAction k)) ↔ ClosesAt k := by
  rw [nonReinforcingLocus_empty_iff_identity]
  constructor
  · intro h
    have h1 := h 1
    show orient k = 1
    simpa [baseAction] using h1
  · intro h n
    have hk : orient k = 1 := h
    simp [baseAction, hk]

/-- **F — on the phase, the same.** -/
theorem phase_reinforces_everywhere_iff_closes (k : ℕ) :
    IsEmpty (NonReinforcingLocus (phaseAction k)) ↔ ClosesAt k := by
  rw [nonReinforcingLocus_empty_iff_identity, ← action_is_identity_iff_closes]
  exact ⟨fun h => funext h, fun h z => congrFun h z⟩

/-- **F — the two registers agree**, by routes that share no step. -/
theorem both_registers_agree (k : ℕ) :
    IsEmpty (NonReinforcingLocus (baseAction k)) ↔ IsEmpty (NonReinforcingLocus (phaseAction k)) :=
  (base_reinforces_everywhere_iff_closes k).trans (phase_reinforces_everywhere_iff_closes k).symm

/-- **F — at the half-return the base's non-reinforcing locus is inhabited.** -/
theorem half_return_does_not_reinforce_everywhere : Nonempty (NonReinforcingLocus (baseAction 1)) := by
  refine ⟨⟨1, ?_⟩⟩
  show orient 1 * 1 ≠ 1
  rw [orient_half]
  decide

/-- **F — and at the full return it is empty.** -/
theorem full_return_reinforces_everywhere : IsEmpty (NonReinforcingLocus (baseAction 2)) :=
  (base_reinforces_everywhere_iff_closes 2).mpr orient_full

/-! ## §6 — the actions are derived -/

open AddCircle
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.GL2ZMobiusOrbits (Mφ)
open RET.Convergence.PhaseCircleDoubleCoverSqrt
  (deckτ deckτ_involutive deckτ_ne_self deckτ_character_sign)

/-! ### §6a — the phase action -/

/-- The `k`-fold return on the phase: the shipped deck transformation, iterated. -/
noncomputable def deckIter (k : ℕ) : PhaseCircle → PhaseCircle := deckτ^[k]

theorem deckτ_is_involutive : Function.Involutive deckτ := deckτ_involutive

theorem orient_zero : orient 0 = 1 := by rw [orient_eq_neg_one_pow]; norm_num

/-- **F — one more return negates the orientation.** -/
theorem orient_succ (k : ℕ) : orient (k + 1) = - orient k := by
  rw [orient_eq_neg_one_pow, orient_eq_neg_one_pow, pow_succ]; ring

/-- **F — the `k`-fold deck step multiplies the fundamental character by `orient k`.** -/
theorem deckIter_character (k : ℕ) (x : PhaseCircle) :
    fourier 1 (deckIter k x) = ((orient k : ℤ) : ℂ) * fourier 1 x := by
  induction k with
  | zero =>
      show fourier 1 (deckτ^[0] x) = ((orient 0 : ℤ) : ℂ) * fourier 1 x
      rw [Function.iterate_zero_apply, orient_zero]
      norm_num
  | succ n ih =>
      have hstep : deckIter (n + 1) x = deckτ (deckIter n x) := by
        unfold deckIter; rw [Function.iterate_succ_apply']
      rw [hstep, deckτ_character_sign, ih, orient_succ]
      push_cast
      ring

/-- **F — so `phaseAction` is the deck action read on the character.** -/
theorem phaseAction_is_the_induced_character_action (k : ℕ) (x : PhaseCircle) :
    fourier 1 (deckIter k x) = phaseAction k (fourier 1 x) := by
  rw [deckIter_character]
  show ((orient k : ℤ) : ℂ) * fourier 1 x = halfTurn k * fourier 1 x
  rw [halfTurn_eq_orient]

/-- **F — the deck action is the identity exactly when the return closes.** -/
theorem deckIter_closes_iff (k : ℕ) : deckIter k = id ↔ ClosesAt k := by
  constructor
  · intro h
    rw [closesAt_iff_even]
    rcases Nat.even_or_odd k with he | ho
    · exact he
    · exfalso
      have hd : deckIter k = deckτ := deckτ_is_involutive.iterate_odd ho
      rw [hd] at h
      exact deckτ_ne_self (0 : PhaseCircle) (congrFun h 0)
  · intro h
    exact deckτ_is_involutive.iterate_even ((closesAt_iff_even k).mp h)

/-- **F — on the phase the mode is all-or-nothing**: at a closing depth the action fixes every point,
at a non-closing depth it fixes none. -/
theorem return_is_identity_or_fixed_point_free (k : ℕ) :
    (ClosesAt k → deckIter k = id) ∧ (¬ ClosesAt k → ∀ x : PhaseCircle, deckIter k x ≠ x) := by
  constructor
  · intro h; exact (deckIter_closes_iff k).mpr h
  · intro h x
    have ho : Odd k := by
      rcases Nat.even_or_odd k with he | ho
      · exact absurd ((closesAt_iff_even k).mpr he) h
      · exact ho
    have hd : deckIter k = deckτ := deckτ_is_involutive.iterate_odd ho
    rw [hd]
    exact deckτ_ne_self x

/-! ### §6b — the base action -/

/-- The rank-two base's **area form**. -/
def areaForm (v w : Fin 2 → ℤ) : ℤ := v 0 * w 1 - v 1 * w 0

/-- **F — a determinant is the factor by which a map scales the area form.** -/
theorem areaForm_scales (M : Matrix (Fin 2) (Fin 2) ℤ) (v w : Fin 2 → ℤ) :
    areaForm (Matrix.mulVec M v) (Matrix.mulVec M w) = M.det * areaForm v w := by
  simp [areaForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- **F — the `k`-fold return scales areas by `orient k`.** -/
theorem return_scales_area (k : ℕ) (v w : Fin 2 → ℤ) :
    areaForm (Matrix.mulVec (Mφ ^ k) v) (Matrix.mulVec (Mφ ^ k) w) = orient k * areaForm v w := by
  rw [areaForm_scales]
  rfl

/-- **F — every base value is an area.** -/
theorem areaForm_surjective (n : ℤ) : ∃ v w : Fin 2 → ℤ, areaForm v w = n :=
  ⟨![n, 0], ![0, 1], by simp [areaForm]⟩

/-- **F — so the return acts on every base value by `orient k`**, which is `baseAction k`. -/
theorem base_action_is_multiplication_by_orient (k : ℕ) (n : ℤ) :
    ∃ v w : Fin 2 → ℤ, areaForm v w = n ∧
      areaForm (Matrix.mulVec (Mφ ^ k) v) (Matrix.mulVec (Mφ ^ k) w) = baseAction k n := by
  obtain ⟨v, w, hvw⟩ := areaForm_surjective n
  exact ⟨v, w, hvw, by rw [return_scales_area, hvw]; rfl⟩

/-- **F (assembled) — both actions are the shipped objects' own.** -/
theorem the_actions_are_derived :
    (∀ (k : ℕ) (x : PhaseCircle),
      fourier 1 (deckIter k x) = ((orient k : ℤ) : ℂ) * fourier 1 x) ∧
    (∀ (k : ℕ) (x : PhaseCircle), fourier 1 (deckIter k x) = phaseAction k (fourier 1 x)) ∧
    (∀ k : ℕ, deckIter k = id ↔ ClosesAt k) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℤ) (v w : Fin 2 → ℤ),
      areaForm (Matrix.mulVec M v) (Matrix.mulVec M w) = M.det * areaForm v w) ∧
    (∀ (k : ℕ) (n : ℤ), ∃ v w : Fin 2 → ℤ, areaForm v w = n ∧
      areaForm (Matrix.mulVec (Mφ ^ k) v) (Matrix.mulVec (Mφ ^ k) w) = baseAction k n) :=
  ⟨deckIter_character, phaseAction_is_the_induced_character_action, deckIter_closes_iff,
   areaForm_scales, base_action_is_multiplication_by_orient⟩

/-! ## §7 — the sources are not selections -/

open RET.Convergence.GL2ZMobiusOrbits (Mat det_Mφ)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (half half_add_half half_ne_zero two_torsion)

/-! ### §7a — the half-turn is unique -/

/-- **F (re-exported) — the closing period is one.** -/
theorem the_closing_period (θ : ℝ) : ((θ + 1 : ℝ) : PhaseCircle) = (θ : PhaseCircle) :=
  RET.Convergence.PhaseCircleUniversalCover.deck_translation_closes_loop θ

/-- **F — the half-period doubles to the period.** -/
theorem half_doubles_to_the_period : half + half = 0 := half_add_half

/-- **F — and is not itself a closure.** -/
theorem half_is_not_the_period : half ≠ 0 := half_ne_zero

/-- **F — THE HALF-TURN IS UNIQUE.** -/
theorem half_turn_is_unique (z : PhaseCircle) (hz : z + z = 0) (hne : z ≠ 0) : z = half := by
  rcases (two_torsion z).mp hz with h | h
  · exact absurd h hne
  · exact h

/-- **F — so `deckτ` is the half-turn.** -/
theorem deckτ_is_the_unique_half_turn (τ : PhaseCircle → PhaseCircle) (z : PhaseCircle)
    (hz2 : z + z = 0) (hzne : z ≠ 0) (hτ : ∀ x, τ x = x + z) : τ = deckτ := by
  have hz : z = half := half_turn_is_unique z hz2 hzne
  funext x
  rw [hτ x, hz]
  rfl

/-- **F (assembled).** -/
theorem the_phase_reading_is_closed :
    (∀ θ : ℝ, ((θ + 1 : ℝ) : PhaseCircle) = (θ : PhaseCircle)) ∧
    (half + half = 0 ∧ half ≠ 0) ∧
    (∀ z : PhaseCircle, z + z = 0 → z ≠ 0 → z = half) ∧
    (∀ x : PhaseCircle, deckτ x = x + half) :=
  ⟨the_closing_period, ⟨half_doubles_to_the_period, half_is_not_the_period⟩,
   half_turn_is_unique, fun _ => rfl⟩

/-! ### §7b — the character does not depend on the generator -/

/-- **F — the `k`-fold character of any orientation-reversing integer generator is `(−1)^k`.** -/
theorem det_pow_of_det_neg_one (M : Mat) (h : Matrix.det M = -1) (k : ℕ) :
    Matrix.det (M ^ k) = (-1) ^ k := by
  rw [Matrix.det_pow, h]

/-- **F — any two orientation-reversing generators give the same character.** -/
theorem character_is_generator_independent (M N : Mat)
    (hM : Matrix.det M = -1) (hN : Matrix.det N = -1) (k : ℕ) :
    Matrix.det (M ^ k) = Matrix.det (N ^ k) := by
  rw [det_pow_of_det_neg_one M hM, det_pow_of_det_neg_one N hN]

/-- **F — and each reproduces `orient`.** -/
theorem orient_is_the_generic_character (M : Mat) (hM : Matrix.det M = -1) (k : ℕ) :
    Matrix.det (M ^ k) = orient k := by
  rw [det_pow_of_det_neg_one M hM, orient_eq_neg_one_pow]

/-- **F — `Mφ` is one such generator.** -/
theorem Mφ_is_one_such_generator : Matrix.det Mφ = -1 := det_Mφ

/-! ### §7c — the reversal is the half-turn's own character -/

/-- **F (re-exported) — the half-turn's effect on the character is `−1`.** -/
theorem the_half_turn_character (x : PhaseCircle) : fourier 1 (deckτ x) = - fourier 1 x :=
  deckτ_character_sign x

/-- **F — which is the one-step orientation character.** -/
theorem half_turn_character_is_orient_one : orient 1 = -1 := orient_half

/-- **F — a generator whose one-step character matches the half-turn's has `det = −1`.** -/
theorem character_at_one_forces_det (M : Mat) (h : Matrix.det (M ^ 1) = orient 1) :
    Matrix.det M = -1 := by
  rw [pow_one] at h
  rw [h, orient_half]

/-- **F (assembled).** -/
theorem the_two_source_readings_are_closed :
    (∀ z : PhaseCircle, z + z = 0 → z ≠ 0 → z = half) ∧
    (∀ x : PhaseCircle, fourier 1 (deckτ x) = - fourier 1 x) ∧
    (orient 1 = -1) ∧
    (∀ M : Mat, Matrix.det (M ^ 1) = orient 1 → Matrix.det M = -1) ∧
    (∀ (M : Mat), Matrix.det M = -1 → ∀ k : ℕ, Matrix.det (M ^ k) = orient k) ∧
    (Matrix.det Mφ = -1) :=
  ⟨half_turn_is_unique, the_half_turn_character, half_turn_character_is_orient_one,
   character_at_one_forces_det, orient_is_the_generic_character, Mφ_is_one_such_generator⟩

/-! ## §8 — uniqueness -/

/-- **F — THE ISOMORPHISM TO `ℤ/2` IS UNIQUE.** An isomorphism of two-element groups sends the identity
to the identity, hence the other element to the other. -/
theorem orientation_iso_unique (e₁ e₂ : ℤˣ ≃* Multiplicative (ZMod 2)) : e₁ = e₂ := by
  have hother : ∀ x : Multiplicative (ZMod 2), x ≠ 1 → x = Multiplicative.ofAdd 1 := by decide
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine MulEquiv.ext (fun u => ?_)
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one, map_one]
  · have h1 : e₁ (-1) ≠ 1 := fun h => hne (e₁.injective (h.trans (map_one e₁).symm))
    have h2 : e₂ (-1) ≠ 1 := fun h => hne (e₂.injective (h.trans (map_one e₂).symm))
    rw [hother _ h1, hother _ h2]

/-- **F — any two injective classifications of a two-element index differ by a constant.** -/
theorem no_second_binary (f g : Bool → ZMod 2)
    (hf : Function.Injective f) (hg : Function.Injective g) (b : Bool) :
    f b - g b = f false - g false := by
  have hflip : ∀ x y : ZMod 2, x ≠ y → x = y + 1 := by decide
  cases b
  · rfl
  · have hfne : f true ≠ f false := fun h => by simpa using hf h
    have hgne : g true ≠ g false := fun h => by simpa using hg h
    rw [hflip _ _ hfne, hflip _ _ hgne]
    ring

/-- **F — so agreement at one value forces agreement everywhere.** -/
theorem classifications_agree (f g : Bool → ZMod 2)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h0 : f false = g false) : f = g := by
  funext b
  have h := no_second_binary f g hf hg b
  rw [h0] at h
  linear_combination h

/-! ## §9 — capstone -/

/-- **F (capstone) — the minimal binary is the orientation character.**

(i) The return closes exactly at even depth, and both values are realized.
(ii) The orientation character's own value group `ℤˣ` receives the two legs as an exhausting
separation, so it is minimal separating and Move 5's forcing gives `card ℤˣ = 2` and `ℤˣ ≃* ℤ/2`.
(iii) Its identity element is the one whose action on the phase is the identity — the reinforcing
mode — and Q3's self-relation is the identity.
(iv) On the base and on the phase, separately, the return's non-reinforcing locus is empty exactly
when it closes; at the half-return the base's is inhabited.
(v) Both actions are derived, and their sources are not selections.
(vi) The isomorphism to `ℤ/2` is unique. -/
theorem minimal_binary_is_the_orientation_character :
    (∀ k : ℕ, ClosesAt k ↔ Even k) ∧
    (ClosesAt 2 ∧ ¬ ClosesAt 1) ∧
    (∀ k : ℕ, ((orientU k : ℤˣ) : ℤ) = orient k) ∧
    MinimalSeparating ℤˣ ∧
    (Fintype.card ℤˣ = 2 ∧ Nonempty (ℤˣ ≃* Multiplicative (ZMod 2))) ∧
    (∀ k : ℕ, orientU k = 1 ↔ phaseAction k = id) ∧
    (∀ f : Nothing.{0} → Nothing.{0}, f = id) ∧
    (∀ k : ℕ, IsEmpty (NonReinforcingLocus (baseAction k)) ↔ ClosesAt k) ∧
    (∀ k : ℕ, IsEmpty (NonReinforcingLocus (phaseAction k)) ↔ ClosesAt k) ∧
    (Nonempty (NonReinforcingLocus (baseAction 1)) ∧ IsEmpty (NonReinforcingLocus (baseAction 2))) ∧
    (∀ k : ℕ, (ClosesAt k → deckIter k = id) ∧
      (¬ ClosesAt k → ∀ x : PhaseCircle, deckIter k x ≠ x)) ∧
    (∀ z : PhaseCircle, z + z = 0 → z ≠ 0 → z = half) ∧
    (∀ M : Mat, Matrix.det M = -1 → ∀ k : ℕ, Matrix.det (M ^ k) = orient k) ∧
    (∀ M : Mat, Matrix.det (M ^ 1) = orient 1 → Matrix.det M = -1) ∧
    (∀ e₁ e₂ : ℤˣ ≃* Multiplicative (ZMod 2), e₁ = e₂) :=
  ⟨closesAt_iff_even,
   closing_is_two_valued,
   orientU_val,
   orientation_group_is_minimal_separating,
   move5_forces_the_orientation_group,
   the_identity_unit_acts_reinforcingly,
   the_reinforcing_self_relation_is_the_identity,
   base_reinforces_everywhere_iff_closes,
   phase_reinforces_everywhere_iff_closes,
   ⟨half_return_does_not_reinforce_everywhere, full_return_reinforces_everywhere⟩,
   return_is_identity_or_fixed_point_free,
   half_turn_is_unique,
   orient_is_the_generic_character,
   character_at_one_forces_det,
   orientation_iso_unique⟩

/-! ## Axiom footprint -/

#print axioms closesAt_iff_even
#print axioms closing_is_two_valued
#print axioms orientU_val
#print axioms orientU_eq_one_iff_closes
#print axioms orientU_separates
#print axioms the_legs_separate_onto_the_units
#print axioms orientation_group_is_minimal_separating
#print axioms move5_forces_the_orientation_group
#print axioms orientation_group_card_le_two
#print axioms orient_lands_in_the_group
#print axioms action_is_identity_iff_closes
#print axioms the_identity_unit_acts_reinforcingly
#print axioms base_reinforces_everywhere_iff_closes
#print axioms phase_reinforces_everywhere_iff_closes
#print axioms both_registers_agree
#print axioms half_return_does_not_reinforce_everywhere
#print axioms full_return_reinforces_everywhere
#print axioms deckIter_character
#print axioms phaseAction_is_the_induced_character_action
#print axioms deckIter_closes_iff
#print axioms return_is_identity_or_fixed_point_free
#print axioms areaForm_scales
#print axioms return_scales_area
#print axioms areaForm_surjective
#print axioms base_action_is_multiplication_by_orient
#print axioms the_actions_are_derived
#print axioms the_closing_period
#print axioms half_turn_is_unique
#print axioms deckτ_is_the_unique_half_turn
#print axioms the_phase_reading_is_closed
#print axioms det_pow_of_det_neg_one
#print axioms character_is_generator_independent
#print axioms orient_is_the_generic_character
#print axioms character_at_one_forces_det
#print axioms the_two_source_readings_are_closed
#print axioms orientation_iso_unique
#print axioms no_second_binary
#print axioms classifications_agree
#print axioms minimal_binary_is_the_orientation_character

end RET.Convergence.MinimalBinaryIsTheOrientationCharacter
