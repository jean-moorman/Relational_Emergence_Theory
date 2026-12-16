/-
Copyright (c) 2026 RET program. GPL-3.0.

# SelfInverseHarmonicEdge — the half-turn is the phase circle's only non-trivial self-inverse,
  so the n = 2 harmonic is the unique edge whose mediation forces register exit:
  its parameters are forced NON-invariant

## The derivation (maintainer-directed 2026-07-25; composes `MutualForcingNoSelfMediation`)

The harmonic ladder of the loop lives on the phase circle: harmonic `n` carries the deck
rotation `deck n = e^{2πi/n}`, the generator of its ℤ/n. Three facts, each elementary, compose
into the edge theorem:

  · **Uniqueness of the half-turn.** `z² = 1 ⟺ z = ±1` (`sq_eq_one_iff'`): the circle has
    exactly one NON-trivial self-inverse element, `−1` — the half-turn
    (`selfInverse_nontrivial_unique`). Self-inverse is literal: `z⁻¹ = z ⟺ z² = 1`
    (`self_inverse_iff_sq`).
  · **The unique self-inverse harmonic is n = 2.** Among non-trivial harmonics (`n ≥ 2`), the
    deck is self-inverse iff `n = 2` (`edge_unique_self_inverse`), and its value is the
    half-turn itself: `deck 2 = −1 = e^{iπ} = halfTurn 1 = det Mφ = φ·ψ`
    (`deck_two`, `edge_deck_is_halfTurn`, `edge_deck_is_radial_product`) — the edge harmonic's
    deck IS the radial pair's product, the orientation-reversal character
    (`OrientationBinaryAndSystoleDoubling`).
  · **Mediator exit (the shipped lemma, composed).** A register-internal presentation of the
    edge would be a real mediator `x` with `x² = deck 2 = φ·ψ`; none exists
    (`edge_no_real_mediator`, via `MutualForcingNoSelfMediation.no_real_radial_mediator`). The
    hosted mediators are exactly the two quarter-turns `±i` (`edge_mediators_are_quarter_turns`)
    — and `+i = deck 4` (`deck_four`): **the edge's mediator is the next dyadic harmonic's
    deck** (`deck_four_sq`), the double-cover descent, made explicit.

**Why this is "parameters forced non-invariant".** The edge is the unique harmonic whose deck
the register can HOST (`deck 2 = −1 ∈ ℝ` — real, presentable) but whose MEDIATION it cannot
(`edge_characterization`: register-presentable deck + register-exiting mediation ⟺ `n = 2`;
the trivial harmonic `deck 1 = 1` self-mediates in-register, `trivial_harmonic_self_mediates`;
harmonics `n ≥ 3` have non-real decks — not register-presentable at all). And no mediator of
the edge is fixed by the register's own mirror (conjugation): the mediation is carried ONLY by
the conjugation-SWAPPED pair `{i, −i}` (`no_conjugation_fixed_mediator`,
`mediation_swapped_by_register_mirror`) — every presentation of the edge's mediation is moved
by the register involution; there is no invariant one. The edge's parameters are structurally
those of a FLUX mode: hosted as a value, never as a fixed presentation.

This is the empirical program's standing order 4 ("never pre-register edge-mode invariance")
turned from discipline into theorem, and the theorem-ground under the two-column correction of
the disjunction verdict (`DISJUNCTION_RESULT.md` addendum, `EDGE_REGISTER_PREREG.md`): the n = 2
mode's register (arithmetic `2` vs golden `φ²` — `metric_is_presentation_dependent`, ambiguity
pinned to the seed by `seed_correspondence`) and its parameters are regime gauges, not
invariants — the ONLY harmonic for which that is forced is the edge.

## Honest scope

F (0-sorry): everything stated — the uniqueness chain, the deck values (`deck 1/2/4`), the
self-inverse characterization at `n = 2`, the no-real-mediator composition, the quarter-turn
pair, the conjugation non-invariance, and the register-presentability characterization.
IDENTIFIED (the reading, not proven here): that the empirical ACF harmonic index `n` is the
deck order of the loop's ℤ/n (the resonance-program identification), and that ℝ is the
measured register (the same identification `MutualForcingNoSelfMediation` names). Axioms
`{propext, Classical.choice, Quot.sound}`, no `native_decide`.
-/

import RET.Convergence.MutualForcingNoSelfMediation
import RET.Convergence.OrientationBinaryAndSystoleDoubling
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.SelfInverseHarmonicEdge

open RET.Convergence.MutualForcingNoSelfMediation
  (phi_mul_psi' no_real_radial_mediator radial_mediator_is_quarter_turn)
open RET.Convergence.GL2ZMobiusOrbits (phi psi)
open RET.Convergence.OrientationBinaryAndSystoleDoubling (halfTurn euler_identity_native)

/-! ## §1 — uniqueness of the half-turn: the only non-trivial self-inverse on the circle -/

/-- **F — self-inverse is `z² = 1`** (literally: the element is its own inverse). -/
theorem self_inverse_iff_sq {z : ℂ} (hz : z ≠ 0) : z⁻¹ = z ↔ z ^ 2 = 1 := by
  rw [sq]
  constructor
  · intro h
    nth_rewrite 2 [← h]
    exact mul_inv_cancel₀ hz
  · intro h
    exact (eq_inv_of_mul_eq_one_left h).symm

/-- **F — `z² = 1 ⟺ z = ±1`**: the circle carries exactly two self-inverse elements. -/
theorem sq_eq_one_iff' (z : ℂ) : z ^ 2 = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have h2 : (z - 1) * (z + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h3)
  · rintro (rfl | rfl) <;> ring

/-- **F — the half-turn is the UNIQUE non-trivial self-inverse**: `z² = 1 ∧ z ≠ 1 ⟺ z = −1`. -/
theorem selfInverse_nontrivial_unique (z : ℂ) : (z ^ 2 = 1 ∧ z ≠ 1) ↔ z = -1 := by
  constructor
  · rintro ⟨hsq, hne⟩
    rcases (sq_eq_one_iff' z).mp hsq with h | h
    · exact absurd h hne
    · exact h
  · rintro rfl
    exact ⟨by ring, by intro h; exact (by norm_num : (-1 : ℂ) ≠ 1) h⟩

/-! ## §2 — the harmonic ladder's decks, and the edge -/

/-- The **deck rotation of harmonic `n`**: `e^{2πi/n}`, the generator of the harmonic's ℤ/n on
the phase circle. -/
noncomputable def deck (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n)

/-- **F — the trivial harmonic's deck is `1`** (the full turn). -/
theorem deck_one : deck 1 = 1 := by
  unfold deck
  norm_num

/-- **F — the edge harmonic's deck is the half-turn `−1`** (Euler: `e^{iπ} = −1`). -/
theorem deck_two : deck 2 = -1 := by
  unfold deck
  rw [show (2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ) : ℂ) = (Real.pi : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- **F — the fourth harmonic's deck is the quarter-turn `i`.** -/
theorem deck_four : deck 4 = Complex.I := by
  unfold deck
  rw [show (2 * (Real.pi : ℂ) * Complex.I / (4 : ℕ) : ℂ)
        = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact radial_mediator_is_quarter_turn

/-- **F — the edge's deck IS the shipped half-turn character** (`e^{iπ}`, Euler's identity):
`deck 2 = halfTurn 1`. -/
theorem edge_deck_is_halfTurn : deck 2 = halfTurn 1 := by
  rw [deck_two, eq_comm]
  exact eq_neg_of_add_eq_zero_left euler_identity_native

/-- **F — the edge's deck IS the radial pair's product**: `deck 2 = φ·ψ` — the edge harmonic
carries exactly the value whose real mediation `MutualForcingNoSelfMediation` proves
impossible. -/
theorem edge_deck_is_radial_product : deck 2 = ((phi * psi : ℝ) : ℂ) := by
  rw [deck_two, RET.Convergence.GL2ZMobiusOrbits.phi_mul_psi]
  norm_num

/-- **F — the self-inverse harmonics are exactly `n ∣ 2`**: `(deck n)² = 1 ⟺ n ∣ 2`
(for `n ≥ 1`). -/
theorem deck_sq_eq_one_iff {n : ℕ} (hn : 1 ≤ n) : deck n ^ 2 = 1 ↔ (n : ℤ) ∣ 2 := by
  have hn0 : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact_mod_cast Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.I_ne_zero
  unfold deck
  rw [sq, ← Complex.exp_add, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← add_div, div_eq_iff hn0] at hk
    have hC : (2 : ℂ) = (n : ℂ) * (k : ℂ) := by
      apply mul_right_cancel₀ h2pi
      linear_combination hk
    exact_mod_cast hC
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hC : (2 : ℂ) = (n : ℂ) * (k : ℂ) := by exact_mod_cast hk
    rw [← add_div, div_eq_iff hn0]
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hC

/-- **F — THE EDGE THEOREM: the unique non-trivial self-inverse harmonic is `n = 2`.**
Among the non-trivial harmonics, self-inversion singles out the edge. -/
theorem edge_unique_self_inverse {n : ℕ} (hn : 2 ≤ n) : deck n ^ 2 = 1 ↔ n = 2 := by
  constructor
  · intro h
    have hdvd : (n : ℤ) ∣ 2 := (deck_sq_eq_one_iff (by omega)).mp h
    have hnat : n ∣ 2 := by exact_mod_cast hdvd
    have := Nat.le_of_dvd (by norm_num) hnat
    omega
  · rintro rfl
    rw [deck_two]
    ring

/-! ## §3 — the mediator exit, composed: the edge cannot be mediated in-register -/

/-- **F — NO REAL MEDIATOR FOR THE EDGE** (the composition): a register-internal presentation
of the edge's mediation would be `x : ℝ` with `x² = deck 2 = φ·ψ`, and
`MutualForcingNoSelfMediation.no_real_radial_mediator` proves there is none. -/
theorem edge_no_real_mediator : ¬ ∃ x : ℝ, ((x : ℂ)) ^ 2 = deck 2 := by
  rintro ⟨x, hx⟩
  rw [edge_deck_is_radial_product] at hx
  apply no_real_radial_mediator
  refine ⟨x, ?_⟩
  exact_mod_cast hx

/-- **F — the trivial harmonic self-mediates in-register**: `1² = deck 1`, with `1 ∈ ℝ`. The
contrast that makes the edge's exit a distinction, not a generic fact. -/
theorem trivial_harmonic_self_mediates : ∃ x : ℝ, ((x : ℂ)) ^ 2 = deck 1 :=
  ⟨1, by rw [deck_one]; norm_num⟩

/-- **F — the hosted mediators are exactly the two quarter-turns**: `m² = deck 2 ⟺ m = ±i`. -/
theorem edge_mediators_are_quarter_turns (m : ℂ) :
    m ^ 2 = deck 2 ↔ m = Complex.I ∨ m = -Complex.I := by
  rw [deck_two]
  constructor
  · intro h
    have h2 : (m - Complex.I) * (m + Complex.I) = 0 := by
      linear_combination h - Complex.I_sq
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h3)
  · rintro (rfl | rfl)
    · exact Complex.I_sq
    · rw [neg_pow, Complex.I_sq]; ring

/-- **F — the edge's mediator IS the next dyadic harmonic**: `deck 4 = i` and
`(deck 4)² = deck 2` — the double-cover descent of the mediation ladder, explicit. -/
theorem deck_four_sq : deck 4 ^ 2 = deck 2 := by
  rw [deck_four, deck_two]
  exact Complex.I_sq

/-! ## §4 — non-invariance forced: no mediator is fixed by the register's mirror -/

/-- **F — no conjugation-fixed mediator**: no `m` with `m² = deck 2` is fixed by the register
mirror (conjugation) — a conjugation-fixed `m` is real, and the edge has no real mediator. The
edge's mediation is carried only by presentations the register involution MOVES. -/
theorem no_conjugation_fixed_mediator :
    ¬ ∃ m : ℂ, m ^ 2 = deck 2 ∧ (starRingEnd ℂ) m = m := by
  rintro ⟨m, hm, hfix⟩
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp hfix
  exact edge_no_real_mediator ⟨r, hm⟩

/-- **F — the register mirror SWAPS the mediator pair**: `conj i = −i`. Together with
`no_conjugation_fixed_mediator`: the mediation exists only as a conjugation-swapped pair,
never as an invariant presentation — the edge's parameters are forced non-invariant. -/
theorem mediation_swapped_by_register_mirror :
    (starRingEnd ℂ) Complex.I = -Complex.I ∧
      ¬ ∃ m : ℂ, m ^ 2 = deck 2 ∧ (starRingEnd ℂ) m = m :=
  ⟨Complex.conj_I, no_conjugation_fixed_mediator⟩

/-- **F — the edge characterization**: among all harmonics `n ≥ 1`, the REGISTER-PRESENTABLE
deck (`deck n ∈ ℝ`) with REGISTER-EXITING mediation (no real `x` with `x² = deck n`) is
exactly `n = 2`. The trivial harmonic is presentable and self-mediates; harmonics `n ≥ 3` are
not register-presentable at all (their decks are non-real); only the edge is hosted as a value
while its mediation is expelled. -/
theorem edge_characterization {n : ℕ} (hn : 1 ≤ n) :
    ((∃ r : ℝ, deck n = (r : ℂ)) ∧ ¬ ∃ x : ℝ, ((x : ℂ)) ^ 2 = deck n) ↔ n = 2 := by
  constructor
  · rintro ⟨⟨r, hr⟩, hno⟩
    -- a real point of the circle is ±1, hence self-inverse
    have habs : ‖deck n‖ = 1 := by
      unfold deck
      rw [show (2 * (Real.pi : ℂ) * Complex.I / (n : ℕ) : ℂ)
            = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hr, Complex.norm_real, Real.norm_eq_abs] at habs
    have hr1 : r = 1 ∨ r = -1 := by
      rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp habs with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hsq : deck n ^ 2 = 1 := by
      rcases hr1 with rfl | rfl
      · rw [hr]; norm_num
      · rw [hr]; norm_num
    have hdvd : (n : ℤ) ∣ 2 := (deck_sq_eq_one_iff hn).mp hsq
    have hnat : n ∣ 2 := by exact_mod_cast hdvd
    have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hnat
    interval_cases n
    · exact absurd trivial_harmonic_self_mediates hno
    · rfl
  · rintro rfl
    exact ⟨⟨-1, by rw [deck_two]; norm_num⟩, edge_no_real_mediator⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the self-inverse harmonic edge.**
(i) The phase circle has exactly one non-trivial self-inverse element — the half-turn `−1`.
(ii) The unique self-inverse non-trivial harmonic is `n = 2`, and its deck is that half-turn,
`= e^{iπ} = φ·ψ` — the radial pair's product.
(iii) The edge's mediation exits the register (no real mediator; the hosted mediators are the
quarter-turn pair `±i`, with `+i = deck 4`, the next dyadic harmonic).
(iv) No mediator is fixed by the register mirror: the edge's parameters are forced
non-invariant — the flux mode. Among all harmonics, the edge is the UNIQUE one hosted as a
register value whose mediation is expelled. -/
theorem self_inverse_harmonic_edge :
    (∀ z : ℂ, (z ^ 2 = 1 ∧ z ≠ 1) ↔ z = -1) ∧
    (∀ n : ℕ, 2 ≤ n → (deck n ^ 2 = 1 ↔ n = 2)) ∧
    (deck 2 = -1 ∧ deck 2 = ((phi * psi : ℝ) : ℂ)) ∧
    (¬ ∃ x : ℝ, ((x : ℂ)) ^ 2 = deck 2) ∧
    (∀ m : ℂ, m ^ 2 = deck 2 ↔ m = Complex.I ∨ m = -Complex.I) ∧
    (deck 4 = Complex.I ∧ deck 4 ^ 2 = deck 2) ∧
    (¬ ∃ m : ℂ, m ^ 2 = deck 2 ∧ (starRingEnd ℂ) m = m) ∧
    (∀ n : ℕ, 1 ≤ n →
      (((∃ r : ℝ, deck n = (r : ℂ)) ∧ ¬ ∃ x : ℝ, ((x : ℂ)) ^ 2 = deck n) ↔ n = 2)) :=
  ⟨selfInverse_nontrivial_unique,
   fun _ hn => edge_unique_self_inverse hn,
   ⟨deck_two, edge_deck_is_radial_product⟩,
   edge_no_real_mediator,
   edge_mediators_are_quarter_turns,
   ⟨deck_four, deck_four_sq⟩,
   no_conjugation_fixed_mediator,
   fun _ hn => edge_characterization hn⟩

/-! ## Axiom footprint -/

#print axioms self_inverse_iff_sq
#print axioms sq_eq_one_iff'
#print axioms selfInverse_nontrivial_unique
#print axioms deck_one
#print axioms deck_two
#print axioms deck_four
#print axioms edge_deck_is_halfTurn
#print axioms edge_deck_is_radial_product
#print axioms deck_sq_eq_one_iff
#print axioms edge_unique_self_inverse
#print axioms edge_no_real_mediator
#print axioms trivial_harmonic_self_mediates
#print axioms edge_mediators_are_quarter_turns
#print axioms deck_four_sq
#print axioms no_conjugation_fixed_mediator
#print axioms mediation_swapped_by_register_mirror
#print axioms edge_characterization
#print axioms self_inverse_harmonic_edge

end RET.Convergence.SelfInverseHarmonicEdge
