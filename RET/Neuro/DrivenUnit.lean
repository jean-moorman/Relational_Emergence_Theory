/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.DrivenUnit — a gated closure is two conditions, a continuous threshold and an integrality
  at a modulus `m`; the integrality is blind to its own modulus, a closure of the target moves it off
  the agreement whenever `m > 1`, and at modulus one it holds of every two counts, so the gated closure
  is its threshold; a radial blockade of the pair survives every winding shift

The isolated unit closes on its own self-modulation (`IsolatedUnitSelfModulates`). A **driven** unit
also receives afferents.

**Two conditions.** A weld is a conjunction of exactly two conjuncts, one per register
(`PairedSpiralTension.weld_is_both_registers`, re-exported as `closure_is_two_conditions`). A gated
closure at modulus `m` (`GatedClosureAt`) pairs

  * a **continuous** condition, `Reaches D w := 1 ≤ D + w`, which detects every nonzero shift of its
    coordinate (`reaches_detects_every_shift`); and
  * an **integrality** condition, `ClearAt m a b := (a − b) % m = 0` — source and target closure counts
    agreeing modulo `m` — which is blind to a shift by its own modulus (`clearAt_blind_at_its_modulus`).

`PolesAreNotRegisters` §5 reads blindness to a nonzero quantum of one's own coordinate as the
integrality signature, and the native weld's isometric conjunct has it at one pitch
(`the_two_conditions_are_an_integrality_and_a_threshold`). Either condition vetoes alone
(`clear_veto`, `reaches_veto`).

**The integrality at a modulus.** `ClearAt m` is `∃ n, a − b = m·n` (`clearAt_iff_multiple`), symmetric
(`clearAt_symm`), periodic with period `m` in the target's count (`clearAt_period`), and for `m > 1` a
single closure of the target moves it off the agreement (`clearAt_rotates`). A blockade of the pair's
radial register (`TwoRegisterBlockade.RadialBlocked`) survives every winding shift
(`radial_mismatch_is_drive_proof`). At modulus one every two counts agree
(`clearAt_one`), so the gated closure at modulus one is exactly its continuous condition
(`gatedClosureAt_one_iff_reaches`). Among moduli that count closures, modulus one is the one whose carry pattern on the
rungs is derived (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).

**Coincidence from the widths.** Every modulation advances the phase by at most half a turn, so no
single afferent carries a unit from rest to closure (`no_single_afferent_fires_from_rest`); two of the
widest gates exactly suffice (`two_widest_gates_close`), and `n` steps of width `1/n` close exactly
(`n_steps_of_width_close_exactly`).

**The target reads one modulation.** The composite of afferents drawn from the shipped 24-element list
is an element of it (`composite_is_one_modulation`), and every four-fold reading is compatible with a
purely three-fold population while four-fold populations never produce a three-fold reading
(`composite_hides_afferents`).

No domain term occurs in any statement.
-/

import RET.Convergence.PolesAreNotRegisters
import RET.Neuro.LocusDrivenCycle
import RET.Neuro.IsolatedUnitSelfModulates
import RET.Neuro.ChannelLevelAggregatesToOneModulation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DrivenUnit

open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.PairedSpiralTension (Pair Welded weld_is_both_registers)
open RET.Neuro.TwoRegisterBlockade
  (RadialBlocked windingShift radial_blockade_survives_every_shift)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (aggregate aggregate_mem threeFold fourFold)

/-- **`base` as an integer.** `base` is the per-rung count of non-reinforcing cells. -/
theorem base_int : ((base : ℕ) : ℤ) = 3 := by rw [base_eq_three]; norm_num

/-! ## §1 — a gated closure is two conditions -/

/-- The **continuous condition**: the composite's step carries the phase to closure. -/
def Reaches (D w : ℝ) : Prop := 1 ≤ D + w

/-- The **integrality condition at modulus `m`**: source and target closure counts agree modulo `m`. -/
def ClearAt (m a b : ℤ) : Prop := (a - b) % m = 0

instance (m a b : ℤ) : Decidable (ClearAt m a b) := by unfold ClearAt; infer_instance

/-- **F (re-exported) — a weld is exactly the two conjuncts.** -/
theorem closure_is_two_conditions (P : Pair) (h : Welded P) :
    P.hi.re = P.lo.re ∧
    ∃ n : ℤ, P.hi.im - P.lo.im =
      (n : ℝ) * RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch :=
  weld_is_both_registers P h

/-- **F — the integrality condition in its lattice form.** -/
theorem clearAt_iff_multiple (m a b : ℤ) : ClearAt m a b ↔ ∃ n : ℤ, a - b = m * n := by
  unfold ClearAt
  constructor
  · intro h; exact Int.dvd_of_emod_eq_zero h
  · intro h; exact Int.emod_eq_zero_of_dvd h

/-! ## §1b — which register each condition belongs to -/

open RET.Convergence.PolesAreNotRegisters
  (QuantumBlind radialGapConjunct radialGapConjunct_not_blind isometric_gap_conjunct_is_blind
   radial_conjunct_is_an_equality isometric_conjunct_is_an_integrality)

/-- **F — THE INTEGRALITY CONDITION IS BLIND TO ITS OWN MODULUS.** Shifting the source's count by `m`
never changes it. -/
theorem clearAt_blind_at_its_modulus (m a b : ℤ) : ClearAt m (a + m) b ↔ ClearAt m a b := by
  unfold ClearAt
  rw [show a + m - b = a - b + m * 1 by ring, Int.add_mul_emod_self_left]

/-- **F — THE CONTINUOUS CONDITION DETECTS EVERY NONZERO SHIFT.** A threshold cannot be invariant
under a nonzero translation of its coordinate. -/
theorem reaches_detects_every_shift (w : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ¬ QuantumBlind (fun D => Reaches D w) c := by
  intro h
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h1 : Reaches (1 - w) w := by unfold Reaches; linarith
    have h2 := (h (1 - w)).mpr h1
    unfold Reaches at h2; linarith
  · have h1 : Reaches ((1 - w - c) + c) w := by unfold Reaches; linarith
    have h2 := (h (1 - w - c)).mp h1
    unfold Reaches at h2; linarith

/-- **F (re-exported) — the native weld's two conjuncts.** The radial one is a continuous equality;
the isometric one carries the integer. -/
theorem the_native_conjunct_kinds (P : Pair) (h : Welded P) :
    (P.hi.re = P.lo.re) ∧
    (∃ n : ℤ, P.hi.im - P.lo.im =
      (n : ℝ) * RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch) :=
  ⟨radial_conjunct_is_an_equality P h, isometric_conjunct_is_an_integrality P h⟩

/-- **F (assembled) — the two conditions are an integrality and a threshold.** `ClearAt m` is blind
at its modulus and `Reaches` at no nonzero shift; the native radial conjunct is blind at no nonzero
shift and the native isometric one is blind at its pitch, so the test separates the two kinds. -/
theorem the_two_conditions_are_an_integrality_and_a_threshold :
    (∀ m a b : ℤ, ClearAt m (a + m) b ↔ ClearAt m a b) ∧
    (∀ (w : ℝ) (c : ℝ), c ≠ 0 → ¬ QuantumBlind (fun D => Reaches D w) c) ∧
    (∀ c : ℝ, c ≠ 0 → ¬ QuantumBlind radialGapConjunct c) ∧
    QuantumBlind (fun g : ℝ => ∃ n : ℤ,
      g = (n : ℝ) * RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch)
      RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct.pitch :=
  ⟨clearAt_blind_at_its_modulus,
   fun w c hc => reaches_detects_every_shift w hc,
   fun c hc => radialGapConjunct_not_blind hc,
   isometric_gap_conjunct_is_blind⟩

/-! ## §2 — the radial blockade is drive-proof -/

/-- **F (re-exported) — a radial blockade survives every winding shift.** No winding shift of any
size clears it. -/
theorem radial_mismatch_is_drive_proof (P : Pair) (h : RadialBlocked P) (w : ℝ) :
    RadialBlocked (windingShift w P) :=
  radial_blockade_survives_every_shift P h w

/-! ## §3 — the integrality at a modulus -/

/-- **F — agreement modulo `m` is symmetric in source and target.** -/
theorem clearAt_symm (m a b : ℤ) : ClearAt m a b ↔ ClearAt m b a := by
  rw [clearAt_iff_multiple, clearAt_iff_multiple]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨-n, by rw [mul_neg, ← hn]; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨-n, by rw [mul_neg, ← hn]; ring⟩

/-- **F — agreement modulo `m` has period `m` in the target's count.** -/
theorem clearAt_period (m a b : ℤ) : ClearAt m a (b + m) ↔ ClearAt m a b := by
  unfold ClearAt
  rw [show a - (b + m) = a - b + m * (-1) by ring, Int.add_mul_emod_self_left]

/-- **F — at a modulus past one, a closure of the target moves it off the agreement.** -/
theorem clearAt_rotates (m : ℤ) (hm : 1 < m) (a b : ℤ) (h : ClearAt m a b) :
    ¬ ClearAt m a (b + 1) := by
  rw [clearAt_iff_multiple] at h ⊢
  rintro ⟨n', hn'⟩
  obtain ⟨n, hn⟩ := h
  have d3 : m ∣ 1 := ⟨n - n', by linear_combination hn - hn'⟩
  have := Int.le_of_dvd one_pos d3
  omega

/-- **F — at modulus one every two counts agree.** -/
theorem clearAt_one (a b : ℤ) : ClearAt 1 a b := Int.emod_one _

/-! ## §4 — coincidence is forced by the widths -/

/-- **F — no single afferent carries a unit from rest to closure.** Every modulation advances the
phase by at most half a turn, so one is never enough. -/
theorem no_single_afferent_fires_from_rest (w : ℝ) (hw : w ≤ 1 / 2) : ¬ Reaches 0 w := by
  unfold Reaches
  intro h
  linarith

/-- **F — two of the widest gates exactly suffice.** -/
theorem two_widest_gates_close : Reaches (1 / 2) (1 / 2) := by
  unfold Reaches; norm_num

/-- **F — and `n` steps of width `1/n` close exactly.** -/
theorem n_steps_of_width_close_exactly (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) * (1 / (n : ℝ)) = 1 := by
  have : ((n : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

/-! ## §5 — the target reads one modulation, not a population -/

/-- **F (re-exported) — the composite is a single element of the same list.** -/
theorem composite_is_one_modulation (L : List HQ) (h : ∀ x ∈ L, x ∈ units) :
    aggregate L ∈ units := aggregate_mem L h

/-- **F (re-exported) — and it hides its constituents.** Every four-fold reading is compatible with
a purely three-fold afferent population, while four-fold populations never produce a three-fold
reading. -/
theorem composite_hides_afferents :
    (∀ z ∈ fourFold, ∃ x ∈ threeFold, ∃ y ∈ threeFold, mul x y = z) ∧
    (∀ x ∈ fourFold, ∀ y ∈ fourFold, mul x y ∉ threeFold) :=
  ⟨RET.Neuro.ChannelLevelAggregatesToOneModulation.threes_generate_every_four,
   RET.Neuro.ChannelLevelAggregatesToOneModulation.fours_never_make_a_three⟩

/-! ## §6 — the gated closure, assembled -/

/-- A **gated closure at modulus `m`**: both conditions together. -/
def GatedClosureAt (m : ℤ) (D w : ℝ) (a b : ℤ) : Prop := Reaches D w ∧ ClearAt m a b

/-- **F — the integrality condition alone can veto.** -/
theorem clear_veto (m : ℤ) (D w : ℝ) (a b : ℤ) (h : ¬ ClearAt m a b) :
    ¬ GatedClosureAt m D w a b := by
  rintro ⟨-, hc⟩; exact h hc

/-- **F — and the continuous condition alone can too.** -/
theorem reaches_veto (m : ℤ) (D w : ℝ) (a b : ℤ) (h : ¬ Reaches D w) :
    ¬ GatedClosureAt m D w a b := by
  rintro ⟨hr, -⟩; exact h hr

/-- **F — AT MODULUS ONE THE GATED CLOSURE IS ITS CONTINUOUS CONDITION.** -/
theorem gatedClosureAt_one_iff_reaches (D w : ℝ) (a b : ℤ) :
    GatedClosureAt 1 D w a b ↔ Reaches D w :=
  ⟨And.left, fun h => ⟨h, clearAt_one a b⟩⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the driven unit.**

(i) At every modulus the integrality condition alone vetoes a gated closure.
(ii) A radial blockade survives every winding shift.
(iii) Agreement modulo `m` has period `m` in the target's count, and for `m > 1` one closure of the
target moves it off the agreement.
(iv) At modulus one the gated closure is its continuous condition.
(v) No single afferent of width at most a half-turn fires a unit from rest.
(vi) The target receives one modulation of the same list. -/
theorem driven_unit :
    (∀ (m : ℤ) (D w : ℝ) (a b : ℤ), ¬ ClearAt m a b → ¬ GatedClosureAt m D w a b) ∧
    (∀ (P : Pair), RadialBlocked P → ∀ w : ℝ, RadialBlocked (windingShift w P)) ∧
    (∀ m a b : ℤ, ClearAt m a (b + m) ↔ ClearAt m a b) ∧
    (∀ m : ℤ, 1 < m → ∀ a b : ℤ, ClearAt m a b → ¬ ClearAt m a (b + 1)) ∧
    (∀ (D w : ℝ) (a b : ℤ), GatedClosureAt 1 D w a b ↔ Reaches D w) ∧
    (∀ w : ℝ, w ≤ 1 / 2 → ¬ Reaches 0 w) ∧
    (∀ L : List HQ, (∀ x ∈ L, x ∈ units) → aggregate L ∈ units) :=
  ⟨clear_veto, fun P h w => radial_mismatch_is_drive_proof P h w,
   clearAt_period, clearAt_rotates, gatedClosureAt_one_iff_reaches,
   no_single_afferent_fires_from_rest, composite_is_one_modulation⟩

/-! ## Axiom footprint -/

#print axioms clearAt_iff_multiple
#print axioms clearAt_blind_at_its_modulus
#print axioms reaches_detects_every_shift
#print axioms the_native_conjunct_kinds
#print axioms the_two_conditions_are_an_integrality_and_a_threshold
#print axioms closure_is_two_conditions
#print axioms radial_mismatch_is_drive_proof
#print axioms clearAt_symm
#print axioms clearAt_period
#print axioms clearAt_rotates
#print axioms clearAt_one
#print axioms no_single_afferent_fires_from_rest
#print axioms n_steps_of_width_close_exactly
#print axioms composite_is_one_modulation
#print axioms composite_hides_afferents
#print axioms clear_veto
#print axioms reaches_veto
#print axioms gatedClosureAt_one_iff_reaches
#print axioms driven_unit

end RET.Neuro.DrivenUnit
