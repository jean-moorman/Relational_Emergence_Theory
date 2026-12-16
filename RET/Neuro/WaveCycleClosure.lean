/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.WaveCycleClosure — the forward sweep cannot close itself, and the closing weld carries
  rather than erases

A population runs a cycle: every element **advances** one closure — the radial coordinate by one
rung, the isometric by one winding — and a selected subset is then **welded**.

**The forward sweep cannot be its own closure.** Any idempotent map has multiplier of norm `≤ 1`,
while the outward leg's multiplier is `−φ` with `φ > 1` (`outward_nonidempotent`), and two outward
half-turns compose to the full closure `φ²` (`outward_sq_is_downward`). A population that only
advances never closes; the closing step is required.

*(Corrected 2026-09-03: the two legs were called "the generative leg" and "generative half-turns",
and the paragraph ended "…and cannot itself generate". Both legs are non-idempotent
(`CouplingLegsAndAmbientFaces.downward_nonidempotent`), so non-idempotence names neither as the
generator; generation is decided positionally and lands on the **closing** step, not the advancing
one — `OnlyTheCascadeGenerates.generative_iff_integration`. The argument here is untouched: it needs
only that the advance is not idempotent, which it is not.)*

**The weld carries.** Destroying content requires an external sink, which GPN-strong forbids, so
the weld cannot send accumulated depth to the prior ambient. It splits depth against the modulus
into a within-level residue and a digit that ascends (`WeldIsCarryNotErasure`), conserving the
total (`weld_conserves`) while leaving the level's own register bounded (`weld_bounded`). From
inside one level this presents as a reset; across two levels nothing has been lost.

**Two levels, at a modulus.** The two-level step at a modulus `m` welds the lower level's radial
coordinate against `m` and hands the carried count to the upper level (`levelStepAt`). It conserves
(`levelStepAt_conserves`); from a ground lower level the first `m − 1` closures carry nothing and the
`m`-th carries once and returns the lower level to its ground (`closures_before_the_modulus`,
`the_modulus_closures_carry_once`). At modulus one every closure carries one rung and the lower register
rebases (`one_closure_one_carry`), so a total weld lifts the upper level at every closure
(`total_weld_lifts_at_every_closure`). Among moduli that count closures, modulus one is the one whose firing pattern on the
rungs is derived (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).

**The isometric register is out of the weld's reach**, for every element regardless of the weld
(`winding_survives_weld`), so an element keeps its accumulated position across a weld.

**Retracted from the previous version of this module.** `resetRadial z = ⟨0, z.im⟩` sent depth to
the prior ambient — the amnesia GPN-strong forbids — and on it rested `radial_pinned_on_S` and
`total_reset_accumulates_nothing`. The latter said a total reset accumulates nothing anywhere, and
it was used to argue that the weld's *partiality* is forced by the requirement that anything lift.
Under the carry that argument fails: a total weld still lifts, at the level above
(`total_weld_lifts_at_every_closure`). Whatever forces selection, it is not this.

Statable without the domain word throughout.
-/

import RET.Neuro.WeldIsCarryNotErasure
import RET.Neuro.PairedSpiralTension
import RET.Convergence.CouplingLegsAndAmbientFaces
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.WaveCycleClosure

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Convergence.CouplingLegsAndAmbientFaces
  (outwardLeg downwardLeg outward_sq_is_downward outward_nonidempotent)
open RET.Neuro.WeldIsCarryNotErasure (residue carried carry_conserves residue_lt residue_nonneg)

/-! ## §1 — the forward sweep cannot close itself -/

theorem forward_cannot_close : outwardLeg ∘ outwardLeg ≠ outwardLeg := outward_nonidempotent

theorem two_half_turns_close : outwardLeg ∘ outwardLeg = downwardLeg := outward_sq_is_downward

/-! ## §2 — the cycle -/

variable {ι : Type*}

/-- One closure: the radial coordinate advances one rung, the isometric one winding. -/
noncomputable def closureStep : ℂ := 1 + (pitch : ℂ) * Complex.I

theorem closureStep_re : closureStep.re = 1 := by simp [closureStep]

theorem closureStep_im : closureStep.im = pitch := by simp [closureStep]

noncomputable def advance (z : ℂ) : ℂ := z + closureStep

/-- The **weld**: carry the radial coordinate against the modulus, leave the winding untouched. -/
noncomputable def weldRadial (m : ℝ) (z : ℂ) : ℂ := ⟨residue m z.re, z.im⟩

theorem weldRadial_re (m : ℝ) (z : ℂ) : (weldRadial m z).re = residue m z.re := rfl

theorem weldRadial_im (m : ℝ) (z : ℂ) : (weldRadial m z).im = z.im := rfl

/-- **The weld conserves.** What the level shows plus what ascended is what was there: the weld
redistributes depth across two levels rather than destroying it, so it needs no external sink. -/
theorem weld_conserves (m : ℝ) (z : ℂ) :
    (weldRadial m z).re + m * (carried m z.re : ℝ) = z.re :=
  carry_conserves m z.re

/-- **The level's own register stays bounded by the modulus** — which is why, seen from inside one
level, a carry is indistinguishable from a reset. -/
theorem weld_bounded {m : ℝ} (hm : 0 < m) (z : ℂ) : (weldRadial m z).re < m :=
  residue_lt hm

theorem weld_nonneg {m : ℝ} (hm : 0 < m) (z : ℂ) : 0 ≤ (weldRadial m z).re :=
  residue_nonneg hm

noncomputable def cycle (m : ℝ) (S : Set ι) [DecidablePred (· ∈ S)] (d : ι → ℂ) : ι → ℂ :=
  fun i => if i ∈ S then weldRadial m (advance (d i)) else advance (d i)

/-! ## §3 — the isometric register is out of the weld's reach -/

variable {m : ℝ} {S : Set ι} [DecidablePred (· ∈ S)]

theorem cycle_im (d : ι → ℂ) (i : ι) : (cycle m S d i).im = (d i).im + pitch := by
  unfold cycle advance
  by_cases h : i ∈ S <;> simp [h, weldRadial_im, Complex.add_im, closureStep_im]

/-- **The winding survives the weld, for every element.** After `n` cycles every element's
isometric coordinate has advanced by exactly `n` pitches, welded or not. -/
theorem winding_survives_weld (d : ι → ℂ) (i : ι) :
    ∀ n : ℕ, ((cycle m S)^[n] d i).im = (d i).im + (n : ℝ) * pitch := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      rw [Function.iterate_succ_apply', cycle_im, ih]
      push_cast; ring

/-! ## §4 — the radial register -/

theorem cycle_re_off (d : ι → ℂ) (i : ι) (h : i ∉ S) : (cycle m S d i).re = (d i).re + 1 := by
  unfold cycle advance
  simp [h, Complex.add_re, closureStep_re]

/-- **Off the weld set depth accumulates without bound.** -/
theorem radial_accumulates_off_S (d : ι → ℂ) (i : ι) (h : i ∉ S) :
    ∀ n : ℕ, ((cycle m S)^[n] d i).re = (d i).re + (n : ℕ) := by
  intro n
  induction n with
  | zero => simp
  | succ p ih =>
      rw [Function.iterate_succ_apply', cycle_re_off _ i h, ih]
      push_cast; ring

/-- **On the weld set the register is bounded, not zeroed.** This replaces the retracted
`radial_pinned_on_S`: the level sees a bounded coordinate because the overflow has ascended, not
because the content was destroyed. -/
theorem radial_bounded_on_S (hm : 0 < m) (d : ι → ℂ) (i : ι) (h : i ∈ S) :
    ∀ n : ℕ, ((cycle m S)^[n + 1] d i).re < m := by
  intro n
  rw [Function.iterate_succ_apply']
  unfold cycle
  simp only [h, if_true]
  exact weld_bounded hm _

/-! ## §5 — two levels: the lower's overflow is the upper's ground -/

/-- A closure coordinate (`lo`) and the ground that receives what its weld carries (`hi`). -/
structure TwoLevel where
  /-- The lower level's closure coordinate. -/
  lo : ℂ
  /-- The upper level's accumulated ground. -/
  hi : ℝ

/-- **The two-level step at modulus `m`**: the lower level advances one closure and welds against `m`,
and what it carries lands on the upper level's ground. -/
noncomputable def levelStepAt (m : ℝ) (T : TwoLevel) : TwoLevel :=
  ⟨weldRadial m (advance T.lo), T.hi + (carried m (advance T.lo).re : ℝ)⟩

theorem advance_re (z : ℂ) : (advance z).re = z.re + 1 := by
  simp [advance, Complex.add_re, closureStep_re]

/-- **F — the two-level step conserves, at every modulus.** What the lower level lost, the upper level
gained, exactly: nothing leaves the pair. -/
theorem levelStepAt_conserves (m : ℝ) (T : TwoLevel) :
    (levelStepAt m T).lo.re + m * ((levelStepAt m T).hi - T.hi) = (advance T.lo).re := by
  simp only [levelStepAt, weldRadial_re]
  have := carry_conserves m (advance T.lo).re
  linarith

/-- **F — the lower level's winding is untouched by the two-level step**, at every modulus. -/
theorem levelStepAt_preserves_winding (m : ℝ) (T : TwoLevel) :
    (levelStepAt m T).lo.im = T.lo.im + pitch := by
  unfold levelStepAt advance
  simp [weldRadial_im, Complex.add_im, closureStep_im]

/-- **F — at modulus one, one closure carries one rung and the lower register rebases.** -/
theorem one_closure_one_carry (T : TwoLevel) (h0 : 0 ≤ T.lo.re) (h1 : T.lo.re < 1) :
    (levelStepAt 1 T).hi = T.hi + 1 ∧ (levelStepAt 1 T).lo.re = T.lo.re := by
  have hf : ⌊T.lo.re + 1⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  simp only [levelStepAt, weldRadial_re, residue, carried, advance_re, div_one, hf]
  constructor <;> push_cast <;> ring

/-- **F — at a modulus `m`, the closures before the `m`-th carry nothing.** From a ground lower level,
after `j < m` closures the lower register reads `j` and the upper level has not moved. -/
theorem closures_before_the_modulus (m : ℕ) (T : TwoLevel) (h : T.lo.re = 0) :
    ∀ j : ℕ, j < m →
      ((levelStepAt (m : ℝ))^[j] T).lo.re = j ∧ ((levelStepAt (m : ℝ))^[j] T).hi = T.hi := by
  intro j
  induction j with
  | zero => intro _; simp [h]
  | succ j ih =>
    intro hj
    obtain ⟨hl, hh⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hf : ⌊((j : ℝ) + 1) / m⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hmpos]; exact_mod_cast (by omega : j + 1 < m)
    simp only [levelStepAt, weldRadial_re, residue, carried, advance_re, hl, hh, hf]
    push_cast
    constructor <;> ring

/-- **F — and the `m`-th closure carries once and returns the lower level to its ground.** -/
theorem the_modulus_closures_carry_once (m : ℕ) (hm : 0 < m) (T : TwoLevel) (h : T.lo.re = 0) :
    ((levelStepAt (m : ℝ))^[m] T).hi = T.hi + 1 ∧ ((levelStepAt (m : ℝ))^[m] T).lo.re = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨hl, hh⟩ := closures_before_the_modulus (k + 1) T h k (by omega)
  rw [Function.iterate_succ_apply']
  have hmpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hf : ⌊((k : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)⌋ = 1 := by
    rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, div_self hmpos.ne']
    simp
  simp only [levelStepAt, weldRadial_re, residue, carried, advance_re, hl, hh, hf]
  push_cast
  constructor <;> ring

/-- **F — a total weld lifts the upper level at every closure**, at modulus one. This is the retraction
of `total_reset_accumulates_nothing`: under the carry, welding every element does not stop the
population accumulating, so the weld's partiality is not forced by the lift requirement. -/
theorem total_weld_lifts_at_every_closure (T : TwoLevel) (h0 : 0 ≤ T.lo.re) (h1 : T.lo.re < 1) :
    (levelStepAt 1 T).hi > T.hi := by
  rw [(one_closure_one_carry T h0 h1).1]; linarith

/-! ## §6 — capstone -/

/-- **The cycle's structure, with the weld as a carry.**
(i) The outward leg is not idempotent, so a population that only advances never closes.
(ii) The weld conserves — what the level shows plus what ascended is what was there — and leaves
the level's register bounded by the modulus, so from inside one level it presents as a reset.
(iii) The winding survives the weld for every element.
(iv) Depth accumulates off the weld set; on it the register is bounded rather than zeroed.
(v) Across two levels at modulus one, every closure carries one rung into the upper level. -/
theorem wave_cycle_closure :
    (outwardLeg ∘ outwardLeg ≠ outwardLeg) ∧
    (∀ (m : ℝ) (z : ℂ), (weldRadial m z).re + m * (carried m z.re : ℝ) = z.re) ∧
    (∀ (m : ℝ), 0 < m → ∀ z : ℂ, (weldRadial m z).re < m) ∧
    (∀ (d : ι → ℂ) (i : ι) (n : ℕ),
      ((cycle m S)^[n] d i).im = (d i).im + (n : ℝ) * pitch) ∧
    (∀ (d : ι → ℂ) (i : ι), i ∉ S → ∀ n : ℕ,
      ((cycle m S)^[n] d i).re = (d i).re + (n : ℕ)) ∧
    (∀ T : TwoLevel, 0 ≤ T.lo.re → T.lo.re < 1 → (levelStepAt 1 T).hi = T.hi + 1) :=
  ⟨forward_cannot_close, weld_conserves, fun m hm z => weld_bounded hm z,
   fun d i n => winding_survives_weld d i n,
   fun d i h n => radial_accumulates_off_S d i h n,
   fun T h0 h1 => (one_closure_one_carry T h0 h1).1⟩

/-! ## Axiom footprint -/

#print axioms forward_cannot_close
#print axioms weld_conserves
#print axioms weld_bounded
#print axioms winding_survives_weld
#print axioms radial_accumulates_off_S
#print axioms radial_bounded_on_S
#print axioms levelStepAt_conserves
#print axioms levelStepAt_preserves_winding
#print axioms one_closure_one_carry
#print axioms closures_before_the_modulus
#print axioms the_modulus_closures_carry_once
#print axioms total_weld_lifts_at_every_closure
#print axioms wave_cycle_closure

end RET.Neuro.WaveCycleClosure
