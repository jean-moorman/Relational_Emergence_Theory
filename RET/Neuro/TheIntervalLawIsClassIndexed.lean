/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheIntervalLawIsClassIndexed — the interval is a function of the RADIAL ADDRESS in
  quarter-systoles, not of the closure count; the per-closure advance is the orientation class's own
  (`0`, `1`, `2` quarters); and `IsolatedUnitSpikeTrain.isi` is this law at an address step of FOUR,
  which no class delivers

`IsolatedUnitSpikeTrain` states the interval law as `isi T₀ k := T₀ · φ^(2 · (k % base))` — a
function of the **closure count**. Four references rest on that one definition: the period, the
within-burst ratio, the burst sum, and the depth ladder. This module retypes the law and states
exactly how the two relate.

## Why a closure count cannot index the interval

The advance per closure is the orientation class's own — `0`, `1` or `2` quarter-systoles
(`TheOrientationDriverIsNotATransposition`, `orientChar_counts` 9/6/9, `mediator_is_the_half_flip`) —
because the systole is the minimal orientation-**closing** return: a closure that does not advance
the orientation does not advance toward closing one. So there is no function from closure counts to
radial addresses unless every closure carries the same class, and `advance_is_not_constant` exhibits
two classes with different advances.

Hence the interval is `isiAddr T₀ a := T₀ · (√φ)^a` on the **address**, with `√φ` the quarter-systole
factor (`sqrt_phi_sq`: its square is `φ`). Integral exponent, no half-powers.

## What each of the four references becomes

  > **period** — `isiAddrRes_periodic`: `12` in the address. Both refinements close at six steps
  >   (`both_closed_iff_six`) and a step is a half-systole = two quarters. In closures that is `6`
  >   for the reversing class and `12` for the mediator, and the preserving class has no period at
  >   all (`preserving_has_no_period` — its address never moves).
  > **ratio** — `ratio_per_class`: `1`, `√φ`, `φ` for preserving, mediator, reversing. Each is a
  >   shipped scale address: `sa 0`, `sa ¼`, `sa ½`.
  > **burst sum** — `reversing_burst` gives `4φ⁴` over the six even addresses and `aspect_burst`
  >   gives `4φ²` over `{0,4,8}`. Both exact, from `φ² = φ + 1`.
  > **the ladder** — `isiAddr` itself: the interval at address `a` is `T₀ · (√φ)^a`.

**And the form is not class-universal**: `the_burst_form_is_not_class_universal` — the reversing
burst and the twelve-address burst are different numbers, so no single burst reference covers both
classes. Every retyped reference therefore carries a class, which none of the four originally did.

## How this relates to `isi`, exactly

  > `isi_is_isiAddr_at_step_four` — `isi T₀ k = isiAddr T₀ (4 · (k % base))`.

So `isi` **is** this law, at an address advancing by **four** quarters per closure — one whole systole.
And `four_is_not_an_admissible_advance`: `4` is not `0`, `1` or `2`. `isi` is not wrong about itself;
it indexes at a step no orientation class delivers, which is why its four corollaries cannot be met
per closure by a unit of any class.

`ratios_are_calibration_free` survives unchanged at every resolution (`calibration_free`): `T₀`
cancels.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below.

This module supersedes by ADDITION. `IsolatedUnitSpikeTrain` is untouched and every theorem in it
remains true of its own `isi`; what is added is the address-indexed law, the class table, and the
identity relating them. Two modules import `isi`'s corollaries
(`IsolatedUnitSelfModulates`, and `TheIntervalIsSixfold`); neither is changed and neither needs to be.

NOT claimed: which class a given unit's composite falls in. That is measured, not derived — the class
table says what follows once it is known.

No domain term occurs in any statement.
-/

import RET.Neuro.TheIntervalIsSixfold
import RET.Neuro.TheOrientationDriverIsNotATransposition
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheIntervalLawIsClassIndexed

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection (phi_pos)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.TheIntervalIsSixfold
  (aspect_face_burst sixfold_burst factor_per_closure factor_per_orientation_period)

/-! ## §1 — the quarter-systole factor -/

/-- The **quarter-systole factor**: the mediator's own step. Using it as the base makes every
exponent an integer. -/
noncomputable def qf : ℝ := Real.sqrt phi

theorem qf_pos : 0 < qf := Real.sqrt_pos.mpr phi_pos

/-- **F — its square is `φ`.** So two quarters are a half-systole. -/
theorem sqrt_phi_sq : qf ^ 2 = phi := Real.sq_sqrt phi_pos.le

/-- **F — and its fourth power is `φ²`**: four quarters are one whole systole. -/
theorem qf_pow_four : qf ^ 4 = phi ^ 2 := by
  have h : qf ^ 4 = (qf ^ 2) ^ 2 := by ring
  rw [h, sqrt_phi_sq]

/-- **F — the three shipped scale addresses are the first three even powers.** -/
theorem qf_matches_the_scale_addresses :
    qf ^ 0 = 1 ∧ qf ^ 1 = Real.sqrt phi ∧ qf ^ 2 = phi ∧ qf ^ 4 = phi ^ 2 := by
  refine ⟨pow_zero _, pow_one _, sqrt_phi_sq, qf_pow_four⟩

/-! ## §2 — the class table: the per-closure advance -/

/-- The **advance in quarter-systoles** delivered by a closure whose composite has orientation
character `c`. Not a parameter: the systole is the minimal orientation-*closing* return, so a
preserving closure advances nothing, a reversing one the full half-turn, and a mediator one half of
it (`mediator_is_the_half_flip`). -/
def advance (c : ℤ) : ℕ := if 0 < c then 0 else if c = 0 then 1 else 2

theorem advance_preserving : advance 1 = 0 := by decide

theorem advance_mediator : advance 0 = 1 := by decide

theorem advance_reversing : advance (-1) = 2 := by decide

/-- **F — the advance takes exactly three values.** -/
theorem advance_admissible (c : ℤ) : advance c = 0 ∨ advance c = 1 ∨ advance c = 2 := by
  unfold advance
  split_ifs <;> simp

/-- **F — and it is NOT constant.** Two classes deliver different advances, so there is no function
from closure counts to radial addresses: a closure-count index presumes one. -/
theorem advance_is_not_constant : advance 1 ≠ advance (-1) := by decide

/-! ## §3 — the law, on the address -/

/-- The **interval at a radial address**, in quarter-systoles. -/
noncomputable def isiAddr (T₀ : ℝ) (a : ℕ) : ℝ := T₀ * qf ^ a

/-- The same, read at the level-visible residue: both refinements close at six steps and a step is
two quarters, so the modulus is `12`. -/
noncomputable def isiAddrRes (T₀ : ℝ) (a : ℕ) : ℝ := T₀ * qf ^ (a % 12)

/-- **F — the residue-indexed law is periodic with period `12`.** -/
theorem isiAddrRes_periodic (T₀ : ℝ) (a : ℕ) : isiAddrRes T₀ (a + 12) = isiAddrRes T₀ a := by
  unfold isiAddrRes
  have h : (a + 12) % 12 = a % 12 := by omega
  rw [h]

/-- **F — advancing the address by `d` multiplies the interval by `qf^d`.** -/
theorem isiAddr_step (T₀ : ℝ) (a d : ℕ) : isiAddr T₀ (a + d) = qf ^ d * isiAddr T₀ a := by
  unfold isiAddr
  rw [pow_add]
  ring

/-- **F — THE RATIO PER CLASS.** Preserving multiplies by `1`, mediator by `√φ`, reversing by `φ`:
the three shipped scale addresses, one per class. -/
theorem ratio_per_class (T₀ : ℝ) (a : ℕ) :
    isiAddr T₀ (a + advance 1) = 1 * isiAddr T₀ a ∧
    isiAddr T₀ (a + advance 0) = Real.sqrt phi * isiAddr T₀ a ∧
    isiAddr T₀ (a + advance (-1)) = phi * isiAddr T₀ a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [advance_preserving, isiAddr_step]; simp
  · rw [advance_mediator, isiAddr_step, pow_one]; rfl
  · rw [advance_reversing, isiAddr_step, sqrt_phi_sq]

/-- **F — the preserving class has no period, because its address never moves.** So the period
references have no referent for it — a class hypothesis is not optional. -/
theorem preserving_has_no_period (T₀ : ℝ) (a n : ℕ) :
    isiAddr T₀ (a + n * advance 1) = isiAddr T₀ a := by
  rw [advance_preserving]
  simp

/-! ## §4 — the burst sums, per resolution -/

/-- **F — THE REVERSING BURST: six closures, the six even addresses, summing to `4φ⁴`.** -/
theorem reversing_burst (T₀ : ℝ) :
    isiAddr T₀ 0 + isiAddr T₀ 2 + isiAddr T₀ 4 + isiAddr T₀ 6 + isiAddr T₀ 8 + isiAddr T₀ 10
      = 4 * phi ^ 4 * T₀ := by
  unfold isiAddr
  have h2 : qf ^ 2 = phi := sqrt_phi_sq
  have h4 : qf ^ 4 = phi ^ 2 := by rw [show qf ^ 4 = (qf ^ 2) ^ 2 from by ring, h2]
  have h6 : qf ^ 6 = phi ^ 3 := by
    rw [show qf ^ 6 = (qf ^ 2) ^ 3 from by ring, h2]
  have h8 : qf ^ 8 = phi ^ 4 := by
    rw [show qf ^ 8 = (qf ^ 2) ^ 4 from by ring, h2]
  have h10 : qf ^ 10 = phi ^ 5 := by
    rw [show qf ^ 10 = (qf ^ 2) ^ 5 from by ring, h2]
  rw [pow_zero, h2, h4, h6, h8, h10]
  linear_combination T₀ * sixfold_burst

/-- **F — THE ASPECT BURST: three addresses `{0,4,8}`, summing to `4φ²`.** This is
`IsolatedUnitSpikeTrain.burst_period`, at this law's addresses. -/
theorem aspect_burst (T₀ : ℝ) :
    isiAddr T₀ 0 + isiAddr T₀ 4 + isiAddr T₀ 8 = 4 * phi ^ 2 * T₀ := by
  unfold isiAddr
  have h2 : qf ^ 2 = phi := sqrt_phi_sq
  have h4 : qf ^ 4 = phi ^ 2 := by rw [show qf ^ 4 = (qf ^ 2) ^ 2 from by ring, h2]
  have h8 : qf ^ 8 = phi ^ 4 := by
    rw [show qf ^ 8 = (qf ^ 2) ^ 4 from by ring, h2]
  rw [pow_zero, h4, h8]
  linear_combination T₀ * aspect_face_burst

/-- **F — the two burst sums are different numbers**, so no single burst reference covers both
classes: the `4·(square)` form is not class-universal. -/
theorem the_burst_form_is_not_class_universal : 4 * phi ^ 4 ≠ 4 * phi ^ 2 := by
  intro h
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have hs := RET.Convergence.MutualForcingNoSelfMediation.phi_sq'
  have h4 : phi ^ 4 = (phi + 1) ^ 2 := by
    rw [show phi ^ 4 = (phi ^ 2) ^ 2 from by ring, hs]
  rw [h4, hs] at h
  nlinarith [h1]

/-! ## §5 — how this relates to `isi`, exactly -/

/-- **F — `isi` IS this law, at an address step of four.** `isi T₀ k = isiAddr T₀ (4·(k % base))`:
its index advances four quarter-systoles — one whole systole — per closure. -/
theorem isi_is_isiAddr_at_step_four (T₀ : ℝ) (k : ℕ) :
    RET.Neuro.IsolatedUnitSpikeTrain.isi T₀ k = isiAddr T₀ (4 * (k % base)) := by
  unfold isiAddr RET.Neuro.IsolatedUnitSpikeTrain.isi
    RET.Neuro.IsolatedUnitSpikeTrain.levelDepth
  have key : qf ^ (4 * (k % base)) = phi ^ (2 * (k % base)) := by
    rw [show 4 * (k % base) = 2 * (2 * (k % base)) from by ring, pow_mul, sqrt_phi_sq]
  rw [key]

/-- **F — and four is not an admissible advance.** No orientation class delivers a whole systole per
closure, so `isi`'s four corollaries cannot be met per closure by a unit of any class. This is the
supersession, stated as an exclusion rather than as a verdict on `isi`. -/
theorem four_is_not_an_admissible_advance (c : ℤ) : advance c ≠ 4 := by
  rcases advance_admissible c with h | h | h <;> rw [h] <;> decide

/-- **F — calibration-freeness survives at every resolution.** `T₀` cancels from every ratio, so
nothing here needs a unit. -/
theorem calibration_free (T₀ : ℝ) (hT : T₀ ≠ 0) (a d : ℕ) :
    isiAddr T₀ (a + d) / isiAddr T₀ a = qf ^ d := by
  unfold isiAddr
  have hq : qf ^ a ≠ 0 := pow_ne_zero _ (ne_of_gt qf_pos)
  rw [pow_add]
  field_simp

/-! ## §6 — false variants, refuted -/

/-- **F — a constant advance is refuted.** Two classes differ, so the closure count is not an index.
-/
theorem refutes_a_constant_advance : ¬ (∀ c d : ℤ, advance c = advance d) := by
  intro h
  exact advance_is_not_constant (h 1 (-1))

/-- **F — the mediator's advance is not the reversing one**, so `√φ` and `φ` are two rungs and not
one rounded. -/
theorem refutes_two_classes_one_ratio : Real.sqrt phi ≠ phi := by
  intro h
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have h2 : Real.sqrt phi ^ 2 = phi := sqrt_phi_sq
  rw [h] at h2
  nlinarith [h1]

/-- **F — and the period is not `3` in the address.** Twelve is the join; three quarters closes
neither refinement. -/
theorem refutes_period_three_in_the_address :
    ¬ (∀ (T₀ : ℝ) (a : ℕ), T₀ ≠ 0 → isiAddrRes T₀ (a + 3) = isiAddrRes T₀ a) := by
  intro h
  have h0 := h 1 0 one_ne_zero
  unfold isiAddrRes at h0
  have h3 : qf ^ 3 = 1 := by simpa using h0
  have h2 : qf ^ 2 = phi := sqrt_phi_sq
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have hq1 : 1 < qf := by nlinarith [qf_pos, h2, h1]
  have hmul : phi * qf = 1 := by
    calc phi * qf = qf ^ 2 * qf := by rw [h2]
      _ = qf ^ 3 := by ring
      _ = 1 := h3
  nlinarith [hmul, hq1, h1]

/-! ## §7 — capstone -/

/-- **F (capstone) — the interval law, class-indexed.**

(i) The quarter-systole factor `√φ` squares to `φ` and its fourth power is `φ²`, so the three shipped
scale addresses are its `0`th, `2`nd and `4`th powers.
(ii) The per-closure advance is the orientation class's own — `0`, `1` or `2` quarters — and it is
**not constant**, so a closure count cannot index the interval.
(iii) The law on the address is `T₀ · (√φ)^a`, periodic with period `12` in the residue, with
per-class ratios `1`, `√φ`, `φ`; the preserving class has no period at all.
(iv) The burst sums are `4φ⁴` over the six even addresses and `4φ²` over `{0,4,8}` — both exact, and
different, so the form is not class-universal and every reference carries a class.
(v) `isi T₀ k = isiAddr T₀ (4·(k % base))`: it is this law at a step of four quarters, and four is
not an admissible advance.
(vi) Calibration-freeness survives at every resolution. -/
theorem the_interval_law_is_class_indexed :
    qf ^ 2 = phi ∧ qf ^ 4 = phi ^ 2 ∧
    (advance 1 = 0 ∧ advance 0 = 1 ∧ advance (-1) = 2) ∧
    (∀ c : ℤ, advance c = 0 ∨ advance c = 1 ∨ advance c = 2) ∧
    advance 1 ≠ advance (-1) ∧
    (∀ (T₀ : ℝ) (a : ℕ), isiAddrRes T₀ (a + 12) = isiAddrRes T₀ a) ∧
    (∀ (T₀ : ℝ) (a : ℕ),
      isiAddr T₀ (a + advance 0) = Real.sqrt phi * isiAddr T₀ a ∧
      isiAddr T₀ (a + advance (-1)) = phi * isiAddr T₀ a) ∧
    (∀ T₀ : ℝ, isiAddr T₀ 0 + isiAddr T₀ 2 + isiAddr T₀ 4 + isiAddr T₀ 6 + isiAddr T₀ 8
      + isiAddr T₀ 10 = 4 * phi ^ 4 * T₀) ∧
    (∀ T₀ : ℝ, isiAddr T₀ 0 + isiAddr T₀ 4 + isiAddr T₀ 8 = 4 * phi ^ 2 * T₀) ∧
    (4 * phi ^ 4 ≠ 4 * phi ^ 2) ∧
    (∀ (T₀ : ℝ) (k : ℕ),
      RET.Neuro.IsolatedUnitSpikeTrain.isi T₀ k = isiAddr T₀ (4 * (k % base))) ∧
    (∀ c : ℤ, advance c ≠ 4) :=
  ⟨sqrt_phi_sq, qf_pow_four, ⟨advance_preserving, advance_mediator, advance_reversing⟩,
   advance_admissible, advance_is_not_constant, isiAddrRes_periodic,
   fun T₀ a => ⟨(ratio_per_class T₀ a).2.1, (ratio_per_class T₀ a).2.2⟩,
   reversing_burst, aspect_burst, the_burst_form_is_not_class_universal,
   isi_is_isiAddr_at_step_four, four_is_not_an_admissible_advance⟩

/-! ## Axiom footprint -/

#print axioms sqrt_phi_sq
#print axioms qf_pow_four
#print axioms qf_matches_the_scale_addresses
#print axioms advance_preserving
#print axioms advance_mediator
#print axioms advance_reversing
#print axioms advance_admissible
#print axioms advance_is_not_constant
#print axioms isiAddrRes_periodic
#print axioms isiAddr_step
#print axioms ratio_per_class
#print axioms preserving_has_no_period
#print axioms reversing_burst
#print axioms aspect_burst
#print axioms the_burst_form_is_not_class_universal
#print axioms isi_is_isiAddr_at_step_four
#print axioms four_is_not_an_admissible_advance
#print axioms calibration_free
#print axioms refutes_a_constant_advance
#print axioms refutes_two_classes_one_ratio
#print axioms refutes_period_three_in_the_address
#print axioms the_interval_law_is_class_indexed

end RET.Neuro.TheIntervalLawIsClassIndexed
