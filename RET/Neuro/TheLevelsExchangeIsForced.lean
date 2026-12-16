/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheLevelsExchangeIsForced — among all affine involutions of the radial axis, exactly one
  exchanges the endpoints of a span `[0, m]`, `m ≠ 0`; on the span `[0, base]` it is `radialSwap`, whose
  centre is `base/2` and whose closed fixed locus is the two presentation classes

`WeldSetIsTheFixedLocus` derives the weld set as the fixed locus of the closed exchange
`radialSwap D = base − D`. This module shows that, given the span, the exchange is not a choice among
affine involutions.

**The span.** At a modulus `m` the two-level step runs the register from its ground `0` back to `0` in
exactly `m` closures while the upper level advances by one
(`WaveCycleClosure.the_modulus_closures_carry_once`), and at `m = base` the residue lives in `[0, base)`
(`residue_nonneg`, `residue_lt`). The premise of §3–§4 is the span `[0, base]`: the exchange
condition `Exchanges` is `ExchangesAt base`.

**The affine involutions are classified.** An affine `D ↦ a·D + b` that is its own inverse satisfies
`a·b + b = 0` at `D = 0` and `a² = 1` from the difference at `D = 1`, so it is either the identity
(`a = 1, b = 0`) or a reflection (`a = −1`, any `b`)
(`affine_involution_classification`). That is the whole family — there is no third kind.

**And exactly one of them exchanges the endpoints.** At every modulus `m ≠ 0` the exchange condition
`a·0 + b = m` forces `b = m`, and the identity does not exchange; so the exchanging involution is
`D ↦ m − D` (`the_exchange_at_a_modulus_is_unique`). On the span `[0, base]`

  > `the_exchange_is_unique` — an affine involution exchanging the level's ground and its period is
  > `a = −1`, `b = base`, and that map is exactly `radialSwap`
  > (`radialSwap_is_the_forced_exchange`).

Not a choice among reflections: the two conditions — being an involution, and exchanging the level's own two endpoints — have a unique
common solution.

**Given the span, the weld set follows.** `WeldSetIsTheFixedLocus` derives the locus from the
exchange; this module derives the exchange from the span `[0, base]`. The centre is `base/2`
(`the_centre_is_half_the_period`) and the fixed locus the two presentation classes (`the_forced_locus`).

**The modulus.** The exchange, its centre and its locus are stated on the span `[0, base]`, where
`base` is the per-rung count of non-reinforcing cells; the uniqueness holds at every modulus. Among moduli that count closures, the modulus whose carry pattern on the
rungs is derived is one rung (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`), and on the
rung's span `[0, 1]` the ends' exchange carries one leg onto the other exactly at `½`
(`TheLegsForceTheDoubling.exchange_carries_iff_half`). No domain term occurs in any theorem.
-/

import RET.Neuro.WeldSetIsTheFixedLocus
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheLevelsExchangeIsForced

open RET.Neuro.WeldIsCarryNotErasure (base residue residue_nonneg residue_lt)
open RET.Neuro.WaveCycleClosure (TwoLevel levelStepAt the_modulus_closures_carry_once)
open RET.Neuro.WeldSetIsTheFixedLocus
  (base_real base_real_pos radialSwap GCCIdentified GroundPresentation AntipodalPresentation
   closed_fixed_iff_presentation presentations_split open_axis_sees_only_one)

/-! ## §1 — the level's span: from its ground to its period -/

/-- **F (re-exported) — at a modulus `m` the register runs from its ground back to its ground in `m`
closures**, while the upper level advances by exactly one. This is the span `[0, m]` the level
traverses. -/
theorem the_span_is_ground_to_period (m : ℕ) (hm : 0 < m) (T : TwoLevel) (h : T.lo.re = 0) :
    ((levelStepAt (m : ℝ))^[m] T).hi = T.hi + 1 ∧ ((levelStepAt (m : ℝ))^[m] T).lo.re = 0 :=
  the_modulus_closures_carry_once m hm T h

/-- **F (re-exported) — and the register lives in `[0, base)`.** Its ground is `0` and its period is
`base`; nothing else about the span is available. -/
theorem the_register_is_bounded_by_the_period (d : ℝ) :
    0 ≤ residue ((base : ℕ) : ℝ) d ∧ residue ((base : ℕ) : ℝ) d < ((base : ℕ) : ℝ) :=
  ⟨residue_nonneg base_real_pos, residue_lt base_real_pos⟩

/-! ## §2 — the affine involutions of the radial axis, classified -/

/-- An affine map `D ↦ a·D + b` that is its own inverse. -/
def AffineInvolution (a b : ℝ) : Prop := ∀ D : ℝ, a * (a * D + b) + b = D

/-- **F — a reflection is an involution**, for every centre. -/
theorem reflection_is_an_involution (c : ℝ) : AffineInvolution (-1) c := by
  intro D; ring

/-- **F — and so is the identity.** -/
theorem identity_is_an_involution : AffineInvolution 1 0 := by
  intro D; ring

/-- **F — THE CLASSIFICATION.** An affine involution is the identity or a reflection: evaluating at
`D = 0` gives `a·b + b = 0`, and the difference with `D = 1` gives `a² = 1`. There is no third
kind, so the family the level chooses from is exactly `{id} ∪ {reflections}`. -/
theorem affine_involution_classification {a b : ℝ} (h : AffineInvolution a b) :
    (a = 1 ∧ b = 0) ∨ a = -1 := by
  have h0 : a * b + b = 0 := by linear_combination h 0
  have hsq : a * a = 1 := by linear_combination h 1 - h 0
  rcases mul_self_eq_one_iff.mp hsq with ha | ha
  · left
    refine ⟨ha, ?_⟩
    rw [ha] at h0
    linarith
  · right; exact ha

/-! ## §3 — exactly one of them exchanges the level's endpoints -/

/-- An affine map **exchanges the endpoints of the span `[0, m]`** when it carries `0` to `m` and `m`
back to `0`. -/
def ExchangesAt (m a b : ℝ) : Prop := a * 0 + b = m ∧ a * m + b = 0

/-- **F — at every modulus `m ≠ 0` the exchanging affine involution is `D ↦ m − D`.** -/
theorem the_exchange_at_a_modulus_is_unique {m a b : ℝ} (hm : m ≠ 0)
    (hinv : AffineInvolution a b) (hex : ExchangesAt m a b) : a = -1 ∧ b = m := by
  obtain ⟨h1, h2⟩ := hex
  have hb : b = m := by linarith
  rcases affine_involution_classification hinv with ⟨ha, hb0⟩ | ha
  · exact absurd (hb.symm.trans hb0) hm
  · exact ⟨ha, hb⟩

/-- The exchange condition on the span `[0, base]`. -/
def Exchanges (a b : ℝ) : Prop := ExchangesAt ((base : ℕ) : ℝ) a b

/-- **F — the identity does not exchange.** It would need the ground and the period to coincide. -/
theorem identity_does_not_exchange : ¬ Exchanges 1 0 := by
  rintro ⟨h1, -⟩
  rw [base_real] at h1
  norm_num at h1

/-- **F — on the span `[0, base]` the exchange is unique.** An affine involution exchanging `0` and
`base` has `a = −1` and `b = base`. -/
theorem the_exchange_is_unique {a b : ℝ}
    (hinv : AffineInvolution a b) (hex : Exchanges a b) :
    a = -1 ∧ b = ((base : ℕ) : ℝ) := by
  rcases affine_involution_classification hinv with ⟨ha, hb⟩ | ha
  · exfalso
    obtain ⟨h1, -⟩ := hex
    rw [ha, hb, base_real] at h1
    norm_num at h1
  · refine ⟨ha, ?_⟩
    obtain ⟨h1, -⟩ := hex
    rw [ha] at h1
    linarith

/-- **F — and the pair forced on `[0, base]` IS the shipped exchange.** `radialSwap D = base − D` is exactly
`(−1)·D + base`, so the map `WeldSetIsTheFixedLocus` built is the one the two conditions force. -/
theorem radialSwap_is_the_forced_exchange (D : ℝ) :
    radialSwap D = (-1) * D + ((base : ℕ) : ℝ) := by
  unfold radialSwap; ring

/-- **F — and it satisfies both conditions**, so the unique solution is realised and not vacuous. -/
theorem radialSwap_realizes_both :
    AffineInvolution (-1) ((base : ℕ) : ℝ) ∧ Exchanges (-1) ((base : ℕ) : ℝ) := by
  refine ⟨reflection_is_an_involution _, ?_, ?_⟩ <;> ring

/-! ## §4 — hence, given the span, the centre and the weld set -/

/-- **F (re-exported) — the centre is half the period.** The exchange's fixed point on the open
axis is `base/2`. -/
theorem the_centre_is_half_the_period (D : ℝ) :
    radialSwap D = D ↔ D = ((base : ℕ) : ℝ) / 2 :=
  open_axis_sees_only_one D

/-- **F (re-exported) — and the fixed locus is the two presentation classes.** With the exchange
fixed by the span, the closed fixed locus `WeldSetIsTheFixedLocus` reads off it is the two classes. -/
theorem the_forced_locus (D : ℝ) :
    GCCIdentified (radialSwap D) D ↔ GroundPresentation D ∨ AntipodalPresentation D :=
  (closed_fixed_iff_presentation D).trans (presentations_split D)

/-- **F (assembled) — given the span `[0, base]`.** The affine involutions are the identity and the
reflections; the identity does not exchange `0` and `base` and exactly one reflection does; that
reflection is `radialSwap`; its centre is `base/2`; and its closed fixed locus is the two presentation
classes. -/
theorem given_the_span_the_exchange_and_its_locus_follow :
    (∀ a b : ℝ, AffineInvolution a b → (a = 1 ∧ b = 0) ∨ a = -1) ∧
    (¬ Exchanges 1 0) ∧
    (∀ a b : ℝ, AffineInvolution a b → Exchanges a b → a = -1 ∧ b = ((base : ℕ) : ℝ)) ∧
    (∀ D : ℝ, radialSwap D = (-1) * D + ((base : ℕ) : ℝ)) ∧
    (∀ D : ℝ, radialSwap D = D ↔ D = ((base : ℕ) : ℝ) / 2) ∧
    (∀ D : ℝ, GCCIdentified (radialSwap D) D ↔
      GroundPresentation D ∨ AntipodalPresentation D) :=
  ⟨fun a b h => affine_involution_classification h,
   identity_does_not_exchange,
   fun a b hi he => the_exchange_is_unique hi he,
   radialSwap_is_the_forced_exchange,
   the_centre_is_half_the_period,
   the_forced_locus⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — given the span `[0, base]`, the exchange and its locus.**

(i) At a modulus `m` the two-level step runs the register from its ground `0` back to `0` in `m`
closures.
(ii) The affine involutions of the radial axis are exactly the identity and the reflections — a
classification, not a survey.
(iii) The identity does not exchange the endpoints, and exactly one reflection does: the exchange
condition forces `b = base` outright.
(iv) That unique solution is `radialSwap`, and it realises both conditions.
(v) Its closed fixed locus is the two presentation classes. -/
theorem the_levels_exchange_is_forced :
    (∀ (m : ℕ), 0 < m → ∀ T : TwoLevel, T.lo.re = 0 →
      ((levelStepAt (m : ℝ))^[m] T).lo.re = 0) ∧
    (∀ a b : ℝ, AffineInvolution a b → (a = 1 ∧ b = 0) ∨ a = -1) ∧
    (¬ Exchanges 1 0) ∧
    (∀ a b : ℝ, AffineInvolution a b → Exchanges a b → a = -1 ∧ b = ((base : ℕ) : ℝ)) ∧
    (AffineInvolution (-1) ((base : ℕ) : ℝ) ∧ Exchanges (-1) ((base : ℕ) : ℝ)) ∧
    (∀ D : ℝ, radialSwap D = (-1) * D + ((base : ℕ) : ℝ)) ∧
    (∀ D : ℝ, GCCIdentified (radialSwap D) D ↔
      GroundPresentation D ∨ AntipodalPresentation D) :=
  ⟨fun m hm T h => (the_modulus_closures_carry_once m hm T h).2,
   fun a b h => affine_involution_classification h,
   identity_does_not_exchange,
   fun a b hi he => the_exchange_is_unique hi he,
   radialSwap_realizes_both,
   radialSwap_is_the_forced_exchange,
   the_forced_locus⟩

/-! ## Axiom footprint -/

#print axioms the_span_is_ground_to_period
#print axioms the_register_is_bounded_by_the_period
#print axioms reflection_is_an_involution
#print axioms identity_is_an_involution
#print axioms affine_involution_classification
#print axioms identity_does_not_exchange
#print axioms the_exchange_is_unique
#print axioms radialSwap_is_the_forced_exchange
#print axioms radialSwap_realizes_both
#print axioms the_centre_is_half_the_period
#print axioms the_forced_locus
#print axioms the_exchange_at_a_modulus_is_unique
#print axioms given_the_span_the_exchange_and_its_locus_follow
#print axioms the_levels_exchange_is_forced

end RET.Neuro.TheLevelsExchangeIsForced
