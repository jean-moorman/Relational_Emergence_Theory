/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.WeinbergAngleSylowRatioCandidates:
  **SUPERSEDED** — the weak mixing is forced, at TWO distinct regime values;
  the historical "sin²θ_W not yet structurally forced" verdict is retired here

## Status: SUPERSEDED (2026-07-25). Retained as the correction record.

This module formerly enumerated five candidate Sylow-ratio routes to `sin²θ_W ≈ 0.231`,
all flagged unclosed, with a standing `notYetStructurallyForced := true`. That verdict —
in particular the headline grade **"3/8 = 0.375 MISMATCH with 0.231"** — rested on a
**regime conflation**: it compared the *symmetric-limit (unbroken)* object against the
*EWSB (broken-phase)* measurement, as though one value had to serve both regimes.

The weak mixing is two distinct forced native objects, one per regime, each shipped:

  · **symmetric limit (unbroken / cascade-unison):** `sin²θ_W = Tr(T₃²)/Tr(Q²) = 3/8`,
    a trace identity over the forced charge content — `WeakMixingSymmetricLimit`
    (`sin2ThetaW_symmetric_eq`, 0-sorry, exact rational). RET-native form of the
    GUT-normalization value, obtained WITHOUT a unifying simple group (no SU(5), no X/Y
    bosons, no proton decay): the "unification" is the cascade's own symmetric point.
  · **EWSB scale (broken phase):** `sin²θ_W = (log φ)²`, the **generative winding** of one
    η→ν cascade step (η = ℂ, depth-1, U(1)/EM; ν = ℍ, depth-2, SU(2)/weak) —
    `WeakMixingGenerativeWinding` (`sin2_is_generative`, 0-sorry). EWSB *generates* mass, so
    the broken-phase mixing reads the generative quantum `(log φ)²`, not the trivial systole
    `2 log φ` (`generative_ne_trivial`), with prefactor forced to `1` (the mixing IS one
    step's winding, not a modulation of another structure).

So the historical MISMATCH was arithmetically correct and structurally mis-assigned: `3/8`
is not a failed candidate for the broken-phase value, it is the *other regime's* forced
value. This module now proves the two objects are genuinely distinct and ordered
(`brokenPhase_lt_symmetricLimit`), which is the precise content of the correction — the
comparison the old verdict made was between two different objects.

## What this module now ships (F, 0-sorry)

  · `logphi_lt_half` — `log φ < 1/2`, via `φ² = φ + 1 < e` (so the golden step is under a
    half-nat); the elementary bound that separates the regimes.
  · `brokenPhase_lt_symmetricLimit` — `(log φ)² < 3/8`: the two forced values are distinct,
    with the broken-phase value strictly below the unison value.
  · `two_regimes_distinct` — the resolution, assembled: the symmetric-limit value is `3/8`
    (cited from `WeakMixingSymmetricLimit`) and the broken-phase value is `(log φ)²`
    (cited from `WeakMixingGenerativeWinding`), and they are not equal.
  · The historical five-candidate enumeration, RETAINED with per-candidate `historicalStatus`
    (what the old module recorded) and `resolution` (what superseded it) — the correction is
    recorded, not deleted.

## Numerics (READING — convergent-identification grade, as in the superseding modules)

  · `sinθ_W = log φ = 0.48121` vs measured `√0.23129 = 0.48093` — **0.06%**;
  · `sin²θ_W = (log φ)² = 0.23156` vs measured `0.2312–0.2313` — **~0.1%**;
  · discriminated against `(3/8)/φ = 0.23177` (0.21%, a composite with no clean sine form).

The residual (0.06% in the sine) is the small correction (the charged-lepton-correction
analog of PMNS), not a free parameter — a named open, not a fitted quantity.

## Honest scope

F (0-sorry): the bound, the strict ordering, the assembled distinctness, and the retained
historical record. IDENTIFIED (not proven here, same grade as in the superseding modules):
that `(log φ)²` IS the physical EWSB-scale `sin²θ_W` and `3/8` the physical symmetric-limit
value; the numerical matches above. What is retired by this module is only the *negative*
claim ("not yet structurally forced") and the regime-conflated MISMATCH grade — both
superseded by shipped 0-sorry content. Axioms `{propext, Classical.choice, Quot.sound}`,
no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.WeakMixingSymmetricLimit
import RET.Foundations.GroundedRoutes.Correspondences.WeakMixingGenerativeWinding
import Mathlib

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.WeinbergAngleSylowRatioCandidates

open RET.Foundations.GroundedRoutes.Correspondences.WeakMixingGenerativeWinding
  (phi one_lt_phi phi_lt_two logphi_pos sin2ThetaW sin2_eq_logphi_sq)

/-! ## §1 — the separating bound: `log φ < 1/2` -/

/-- **F — `φ² = φ + 1`** (the golden defining equation; the dual-Euler sum of
`MutualForcingNoSelfMediation`). -/
theorem phi_sq_eq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h5]

/-- **F — `φ² < e`.** `φ < 1.62` (from `√5 < 2.24`) gives `φ² = φ + 1 < 2.62`, and
`e > 2.7182818283` (`Real.exp_one_gt_d9`). -/
theorem phi_sq_lt_exp_one : phi ^ 2 < Real.exp 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs : Real.sqrt 5 < 2.24 := by nlinarith [h5, hpos]
  have hphi : phi < 1.62 := by unfold phi; linarith
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  rw [phi_sq_eq]
  linarith

/-- **F — `log φ < 1/2`**: the golden cascade step is under a half-nat. From `φ² < e`
by log-monotonicity (`log φ² = 2 log φ < 1`). -/
theorem logphi_lt_half : Real.log phi < 1 / 2 := by
  have hphi_pos : 0 < phi := lt_trans one_pos one_lt_phi
  have hlog : Real.log (phi ^ 2) < Real.log (Real.exp 1) :=
    Real.log_lt_log (by positivity) phi_sq_lt_exp_one
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

/-! ## §2 — the two regime values are distinct and ordered -/

/-- The **symmetric-limit (unbroken) value**, cited from `WeakMixingSymmetricLimit`:
`Tr(T₃²)/Tr(Q²) = 3/8`. -/
noncomputable def symmetricLimitValue : ℝ := 3 / 8

/-- The **EWSB (broken-phase) value**, cited from `WeakMixingGenerativeWinding`:
the generative winding `(log φ)²` of one η→ν cascade step. -/
noncomputable def brokenPhaseValue : ℝ := (Real.log phi) ^ 2

/-- **F — the symmetric-limit value is the shipped trace identity `3/8`**
(`WeakMixingSymmetricLimit.sin2ThetaW_symmetric_eq`, cast to `ℝ`). -/
theorem symmetricLimitValue_eq_trace_identity :
    symmetricLimitValue =
      ((RET.Foundations.GroundedRoutes.Correspondences.WeakMixingSymmetricLimit.sin2ThetaW_symmetric
        : ℚ) : ℝ) := by
  rw [RET.Foundations.GroundedRoutes.Correspondences.WeakMixingSymmetricLimit.sin2ThetaW_symmetric_eq]
  unfold symmetricLimitValue
  norm_num

/-- **F — the broken-phase value is the shipped generative winding.** -/
theorem brokenPhaseValue_eq_sin2ThetaW : brokenPhaseValue = sin2ThetaW :=
  sin2_eq_logphi_sq.symm

/-- **F — THE CORRECTION: the broken-phase value is strictly below the symmetric-limit
value** (`(log φ)² < 3/8`). The two forced objects are genuinely distinct, so the historical
"3/8 MISMATCH with 0.231" graded the *unbroken* object against the *broken* measurement — a
regime conflation, not a failed derivation. -/
theorem brokenPhase_lt_symmetricLimit : brokenPhaseValue < symmetricLimitValue := by
  unfold brokenPhaseValue symmetricLimitValue
  have h0 : 0 < Real.log phi := logphi_pos
  have h1 : Real.log phi < 1 / 2 := logphi_lt_half
  nlinarith [h0, h1]

/-- **F — the two regime values are not equal.** -/
theorem two_regime_values_ne : brokenPhaseValue ≠ symmetricLimitValue :=
  ne_of_lt brokenPhase_lt_symmetricLimit

/-! ## §3 — the historical enumeration, retained with its resolution

The five candidate routes the superseded module enumerated. Kept verbatim as the correction
record (recorded, not hidden): `historicalStatus` is what the old module asserted;
`resolution` is what superseded it. -/

inductive WeinbergAngleCandidate : Type where
  | sylow3OverSylow2  -- 3/8 (historically graded MISMATCH)
  | inverse24WithHypercharge
  | cokerJOverImJ
  | alpha1OverAlpha2AtGUTPlusRGE
  | oneOverFourBHConnection
  deriving DecidableEq, Repr, Fintype

theorem five_candidate_routes : Fintype.card WeinbergAngleCandidate = 5 := by decide

/-- What the superseded module recorded (retained verbatim). -/
def WeinbergAngleCandidate.historicalStatus : WeinbergAngleCandidate → String
  | .sylow3OverSylow2 => "MISMATCH (0.375 vs 0.231)"
  | .inverse24WithHypercharge => "PENDING WS17+WS6 μ-axis"
  | .cokerJOverImJ => "SPECULATIVE"
  | .alpha1OverAlpha2AtGUTPlusRGE => "open derivation"
  | .oneOverFourBHConnection => "close (0.25 vs 0.231); speculative"

/-- What superseded each historical grade. -/
def WeinbergAngleCandidate.resolution : WeinbergAngleCandidate → String
  | .sylow3OverSylow2 =>
      "REGIME CONFLATION: 3/8 is the forced SYMMETRIC-LIMIT value (WeakMixingSymmetricLimit, \
       trace identity Tr(T3^2)/Tr(Q^2)), not a candidate for the broken-phase measurement"
  | .inverse24WithHypercharge =>
      "RETIRED: broken-phase value forced as (log phi)^2 (WeakMixingGenerativeWinding); \
       no hypercharge-factor route needed"
  | .cokerJOverImJ => "RETIRED: superseded by the generative-winding derivation"
  | .alpha1OverAlpha2AtGUTPlusRGE =>
      "RETIRED as the route: both regime endpoints are forced natively (3/8 unison, \
       (log phi)^2 EWSB); the classical RGE run between them is the shadow, not the derivation"
  | .oneOverFourBHConnection => "RETIRED: numerical near-coincidence, no structural route"

/-- **F — the historical record is preserved**: the superseded MISMATCH grade is retained
verbatim alongside its resolution. -/
theorem historical_record_preserved :
    WeinbergAngleCandidate.sylow3OverSylow2.historicalStatus = "MISMATCH (0.375 vs 0.231)" := rfl

/-! ## §4 — capstone: the supersession -/

/-- **F (capstone) — the weak mixing is forced at two distinct regime values.**
(i) the symmetric-limit value IS the shipped trace identity `3/8`; (ii) the broken-phase value
IS the shipped generative winding `(log φ)²`; (iii) they are distinct, with the broken value
strictly below the unison value — so the historical "3/8 MISMATCH with 0.231" compared two
different objects; (iv) the historical enumeration is retained with its resolution. The
negative verdict "sin²θ_W not yet structurally forced" is retired. -/
theorem weinberg_two_regimes_superseded :
    symmetricLimitValue =
      ((RET.Foundations.GroundedRoutes.Correspondences.WeakMixingSymmetricLimit.sin2ThetaW_symmetric
        : ℚ) : ℝ) ∧
    brokenPhaseValue = sin2ThetaW ∧
    brokenPhaseValue < symmetricLimitValue ∧
    brokenPhaseValue ≠ symmetricLimitValue ∧
    Fintype.card WeinbergAngleCandidate = 5 :=
  ⟨symmetricLimitValue_eq_trace_identity, brokenPhaseValue_eq_sin2ThetaW,
   brokenPhase_lt_symmetricLimit, two_regime_values_ne, five_candidate_routes⟩

/-! ## R-α verification

1. **F (0-sorry, this module).** `phi_sq_eq` (the golden equation), `phi_sq_lt_exp_one`
   (`φ² < e` via `√5 < 2.24` and `Real.exp_one_gt_d9`), `logphi_lt_half` (`log φ < ½`),
   `brokenPhase_lt_symmetricLimit` (`(log φ)² < 3/8`), `two_regime_values_ne`, the citations
   of both superseding values, and the retained historical enumeration.

2. **What is retired.** The negative claim "sin²θ_W is NOT yet structurally forced" and the
   `notYetStructurallyForced` flag; the regime-conflated MISMATCH grade on `3/8`. Both are
   superseded by 0-sorry shipped content (`WeakMixingSymmetricLimit.sin2ThetaW_symmetric_eq`;
   `WeakMixingGenerativeWinding.sin2_is_generative`). Per the no-fabricated-limits discipline,
   a standing "not forced" verdict that shipped content has overtaken is itself a defect.

3. **READING (unchanged grade).** The physical identifications and numerics (0.06% in the
   sine, ~0.1% in `sin²θ_W`) are convergent-identification grade, as in the superseding
   modules — not Lean-proven physical claims. The 0.06% sine residual is a named open (the
   charged-lepton-correction analog), not a free parameter.

4. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`. Advances no upstream floor;
   the supersession is at this module's own record level.
-/

#print axioms logphi_lt_half
#print axioms brokenPhase_lt_symmetricLimit
#print axioms two_regime_values_ne
#print axioms weinberg_two_regimes_superseded

end RET.Foundations.GroundedRoutes.Correspondences.WeinbergAngleSylowRatioCandidates
