/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Foundations.GroundedRoutes.Correspondences.WeakMixingRunningUnison

  the IMPORTED GUT-unification route to `sin²θ_W(M_Z)`, computed to show it is NOT RET's native
  route: meet-at-unison + SM β's gives `≈ 0.2076 ≠ 0.23129`. RET's native `sin²θ_W` is the η Hopf
  fiber/base (the symmetric `3/8`, `WeakMixingHopfGeometric`); the physical-scale value is the native
  per-level η/ν derivation (in progress), NOT the GUT trace-run-down computed here.

  **Framing note (per `drafts/2026-06-16_substrate-gap-framing-cleanup/CATALOG.md`).** An earlier
  version of this docstring read the `0.2076 ≠ data` result as a "non-SUSY shortfall RET inherits" and
  posed a "SUSY-vs-approximate-unison fork." That imports the GUT/SUSY paradigm as the *measure* — the
  anti-pattern. Corrected reading: this module computes what the *classical GUT-unification route*
  predicts, and the miss simply shows that route is the classical mask, not RET's native handle.

## The setup (1-loop running + meet-at-unison)

`3/8` (`WeakMixingSymmetricLimit`) is `sin²θ_W` AT the unison scale. The measured
`sin²θ_W(M_Z) = 0.23129` is `3/8` *run down* to `M_Z`. At 1 loop, `α_i⁻¹` runs linearly:
`α_i⁻¹(M_Z) = α_U⁻¹ + b_i · s` (`s = ln(M_U/M_Z)/2π`), with the **forced** β-coefficients
(`ChiralB0FromForcedReps`; magnitudes `|b| = (7, 19/6, 41/10)`, the U(1) opposite-signed to the
asymptotically-free SU(2)/SU(3) — here `b = (b₁,b₂,b₃) = (−41/10, 19/6, 7)`, "+ = asymptotically
free" convention).

**Meet-at-unison self-consistency** = demand all three `α_i⁻¹` coincide at one scale `M_U` (the
cascade-unison point). This ELIMINATES the displacement `s` and `α_U`, leaving a *parameter-free*
relation among the `M_Z` couplings:

  `α₁⁻¹(M_Z) − α₂⁻¹(M_Z) = κ · (α₂⁻¹(M_Z) − α₃⁻¹(M_Z))`,   `κ = (b₁−b₂)/(b₂−b₃)`.

With the EW relations (GUT-normalized) `α_em⁻¹ = α₂⁻¹ + (5/3)α₁⁻¹` and `sin²θ_W = α₂⁻¹/α_em⁻¹`,
this gives the standard 1-loop prediction:

  `sin²θ_W(M_Z) = 3/(8+5κ) + (5κ/(8+5κ)) · (α_em/α_s)`.

## What the GUT-import route computes

The SM β's give `κ = 218/115`, hence `3/(8+5κ) = 23/134`, `5κ/(8+5κ) = 109/201`, and with the
measured `α_em(M_Z)/α_s(M_Z) ≈ 0.0662` (`α_em⁻¹≈127.9`, `α_s≈0.118`):

  GUT-unification route:  `sin²θ_W(M_Z) ≈ 0.2076`   vs measured  `0.23129`.

The route's output misses the datum. The arithmetic is exact (the theorems below); the *miss* is a
fact about the **classical GUT-unification route**, not about RET. (As a check that the formula is the
standard one: the MSSM `κ = 7/5` gives `≈ 0.2309` — i.e. the prediction is entirely controlled by `κ`,
the β-content of the chosen classical model.) Per the cleanup CATALOG, the correct conclusion is NOT
"RET has a ~10% shortfall" and NOT "RET needs SUSY" — both import the GUT/SUSY paradigm as the measure.
The conclusion is: **the GUT-trace-run-down is the classical mask; RET's native `sin²θ_W` is the η
Hopf fiber/base** (`WeakMixingHopfGeometric`, the symmetric `3/8` with no unification-scale input),
**and the physical-scale value is the native per-level η/ν derivation** (the depth-1→2 functorial
transfer + the closed depth-3 return as available native machinery — `TransferOperatorGradedTwist`,
the RH trace-scaling closure), which is ordinary derivation work, not a frontier.

## REAL vs READING

REAL (0-sorry): the unison elimination (`unison_eliminates`), the prediction formula
(`sin2W_prediction`), `κ = 218/115`, the coefficients `23/134, 109/201`, and the numerical brackets
(`∈ (0.207, 0.208)` for SM `κ`; `∈ (0.230, 0.232)` for MSSM `κ`). These are exact facts about the
*classical GUT-unification route*.

READING: that the GUT-unification route is anything other than a classical mask. The *formula* is
exact; the route is the *shadow* (Principle XVI/XXIV) — its output is recorded to identify it as the
mask, not to measure RET against it.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.dupNamespace false

namespace RET.Foundations.GroundedRoutes.Correspondences.WeakMixingRunningUnison

/-! ## §1 — The forced β-coefficients and the running ratio κ -/

/-- Forced 1-loop β-coefficient for `U(1)_Y` (GUT-normalized), "+ = asymptotically free" convention
(`ChiralB0FromForcedReps`: magnitude `41/10`, sign opposite to SU(2)/SU(3)). -/
def b1 : ℚ := -41/10
/-- Forced 1-loop β-coefficient for `SU(2)` (magnitude `19/6`). -/
def b2 : ℚ := 19/6
/-- Forced 1-loop β-coefficient for `SU(3)` (magnitude `7`). -/
def b3 : ℚ := 7

/-- The running ratio `κ = (b₁−b₂)/(b₂−b₃)` — the single combination of the forced β's that
controls the `sin²θ_W` prediction (sign-convention-independent). -/
def kappa : ℚ := (b1 - b2) / (b2 - b3)

/-- **REAL — `κ = 218/115`** from the forced SM β-coefficients. -/
theorem kappa_forced : kappa = 218 / 115 := by unfold kappa b1 b2 b3; norm_num

/-! ## §2 — Meet-at-unison eliminates the displacement -/

/-- **REAL — the unison elimination.** If the three GUT-normalized inverse couplings meet at one
scale (`α_i⁻¹(M_Z) + b_i·s = α_U⁻¹` for a common `α_U⁻¹, s`), then the displacement `s` and `α_U`
drop out, leaving the parameter-free relation `a₁ − a₂ = κ·(a₂ − a₃)` among the `M_Z` couplings
(`a_i = α_i⁻¹(M_Z)`). This is the "meet-at-unison self-consistency condition." -/
theorem unison_eliminates (a1 a2 a3 aU s : ℚ)
    (h1 : a1 + b1 * s = aU) (h2 : a2 + b2 * s = aU) (h3 : a3 + b3 * s = aU) :
    a1 - a2 = kappa * (a2 - a3) := by
  rw [kappa_forced]
  simp only [b1, b2, b3] at h1 h2 h3
  linear_combination h1 - (333 / 115) * h2 + (218 / 115) * h3

/-! ## §3 — The prediction formula -/

/-- **REAL — the 1-loop `sin²θ_W` prediction.** Given the eliminated unison relation
`a₁ − a₂ = κ(a₂ − a₃)` and the GUT-normalized EW relation `a_em = a₂ + (5/3)a₁`, the weak mixing
`sin²θ_W = a₂/a_em` satisfies
  `sin²θ_W = 3/(8+5κ) + (5κ/(8+5κ))·(a₃/a_em)`
where `a₃/a_em = α_em/α_s`. (Pure field algebra; `α_U` and the displacement are gone.) -/
theorem sin2W_prediction (a1 a2 a3 aem : ℚ) (hem0 : aem ≠ 0)
    (hunif : a1 - a2 = kappa * (a2 - a3)) (hem : aem = a2 + (5 / 3) * a1) :
    a2 / aem = 3 / (8 + 5 * kappa) + (5 * kappa / (8 + 5 * kappa)) * (a3 / aem) := by
  have hk : (8 : ℚ) + 5 * kappa ≠ 0 := by rw [kappa_forced]; norm_num
  -- (8 + 5κ)·a₂ = 3·a_em + 5κ·a₃
  have hkey : (8 + 5 * kappa) * a2 = 3 * aem + 5 * kappa * a3 := by
    have ha1 : a1 = a2 + kappa * (a2 - a3) := by linarith
    rw [hem, ha1]; ring
  have ha2 : a2 = (3 * aem + 5 * kappa * a3) / (8 + 5 * kappa) := by
    rw [eq_div_iff hk]; linear_combination hkey
  rw [ha2]; field_simp [hem0, hk]

/-! ## §4 — Evaluating with the forced κ and the data -/

/-- The prediction as a function of `r = α_em/α_s`. -/
def sin2W_predict (r : ℚ) : ℚ := 3 / (8 + 5 * kappa) + (5 * kappa / (8 + 5 * kappa)) * r

/-- **REAL — the forced coefficients: `3/(8+5κ) = 23/134`, `5κ/(8+5κ) = 109/201`.** -/
theorem sin2W_coeffs :
    3 / (8 + 5 * kappa) = (23 : ℚ) / 134 ∧ 5 * kappa / (8 + 5 * kappa) = (109 : ℚ) / 201 := by
  rw [kappa_forced]; constructor <;> norm_num

/-- **REAL — the prediction in lowest terms: `sin²θ_W = 23/134 + (109/201)·r`.** -/
theorem sin2W_predict_eq (r : ℚ) : sin2W_predict r = 23 / 134 + (109 / 201) * r := by
  unfold sin2W_predict
  obtain ⟨h1, h2⟩ := sin2W_coeffs
  rw [h1, h2]

/-- **REAL — the SM result: `sin²θ_W(M_Z) ∈ (0.207, 0.208)`.** With the measured
`α_em(M_Z)/α_s(M_Z) = r ∈ [0.066, 0.0665]` (`α_em⁻¹≈127.9`, `α_s≈0.118`), the forced-SM exact-unison
prediction is `≈ 0.2076` — squarely BELOW the measured `0.23129` (the non-SUSY GUT shortfall). -/
theorem sin2W_SM_bracket {r : ℚ} (hlo : (33 : ℚ) / 500 ≤ r) (hhi : r ≤ 133 / 2000) :
    (207 : ℚ) / 1000 < sin2W_predict r ∧ sin2W_predict r < 208 / 1000 := by
  rw [sin2W_predict_eq]; constructor <;> linarith

/-- **REAL — the SM prediction misses the data.** For the measured `r`, the forced-SM exact-unison
`sin²θ_W < 0.208 < 0.23129 = ` measured: a ~10% undershoot, the non-SUSY GUT shortfall (READING:
that this IS the measured value). -/
theorem sin2W_SM_misses_data {r : ℚ} (hlo : (33 : ℚ) / 500 ≤ r) (hhi : r ≤ 133 / 2000) :
    sin2W_predict r < 23129 / 100000 := by
  have := (sin2W_SM_bracket hlo hhi).2
  linarith

/-! ## §5 — Validation: the SAME formula with MSSM κ hits the data -/

/-- The MSSM running ratio `κ = (33/5 − 1)/(1 − (−3)) = 7/5` (a cross-check input, NOT RET content). -/
def kappaMSSM : ℚ := 7 / 5

/-- The prediction with an arbitrary `κ` (to feed the MSSM value). -/
def sin2W_predict_kappa (k r : ℚ) : ℚ := 3 / (8 + 5 * k) + (5 * k / (8 + 5 * k)) * r

/-- **REAL — formula validation.** The SAME prediction with the MSSM `κ = 7/5` gives
`sin²θ_W ∈ (0.230, 0.232)` for the measured `r` — i.e. `≈ 0.2309`, hitting the measured `0.23129`.
This confirms the formula is correct and localizes the SM miss entirely to `κ`: SM `218/115 → 0.2076`
vs MSSM `7/5 → 0.2309`. (MSSM content is NOT RET-forced — this is a cross-check, the fork in §0.) -/
theorem sin2W_MSSM_hits {r : ℚ} (hlo : (33 : ℚ) / 500 ≤ r) (hhi : r ≤ 133 / 2000) :
    (230 : ℚ) / 1000 < sin2W_predict_kappa kappaMSSM r ∧
      sin2W_predict_kappa kappaMSSM r < 232 / 1000 := by
  have he : sin2W_predict_kappa kappaMSSM r = 1 / 5 + (7 / 15) * r := by
    unfold sin2W_predict_kappa kappaMSSM; norm_num
  rw [he]; constructor <;> linarith

/-! ## §6 — Assembled -/

/-- **REAL (assembled).** Forced SM β's ⟹ `κ = 218/115`; meet-at-unison + the EW relations ⟹ the
1-loop prediction `sin²θ_W = 23/134 + (109/201)·(α_em/α_s)`; with the measured input this is
`∈ (0.207, 0.208) ≈ 0.2076`, BELOW the measured `0.23129` (the non-SUSY GUT shortfall); and the same
formula with MSSM `κ = 7/5` gives `≈ 0.2309` (data-consistent — the fork). -/
theorem weak_mixing_running (r : ℚ) (hlo : (33 : ℚ) / 500 ≤ r) (hhi : r ≤ 133 / 2000) :
    kappa = 218 / 115 ∧
    sin2W_predict r = 23 / 134 + (109 / 201) * r ∧
    (sin2W_predict r < 208 / 1000 ∧ sin2W_predict r < 23129 / 100000) ∧
    (230 / 1000 < sin2W_predict_kappa kappaMSSM r) :=
  ⟨kappa_forced, sin2W_predict_eq r,
   ⟨(sin2W_SM_bracket hlo hhi).2, sin2W_SM_misses_data hlo hhi⟩,
   (sin2W_MSSM_hits hlo hhi).1⟩

/-! ## R-α verification

1. **§1–§6 REAL (0-sorry).** The unison elimination, the prediction formula, the forced `κ=218/115`,
   the coefficients `23/134, 109/201`, and the numerical brackets are all proven. No free parameter
   in the formula; the inputs are the forced β's + the measured `α_em/α_s`.

2. **What it computes.** The classical GUT-unification route gives `sin²θ_W(M_Z) ≈ 0.2076 ≠ 0.23129`;
   the prediction is controlled entirely by `κ` (SM `218/115 → 0.2076`; MSSM `7/5 → 0.2309`). The
   arithmetic is exact; the miss is a fact about the *classical route*, not RET.

3. **The reframe (per the cleanup CATALOG).** Reading the miss as "RET's ~10% shortfall" or "RET needs
   SUSY" imports the GUT/SUSY paradigm as the measure — the anti-pattern. Correct reading: the
   GUT-trace-run-down is the classical mask. RET's native `sin²θ_W` is the η Hopf fiber/base
   (`WeakMixingHopfGeometric`, symmetric `3/8`, no unification-scale input); the physical-scale value
   is the native per-level η/ν derivation, with the depth-1→2 functorial transfer + the closed depth-3
   return as available native machinery — ordinary derivation work, not a wall, not a frontier.

4. **Scope.** 0-sorry; 0-new-axiom (audit below).
-/

#print axioms sin2W_prediction
#print axioms weak_mixing_running

end RET.Foundations.GroundedRoutes.Correspondences.WeakMixingRunningUnison
