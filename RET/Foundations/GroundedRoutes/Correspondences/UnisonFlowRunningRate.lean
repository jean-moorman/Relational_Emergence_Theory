/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.UnisonFlowRunningRate:
  the running RATE of the unison coupling flow — a forced parameter-free number, base term = systole/φ

**Direction forced, magnitude OPEN (2026-06-16; honest scope, corrected).** `CouplingValueG1` shipped the
FROZEN fixed-point value `g(1) = ∏_k(1 − ρ_k^{−2}) ≈ 0.0934`; `UnisonScaleFlow` shipped the flow
`g(s) = ∏_k(1 − ρ_k^{−2s})` and its monotonicity. The measured EM coupling is `e² = 4πα ≈ 0.09170 < g(1)`.
This module computes the **running RATE** (the logarithmic derivative of the already-shipped flow) and what
it does — and does NOT — establish must be stated plainly, because a rate alone explains nothing
quantitative:

  `runRate r s = d/ds log(1 − r^{−2s}) = (2 log r · r^{−2s}) / (1 − r^{−2s})`   (`hasDerivAt_logFlow`).

- **What this module establishes: the DIRECTION (the sign), not yet the magnitude.** The rate is a genuine
  derivative (`hasDerivAt_flowFactor`) and strictly positive (`runRate_pos`): the flow runs UP, so
  `e² < g(1)` is reached BELOW the canonical scale. This fixes the *sign* of the running.
- **The magnitude IS forced — it is just not yet DERIVED here.** `e² = 4πα` is dimensionless, so it is a
  forced steady-state value with ZERO scale-address calibration (the one RET calibration — the
  iterated-doubling depth — is for *dimensionful* quantities; it does not enter `e²`). The whole 2% is
  forced. What is open is *computing* it: the observed gap is `∫₁^{s*} runRate ds`, and the displacement
  `s* − 1` is the flow's self-consistency fixed point — forced in STATUS (`ScaleBridgeNormalizationForced`)
  with its VALUE the standing self-consistency residual (`IRCTerminationSelfConsistency`, same object as the
  cosmological-constant value, OOM closure-candidate — a named open with a route, §RESIDUAL, not a wall).
  The observed `e²`/`α` is the **forced target** a correct derivation must reproduce; converging on it is
  verification. The discipline is NOT "don't match the data" (it is forced) but "don't fabricate a forcing
  / don't introduce a fudge" — so this module computes only the sign, not a manufactured magnitude.
- **The dominant rate is the OCTONION level, not the systole.** The total rate `d/ds log g |₁` is the
  forced sum over the four levels (`hasDerivAt_sumLogFlow`); numerically ≈ 2.37, and the LARGEST single
  contributor is the 𝕆/E8 (Lehmer, depth-3) level (≈0.85, ~36%), because `λ_L ≈ 1.18` is the Salem number
  closest to 1 (steepest log-running). The φ/ℝ level is SUBDOMINANT (≈0.59, ~25%). The running lives at
  the generation break, not the base.
- **A subdominant clean identity, NOT the result.** `phi_runRate_one`: `runRate φ 1 = 2 log φ / φ` (because
  `φ² − 1 = φ`). This is a tidy closed form for ONE of four terms — the subdominant one. It is NOT "the
  systole drives the running," and it is NOT the cosmological `rate = systole × activation` form
  (cosmology's `2 log φ` is the level-INDEPENDENT cascade quantum; here `2 log φ/φ` is the φ-LEVEL-SPECIFIC
  term). The gauge running has a different structure: a sum of Ruelle-zeta log-derivatives,
  octonion-dominated, with no clean systole×proximity form yet identified.

## REAL vs RESIDUAL — honest scope (NO VALUE FIT)

REAL (0-sorry): `hasDerivAt_flowFactor` (the flow factor's derivative); `hasDerivAt_logFlow` (the
log-derivative = `runRate`, a genuine derivative — `runRate` is not an arbitrary definition);
`runRate_pos` (rate > 0 ⟹ the flow runs up ⟹ measured value below canonical scale — fixes the DIRECTION
only); `phi_runRate_one` (`runRate φ 1 = 2 log φ / φ` — a clean closed form for the SUBDOMINANT φ-level
term, not the dominant rate); `totalRunRate_pos`; `hasDerivAt_sumLogFlow` (the coupling's log runs at
`totalRunRate`).

RESIDUAL (FORCED but NOT yet derived — this is the LOAD-BEARING half, and it is hard): the 2% MAGNITUDE is
forced (`e²` is dimensionless ⟹ no scale-address calibration) but not yet computed. It is the scale
DISPLACEMENT `Δs = s* − 1` to the EM measurement scale (`g(s*) = e²`), and `Δs` is NOT computed. It is the
flow's self-consistency fixed point — forced in STATUS (a unique fixed point,
`ScaleBridgeNormalizationForced`) but its VALUE the standing self-consistency residual
(`IRCTerminationSelfConsistency`, the same object as the cosmological-constant value — OOM
closure-candidate, NOT a wall). The cosmology-style activation derivation (`Ω_DE` ∝ proximity to the
terminal fixed point) has a gauge analog that is UNATTEMPTED, not absent: the flow's terminal is `g→1` at
`s→∞`, and `g(1)≈0.093 ≪ 1` sits far from it ⟹ a proximity-to-completion activation would be SMALL,
consistent with the small observed displacement. So `Δs` is a named open WITH a route, not "none known."
DIRECTION derived; MAGNITUDE forced-but-not-yet-derived

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace RET.Foundations.GroundedRoutes.Correspondences.UnisonFlowRunningRate

open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2
open RET.Convergence

/-! ## §1 — the flow factor's derivative (REAL) -/

/-- **REAL — the flow factor `1 − r^{−2s}` has derivative `2 log r · r^{−2s}` in `s`** (for `r > 0`).
The cascade running is a genuine derivative, not a defined slope. -/
theorem hasDerivAt_flowFactor {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HasDerivAt (flowFactor r) (2 * Real.log r * r ^ (-(2 * s))) s := by
  -- inner linear map  s ↦ -(2 log r) * s
  have h1 : HasDerivAt (fun s : ℝ => -(2 * Real.log r) * s) (-(2 * Real.log r)) s := by
    simpa using (hasDerivAt_id s).const_mul (-(2 * Real.log r))
  have h2 := h1.exp
  -- pointwise value: exp(-(2 log r) s) = r^{−2s}
  have hval : Real.exp (-(2 * Real.log r) * s) = r ^ (-(2 * s)) := by
    rw [Real.rpow_def_of_pos hr]; congr 1; ring
  -- the exp form equals the flow factor (as functions)
  have hfun : (fun s : ℝ => 1 - Real.exp (-(2 * Real.log r) * s)) = flowFactor r := by
    funext s
    simp only [flowFactor]
    rw [Real.rpow_def_of_pos hr]; congr 2; ring
  have h3 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(2 * Real.log r) * s))
      (-(Real.exp (-(2 * Real.log r) * s) * -(2 * Real.log r))) s := h2.const_sub 1
  rw [hfun] at h3
  convert h3 using 1
  rw [hval]; ring

/-! ## §2 — the running rate as the log-derivative (REAL) -/

/-- The per-level logarithmic running rate `runRate r s = (2 log r · r^{−2s})/(1 − r^{−2s})`. By
`hasDerivAt_logFlow` it is exactly `d/ds log(1 − r^{−2s})` — the rate at which that cascade level's
coupling factor runs. -/
noncomputable def runRate (r s : ℝ) : ℝ := (2 * Real.log r * r ^ (-(2 * s))) / flowFactor r s

/-- **REAL — `runRate` is the logarithmic derivative of the flow factor.** For `r > 1`, `s > 0` (so the
factor `1 − r^{−2s} ∈ (0,1)` is nonzero), `d/ds log(flowFactor r s) = runRate r s`. This grounds
`runRate` as a genuine derivative, not an arbitrary definition. -/
theorem hasDerivAt_logFlow {r : ℝ} (hr : 1 < r) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => Real.log (flowFactor r s)) (runRate r s) s := by
  have hr0 : 0 < r := lt_trans one_pos hr
  have hne : flowFactor r s ≠ 0 := ne_of_gt (flowFactor_mem hr hs).1
  have := (hasDerivAt_flowFactor hr0 s).log hne
  simpa [runRate] using this

/-- **REAL — the running rate is strictly positive** (for `r > 1`, `s > 0`). `log r > 0`, `r^{−2s} > 0`,
and the factor `1 − r^{−2s} > 0`, so `runRate r s > 0`: the flow runs UP. Consequence (the DIRECTION):
the measured `e² = 4πα ≈ 0.0917 < g(1) ≈ 0.0934` is reached at a scale BELOW the canonical `s = 1` — the
running carries the frozen value down to the measured one. -/
theorem runRate_pos {r : ℝ} (hr : 1 < r) {s : ℝ} (hs : 0 < s) : 0 < runRate r s := by
  have hr0 : 0 < r := lt_trans one_pos hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hpow : 0 < r ^ (-(2 * s)) := Real.rpow_pos_of_pos hr0 _
  have hff : 0 < flowFactor r s := (flowFactor_mem hr hs).1
  unfold runRate
  positivity

/-! ## §3 — the base (φ) running rate is the systole over φ (REAL gem) -/

/-- **REAL — `runRate φ 1 = 2 log φ / φ`** (a clean closed form for the φ/ℝ-level term). Because
`φ² − 1 = φ` (the golden relation), the φ-level logarithmic running rate at the canonical scale takes the
tidy form `2 log φ / φ`. HONEST SCOPE: this is ONE of four level-terms and the SUBDOMINANT one (≈0.59 of
the total ≈2.37; the 𝕆/E8 Lehmer level ≈0.85 dominates). It is NOT "the systole drives the running," and
it is NOT the cosmological `rate = systole × activation` form — there `2 log φ` is the level-INDEPENDENT
cascade quantum, here it is the φ-LEVEL-specific term. A pretty identity, not the result. -/
theorem phi_runRate_one :
    runRate GL2ZMobiusOrbits.phi 1
      = 2 * Real.log GL2ZMobiusOrbits.phi / GL2ZMobiusOrbits.phi := by
  have hφ : (0 : ℝ) < GL2ZMobiusOrbits.phi := lt_trans one_pos phi_gt_one
  have hsq : GL2ZMobiusOrbits.phi ^ 2 = GL2ZMobiusOrbits.phi + 1 := GL2ZMobiusOrbits.phi_sq
  have hff : flowFactor GL2ZMobiusOrbits.phi 1 = 1 / GL2ZMobiusOrbits.phi := by
    rw [flowFactor_one hφ, c0_factor_eq_inv_phi]
  have hpow : GL2ZMobiusOrbits.phi ^ (-(2 * (1 : ℝ))) = 1 - 1 / GL2ZMobiusOrbits.phi := by
    have hfd : flowFactor GL2ZMobiusOrbits.phi 1
        = 1 - GL2ZMobiusOrbits.phi ^ (-(2 * (1 : ℝ))) := rfl
    rw [hff] at hfd; linarith
  have e1 : (1 - 1 / GL2ZMobiusOrbits.phi) * GL2ZMobiusOrbits.phi = GL2ZMobiusOrbits.phi - 1 := by
    rw [sub_mul, one_mul, one_div, inv_mul_cancel₀ (ne_of_gt hφ)]
  unfold runRate
  rw [hff, hpow, div_div_eq_mul_div, div_one, mul_assoc, e1, eq_div_iff (ne_of_gt hφ)]
  linear_combination (2 * Real.log GL2ZMobiusOrbits.phi) * hsq

/-! ## §4 — the total coupling running rate (REAL) -/

/-- The total logarithmic running rate of the coupling `g(s) = ∏_k(1 − ρ_k^{−2s})`: the forced sum of
the four cascade-level rates (`φ`/ℝ, `ρ_η`/ℂ, `ρ_ν`/ℍ, `λ_L`/𝕆). -/
noncomputable def totalRunRate (s : ℝ) : ℝ :=
  runRate GL2ZMobiusOrbits.phi s + runRate rhoEta s + runRate rhoNu s + runRate lambdaL s

/-- **REAL — the total running rate is strictly positive at the canonical scale.** Sum of four positive
level-rates: the coupling `g(s)` runs strictly UP, so `e² < g(1)` sits below `s = 1`. -/
theorem totalRunRate_pos : 0 < totalRunRate 1 := by
  have h1 := runRate_pos phi_gt_one (s := 1) one_pos
  have h2 := runRate_pos rhoEta_gt_one (s := 1) one_pos
  have h3 := runRate_pos rhoNu_gt_one (s := 1) one_pos
  have h4 := runRate_pos lambdaL_gt_one (s := 1) one_pos
  unfold totalRunRate
  linarith

/-- **REAL (capstone) — the coupling's log runs at `totalRunRate`.** `d/ds [Σ_k log(1 − ρ_k^{−2s})] =
totalRunRate s` (for `s > 0`). On `s > 0` the summand equals `log g(s)` (`g(s) > 0`), so this is the
running rate of the physical coupling: a single forced structural number at each scale. -/
theorem hasDerivAt_sumLogFlow {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => Real.log (flowFactor GL2ZMobiusOrbits.phi s)
        + Real.log (flowFactor rhoEta s) + Real.log (flowFactor rhoNu s)
        + Real.log (flowFactor lambdaL s)) (totalRunRate s) s := by
  have d1 := hasDerivAt_logFlow phi_gt_one hs
  have d2 := hasDerivAt_logFlow rhoEta_gt_one hs
  have d3 := hasDerivAt_logFlow rhoNu_gt_one hs
  have d4 := hasDerivAt_logFlow lambdaL_gt_one hs
  have := ((d1.add d2).add d3).add d4
  simpa [totalRunRate] using this

/-! ## §NUM — numerical evaluation of the forced rate (value-grade, not floor)

The total running rate at the canonical scale is the forced expression
`totalRunRate 1 = Σ_k 2 log ρ_k / (ρ_k² − 1)` (each term `runRate ρ_k 1 = 2 log ρ_k/(ρ_k²−1)`, since
`r^{−2}/(1−r^{−2}) = 1/(r²−1)`). Evaluating the four FORCED radii (no free parameter):

  φ  term: `2 log φ / φ`            ≈ 0.5948   (= systole/φ, EXACT — `phi_runRate_one`)
  ρ_η term: `2 log ρ_η/(ρ_η²−1)`   ≈ 0.3739   (ρ_η ≈ 2.3695)
  ρ_ν term: `2 log ρ_ν/(ρ_ν²−1)`   ≈ 0.5529   (ρ_ν ≈ 1.7225)
  λ_L term: `2 log λ_L/(λ_L²−1)`   ≈ 0.8463   (λ_L ≈ 1.1765, the 𝕆/E8 Lehmer level — DOMINATES)
  ──────────────────────────────────────────
  totalRunRate 1                   ≈ 2.368

So the coupling's fractional running per unit canonical scale is ≈ 2.37 (the deepest, octonion/depth-3
level contributing most — the running lives at the generation break). The observed gap
`log(g(1)/e²) = log(0.0934/0.0917) ≈ 0.0185` then corresponds to a scale displacement
`Δs ≈ −0.0185/2.37 ≈ −0.0078` (`s* ≈ 0.992`): the EM coupling sits ~0.8% in scale below canonical. This
is a NUMERICAL EVALUATION of the forced rate, not a fit; the displacement `Δs` is the open
self-consistency fixed point (`ScaleBridgeNormalizationForced`, no `Ω_DE`-style form), NOT computed here.
The rate × an unknown displacement is NOT a prediction of the 2% — only its sign.

## §R-alpha — R-α verification

1. **REAL (0-sorry).** `hasDerivAt_flowFactor` (flow-factor derivative `2 log r · r^{−2s}`);
   `hasDerivAt_logFlow` (`runRate` = `d/ds log(flowFactor)`, a genuine derivative); `runRate_pos`
   (rate > 0 ⟹ DIRECTION only: `e² < g(1)` below canonical scale); `phi_runRate_one`
   (`runRate φ 1 = 2 log φ/φ`, the SUBDOMINANT φ-level term); `totalRunRate_pos`; `hasDerivAt_sumLogFlow`
   (the coupling's log runs at `totalRunRate`).

2. **What this establishes — the DIRECTION, not the magnitude.** The cascade flow's logarithmic
   derivative is a FORCED structural rate (≈2.37, octonion/Lehmer-DOMINATED); its positivity fixes the
   SIGN of the running (measured `e² < g(1)` is below the canonical scale). It does NOT establish the 2%
   magnitude — that is `∫₁^{s*} runRate ds`, and `s*` is open (point 3). The φ-level clean form
   `2 log φ/φ` is subdominant and is NOT the cosmological `systole × activation` form (different object).

3. **RESIDUAL (FORCED, not yet derived — the load-bearing half).** The 2% is forced (`e²` dimensionless ⟹
   no calibration); the open is computing it. The displacement `Δs = s* − 1` (`g(s*) = e²`) is the flow's
   self-consistency fixed point — `ScaleBridgeNormalizationForced` (status) / `IRCTerminationSelfConsistency`
   (value), the standing residual (same object as the cosmological-constant value, OOM closure-candidate).
   The cosmology-style activation derivation (proximity to the terminal fixed point) has a gauge analog that
   is UNATTEMPTED, not absent (a named open WITH a route). The observed `e²` is the forced TARGET (matching
   = verification)

4. **0-sorry / 0-new-axiom**: `HasDerivAt` calculus (`.exp`, `.const_sub`, `.log`, `.add`) + `nlinarith`
   + `positivity`; no `native_decide`; audit below.
-/

#print axioms hasDerivAt_flowFactor
#print axioms phi_runRate_one
#print axioms hasDerivAt_sumLogFlow

end RET.Foundations.GroundedRoutes.Correspondences.UnisonFlowRunningRate
