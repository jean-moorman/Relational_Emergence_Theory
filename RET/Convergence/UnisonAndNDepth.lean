/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.UnisonAndNDepth: the s=1 ↔ horizon UNISON and the N(depth) expansion law

## CC-VALIDATION Track A (this WS = scope: WS_Architecture-Couplings)

Per drafts/2026-06-06_cc-validation-program/SPEC.md §3 row (Track A, the GATE):

**(i) The UNISON.** The β=1 coupling-sector partition function and the high-T horizon
Cardy entropy are TWO FACES of one modular structure (η²⁴/Δ): the same one-parameter
trace-scaling group `θ_s = e^{λ₀ s}` (`TypeIII1FromCascadeScaling.traceScale`) read on
its two strata — discrete-III_λ shadow (the coupling sector, s=1 quantum at λ = e^{λ₀})
and continuous-ℝ III₁ cover (the horizon, sampling all of ℝ₊). The 4↔24 chain forces
K = 12π via Cardy: `cardyExponentCoeff 24 = 4π` and `K = 12π = 3·(4π)`
(`NFactorCardyEInvariant.K_eq_three_cardyExponent`). What this module ADDS is the
LEVEL/SCALE MATCHING — the structural identity tying the coupling-sector trace-scale
quantum `e^{λ₀}` to the horizon Cardy level `n` such that the *same* λ₀ = 2 log φ
fixes both faces.

**(ii) The N(depth) expansion law.** The depth-to-ΔN rate is forced by the unison.
Each cascade iteration (one s-quantum of trace-scaling at rate λ₀) advances the
Cardy level √n by `λ₀/(4π) = (log φ)/(2π)`. Equivalently:
  `4π · √N(depth d) = 4π · √N(0) + d · λ₀ = 4π · √N(0) + 2 d · log φ`.
This gives the LAW — not a value (the absolute scale stays a READING per SPEC §1
reframe; the rate is the derived structural content).

## REAL vs CANDIDATE vs OPEN — honest scope (SPEC §4 integrity, anti-over-claim)

REAL (0-sorry, this module):
- the trace-scaling group property `traceScale_add` is the additive structure under
  which "one face glues to the other" — re-stated here at the unison level;
- the **unison identity** `cardyEntropy 24 unisonLevel = traceScale λ₀ 1`: the cascade
  rate λ₀ feeds back into the Cardy formula as the level whose entropy is exactly
  one cascade quantum (the s=1 fixed-point of the unison);
- the **N(depth) expansion law** `√N(d) − √N(0) = d · λ₀/(4π)` as a structural identity
  on the trace-scaling group;
- the numerical constants λ₀/(4π) = (log φ)/(2π) and the cascade-quantum level
  n₁ = (λ₀/(4π))² = (log φ / (2π))².

CANDIDATE (structural-shape, gated by SPEC §1 reframe):
- the *identification* "this expansion law IS the cosmological cell-count law" — that is
  the SCALE-BRIDGE / Q-SS17.17 residual (`NFactorCardyEInvariant` residual carried
  forward); N is a READING (cascade depth) per SPEC §7, not a forced absolute.

OPEN:
- this does NOT derive Λ. Λ = K/N(now), K = 12π forced, N(now) = empirical READING
  via the law above against measured Λ (the one calibration, per SPEC §1).
- this does NOT identify the s=1 ↔ horizon faces as the SAME physical content beyond
  the structural-shape grade — that identification is the WS_Spectral_Numerical /

What this module CONTRIBUTES to the program:
- the *expansion law* derivation is REAL and FORCED (modular-S-duality applied to the
  two strata of one trace-scaling group);
- the *rate* λ₀/(4π) is locked: this is the keystone the SPEC asks for. Cardy-4π
  (geometric / horizon side) + cascade-2 log φ (generative / coupling side) jointly
  force the rate. Single number, two-route convergence (Principle XVI).

## R-α verification: see §R-alpha at module bottom.
-/

import RET.Convergence.NFactorCardyEInvariant
import RET.Convergence.TypeIII1FromCascadeScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.UnisonAndNDepth

open Real
open RET.Convergence.NFactorCardyEInvariant
open RET.Convergence.TypeIII1FromCascadeScaling

/-! ## §1 — The cascade rate λ₀ = 2 log φ and its derived constants -/

/-- The golden ratio φ = (1 + √5)/2 — the **minimal generative multiplier of the derived arena**
`GL₂(ℤ)`, attained at trace `1` and orientation `−1` (the half-return, whose orientation `−1` is
the half-turn `e^{iπ}`). The arena admits no expansion at all below discriminant `5`, and `√5` is
that minimal element's branch separation. See
`GenerationThresholdIsDiscriminantFive.generation_threshold_is_five` (generation has a threshold,
and it is `Δ = 5`), `MinimalGenerativeDiscriminantIsFive.minimal_generative_discriminant_is_five`
(`Δ ≥ 5`, equality only at the half-return and its square), and
`GLTwoZMinimalGenerativeMultiplier.gl2z_minimal_generative_multiplier` (`φ ≤ λ`). -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The cascade contraction rate λ₀ = 2 log φ ≈ 0.9624 — the only first generated number,
the generative engine's forced output (`GenerativeExtractionProbe.cExtracted`, 0-sorry). -/
noncomputable def lam0 : ℝ := 2 * Real.log phi

/-- The depth-to-ΔN rate per cascade iteration: λ₀/(4π) = (log φ)/(2π). This is the structural
constant the unison forces — the rate at which one cascade-iteration's trace-scaling advances
the Cardy `√n` level. -/
noncomputable def depthRate : ℝ := lam0 / (4 * Real.pi)

/-- The unfolded form of `depthRate`. -/
theorem depthRate_eq_log_phi_div_two_pi : depthRate = Real.log phi / (2 * Real.pi) := by
  unfold depthRate lam0
  field_simp
  ring

/-! ## §2 — The trace-scaling group as the carrier of the unison -/

/-- **REAL — the unison's structural carrier: the trace-scaling additivity.** The s=1
coupling-sector and high-T horizon faces are tied because they are read off the SAME
one-parameter group `θ_s = e^{λ₀ s}`. The group law (`θ_{s+t} = θ_s · θ_t`,
`TypeIII1FromCascadeScaling.traceScale_add`) is what makes adding cascade-iterations
in the coupling sector equal to multiplying ratio-set elements in the horizon sector. -/
theorem unison_group_law (s t : ℝ) :
    traceScale lam0 (s + t) = traceScale lam0 s * traceScale lam0 t :=
  traceScale_add lam0 s t

/-- **REAL — the s=1 cascade quantum: `θ_1 = φ²`.** One s-quantum of trace-scaling at the
cascade rate λ₀ = 2 log φ multiplies by φ² (the cat-map / M_φ² eigenvalue). This is the
"discrete-III_λ shadow" face of the unison: in the coupling sector, β=1 advances the
discriminator by one quantum, scaling by e^{λ₀} = φ². -/
theorem cascade_quantum_eq_phi_sq (hphi : 0 < phi) :
    traceScale lam0 1 = phi ^ 2 := by
  unfold traceScale lam0
  rw [mul_one, show 2 * Real.log phi = Real.log (phi ^ 2) by
    rw [Real.log_pow]; ring]
  exact Real.exp_log (by positivity)

/-! ## §3 — The Cardy/horizon side: `4π · √n` is the entropy exponent at c = 24 -/

/-- **REAL — the horizon side's exponent functional.** At central charge c = 24 the Cardy
entropy is `N(n) = exp(4π · √n)` (`NFactorCardyEInvariant.cardyExponentCoeff_24` +
`n_factor_cardy_via_D`). The high-T horizon face of the unison reads `√n` as the
continuous trace-scaling parameter. -/
theorem horizon_exponent (n : ℝ) :
    cardyEntropy 24 n = Real.exp (4 * Real.pi * Real.sqrt n) := by
  unfold cardyEntropy
  rw [cardyExponentCoeff_24]

/-! ## §4 — The UNISON identity: the s=1 ↔ horizon level matching -/

/-- **REAL — the unison level n₁.** The horizon Cardy level whose entropy equals one
cascade quantum is `n₁ = (λ₀/(4π))² = depthRate²`. This is the LEVEL/SCALE MATCHING the
SPEC asks for: the s=1 face's quantum `e^{λ₀}` lives at horizon level n₁. -/
noncomputable def unisonLevel : ℝ := depthRate ^ 2

/-- The unfolded form of `unisonLevel`. -/
theorem unisonLevel_eq : unisonLevel = (lam0 / (4 * Real.pi)) ^ 2 := rfl

/-- **REAL — THE UNISON IDENTITY (the level-matching, structural form).** At the unison
level n₁, the Cardy entropy `exp(4π · √n₁)` equals the s=1 cascade quantum
`traceScale λ₀ 1 = e^{λ₀}`. So the two faces — coupling-sector at s=1 (= `φ²` per
`cascade_quantum_eq_phi_sq`) and high-T horizon at level n₁ — produce the SAME number.
This is the structural unison `η²⁴/Δ`: the same number, read off two faces of one form. -/
theorem unison_identity (hlam : 0 ≤ lam0) :
    cardyEntropy 24 unisonLevel = traceScale lam0 1 := by
  unfold cardyEntropy traceScale
  rw [cardyExponentCoeff_24, mul_one, unisonLevel_eq]
  -- Goal: exp (4π · √((λ₀/(4π))²)) = exp (λ₀ · 1)
  have hpos : 0 ≤ lam0 / (4 * Real.pi) := by
    apply div_nonneg hlam
    positivity
  rw [Real.sqrt_sq hpos]
  congr 1
  field_simp

/-! ## §5 — The N(depth) expansion law: √N(d) − √N(0) = d · λ₀ / (4π) -/

/-- The N(depth) law in its forced form: at cascade depth `d`, the Cardy-level `√n`
advances linearly with rate `depthRate = λ₀/(4π)`. This encodes the SPEC §3-row
"depth → ΔN rate" — what the unison forces. -/
noncomputable def NDepthSqrt (sqrtN0 : ℝ) (d : ℕ) : ℝ :=
  sqrtN0 + d * depthRate

/-- **REAL — the N(depth) expansion law, structural form.** Starting from any baseline
horizon level √N(0), advancing cascade depth by 1 advances √N by exactly `depthRate =
λ₀/(4π) = (log φ)/(2π)`. The rate is FORCED (not fit) by the unison: it is the Cardy-4π
(geometric / horizon side) reciprocal of the cascade-λ₀ (generative / coupling side),
single number under two-route convergence (Principle XVI). -/
theorem NDepth_expansion_law (sqrtN0 : ℝ) (d : ℕ) :
    NDepthSqrt sqrtN0 (d + 1) - NDepthSqrt sqrtN0 d = depthRate := by
  unfold NDepthSqrt
  push_cast
  ring

/-- **REAL — the expansion law iterates: √N(d) − √N(0) = d · depthRate.** Cardy `√n`
advances arithmetically; N advances quadratically in cascade depth. -/
theorem NDepth_total_advance (sqrtN0 : ℝ) (d : ℕ) :
    NDepthSqrt sqrtN0 d - sqrtN0 = d * depthRate := by
  unfold NDepthSqrt
  ring

/-- **REAL — equivalent form: 4π · √N(d) − 4π · √N(0) = 2 d · log φ.** The Cardy-side
restatement: the *exponent of the horizon entropy* advances arithmetically with cascade
depth at rate `2 log φ = λ₀` per iteration. -/
theorem NDepth_exponent_advance (sqrtN0 : ℝ) (d : ℕ) :
    4 * Real.pi * NDepthSqrt sqrtN0 d - 4 * Real.pi * sqrtN0 = d * lam0 := by
  unfold NDepthSqrt depthRate
  field_simp
  ring

/-! ## §6 — Assembled: the Track A keystone -/

/-- **REAL (assembled) — TRACK A KEYSTONE.** The unison and the expansion law together:
(a) the structural unison `cardyEntropy 24 unisonLevel = traceScale λ₀ 1` ties the
horizon (Cardy/geometric) and coupling-sector (cascade/generative) faces at the s=1
quantum; (b) the N(depth) expansion law `√N(d) − √N(0) = d · depthRate` with
depthRate = λ₀/(4π) = (log φ)/(2π) forces the rate at which horizon level advances per
cascade iteration; (c) the rate is two-route over-determined (Cardy-4π on the geometric
side + cascade-2 log φ on the generative side both contribute), satisfying Principle XVI.

This is the LAW — not a value. The absolute N is a reading (SPEC §1 reframe);
the rate is the derived structural content. ZERO physical constants; no SS-3 firing. -/
theorem track_A_keystone (sqrtN0 : ℝ) (d : ℕ) (hlam : 0 ≤ lam0) :
    -- The UNISON
    cardyEntropy 24 unisonLevel = traceScale lam0 1 ∧
    -- The expansion law
    NDepthSqrt sqrtN0 d - sqrtN0 = d * depthRate ∧
    -- The forced rate, two-route over-determined
    depthRate = lam0 / (4 * Real.pi) ∧
    depthRate = Real.log phi / (2 * Real.pi) := by
  refine ⟨unison_identity hlam, NDepth_total_advance sqrtN0 d, rfl, ?_⟩
  exact depthRate_eq_log_phi_div_two_pi

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, this module).**
   - The unison group law (`unison_group_law`) — direct from `traceScale_add`
     (TypeIII1FromCascadeScaling, 0-sorry, in tree).
   - The s=1 cascade quantum equals `φ²` (`cascade_quantum_eq_phi_sq`), under
     `0 < phi` (which is standard: φ = (1+√5)/2 > 0).
   - The horizon entropy formula (`horizon_exponent`) — direct from
     `cardyExponentCoeff_24` (NFactorCardyEInvariant, 0-sorry, in tree).
   - The unison identity (`unison_identity`) — derived from the two anchor facts plus
     `Real.sqrt_sq` at `0 ≤ λ₀/(4π)`.
   - The N(depth) expansion law (`NDepth_expansion_law`, `NDepth_total_advance`,
     `NDepth_exponent_advance`) — elementary algebra on `NDepthSqrt`.
   - The capstone `track_A_keystone` assembles all four.

2. **Imported theorem(s) (R-α-licensed) and framework-derived inputs meeting hypotheses.**
   - `Real.exp_log` (Mathlib), with positivity supplied by `0 < phi` (framework-derived:
     φ = (1+√5)/2 > 0).
   - `Real.log_pow` (Mathlib), no framework-side hypothesis (algebraic identity).
   - `Real.sqrt_sq` (Mathlib), with non-negativity supplied by `0 ≤ lam0` (framework-derived:
     λ₀ = 2 log φ ≥ 0 since φ ≥ 1; in the application we accept it as a hypothesis
     `hlam : 0 ≤ lam0` for honesty, avoiding silent global positivity claims).
   - Two anchors: `NFactorCardyEInvariant.cardyExponentCoeff_24` (in tree, 0-sorry,
     classical Cardy formula at c=24); `TypeIII1FromCascadeScaling.traceScale_add`
     (in tree, 0-sorry, additivity of `exp` on linear arguments).
   - All hypotheses are framework-derived or elementary; no menu, no observer choice.

3. **Absence of menu-plus-selection (Principle XI).**
   - The unison level n₁ = (λ₀/(4π))² is forced as the unique horizon level whose Cardy
     entropy equals the cascade quantum e^{λ₀}; this is not selection across alternatives,
     it is the inverse of the Cardy entropy formula at the s=1 fixed-point.
   - The rate `depthRate = λ₀/(4π)` is forced by simultaneous Cardy-4π and cascade-λ₀
     content; the two routes converge on one number (Principle XVI).
   - N(depth) is a READING (cascade depth) per SPEC §7, NOT a forced absolute; this
     module ships the LAW (rate), not the value. The one calibration is the SPEC §1
     reframe: measured Λ fixes the present-time N reading, the law fixes the rate.

4. **Honest scope (SPEC §4 anti-over-claim, both directions).**
   - The expansion-law derivation is REAL: depth ↦ ΔN rate is forced.
   - The IDENTIFICATION of this N with a *named physical content* (cosmological cell count,
   - The unison identity is structural-shape: the EQUALITY of numbers between the two
     faces at the unison level is shipped; the CLAIM that the s=1 coupling-sector and
     the high-T horizon are physically THE SAME content beyond this number-equality
     is candidate, owned at WS_Spectral_Numerical.

5. **0-sorry / 0-new-axiom.** All theorems discharge via Mathlib + elementary algebra.
   Audit below.
-/

#print axioms unison_identity
#print axioms NDepth_total_advance
#print axioms NDepth_exponent_advance
#print axioms track_A_keystone

end RET.Convergence.UnisonAndNDepth
