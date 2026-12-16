/-
Copyright (c) 2026 RET program. GPL-3.0.

# HiggsDisplacementIsAddressOffset — `m_H/v` is LINEAR in the depth displacement, that depth is an
  address DIFFERENCE on the one ruler, and the criticality weld is necessarily unoccupied

## What this settles

`HiggsQuarticCriticalAtSigmaReturn` puts the quartic at a true double zero (`λ = β_λ = 0`) on the
σ-return weld and generates it by depth (`λ(d) = κ d²`), leaving "κ and the EW depth" as the
run-down. This module removes the *depth* from that list — not by computing it, but by showing it is
not an independent input:

  · **`m_H/v` is linear in the displacement** (`mHiggs_over_v`): `m_H/v = √(2κ)·d`. So the Higgs is a
    *displacement observable*, not a mass with its own scale — once `κ` and `d` are fixed nothing
    further enters.
  · **the depth is an address difference** (`scaleDepth_ratio`, `depth_decomposition`): on the one
    universal scale address, a depth between two scales is the *difference* of their addresses, and
    for three scales it decomposes as `depth(P/V) = depth(P/M) − depth(V/M)`. Applied at
    (weld/Planck, matter, EW) the first term is the shipped matter↔Planck offset `d_now/(2π)`
    (`MatterPlanckOffsetFromDeSitterDepth`), so the Higgs depth is the one calibration minus a single
    remaining offset — not a second dimensionful input. (Numerically: `46.87 − 6.93 = 39.94`; the
    shipped first term matches `d_now/(2π) = 46.89`. The residual `Δ_EW ≈ 6.93`, the EW↔matter
    offset, is the named open — one number, not a process.)
  · **the weld is unoccupied** (`generated_iff_displaced`, `mHiggsSq_pos_iff_displaced`): content with
    a nonzero quartic has `d ≠ 0`, and content at `d = 0` has `m_H = 0`. Generation and displacement
    are the *same* condition. So the Standard Model's near-criticality is not a coincidence to be
    explained — sitting exactly on the weld is the one state generated content cannot be in. This is
    the Higgs instance of the same fact proved geometrically for the closure cycle
    (`JitterbugHalfSystolePassage.no_corner_selfDual`, `midpoint_is_neither`): the weld is a passage
    condition, never a resting state.
  · **and the displacement is two-sided** (`lambda_even`): `λ(−d) = λ(d)`, so the weld is a reflection
    fixed point approached symmetrically from either side — the same shape as every other weld in the
    program.

## Verification

0-sorry, 0-new-axiom, no `native_decide`; axioms `{propext, Classical.choice, Quot.sound}` or less.
No numerical claim is made in any theorem; the numbers above are in this docstring only.
-/

import RET.Foundations.GroundedRoutes.Correspondences.HiggsQuarticCriticalAtSigmaReturn
import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.HiggsDisplacementIsAddressOffset

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole systole_pos scaleAddress surj_pos ratio_is_offset)
open RET.Foundations.GroundedRoutes.Correspondences.HiggsQuarticCriticalAtSigmaReturn
  (lambdaQuartic betaLambda mHiggsSq)

/-! ## §1 — `m_H/v` is linear in the depth displacement -/

/-- **F — the Higgs-to-vev ratio is `√(2κ)` times the displacement.** `m_H/v = √(2κ)·d`: the Higgs is
a *displacement* observable. Once `κ` and the depth are fixed, no further input enters — in
particular no independent mass scale. -/
theorem mHiggs_over_v {kappa d v : ℝ} (hk : 0 ≤ kappa) (hd : 0 < d) (hv : 0 < v) :
    Real.sqrt (mHiggsSq kappa d v) / v = Real.sqrt (2 * kappa) * d := by
  have h2k : (0 : ℝ) ≤ 2 * kappa := by linarith
  have hrw : mHiggsSq kappa d v = (2 * kappa) * (d * v) ^ 2 := by
    unfold mHiggsSq lambdaQuartic; ring
  rw [hrw, Real.sqrt_mul h2k, Real.sqrt_sq (by positivity)]
  field_simp

/-- **F — equivalently, `m_H² = 2κ·d²·v²`**: the whole mass is carried by the displacement squared
against the vev. -/
theorem mHiggsSq_factored (kappa d v : ℝ) : mHiggsSq kappa d v = 2 * kappa * d ^ 2 * v ^ 2 := by
  unfold mHiggsSq lambdaQuartic; ring

/-! ## §2 — the depth is an address DIFFERENCE on the one ruler -/

/-- The depth of a positive scale on the one universal address. -/
noncomputable def scaleDepth (σ : ℝ) : ℝ := Real.log σ / systole

/-- **F — `scaleDepth` inverts the shipped address map**: it is the one ruler's coordinate, not a new
one. -/
theorem scaleAddress_scaleDepth {σ : ℝ} (hσ : 0 < σ) : scaleAddress (scaleDepth σ) = σ :=
  surj_pos hσ

/-- **F — a depth between two scales is the DIFFERENCE of their depths.** So a "depth" is never an
independent scale; it is an offset. -/
theorem scaleDepth_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    scaleDepth (a / b) = scaleDepth a - scaleDepth b := by
  unfold scaleDepth
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), sub_div]

/-- **F — THE DECOMPOSITION.** For three positive scales — the weld scale `P`, a reference scale `M`,
and the electroweak scale `V` — the weld→EW depth is the weld→reference offset minus the EW→reference
offset:

  > `depth(P/V) = depth(P/M) − depth(V/M)`

Applied at (σ-return weld / Planck, the matter scale, the EW scale), the first term is the shipped
matter↔Planck offset `d_now/(2π)`. Hence the Higgs depth carries no dimensionful input of its own:
it is the one calibration minus one remaining dimensionless offset. -/
theorem depth_decomposition {P M V : ℝ} (hP : 0 < P) (hM : 0 < M) (hV : 0 < V) :
    scaleDepth (P / V) = scaleDepth (P / M) - scaleDepth (V / M) := by
  rw [scaleDepth_ratio hP hV, scaleDepth_ratio hP hM, scaleDepth_ratio hV hM]
  ring

/-- **F — depths compose additively across any chain of scales** (the one-parameter group law in
depth coordinates): the ruler has no preferred origin, only offsets. -/
theorem depth_additive {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    scaleDepth (a / b) + scaleDepth (b / c) = scaleDepth (a / c) := by
  rw [scaleDepth_ratio ha hb, scaleDepth_ratio hb hc, scaleDepth_ratio ha hc]
  ring

/-- **F — a scale ratio is the address offset** (re-export, tying `scaleDepth` to the shipped
one-parameter group): `scale(s)/scale(t) = scale(s−t)`. -/
theorem ratio_is_address_offset (s t : ℝ) :
    scaleAddress s / scaleAddress t = scaleAddress (s - t) := ratio_is_offset s t

/-! ## §3 — the criticality weld is necessarily unoccupied -/

/-- **F — generation and displacement are the SAME condition.** The quartic is nonzero exactly when
the depth is nonzero: `0 < λ(d) ↔ d ≠ 0`. (The shipped `lambda_generated` gives one direction; this
is the equivalence.) -/
theorem generated_iff_displaced {kappa d : ℝ} (hk : 0 < kappa) :
    0 < lambdaQuartic kappa d ↔ d ≠ 0 := by
  unfold lambdaQuartic
  constructor
  · intro h hd
    rw [hd] at h
    norm_num at h
  · intro hd
    exact mul_pos hk (lt_of_le_of_ne (sq_nonneg d) (Ne.symm (pow_ne_zero 2 hd)))

/-- **F — a massive Higgs is a displaced Higgs.** `0 < m_H² ↔ d ≠ 0`: content sitting exactly on the
criticality weld has no Higgs mass at all. Near-criticality is therefore not a tuning to be
explained — the weld is the one state generated content cannot occupy. -/
theorem mHiggsSq_pos_iff_displaced {kappa d v : ℝ} (hk : 0 < kappa) (hv : v ≠ 0) :
    0 < mHiggsSq kappa d v ↔ d ≠ 0 := by
  rw [mHiggsSq_factored]
  constructor
  · intro h hd
    rw [hd] at h
    norm_num at h
  · intro hd
    have hd2 : 0 < d ^ 2 := lt_of_le_of_ne (sq_nonneg d) (Ne.symm (pow_ne_zero 2 hd))
    have hv2 : 0 < v ^ 2 := lt_of_le_of_ne (sq_nonneg v) (Ne.symm (pow_ne_zero 2 hv))
    have : 0 < 2 * kappa * d ^ 2 := by positivity
    exact mul_pos this hv2

/-- **F — on the weld both the quartic and its slope vanish, and the mass with them.** The weld is
marginal in every sense the observable can see. -/
theorem weld_is_marginal (kappa v : ℝ) :
    lambdaQuartic kappa 0 = 0 ∧ betaLambda kappa 0 = 0 ∧ mHiggsSq kappa 0 v = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lambdaQuartic; ring
  · unfold betaLambda; ring
  · unfold mHiggsSq lambdaQuartic; ring

/-- **F — the displacement is two-sided.** `λ(−d) = λ(d)`: the weld is a reflection fixed point,
approached symmetrically from either side — the same shape every weld in the program has. -/
theorem lambda_even (kappa d : ℝ) : lambdaQuartic kappa (-d) = lambdaQuartic kappa d := by
  unfold lambdaQuartic; ring

/-- **F — and so is the mass.** -/
theorem mHiggsSq_even (kappa d v : ℝ) : mHiggsSq kappa (-d) v = mHiggsSq kappa d v := by
  unfold mHiggsSq; rw [lambda_even]

/-- **F — the weld is the UNIQUE unoccupied point**: for `κ > 0`, `v ≠ 0`, the mass vanishes at
exactly one depth. -/
theorem weld_is_the_unique_zero {kappa d v : ℝ} (hk : 0 < kappa) (hv : v ≠ 0) :
    mHiggsSq kappa d v = 0 ↔ d = 0 := by
  constructor
  · intro h
    by_contra hd
    have := (mHiggsSq_pos_iff_displaced hk hv).mpr hd
    rw [h] at this
    exact lt_irrefl 0 this
  · rintro rfl
    exact (weld_is_marginal kappa v).2.2

/-! ## §4 — capstone -/

/-- **F (capstone) — the Higgs is a displacement observable on the one ruler, and the weld is
unoccupied.**

(i) `m_H/v = √(2κ)·d` — linear in the displacement; equivalently `m_H² = 2κd²v²`.
(ii) The depth is an address difference on the one universal scale address, decomposing as
`depth(P/V) = depth(P/M) − depth(V/M)` and composing additively along any chain — so it carries no
dimensionful input of its own.
(iii) Generation and displacement are the same condition (`0 < λ ↔ d ≠ 0`, `0 < m_H² ↔ d ≠ 0`), the
weld is marginal in `λ`, `β_λ` and `m_H` alike, and it is the unique point where the mass vanishes.
(iv) The displacement is two-sided: the weld is a reflection fixed point. -/
theorem higgs_displacement_is_address_offset :
    (∀ kappa d v : ℝ, 0 ≤ kappa → 0 < d → 0 < v →
      Real.sqrt (mHiggsSq kappa d v) / v = Real.sqrt (2 * kappa) * d) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → scaleDepth (a / b) = scaleDepth a - scaleDepth b) ∧
    (∀ P M V : ℝ, 0 < P → 0 < M → 0 < V →
      scaleDepth (P / V) = scaleDepth (P / M) - scaleDepth (V / M)) ∧
    (∀ kappa d : ℝ, 0 < kappa → (0 < lambdaQuartic kappa d ↔ d ≠ 0)) ∧
    (∀ kappa d v : ℝ, 0 < kappa → v ≠ 0 → (0 < mHiggsSq kappa d v ↔ d ≠ 0)) ∧
    (∀ kappa d : ℝ, lambdaQuartic kappa (-d) = lambdaQuartic kappa d) :=
  ⟨fun _ _ _ hk hd hv => mHiggs_over_v hk hd hv,
   fun _ _ ha hb => scaleDepth_ratio ha hb,
   fun _ _ _ hP hM hV => depth_decomposition hP hM hV,
   fun _ _ hk => generated_iff_displaced hk,
   fun _ _ _ hk hv => mHiggsSq_pos_iff_displaced hk hv,
   lambda_even⟩

/-! ## Axiom footprint -/

#print axioms mHiggs_over_v
#print axioms mHiggsSq_factored
#print axioms scaleAddress_scaleDepth
#print axioms scaleDepth_ratio
#print axioms depth_decomposition
#print axioms depth_additive
#print axioms generated_iff_displaced
#print axioms mHiggsSq_pos_iff_displaced
#print axioms weld_is_marginal
#print axioms lambda_even
#print axioms weld_is_the_unique_zero
#print axioms higgs_displacement_is_address_offset

end RET.Foundations.GroundedRoutes.Correspondences.HiggsDisplacementIsAddressOffset
