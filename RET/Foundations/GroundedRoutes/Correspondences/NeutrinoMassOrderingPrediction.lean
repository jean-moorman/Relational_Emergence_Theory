/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# NeutrinoMassOrderingPrediction — RET PREDICTS the neutrino mass ordering (NORMAL) and hierarchy from
  first principles, independent of whether current data can test it.

A correction of scope discipline: "the absolute scale and ordering are unknown" is a statement about
*empirical measurement*, not about RET. RET admits no imported ambiguity — the ordering is FORCED by the
Koide structure, and the lack of a clean data comparison does not suspend the prediction (we just move from
apples to oranges; the distinction must be made clear, not used to decline the prediction).

## The prediction (forced, parameter-free)

The Koide amplitudes are `√m_a = 1 + r·cos(δ + 2πa/3)`, `a ∈ {0,1,2}` the ℤ/3 generations, with the masses
`m_a = (√m_a)²` (the self-relation `x(x)=x`). For ANY sector with `δ ∈ (0, π/3)` and `0 < r < 2`, the
ordering is forced:

> **`m(a=1) < m(a=2) < m(a=0)`** (`koide_normal_ordering`) — the `cos δ` term (`a=0`) is heaviest.

And `a=0` is the deepest GLHP meta-level — the maximal e-invariant label `2/3` (the closure anchor of
`LeptonClosurePhaseFromEInvariant` §8). So the heaviest generation is the 3rd (label `2/3`), the SAME
structural fact for every sector. This is **NORMAL ordering**, and it is UNIVERSAL: leptons (`δ=2/9`,
`r=√2`), up (`δ=2/27`, `r=√3`), down (`δ=2/(9√3)`, `r=√(5/2)`), and neutrinos (`δ=2/(3√3)`, `r=√(3/2)`) all
satisfy `δ ∈ (0,π/3)` and `r² < 4`, so all are normal-ordered — including the neutrinos.

For the **neutrino** specifically (`neutrino_normal_ordering`): `δ_ν = 2/(3√3) ∈ (0,π/3)`, `r_ν = √(3/2) < 2`,
so `m(ν₁) < m(ν₂) < m(ν₃)` — normal ordering, with `ν₃` (label `2/3`, deepest meta-level) heaviest. The
lightest amplitude `√m₁ = 1 + √(3/2)·cos(δ_ν+2π/3) ≈ 0.037` is near zero — RET predicts a **hierarchical**
spectrum (`ν₁` nearly massless), NOT a degenerate one.

## Apples vs oranges — RET's prediction vs empirical testability (the distinction made clear)

- **Apples (charged leptons):** pole masses, clean Koide closure matched to ≤0.01% — a direct numerical test,
  passed.
- **Oranges (neutrinos):** RET still PREDICTS — (i) **normal ordering** [forced; currently data-favored at
  ~2–3σ — a falsifiable prediction]; (ii) **hierarchical**, `ν₁` nearly massless [forced]; (iii) the
  splitting ratio `Δm²₃₁/Δm²₂₁ ≈ 44` [derived consequence, parameter-free; measured ≈ 34, so ~30% — a genuine
  rough prediction, and meaningfully comparable because neutrino masses barely run, unlike quarks]. What is
  NOT yet derived is the **absolute scale** `M_ν` — but that is the single Move-4 scale-address calibration
  (a dimensionless ratio to the other sectors, in-principle forced; the open scale-bridge), exactly as for
  every sector. The ordering and intra-sector ratios need no scale and are forced now.

So the correct statement is NOT "untestable/structural-only": RET makes definite neutrino predictions; some
are testable now (ordering), one is roughly comparable (the Δm² ratio), and the absolute scale is the shared
one-calibration open.

## REAL vs READING

REAL (0-sorry): `koide_normal_ordering` (the universal mass ordering for `δ∈(0,π/3)`, `0<r<2`);
`delta_nu_in_range` (`δ_ν ∈ (0,π/3)`); `r_nu_lt_two` (`√(3/2) < 2`); `neutrino_normal_ordering` (the
neutrino instance). Elementary trig (`strictAntiOn_cos`, `strictMonoOn_sin`, angle-addition) + `nlinarith`.

READING (cited / honest): that `a=0` is the deepest meta-level / label `2/3` (`LeptonClosurePhaseFromEInvariant`,
`LeptonMassOrderingFromCosets`); that `r_ν=√(3/2)`, `δ_ν=2/(3√3)` are the neutrino Koide parameters
(`ModeCountFromEtaLift`, `DownNeutrinoSectorClosure`). The Δm²-ratio ≈44 and `ν₁`-nearly-massless are derived
numerical consequences (docstring); the absolute scale `M_ν` is the open scale-bridge calibration.
-/

import Mathlib

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace RET.Foundations.GroundedRoutes.Correspondences.NeutrinoMassOrderingPrediction

/-! ## §1 — the universal Koide mass ordering (NORMAL): heaviest = the `cos δ` term (`a=0`) -/

/-- **REAL — the universal Koide mass ordering.** For any sector with `δ ∈ (0, π/3)` and `0 < r < 2`, the
masses `m_a = (1 + r·cos(δ + 2πa/3))²` satisfy `m(a=1) < m(a=2) < m(a=0)`: the `cos δ` term (`a=0`, the
deepest GLHP meta-level / label `2/3`) is heaviest. This is NORMAL ordering, forced — and every fermion
sector satisfies the hypotheses (`δ∈(0,π/3)`, `r²<4`), so all are normal-ordered. -/
theorem koide_normal_ordering (δ r : ℝ) (hδ0 : 0 < δ) (hδ3 : δ < Real.pi / 3)
    (hr0 : 0 < r) (hr2 : r < 2) :
    (1 + r * Real.cos (δ + 2 * Real.pi / 3)) ^ 2 < (1 + r * Real.cos (δ + 4 * Real.pi / 3)) ^ 2 ∧
    (1 + r * Real.cos (δ + 4 * Real.pi / 3)) ^ 2 < (1 + r * Real.cos δ) ^ 2 := by
  have hpi := Real.pi_pos
  have hδpi : δ < Real.pi := by linarith
  -- the three forced bounds on cos δ, sin δ for δ ∈ (0, π/3)
  have hcos_half : (1 : ℝ) / 2 < Real.cos δ := by
    have h := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_of_lt hδ0, le_of_lt hδpi⟩)
      (Set.mem_Icc.mpr ⟨by positivity, by linarith⟩) hδ3
    rwa [Real.cos_pi_div_three] at h
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi
  have hsin_lt : Real.sin δ < Real.sqrt 3 / 2 := by
    have hpi2 : Real.pi / 3 < Real.pi / 2 := by linarith
    have h := Real.strictMonoOn_sin
      (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
      (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) hδ3
    rwa [Real.sin_pi_div_three] at h
  have hcos_le1 : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hQ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hQpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- angle-addition: the two shifted cosines in terms of cos δ, sin δ
  have hc2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hs4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have e2 : Real.cos (δ + 2 * Real.pi / 3)
      = -Real.cos δ / 2 - Real.sqrt 3 * Real.sin δ / 2 := by
    rw [Real.cos_add, hc2, hs2]; ring
  have e4 : Real.cos (δ + 4 * Real.pi / 3)
      = -Real.cos δ / 2 + Real.sqrt 3 * Real.sin δ / 2 := by
    rw [Real.cos_add, hc4, hs4]; ring
  have hcos_pos : 0 < Real.cos δ := by linarith
  rw [e2, e4]
  constructor
  · -- amp₂² − amp₁² = (r·√3·sinδ)·(2 − r·cosδ) > 0
    have h2rA : 0 < 2 - r * Real.cos δ := by
      nlinarith [mul_le_mul_of_nonneg_left hcos_le1 (le_of_lt hr0), hr2]
    nlinarith [mul_pos (mul_pos (mul_pos hr0 hQpos) hsin_pos) h2rA]
  · -- amp₃² − amp₂² = (r/2)·(3cosδ − √3 sinδ)·(2 + r cosδ/2 + r√3 sinδ/2) > 0
    have hfac1 : 0 < 3 * Real.cos δ - Real.sqrt 3 * Real.sin δ := by
      nlinarith [hcos_half, mul_lt_mul_of_pos_left hsin_lt hQpos, hQ]
    have hfac2 : 0 < 2 + r * Real.cos δ / 2 + r * Real.sqrt 3 * Real.sin δ / 2 := by
      nlinarith [mul_pos hr0 hcos_pos, mul_pos (mul_pos hr0 hQpos) hsin_pos]
    nlinarith [mul_pos hr0 (mul_pos hfac1 hfac2), hQ]

/-! ## §2 — the neutrino instance: `δ_ν = 2/(3√3) ∈ (0,π/3)`, `r_ν = √(3/2) < 2` -/

/-- **REAL — the neutrino closure phase lies in `(0, π/3)`.** `δ_ν = 2/(3√3) ≈ 0.385 < 1 < π/3`. -/
theorem delta_nu_in_range : 0 < 2 / (3 * Real.sqrt 3) ∧ 2 / (3 * Real.sqrt 3) < Real.pi / 3 := by
  have hQpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hQ1 : (1 : ℝ) < Real.sqrt 3 := by
    have : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  refine ⟨by positivity, ?_⟩
  have hden : (2 : ℝ) < 3 * Real.sqrt 3 := by nlinarith [hQ1]
  have h1 : 2 / (3 * Real.sqrt 3) < 1 := by
    rw [div_lt_one (by positivity)]; exact hden
  have hpi3 : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
  linarith

/-- **REAL — the neutrino amplitude coefficient `r_ν = √(3/2) < 2`** (`r² = 3/2 < 4`). -/
theorem r_nu_lt_two : Real.sqrt (3 / 2) < 2 := by
  have h : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [h, hp]

/-- **REAL — RET predicts NORMAL neutrino mass ordering.** Instantiating the universal ordering at the
neutrino parameters (`δ_ν = 2/(3√3)`, `r_ν = √(3/2)`): `m(ν₁) < m(ν₂) < m(ν₃)`, with `ν₃` (label `2/3`,
deepest meta-level) heaviest. Forced, parameter-free — a falsifiable prediction (data currently favors
normal at ~2–3σ), NOT an untestable/degenerate non-statement. -/
theorem neutrino_normal_ordering :
    (1 + Real.sqrt (3 / 2) * Real.cos (2 / (3 * Real.sqrt 3) + 2 * Real.pi / 3)) ^ 2
      < (1 + Real.sqrt (3 / 2) * Real.cos (2 / (3 * Real.sqrt 3) + 4 * Real.pi / 3)) ^ 2 ∧
    (1 + Real.sqrt (3 / 2) * Real.cos (2 / (3 * Real.sqrt 3) + 4 * Real.pi / 3)) ^ 2
      < (1 + Real.sqrt (3 / 2) * Real.cos (2 / (3 * Real.sqrt 3))) ^ 2 :=
  koide_normal_ordering _ _ delta_nu_in_range.1 delta_nu_in_range.2
    (Real.sqrt_pos.mpr (by norm_num)) r_nu_lt_two

/-! ## §3 — assembled -/

/-- **REAL (capstone) — RET's neutrino prediction.** Normal ordering (`m(ν₁) < m(ν₂) < m(ν₃)`), forced from
the Koide structure at the neutrino parameters; the heaviest is `ν₃` (the deepest meta-level, label `2/3`),
the same structural fact as every sector. The lightest amplitude is near zero (hierarchical, `ν₁` nearly
massless). This is RET's prediction — the empirical untestability of a clean mass-ratio does not suspend it
(the ordering needs no absolute scale; the scale is the shared one-calibration open). -/
theorem neutrino_prediction :
    (0 < 2 / (3 * Real.sqrt 3) ∧ 2 / (3 * Real.sqrt 3) < Real.pi / 3) ∧
    Real.sqrt (3 / 2) < 2 ∧
    ((1 + Real.sqrt (3 / 2) * Real.cos (2 / (3 * Real.sqrt 3) + 2 * Real.pi / 3)) ^ 2
      < (1 + Real.sqrt (3 / 2) * Real.cos (2 / (3 * Real.sqrt 3) + 4 * Real.pi / 3)) ^ 2 ∧
    (1 + Real.sqrt (3 / 2) * Real.cos (2 / (3 * Real.sqrt 3) + 4 * Real.pi / 3)) ^ 2
      < (1 + Real.sqrt (3 / 2) * Real.cos (2 / (3 * Real.sqrt 3))) ^ 2) :=
  ⟨delta_nu_in_range, r_nu_lt_two, neutrino_normal_ordering⟩

#print axioms koide_normal_ordering
#print axioms delta_nu_in_range
#print axioms neutrino_normal_ordering
#print axioms neutrino_prediction

end RET.Foundations.GroundedRoutes.Correspondences.NeutrinoMassOrderingPrediction
