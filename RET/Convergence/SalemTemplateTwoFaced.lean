/-
Copyright (c) 2026 RET program. GPL-3.0.

# SalemTemplateTwoFaced — the Salem minimality template has two faces, and "over-extension"
  is a condition on only one of them

`SalemSystoleMinimalityTemplate` governs every cascade level through one relation: a spectral
radius `λ > 1` pairs with its **reciprocal** `1/λ`, with trace `c = λ + 1/λ`. That pairing is the
orientation-preserving face — `λ · (1/λ) = 1` is `det = +1`. The template's central condition,
*over-extension ⟺ trace `> 2` ⟺ hyperbolicity*, is that face's threshold.

The return carries both orientations (`CouplingLegsAndAmbientFaces`), so the pairing does too. On
the **orientation-reversing** face the conjugate is `−1/λ` (`λ · (−1/λ) = −1` is `det = −1`) and the
trace is

  `cMinus λ = λ − 1/λ`

whose hyperbolicity threshold is **`0`**, not `2` (`cMinus_pos_iff`): on the reversing face *any*
nonzero trace already generates. Over-extension is not a requirement of generation as such — it is
what the preserving face costs.

## The weld

Squaring carries the reversing face to the preserving one, and the two traces are welded by

  `cPlus (λ²) = (cMinus λ)² + 2`   (`face_weld`)

— the Salem-language form of `tr(M²) = (tr M)² − 2 det M` at `det = −1`. At level 0 this reads
`3 = 1² + 2`: `cMinus φ = 1` (`phi_cMinus_one`) and `cPlus φ² = 3`
(`SalemSystoleMinimalityTemplate.phiSq_trace_three`). So the template's minimal preserving trace `3`
is the square of the minimal reversing trace `1`, plus the orientation's `2`.

## What carries over, and what does not

Both faces are monotone in the trace (`cMinus_monotone`), so the minimality engine is unchanged —
the systole is still the minimal-trace one, on either face. What changes is the *threshold*, and
with it the reading of over-extension: `SalemSystoleMinimalityTemplate`'s

> spherical/affine Coxeter lattices have entropy-0 Coxeter elements (`c ≤ 2`) and the
> OVER-EXTENSION is forced to reach a hyperbolic Salem Coxeter element (`c > 2`)

is exact on the preserving face and does not transfer: the reversing face reaches hyperbolicity at
`c > 0`.

`cMinus_integral_forces_phi` gives the reversing face's integral minimality directly — an integral
reversing trace on a generative element is `≥ 1`, hence `λ ≥ φ` — which is
`GLTwoZMinimalGenerativeMultiplier.halfTurn_sector_ge_phi` restated level-independently, alongside
the template's own `eigenvalue_ge_phiSq` on the preserving side.

## Verification

0-sorry, standard trio, no `native_decide`. The per-level traces `c_η, c_ν, c_Lehmer` and Lehmer's
conjecture are `SalemSystoleMinimalityTemplate`'s track; nothing here computes a level value.
-/

import RET.Convergence.SalemSystoleMinimalityTemplate
import RET.Convergence.GLTwoZMinimalGenerativeMultiplier
import Mathlib.Tactic

namespace RET.Convergence.SalemTemplateTwoFaced

open RET.Convergence.GL2ZMobiusOrbits
open RET.Convergence.SalemSystoleMinimalityTemplate

/-! ## §1 — The two traces -/

/-- The **orientation-preserving** trace: the conjugate is the reciprocal `1/λ`, product `+1`. -/
noncomputable def cPlus (l : ℝ) : ℝ := l + 1 / l

/-- The **orientation-reversing** trace: the conjugate is `−1/λ`, product `−1`. -/
noncomputable def cMinus (l : ℝ) : ℝ := l - 1 / l

/-! ## §2 — The thresholds differ: `2` on the preserving face, `0` on the reversing face -/

/-- **the preserving face's threshold is `2`** (the template's over-extension condition). -/
theorem cPlus_gt_two (l : ℝ) (h : 1 < l) : 2 < cPlus l :=
  trace_gt_two_of_gt_one l h

/-- **the reversing face's threshold is `0`.** For `λ > 0`, `λ − 1/λ > 0 ⟺ λ > 1`: on the
reversing face any nonzero trace is already hyperbolic. No over-extension is needed. -/
theorem cMinus_pos_iff (l : ℝ) (hl : 0 < l) : 0 < cMinus l ↔ 1 < l := by
  unfold cMinus
  rw [sub_pos, div_lt_iff₀ hl]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **entropy `0` sits at `cMinus = 0`** on the reversing face, as it sits at `cPlus = 2` on the
preserving face: `λ − 1/λ = 0` with `λ > 0` forces `λ = 1`. -/
theorem cMinus_zero_iff (l : ℝ) (hl : 0 < l) : cMinus l = 0 ↔ l = 1 := by
  unfold cMinus
  rw [sub_eq_zero]
  constructor
  · intro h
    have : l * l = 1 := by field_simp at h; linarith
    nlinarith
  · intro h; subst h; norm_num

/-! ## §3 — The weld: squaring carries reversing to preserving -/

/-- **the two faces are welded by squaring**: `cPlus (λ²) = (cMinus λ)² + 2`. This is
`tr(M²) = (tr M)² − 2·det M` at `det = −1`, in the template's trace language. -/
theorem face_weld (l : ℝ) (hl : l ≠ 0) : cPlus (l ^ 2) = (cMinus l) ^ 2 + 2 := by
  unfold cPlus cMinus
  field_simp
  ring

/-! ## §4 — Both faces are monotone: the minimality engine is unchanged -/

/-- **the reversing face is monotone in the trace**, exactly as the preserving face is
(`spectralRadius_monotone`). So the systole is still the minimal-trace one on either face. -/
theorem cMinus_monotone (l1 l2 : ℝ) (h1 : 1 < l1) (h2 : 1 < l2)
    (hle : cMinus l1 ≤ cMinus l2) : l1 ≤ l2 := by
  unfold cMinus at hle
  by_contra hlt
  push_neg at hlt
  have hl1 : (0 : ℝ) < l1 := by linarith
  have hl2 : (0 : ℝ) < l2 := by linarith
  have hdiff : (l1 - 1 / l1) - (l2 - 1 / l2) = (l1 - l2) * (1 + 1 / (l1 * l2)) := by
    field_simp; ring
  have hfac1 : 0 < l1 - l2 := by linarith
  have hfac2 : 0 < 1 + 1 / (l1 * l2) := by positivity
  nlinarith [mul_pos hfac1 hfac2, hdiff]

/-! ## §5 — Level 0 on both faces, and the weld between them -/

/-- **the reversing trace of `φ` is `1`.** `φ − 1/φ = 1`, since `1/φ = φ − 1`. -/
theorem phi_cMinus_one : cMinus phi = 1 := by
  unfold cMinus
  have hpos : (0 : ℝ) < phi := by linarith [one_lt_phi]
  field_simp
  linear_combination phi_sq

/-- **the preserving trace of `φ²` is `3`** (the template's level-0 instance). -/
theorem phiSq_cPlus_three : cPlus (phi ^ 2) = 3 := phiSq_trace_three

/-- **level 0 realizes the weld**: `3 = 1² + 2`. The template's minimal preserving trace is the
square of the minimal reversing trace, plus the orientation's `2`. -/
theorem level_zero_weld : cPlus (phi ^ 2) = (cMinus phi) ^ 2 + 2 := by
  rw [phiSq_cPlus_three, phi_cMinus_one]; norm_num

/-! ## §6 — Integral minimality on the reversing face -/

/-- **an integral reversing trace on a generative element is `≥ 1`, and forces `λ ≥ φ`.** The
reversing-face counterpart of the template's `eigenvalue_ge_phiSq`, level-independent. -/
theorem cMinus_integral_forces_phi (l : ℝ) (n : ℤ) (hl : 1 < l) (hn : cMinus l = (n : ℝ)) :
    1 ≤ n ∧ phi ≤ l := by
  have hl0 : (0 : ℝ) < l := by linarith
  have hpos : 0 < (n : ℝ) := by rw [← hn]; exact (cMinus_pos_iff l hl0).mpr hl
  have hn1 : 1 ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hpos
    omega
  refine ⟨hn1, ?_⟩
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  -- λ − 1/λ ≥ 1  ⟹  λ² − λ − 1 ≥ 0
  have hge : l ^ 2 - l - 1 ≥ 0 := by
    have h := hn ▸ hn1'
    unfold cMinus at h
    have : l * (l - 1 / l) ≥ l * 1 := by nlinarith
    field_simp at this
    nlinarith [this]
  have hfac : (l - phi) * (l - psi) = l ^ 2 - l - 1 := by
    nlinarith [phi_add_psi, phi_mul_psi]
  have hpsi : l - psi > 0 := by
    have := GLTwoZMinimalGenerativeMultiplier.psi_neg; linarith
  nlinarith [hfac, hge, hpsi]

/-! ## §7 — Capstone -/

/-- **The Salem template, two-faced.**

* preserving face: conjugate `1/λ`, trace `λ + 1/λ`, threshold `2` — the template as shipped;
* reversing face: conjugate `−1/λ`, trace `λ − 1/λ`, threshold `0` — any nonzero trace generates,
  so over-extension is the preserving face's cost, not generation's requirement;
* both faces are monotone in the trace, so the minimality engine is unchanged;
* squaring welds them, `cPlus (λ²) = (cMinus λ)² + 2`, realized at level 0 as `3 = 1² + 2`;
* an integral reversing trace forces `λ ≥ φ`, as an integral preserving trace forces `λ ≥ φ²`. -/
theorem salem_template_two_faced :
    (∀ l : ℝ, 1 < l → 2 < cPlus l) ∧
    (∀ l : ℝ, 0 < l → (0 < cMinus l ↔ 1 < l)) ∧
    (∀ l : ℝ, 0 < l → (cMinus l = 0 ↔ l = 1)) ∧
    (∀ l : ℝ, l ≠ 0 → cPlus (l ^ 2) = (cMinus l) ^ 2 + 2) ∧
    (∀ l1 l2 : ℝ, 1 < l1 → 1 < l2 → cMinus l1 ≤ cMinus l2 → l1 ≤ l2) ∧
    (cMinus phi = 1 ∧ cPlus (phi ^ 2) = 3 ∧ cPlus (phi ^ 2) = (cMinus phi) ^ 2 + 2) ∧
    (∀ (l : ℝ) (n : ℤ), 1 < l → cMinus l = (n : ℝ) → 1 ≤ n ∧ phi ≤ l) :=
  ⟨cPlus_gt_two, cMinus_pos_iff, cMinus_zero_iff, face_weld, cMinus_monotone,
   ⟨phi_cMinus_one, phiSq_cPlus_three, level_zero_weld⟩, cMinus_integral_forces_phi⟩

/-! ## Axiom footprint -/

#print axioms salem_template_two_faced
#print axioms cMinus_pos_iff
#print axioms cMinus_zero_iff
#print axioms face_weld
#print axioms cMinus_monotone
#print axioms phi_cMinus_one
#print axioms level_zero_weld
#print axioms cMinus_integral_forces_phi

end RET.Convergence.SalemTemplateTwoFaced
