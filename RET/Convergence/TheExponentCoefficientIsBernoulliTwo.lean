/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheExponentCoefficientIsBernoulliTwo — `cardyExponentCoeff c` is twice the square root of `c` times
  the sum `∑ 1/n²`; at `c = hopfCard 2` that sum enters through `hopfCard 2 · B₂ = 4`; the coefficient is
  the least value of `c·ζ(2)/β + β·n` over `β > 0`; and the ambient's view count times that least value
  at `n = 1` is `12π`, agreeing with the cover-closure route and with `universalK`

## §1 — the coefficient through the sum of the inverse squares

`NFactorCardyEInvariant.cardyExponentCoeff c` is defined as `2 √(c · ∑' n : ℕ, 1/n²)` (the `n = 0`
term is `1/0 = 0`), so `cardyExponentCoeff_eq_zeta_two` holds by definition; its closed form
`2π√(c/6)` is `NFactorCardyEInvariant.cardyExponentCoeff_eq_two_pi_sqrt`. The sum is `π²/6`
(`tsum_inv_sq`, Mathlib's `hasSum_zeta_two`) and `π² · B₂` (`zeta_two_eq_pi_sq_mul_bernoulli_two`, from
`hasSum_zeta_nat` at `k = 1`, which writes `∑ 1/n^{2k}` through `bernoulli (2k)`); both are re-exported
from `TheInverseSquareSumIsPiSquaredTimesBernoulliTwo`, which `NFactorCardyEInvariant` imports.

## §2 — the Bernoulli product

`hopfCard 2 = 24` is the denominator of `B₂/4` (`HopfCardinalityFromBernoulli.hopfCard_nu`), and
`hopfCard 2 · B₂ = 4` (`hopfCard_two_mul_bernoulli_two`). So `hopfCard 2 · ∑ 1/n² = 4π²`
(`hopfCard_two_mul_zeta_two`), and the coefficient at `hopfCard 2` is `2√(4π²) = 4π`
(`cardyExponentCoeff_hopfCard_two`).

## §3 — the coefficient is a least value

For `a > 0` and `n > 0` the least value of `β ↦ a/β + β·n` over `β > 0` is `2√a·√n`, attained at
`β = √a/√n` (`isLeast_inv_add_linear`), since `a/β + βn − 2√a√n = (√a − β√n)²/β`. With `a = c·ζ(2)`
this least value is `cardyExponentCoeff c · √n` (`saddle_is_the_exponent`, in the `π²/6` form
`saddle_is_the_exponent'`).

## §4 — the native constant

  > `nativeK := views.card · sInf {hopfCard 2 · (∑ 1/n²)/β + β | β > 0}`

The infimum is `4π` (`sInf_eq_four_pi`), attained at `β = 2π` (`attained_at_two_pi`), so
`nativeK = 12π` (`nativeK_eq_12pi`). For any winding reading it equals the sum over the views of the
energy of the least closure on the double cover — four legs, two passages, winding `2`
(`TheFourPiIsTheEnergyOfTheTwoLegClosure.spinor_closure_energy`) — and `universalK = nativeK`
(`routes_agree`); per view the least value is that energy (`per_view_agreement`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
import RET.Convergence.HopfCardinalityFromBernoulli
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheExponentCoefficientIsBernoulliTwo

open Real
open RET.Convergence.NFactorCardyEInvariant (cardyExponentCoeff cardyExponentCoeff_24)
open RET.Convergence.HopfCardinalityFromBernoulli (hopfCard hopfCard_nu)
open RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent (universalK universalK_eq_12pi)
open RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices (views viewCount_real)
open RET.Convergence.TheCircleForcesTheWindingReading (WindingReading)
open RET.Convergence.TheWindingEnergyIsTheBridgeSquared (energy)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
  (onTheDeck passagesInCoverClosure spinor_closure_energy K_from_view_spinor_closures)

/-! ## §1 — the coefficient through the sum of the inverse squares -/

/-- **F (re-exported) — the sum of the inverse squares is `π²/6`** (Mathlib's `hasSum_zeta_two`; the
`n = 0` term is `1/0 = 0`). -/
theorem tsum_inv_sq : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = π ^ 2 / 6 :=
  RET.Convergence.TheInverseSquareSumIsPiSquaredTimesBernoulliTwo.tsum_inv_sq

/-- **F (re-exported) — and it is `π² · B₂`**, read off `hasSum_zeta_nat` at `k = 1`. -/
theorem zeta_two_eq_pi_sq_mul_bernoulli_two :
    ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = π ^ 2 * (bernoulli 2 : ℝ) :=
  RET.Convergence.TheInverseSquareSumIsPiSquaredTimesBernoulliTwo.zeta_two_eq_pi_sq_mul_bernoulli_two

/-- **F — THE COEFFICIENT THROUGH `∑ 1/n²`.** For every real `c`,
`cardyExponentCoeff c = 2 √(c · ∑' n, 1/n²)` — the definition. -/
theorem cardyExponentCoeff_eq_zeta_two (c : ℝ) :
    cardyExponentCoeff c = 2 * Real.sqrt (c * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) := rfl

/-! ## §2 — the Bernoulli product -/

/-- **F — `hopfCard 2 · B₂ = 4`.** -/
theorem hopfCard_two_mul_bernoulli_two : (hopfCard 2 : ℚ) * bernoulli 2 = 4 := by
  rw [hopfCard_nu, bernoulli_two]
  norm_num

/-- **F — so `hopfCard 2 · ∑ 1/n² = (hopfCard 2 · B₂) · π² = 4π²`.** -/
theorem hopfCard_two_mul_zeta_two :
    (hopfCard 2 : ℝ) * ∑' n : ℕ, 1 / (n : ℝ) ^ 2
      = (((hopfCard 2 : ℚ) * bernoulli 2 : ℚ) : ℝ) * π ^ 2 ∧
    (hopfCard 2 : ℝ) * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = 4 * π ^ 2 := by
  have h1 : (hopfCard 2 : ℝ) * ∑' n : ℕ, 1 / (n : ℝ) ^ 2
      = (((hopfCard 2 : ℚ) * bernoulli 2 : ℚ) : ℝ) * π ^ 2 := by
    rw [zeta_two_eq_pi_sq_mul_bernoulli_two]
    push_cast
    ring
  refine ⟨h1, ?_⟩
  rw [h1, hopfCard_two_mul_bernoulli_two]
  norm_num

/-- **F — the coefficient at `hopfCard 2` is `4π`**, computed through `∑ 1/n²` and `B₂`. -/
theorem cardyExponentCoeff_hopfCard_two : cardyExponentCoeff (hopfCard 2 : ℝ) = 4 * π := by
  rw [cardyExponentCoeff_eq_zeta_two, hopfCard_two_mul_zeta_two.2,
    show (4 : ℝ) * π ^ 2 = (2 * π) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

/-! ## §3 — the coefficient is a least value -/

/-- **F — the least value of `a/β + β·n` over `β > 0` is `2√a·√n`.** -/
theorem isLeast_inv_add_linear {a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    IsLeast ((fun β => a / β + β * n) '' Set.Ioi 0) (2 * Real.sqrt a * Real.sqrt n) := by
  set s := Real.sqrt a with hs
  set t := Real.sqrt n with ht
  have hs0 : 0 < s := Real.sqrt_pos.mpr ha
  have ht0 : 0 < t := Real.sqrt_pos.mpr hn
  have has : a = s ^ 2 := (Real.sq_sqrt ha.le).symm
  have hnt : n = t ^ 2 := (Real.sq_sqrt hn.le).symm
  refine ⟨⟨s / t, div_pos hs0 ht0, ?_⟩, ?_⟩
  · show a / (s / t) + s / t * n = 2 * s * t
    rw [has, hnt]
    field_simp
    ring
  · rintro _ ⟨β, hβ, rfl⟩
    have hβ0 : (0 : ℝ) < β := hβ
    show 2 * s * t ≤ a / β + β * n
    have key : a / β + β * n - 2 * s * t = (s - β * t) ^ 2 / β := by
      rw [has, hnt]
      field_simp
      ring
    have : 0 ≤ (s - β * t) ^ 2 / β := by positivity
    linarith

/-- **F — THE EXPONENT IS THE SADDLE.** For `c, n > 0`, the least value over `β > 0` of
`c·(∑ 1/k²)/β + β·n` is `cardyExponentCoeff c · √n`. -/
theorem saddle_is_the_exponent {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    IsLeast ((fun β => c * (∑' k : ℕ, 1 / (k : ℝ) ^ 2) / β + β * n) '' Set.Ioi 0)
      (cardyExponentCoeff c * Real.sqrt n) := by
  have ha : 0 < c * ∑' k : ℕ, 1 / (k : ℝ) ^ 2 := by
    rw [tsum_inv_sq]; positivity
  rw [cardyExponentCoeff_eq_zeta_two]
  exact isLeast_inv_add_linear ha hn

/-- **F — the same, with the sum written `π²/6`.** -/
theorem saddle_is_the_exponent' {c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    IsLeast ((fun β => c * (π ^ 2 / 6) / β + β * n) '' Set.Ioi 0)
      (cardyExponentCoeff c * Real.sqrt n) := by
  have h := saddle_is_the_exponent hc hn
  rwa [tsum_inv_sq] at h

/-! ## §4 — the native constant -/

/-- The **native constant**: the ambient's view count times the least value over `β > 0` of
`hopfCard 2 · (∑ 1/n²)/β + β`. -/
noncomputable def nativeK : ℝ :=
  (views.card : ℝ) *
    sInf ((fun β => (hopfCard 2 : ℝ) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) / β + β) '' Set.Ioi 0)

/-- **F — the least value is `4π`.** -/
theorem isLeast_four_pi :
    IsLeast ((fun β => (hopfCard 2 : ℝ) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) / β + β) '' Set.Ioi 0)
      (4 * π) := by
  have hc : (0 : ℝ) < hopfCard 2 := by rw [hopfCard_nu]; norm_num
  have h := saddle_is_the_exponent hc one_pos
  rw [Real.sqrt_one, mul_one, cardyExponentCoeff_hopfCard_two] at h
  have hf : (fun β => (hopfCard 2 : ℝ) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) / β + β)
      = (fun β => (hopfCard 2 : ℝ) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) / β + β * 1) := by
    funext β; ring
  rw [hf]
  exact h

/-- **F — so the infimum is `4π`.** -/
theorem sInf_eq_four_pi :
    sInf ((fun β => (hopfCard 2 : ℝ) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) / β + β) '' Set.Ioi 0)
      = 4 * π :=
  isLeast_four_pi.csInf_eq

/-- **F — it is attained at `β = 2π`.** -/
theorem attained_at_two_pi :
    (hopfCard 2 : ℝ) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) / (2 * π) + 2 * π = 4 * π := by
  rw [hopfCard_two_mul_zeta_two.2]
  field_simp
  ring

/-- **F — the native constant is `12π`.** -/
theorem nativeK_eq_12pi : nativeK = 12 * π := by
  unfold nativeK
  rw [sInf_eq_four_pi, viewCount_real]
  ring

/-- **F — THE ROUTES AGREE.** For every winding reading, the native constant is the sum over the
views of the energy of the least cover closure (winding `passagesInCoverClosure = 2`), and `universalK`
is the native constant. -/
theorem routes_agree {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    nativeK = ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) ∧
    universalK = nativeK := by
  rw [nativeK_eq_12pi, (K_from_view_spinor_closures h).1, universalK_eq_12pi]
  exact ⟨rfl, rfl⟩

/-- **F — per view, the least value is the energy of the least cover closure and
`cardyExponentCoeff 24`.** -/
theorem per_view_agreement {μ : ℝ →+ ℝ} {R : ℝ → ℝ → ℝ} (h : WindingReading μ R) :
    sInf ((fun β => (hopfCard 2 : ℝ) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) / β + β) '' Set.Ioi 0)
      = energy (onTheDeck μ) (passagesInCoverClosure : ℤ) ∧
    sInf ((fun β => (hopfCard 2 : ℝ) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) / β + β) '' Set.Ioi 0)
      = cardyExponentCoeff 24 := by
  rw [sInf_eq_four_pi, spinor_closure_energy h, cardyExponentCoeff_24]
  exact ⟨rfl, rfl⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the exponent coefficient is Bernoulli two.**

(i) For every real `c`, `cardyExponentCoeff c = 2 √(c · ∑ 1/n²)`, and `∑ 1/n² = π² · B₂`.
(ii) `hopfCard 2 · B₂ = 4`, so `hopfCard 2 · ∑ 1/n² = 4π²` and the coefficient at `hopfCard 2` is `4π`.
(iii) For `c, n > 0` the coefficient times `√n` is the least value over `β > 0` of `c·(∑ 1/k²)/β + βn`.
(iv) The view count times the least value at `c = hopfCard 2`, `n = 1` is `12π`; for every winding
reading it equals the sum over the views of the energy of the least cover closure, and `universalK`. -/
theorem the_exponent_coefficient_is_bernoulli_two :
    (∀ c : ℝ, cardyExponentCoeff c = 2 * Real.sqrt (c * ∑' n : ℕ, 1 / (n : ℝ) ^ 2)) ∧
    (∑' n : ℕ, 1 / (n : ℝ) ^ 2 = π ^ 2 * (bernoulli 2 : ℝ)) ∧
    (hopfCard 2 : ℚ) * bernoulli 2 = 4 ∧
    cardyExponentCoeff (hopfCard 2 : ℝ) = 4 * π ∧
    (∀ c n : ℝ, 0 < c → 0 < n →
      IsLeast ((fun β => c * (∑' k : ℕ, 1 / (k : ℝ) ^ 2) / β + β * n) '' Set.Ioi 0)
        (cardyExponentCoeff c * Real.sqrt n)) ∧
    nativeK = 12 * π ∧
    (∀ (μ : ℝ →+ ℝ) (R : ℝ → ℝ → ℝ), WindingReading μ R →
      nativeK = ∑ _T ∈ views, energy (onTheDeck μ) (passagesInCoverClosure : ℤ) ∧
      universalK = nativeK) :=
  ⟨cardyExponentCoeff_eq_zeta_two, zeta_two_eq_pi_sq_mul_bernoulli_two,
   hopfCard_two_mul_bernoulli_two, cardyExponentCoeff_hopfCard_two,
   fun _ _ hc hn => saddle_is_the_exponent hc hn, nativeK_eq_12pi,
   fun _ _ h => routes_agree h⟩

/-! ## Axiom footprint -/

#print axioms tsum_inv_sq
#print axioms zeta_two_eq_pi_sq_mul_bernoulli_two
#print axioms cardyExponentCoeff_eq_zeta_two
#print axioms hopfCard_two_mul_bernoulli_two
#print axioms hopfCard_two_mul_zeta_two
#print axioms cardyExponentCoeff_hopfCard_two
#print axioms isLeast_inv_add_linear
#print axioms saddle_is_the_exponent
#print axioms saddle_is_the_exponent'
#print axioms isLeast_four_pi
#print axioms sInf_eq_four_pi
#print axioms attained_at_two_pi
#print axioms nativeK_eq_12pi
#print axioms routes_agree
#print axioms per_view_agreement
#print axioms the_exponent_coefficient_is_bernoulli_two

end RET.Convergence.TheExponentCoefficientIsBernoulliTwo
