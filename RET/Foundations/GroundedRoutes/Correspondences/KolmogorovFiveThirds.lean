/-
Copyright (c) 2026 RET program. GPL-3.0.

# KolmogorovFiveThirds — on the rung ladder, with a rung's content of degree `p` in a positive amplitude and
  its rate the content divided by the extent over the amplitude: the rate is the same on every rung exactly
  when the content over each rung's band is `(e₁^{1/(p+1)} · R^{p/(p+1)} / φ) · reciprocalReading n ^ (−(2p+1)/(p+1))`

## §1 — the ladder

Rung `n` has radial extent `extent n = scaleAddress (−n)` and reciprocal reading
`reciprocalReading n = scaleAddress n`; they multiply to `1` (`reciprocalReading_mul_extent`). The band of
rung `n` on the reciprocal reading is `reciprocalReading (n+1) − reciprocalReading n = φ · reciprocalReading n`
(`band_width`, from `scaleAddress 1 = φ²` and `φ² − 1 = φ`).

## §2 — the definitions

For an amplitude `u n > 0` on each rung (all definitions, nothing assumed of `u`):
`extentPerAmplitude n = extent n / u n`; `content n = e₁ · u n ^ p`; `rate n = content n / extentPerAmplitude n`,
which is `e₁ · u n ^ (p+1) / extent n` (`rate_eq`); `contentPerBand n = content n / band n`.

## §3 — the law, as an equivalence

`carried R n = (R · extent n / e₁)^{1/(p+1)}`. On rung `n`, `rate n = R` exactly when `u n = carried R n`
(`rate_eq_iff_carried`), and the content over the band equals `bandValue R n` exactly when `u n = carried R n`
(`contentPerBand_eq_iff_carried`). So the rate is the same on every rung exactly when the content over every
band is `bandValue (rate 0)` (`rate_constant_iff_band_law`): the band law and the constant rate are one
statement. The carried amplitudes realize it for every positive rate (`the_carried_cascade`).

## §4 — at degree two

The energy reading of a winding has degree two (`TheWindingEnergyIsTheBridgeSquared.the_energy_is_quadratic`):
at `p = 2` with `e₁` the unit winding's energy, a rung's content at an integer winding is the energy reading of
that winding (`content_at_degree_two_is_the_energy`). `band_law_at_degree_two` is `rate_constant_iff_band_law`
at `p = 2` and `e₁ = energy μ 1`. The law takes any positive real amplitude `u`; the match with the energy reading
holds only at integer windings.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
import RET.Convergence.TheWindingEnergyIsTheBridgeSquared
import Mathlib

namespace RET.Foundations.GroundedRoutes.Correspondences.KolmogorovFiveThirds

open Real
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress scaleAddress_pos group_law one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection (scaleAddress_one)

/-! ## §1 — the ladder -/

/-- The radial extent of rung `n`: the ruler read `n` rungs down. -/
noncomputable def extent (n : ℕ) : ℝ := scaleAddress (-(n : ℝ))
/-- The reciprocal reading of rung `n`: the ruler read `n` rungs up. -/
noncomputable def reciprocalReading (n : ℕ) : ℝ := scaleAddress (n : ℝ)

theorem extent_pos (n : ℕ) : 0 < extent n := scaleAddress_pos _
theorem reciprocalReading_pos (n : ℕ) : 0 < reciprocalReading n := scaleAddress_pos _

/-- **F — the two readings of a rung multiply to `1`.** -/
theorem reciprocalReading_mul_extent (n : ℕ) : reciprocalReading n * extent n = 1 := by
  unfold reciprocalReading extent; rw [← group_law, add_neg_cancel]; simp [scaleAddress]

theorem phi_sq_sub_one : phi ^ 2 - 1 = phi := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- **F — the band of rung `n` on the reciprocal reading is `φ` times its reading.** -/
theorem band_width (n : ℕ) :
    reciprocalReading (n + 1) - reciprocalReading n = phi * reciprocalReading n := by
  unfold reciprocalReading
  push_cast
  rw [group_law, scaleAddress_one]
  have := phi_sq_sub_one
  linear_combination scaleAddress (n : ℝ) * this

/-! ## §2 — the definitions -/

variable (p e₁ : ℝ) (u : ℕ → ℝ)

/-- The extent of rung `n` over its amplitude. -/
noncomputable def extentPerAmplitude (n : ℕ) : ℝ := extent n / u n
/-- The content of rung `n`: degree `p` in its amplitude. -/
noncomputable def content (n : ℕ) : ℝ := e₁ * u n ^ p
/-- The rate of rung `n`: its content over its extent per amplitude. -/
noncomputable def rate (n : ℕ) : ℝ := content p e₁ u n / extentPerAmplitude u n
/-- The content of rung `n` over its band on the reciprocal reading. -/
noncomputable def contentPerBand (n : ℕ) : ℝ :=
  content p e₁ u n / (reciprocalReading (n + 1) - reciprocalReading n)

/-- **F — the rate is `e₁ · u n ^ (p+1) / extent n`.** -/
theorem rate_eq (hu : ∀ n, 0 < u n) (n : ℕ) :
    rate p e₁ u n = e₁ * u n ^ (p + 1) / extent n := by
  unfold rate content extentPerAmplitude
  have := (extent_pos n).ne'; have := (hu n).ne'
  rw [Real.rpow_add (hu n), Real.rpow_one]
  field_simp

theorem rate_pos (he : 0 < e₁) (hu : ∀ n, 0 < u n) (n : ℕ) : 0 < rate p e₁ u n := by
  rw [rate_eq p e₁ u hu n]
  exact div_pos (mul_pos he (Real.rpow_pos_of_pos (hu n) _)) (extent_pos n)

/-! ## §3 — the law, as an equivalence -/

/-- The amplitude carrying rate `R` on rung `n`. -/
noncomputable def carried (R : ℝ) (n : ℕ) : ℝ := (R * extent n / e₁) ^ (1 / (p + 1))

/-- The band value at rate `R` on rung `n`. -/
noncomputable def bandValue (R : ℝ) (n : ℕ) : ℝ :=
  (e₁ ^ (1 / (p + 1)) * R ^ (p / (p + 1)) / phi) * reciprocalReading n ^ (-(2 * p + 1) / (p + 1))

theorem carried_pos (he : 0 < e₁) {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < carried p e₁ R n :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hR (extent_pos n)) he) _

/-- **F — on rung `n`, the rate is `R` exactly when the amplitude is the carried one.** -/
theorem rate_eq_iff_carried (hp : 0 < p) (he : 0 < e₁) (hu : ∀ n, 0 < u n) {R : ℝ} (hR : 0 < R)
    (n : ℕ) : rate p e₁ u n = R ↔ u n = carried p e₁ R n := by
  have hp1 : (p + 1) ≠ 0 := by linarith
  have hb : 0 < R * extent n / e₁ := div_pos (mul_pos hR (extent_pos n)) he
  have hcpow : carried p e₁ R n ^ (p + 1) = R * extent n / e₁ := by
    unfold carried
    rw [← Real.rpow_mul hb.le, show 1 / (p + 1) * (p + 1) = (1 : ℝ) by field_simp, Real.rpow_one]
  rw [rate_eq p e₁ u hu n, ← Real.rpow_left_inj (hu n).le (carried_pos p e₁ he hR n).le hp1, hcpow]
  have := (extent_pos n).ne'
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- **F — the band value is `e₁ · (R · extent n / e₁)^{p/(p+1)}` over `φ · reciprocalReading n`.** -/
theorem bandValue_eq (hp : 0 < p) (he : 0 < e₁) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    bandValue p e₁ R n = e₁ * (R * extent n / e₁) ^ (p / (p + 1)) / (phi * reciprocalReading n) := by
  have hp1 : 0 < p + 1 := by linarith
  have hk := reciprocalReading_pos n
  have hℓ : extent n = (reciprocalReading n)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact reciprocalReading_mul_extent n)
  have hphi : 0 < phi := by linarith [one_lt_phi]
  rw [hℓ, Real.div_rpow (mul_pos hR (inv_pos.mpr hk)).le he.le,
    Real.mul_rpow hR.le (inv_pos.mpr hk).le, Real.inv_rpow hk.le]
  have e1 : e₁ ^ (1 / (p + 1)) * e₁ ^ (p / (p + 1)) = e₁ := by
    rw [← Real.rpow_add he, show 1 / (p + 1) + p / (p + 1) = (1 : ℝ) by field_simp; ring]; simp
  have k1 : reciprocalReading n ^ (-(2 * p + 1) / (p + 1)) * reciprocalReading n *
      reciprocalReading n ^ (p / (p + 1)) = 1 := by
    rw [mul_comm _ (reciprocalReading n), ← Real.rpow_one_add' hk.le, ← Real.rpow_add hk]
    · rw [show 1 + -(2 * p + 1) / (p + 1) + p / (p + 1) = (0:ℝ) by field_simp; ring]; simp
    · rw [show 1 + -(2 * p + 1) / (p + 1) = -p / (p + 1) by field_simp; ring]
      exact div_ne_zero (by linarith) hp1.ne'
  have hkp := Real.rpow_pos_of_pos hk (p / (p + 1))
  have hep := Real.rpow_pos_of_pos he (p / (p + 1))
  unfold bandValue
  set A := R ^ (p / (p + 1))
  set B := reciprocalReading n ^ (p / (p + 1))
  set C := e₁ ^ (p / (p + 1))
  set D := e₁ ^ (1 / (p + 1))
  set E := reciprocalReading n ^ (-(2 * p + 1) / (p + 1))
  have hE : E = (reciprocalReading n * B)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact k1)
  rw [← e1, hE]
  field_simp

/-- **F — on rung `n`, the content over the band is the band value exactly when the amplitude is the
carried one.** -/
theorem contentPerBand_eq_iff_carried (hp : 0 < p) (he : 0 < e₁) (hu : ∀ n, 0 < u n) {R : ℝ}
    (hR : 0 < R) (n : ℕ) :
    contentPerBand p e₁ u n = bandValue p e₁ R n ↔ u n = carried p e₁ R n := by
  have hb : 0 < R * extent n / e₁ := div_pos (mul_pos hR (extent_pos n)) he
  have hcp : carried p e₁ R n ^ p = (R * extent n / e₁) ^ (p / (p + 1)) := by
    unfold carried; rw [← Real.rpow_mul hb.le]; congr 1; field_simp
  have hk := reciprocalReading_pos n
  have hphi : 0 < phi := by linarith [one_lt_phi]
  have hden : 0 < phi * reciprocalReading n := mul_pos hphi hk
  rw [bandValue_eq p e₁ hp he hR n, ← hcp, ← Real.rpow_left_inj (hu n).le
    (carried_pos p e₁ he hR n).le hp.ne']
  unfold contentPerBand content
  rw [band_width]
  constructor
  · intro h
    have := congrArg (fun x => x * (phi * reciprocalReading n) / e₁) h
    simp only at this
    field_simp at this
    linarith
  · intro h; rw [h]

/-- **F — THE RATE IS THE SAME ON EVERY RUNG EXACTLY WHEN THE CONTENT OVER EVERY BAND IS THE BAND VALUE
AT THE FIRST RUNG'S RATE.** -/
theorem rate_constant_iff_band_law (hp : 0 < p) (he : 0 < e₁) (hu : ∀ n, 0 < u n) :
    (∀ n, rate p e₁ u (n + 1) = rate p e₁ u n) ↔
      ∀ n, contentPerBand p e₁ u n = bandValue p e₁ (rate p e₁ u 0) n := by
  have hR := rate_pos p e₁ u he hu 0
  constructor
  · intro hcarry n
    have hconst : ∀ n, rate p e₁ u n = rate p e₁ u 0 := by
      intro n; induction n with
      | zero => rfl
      | succ m ih => rw [hcarry, ih]
    exact (contentPerBand_eq_iff_carried p e₁ u hp he hu hR n).mpr
      ((rate_eq_iff_carried p e₁ u hp he hu hR n).mp (hconst n))
  · intro hlaw n
    have h1 := (rate_eq_iff_carried p e₁ u hp he hu hR (n + 1)).mpr
      ((contentPerBand_eq_iff_carried p e₁ u hp he hu hR (n + 1)).mp (hlaw (n + 1)))
    have h0 := (rate_eq_iff_carried p e₁ u hp he hu hR n).mpr
      ((contentPerBand_eq_iff_carried p e₁ u hp he hu hR n).mp (hlaw n))
    rw [h1, h0]

/-- **F — for every positive rate the carried amplitudes have that rate on every rung.** -/
theorem the_carried_cascade (hp : 0 < p) (he : 0 < e₁) {R : ℝ} (hR : 0 < R) :
    (∀ n, 0 < carried p e₁ R n) ∧ ∀ n, rate p e₁ (carried p e₁ R) n = R :=
  ⟨carried_pos p e₁ he hR, fun n =>
    (rate_eq_iff_carried p e₁ (carried p e₁ R) hp he (carried_pos p e₁ he hR) hR n).mpr rfl⟩

/-! ## §4 — at degree two -/

/-- **F — at degree two, with `e₁` the unit winding's energy, a rung's content at an integer winding is
the energy reading of that winding.** -/
theorem content_at_degree_two_is_the_energy (μ : ℤ →+ ℝ) (w : ℕ → ℤ) (n : ℕ) :
    content 2 (RET.Convergence.TheWindingEnergyIsTheBridgeSquared.energy μ 1) (fun m => (w m : ℝ)) n =
      RET.Convergence.TheWindingEnergyIsTheBridgeSquared.energy μ (w n) := by
  unfold content
  rw [RET.Convergence.TheWindingEnergyIsTheBridgeSquared.the_energy_is_quadratic μ (w n)]
  simp only [Real.rpow_two]

/-- **F — the law at degree two with `e₁` the unit winding's energy.** -/
theorem band_law_at_degree_two (μ : ℤ →+ ℝ)
    (hμ : 0 < RET.Convergence.TheWindingEnergyIsTheBridgeSquared.energy μ 1)
    (u : ℕ → ℝ) (hu : ∀ n, 0 < u n) :
    (∀ n, rate 2 (RET.Convergence.TheWindingEnergyIsTheBridgeSquared.energy μ 1) u (n + 1) =
        rate 2 (RET.Convergence.TheWindingEnergyIsTheBridgeSquared.energy μ 1) u n) ↔
      ∀ n, contentPerBand 2 (RET.Convergence.TheWindingEnergyIsTheBridgeSquared.energy μ 1) u n =
        (RET.Convergence.TheWindingEnergyIsTheBridgeSquared.energy μ 1 ^ (1 / (2 + 1 : ℝ)) *
          rate 2 (RET.Convergence.TheWindingEnergyIsTheBridgeSquared.energy μ 1) u 0 ^
            ((2 : ℝ) / (2 + 1)) / phi) *
          reciprocalReading n ^ (-(2 * (2 : ℝ) + 1) / (2 + 1)) :=
  rate_constant_iff_band_law 2 _ u (by norm_num) hμ hu

#print axioms band_width
#print axioms rate_eq_iff_carried
#print axioms contentPerBand_eq_iff_carried
#print axioms rate_constant_iff_band_law
#print axioms the_carried_cascade
#print axioms content_at_degree_two_is_the_energy
#print axioms band_law_at_degree_two

end RET.Foundations.GroundedRoutes.Correspondences.KolmogorovFiveThirds
