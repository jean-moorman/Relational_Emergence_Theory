/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDepthReadsAReadingAsCoordinateTimesRate — the depth of a positive directed reading at coordinate
  `r` is `r` times its depth at `1`; the radial ruler at `r` has depth `r · rungDepth`; the real powers
  of a positive scale are such a reading, so `depth (x ^ r) = r · depth x`; and
  `depth ((1 / rungDepth) ^ w) = −w · depth rungDepth`

## §1 — the depth of an inverse

`depth x⁻¹ = −depth x` (`depth_inv`), from `EIsTheScaleOfUnitDepth.depth_mul` and `depth_one`.

## §2 — the depth of a reading

Every reading `R : Reading ℝ ℝ` (`BridgeCompositionIsProduct.Reading`: identity and composition roles)
is positive: `R r = R (r/2)²` and `R r · R (−r) = 1` (`reading_pos`). So `r ↦ depth (R.read r)` is an
additive map of the coordinate (`depthHom`): the identity role and `depth_one` give its zero, the
composition role and `depth_mul` its additivity. If `R.read` is monotone or antitone, so is its depth
(`depthHom_directed`, from `depth_le_iff`). A directed additive map of the
line is linear (`TheCircleForcesTheWindingReading.directed_additive_is_linear`), so

  > `depth (R.read r) = r · depth (R.read 1)` (`the_depth_of_a_reading`).

## §3 — the radial ruler

The scale ruler is such a reading (`BridgeCompositionIsProduct.scaleReading`), strictly increasing, with
`scaleAddress 1 = φ²` (`GenerationWeldReflection.scaleAddress_one`) and `depth (φ²) = rungDepth`
(`EIsTheScaleOfUnitDepth.depth_phi_sq_is_the_rung_depth`), so `depth (scaleAddress r) = r · rungDepth`
(`the_depth_of_the_radial_ruler`). The ruler enters as the shipped reading `scaleAddress`, whose definition
is written through `Real.exp`; the proof does not use `depth = log`.

## §4 — the real powers

For `x > 0`, `r ↦ x ^ r` is a reading (`powReading`: `rpow_zero`, `rpow_add`), monotone in `r` for
`x ≥ 1` (`powReading_monotone`) and antitone for `x ≤ 1` (`powReading_antitone`), so
`depth (x ^ r) = r · depth x` (`depth_rpow`). With `rungDepth > 0`, `depth ((1 / rungDepth) ^ w) = −(w · depth rungDepth)`
(`depth_of_the_inverse_rung_power`), and since `rungDepth = systole`
(`TheHalvingTowersReadTheHalfTurnAndTheRung.rungDepth_eq_systole`) the same holds with `systole`, the
convergent shadow (`depth_of_the_inverse_systole_power`).

## §5 — capstone

`the_depth_reads_a_reading_as_coordinate_times_rate` collects (i)–(v); the `systole` form is the shadow
corollary and stays outside it.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.EIsTheScaleOfUnitDepth
import RET.Convergence.TheCircleForcesTheWindingReading
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection

namespace RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate

open RET.Convergence.EIsTheScaleOfUnitDepth
  (depth depth_mul depth_one depth_le_iff depth_phi_sq_is_the_rung_depth)
open RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung
  (rungDepth rungDepth_pos rungDepth_eq_systole)
open RET.Convergence.TheCircleForcesTheWindingReading (directed_additive_is_linear)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (Reading scaleReading)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress scaleAddress_strictMono)

/-! ## §1 — the depth of an inverse -/

/-- **F — the depth of an inverse is minus the depth.** -/
theorem depth_inv {x : ℝ} (hx : 0 < x) : depth x⁻¹ = -depth x := by
  have h := depth_mul hx (inv_pos.mpr hx)
  rw [mul_inv_cancel₀ hx.ne', depth_one] at h
  linarith

/-! ## §2 — the depth of a reading -/

/-- **F — every reading of the line is positive.** -/
theorem reading_pos (R : Reading ℝ ℝ) (r : ℝ) : 0 < R.read r := by
  have h1 : R.read r = R.read (r / 2) * R.read (r / 2) := by
    rw [← R.compose]; congr 1; ring
  have h2 : R.read r * R.read (-r) = 1 := by
    rw [← R.compose, add_neg_cancel, R.identity]
  have hne : R.read r ≠ 0 := fun h => by
    rw [h, zero_mul] at h2; exact zero_ne_one h2
  have hnn : 0 ≤ R.read r := by rw [h1]; exact mul_self_nonneg _
  exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- The depth of a reading, as an additive map of its coordinate. -/
noncomputable def depthHom (R : Reading ℝ ℝ) : ℝ →+ ℝ where
  toFun r := depth (R.read r)
  map_zero' := by simp only [R.identity, depth_one]
  map_add' r r' := by
    show depth (R.read (r + r')) = depth (R.read r) + depth (R.read r')
    rw [R.compose, depth_mul (reading_pos R r) (reading_pos R r')]

/-- **F — a directed reading has a directed depth.** -/
theorem depthHom_directed (R : Reading ℝ ℝ) (hdir : Monotone R.read ∨ Antitone R.read) :
    Monotone (depthHom R) ∨ Antitone (depthHom R) := by
  rcases hdir with hm | ha
  · exact Or.inl fun a b hab =>
      (depth_le_iff (reading_pos R a) (reading_pos R b)).mpr (hm hab)
  · exact Or.inr fun a b hab =>
      (depth_le_iff (reading_pos R b) (reading_pos R a)).mpr (ha hab)

/-- **F — THE DEPTH READS A DIRECTED READING AS COORDINATE TIMES RATE.** -/
theorem the_depth_of_a_reading (R : Reading ℝ ℝ) (hdir : Monotone R.read ∨ Antitone R.read)
    (r : ℝ) : depth (R.read r) = r * depth (R.read 1) :=
  directed_additive_is_linear (depthHom R) (depthHom_directed R hdir) r

/-! ## §3 — the radial ruler -/

/-- **F — the depth of the radial ruler at `r` is `r · rungDepth`.** -/
theorem the_depth_of_the_radial_ruler (r : ℝ) : depth (scaleAddress r) = r * rungDepth := by
  have h := the_depth_of_a_reading scaleReading (Or.inl scaleAddress_strictMono.monotone) r
  have h1 : scaleReading.read 1 = phi ^ 2 :=
    RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_one
  rw [h1, depth_phi_sq_is_the_rung_depth.1] at h
  exact h

/-! ## §4 — the real powers -/

/-- The real powers of a positive scale, as a reading of the exponent. -/
noncomputable def powReading {x : ℝ} (hx : 0 < x) : Reading ℝ ℝ where
  read r := x ^ r
  identity := Real.rpow_zero x
  compose r r' := Real.rpow_add hx r r'

/-- **F — the power reading of a scale at least `1` is monotone.** -/
theorem powReading_monotone {x : ℝ} (hx : 0 < x) (h : 1 ≤ x) : Monotone (powReading hx).read :=
  fun _ _ hab => Real.rpow_le_rpow_of_exponent_le h hab

/-- **F — the power reading of a scale at most `1` is antitone.** -/
theorem powReading_antitone {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : Antitone (powReading hx).read :=
  fun _ _ hab => Real.rpow_le_rpow_of_exponent_ge hx h hab

/-- **F — the power reading is directed.** -/
theorem powReading_directed {x : ℝ} (hx : 0 < x) :
    Monotone (powReading hx).read ∨ Antitone (powReading hx).read := by
  rcases le_total 1 x with h | h
  · exact Or.inl (powReading_monotone hx h)
  · exact Or.inr (powReading_antitone hx h)

/-- **F — `depth (x ^ r) = r · depth x`**, for every real `r`. -/
theorem depth_rpow {x : ℝ} (hx : 0 < x) (r : ℝ) : depth (x ^ r) = r * depth x := by
  have h := the_depth_of_a_reading (powReading hx) (powReading_directed hx) r
  simpa [powReading, Real.rpow_one] using h

/-- **F — `depth ((1 / rungDepth) ^ w) = −(w · depth rungDepth)`**: `depth_rpow` at the number
`1 / rungDepth`. -/
theorem depth_of_the_inverse_rung_power (w : ℝ) :
    depth ((1 / rungDepth) ^ w) = -(w * depth rungDepth) := by
  rw [depth_rpow (one_div_pos.mpr rungDepth_pos), one_div, depth_inv rungDepth_pos]
  ring

/-- **F (shadow) — the same, with `systole = 2 log φ`**, via `rungDepth_eq_systole`. -/
theorem depth_of_the_inverse_systole_power (w : ℝ) :
    depth ((1 / systole) ^ w) = -(w * depth systole) := by
  rw [← rungDepth_eq_systole]
  exact depth_of_the_inverse_rung_power w

/-! ## §5 — capstone -/

/-- **F (capstone) — the depth reads a reading as coordinate times rate.**
(i) The depth of an inverse is minus the depth.
(ii) Every reading of the line is positive, and a directed one has depth `r · depth (R.read 1)` at
coordinate `r`.
(iii) The radial ruler at `r` has depth `r · rungDepth`.
(iv) `depth (x ^ r) = r · depth x` for `x > 0` and every real `r`.
(v) `depth ((1 / rungDepth) ^ w) = −(w · depth rungDepth)`. -/
theorem the_depth_reads_a_reading_as_coordinate_times_rate :
    (∀ x : ℝ, 0 < x → depth x⁻¹ = -depth x) ∧
    (∀ (R : Reading ℝ ℝ) (r : ℝ), 0 < R.read r) ∧
    (∀ (R : Reading ℝ ℝ), (Monotone R.read ∨ Antitone R.read) →
      ∀ r, depth (R.read r) = r * depth (R.read 1)) ∧
    (∀ r : ℝ, depth (scaleAddress r) = r * rungDepth) ∧
    (∀ x : ℝ, 0 < x → ∀ r : ℝ, depth (x ^ r) = r * depth x) ∧
    (∀ w : ℝ, depth ((1 / rungDepth) ^ w) = -(w * depth rungDepth)) :=
  ⟨fun _ hx => depth_inv hx, reading_pos, the_depth_of_a_reading, the_depth_of_the_radial_ruler,
   fun _ hx r => depth_rpow hx r, depth_of_the_inverse_rung_power⟩

/-! ## Axiom footprint -/

#print axioms depth_inv
#print axioms reading_pos
#print axioms the_depth_of_a_reading
#print axioms the_depth_of_the_radial_ruler
#print axioms depth_rpow
#print axioms depth_of_the_inverse_rung_power
#print axioms depth_of_the_inverse_systole_power
#print axioms the_depth_reads_a_reading_as_coordinate_times_rate

end RET.Convergence.TheDepthReadsAReadingAsCoordinateTimesRate
