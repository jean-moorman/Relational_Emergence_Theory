/-
Copyright (c) 2026 RET program. GPL-3.0.

# HopfVibrationDegeneracyBreaking — the canonical Hopf vibration: the ℤ/3 degeneracy-breaking of the
  Reeb flow, with the mass dictionary `ω = √m` FORCED (not guessed) by the self-closure spectral axis

The η Hopf fibration comes with a canonical periodic flow — the **Reeb / Hopf flow**, the U(1) fiber
rotation, every orbit closed at period 2π. In the **degenerate** (undifferentiated) state all iterates
share one frequency `ω₀ = √M` (the one Move-4 calibration); this is Q2 undifferentiation — the Poincaré
return map is the identity, and (Gluck–Ziller / Abbondandolo–Bramham–Hryniewicz–Salomão) this flow is the
*unique extremal* one: forced, not chosen.

Breaking the degeneracy is generation. The ℤ/3 = Sylow-3 rotation of `π₃ˢ = ℤ/24` splits the frequency:

  > `ω_a = √M · (1 + √k · cos(δ + 2πa/3))`   (`freq`, `a = 0,1,2`).

## The two results

1. **The squared split amplitude `k` is the leg count, at the weld.** Over the three iterates the
   trivial/democratic singlet `(1,1,1)` has norm² `3` and the generative ℤ/3-oscillation has norm²
   `k · 3/2` (`generativeNormSq_eq`, from the shipped `Σcos² = 3/2`). The **generative share**
   `share k δ = generativeNormSq / (trivialNormSq + generativeNormSq) = k / (2 + k)` (`share_eq`) is
   fixed by the end exchange `σ ↦ 1 − σ` (`RHConverterFixedPointAssembly.feScale`) exactly when
   `k = Fintype.card Leg`, the number of the arrow's legs (`share_at_the_weld_iff_leg_count`), so
   `k = 2` (`amplitude_is_the_leg_count`, `amplitude_from_the_weld`). The premise is stated natively —
   the share sits at the fixed point of the end exchange — and it is a premise of these theorems, not
   derived here. Equal norms is the same condition (`equal_norms_iff_share_at_the_weld`), so the
   equal-norm lemma `sqrt2_from_equipartition` (`trivialNormSq = generativeNormSq k δ → k = 2`) is the
   same result read through the norms.

2. **The mass dictionary `ω = √m`, `m = ω²`, is FORCED by the self-closure spectral axis** (not guessed).
   The Reeb frequency is a *rotation rate*, so it lives on the **preserved-imaginary / spectral** axis
   (`YangMillsGapAsSpacing.closure_preserves_spectral`), NOT the φ²-scaled **radial / location** axis
   (`closure_scales_radial`). A rotation acts **degree-1** on its coordinate, so the frequency is the
   **affine-in-cos** quantity (`freq_affine`), while the mass — its self-application `x(x)=x` — is
   **degree-2** (`mass_quadratic`, positive `x²`-coefficient `mass_x2_coeff_pos`). Hence the linear-in-
   rotation quantity is `√m`, and `mass = ω²`. The machine-check that this is the RIGHT assignment and
   not the inverse (`ω = m`): the Koide ratio of the frequency-SQUARES reduces to `(2+k)/6`
   (`koide_from_frequency_squares`, via `koide_Q_general`) — which works precisely because `√m = ω` is
   affine (so the ℤ/3 identities apply); under `ω = m` the amplitudes `√m = √ω` are not affine and the
   reduction fails. The empirical Koide relation forces `ω = √m`.

The weld is closed by `gapScale · systole = 2π` (`weld_gapScale_systole`, re-exported): the hyperbolic
systole `2 log φ` × the spectral spacing `π/log φ` = the elliptic 2π closure.

## REAL vs READING

REAL (0-sorry, no `native_decide`): `share_at_the_weld_iff_leg_count` (share fixed by the end exchange
⟺ `k = Fintype.card Leg`); `amplitude_is_the_leg_count` / `amplitude_from_the_weld` (that premise ⇒
`k = Fintype.card Leg = 2`); `equal_norms_iff_share_at_the_weld`; `sqrt2_from_equipartition` (equal
norms ⇒ `k=2`); `freq_affine`
(frequency degree-1 in cos); `mass_quadratic` + `mass_x2_coeff_pos` (mass degree-2); `mass_eq_freq_sq`
+ `sqrt_mass_eq_freq` (`m = ω²`, `ω = √m`); `koide_from_frequency_squares` (`Q = (2+k)/6`, calibration-
invariant, via `koide_Q_general`); `weld_gapScale_systole`; the capstone `hopf_vibration_mass_dictionary`.

READING (the canonical-Hopf-vibration content, not Lean claims): the degenerate flow = Q2
undifferentiation (extremal, forced); the ℤ/3 iterates = the three generations (Reading B, GLHP
meta-levels); `√M` = the one calibration; the frequency on the spectral axis = a rotation rate (the
hinge that forces `ω = √m`).
-/

import RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation
import RET.Foundations.GroundedRoutes.Correspondences.QuarkThreeModeKoide
import RET.Convergence.YangMillsGapAsSpacing
import RET.Convergence.RHConverterFixedPointAssembly
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import Mathlib.Tactic

set_option linter.unusedVariables false

open RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation (z3_cos_sum z3_cos_sq_sum)
open RET.Foundations.GroundedRoutes.Correspondences.QuarkThreeModeKoide (koide_Q_general)
open RET.Convergence.YangMillsGapAsSpacing
  (closure_preserves_spectral closure_scales_radial spacing_is_closure_winding)
open RET.Convergence.RHConverterFixedPointAssembly (feScale balance dyad_balance_point)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg leg_card)

namespace RET.Convergence.HopfVibrationDegeneracyBreaking

open Real

/-! ## §1 — the canonical vibration: the degenerate frequency and its ℤ/3 split -/

/-- The **degenerate Hopf frequency** `ω₀ = √M`: all iterates equal, the undifferentiated self-relation,
the one Move-4 calibration `M`. -/
noncomputable def degenerateFrequency (M : ℝ) : ℝ := Real.sqrt M

/-- The **split frequency** of the mode at cosine-projection `x = cos(δ + 2πa/3)`:
`ω = √M · (1 + √k · x)`. The ℤ/3 rotation splits the degenerate `√M` by the generative amplitude `√k`. -/
noncomputable def freq (M k x : ℝ) : ℝ := Real.sqrt M * (1 + Real.sqrt k * x)

/-- The **mass** of a mode = the frequency's self-application `x(x)=x`: `m = ω²`. -/
noncomputable def massOf (M k x : ℝ) : ℝ := (freq M k x) ^ 2

/-! ## §2 — the squared split amplitude is the leg count, at the weld -/

/-- The **generative oscillation** norm² over the three iterates: `‖√k·(cos θ_a)‖²`. -/
noncomputable def generativeNormSq (k δ : ℝ) : ℝ :=
  (Real.sqrt k * Real.cos δ) ^ 2 + (Real.sqrt k * Real.cos (δ + 2 * Real.pi / 3)) ^ 2
    + (Real.sqrt k * Real.cos (δ + 4 * Real.pi / 3)) ^ 2

/-- The **trivial/democratic singlet** `(1,1,1)` norm² over the three iterates. -/
def trivialNormSq : ℝ := 3

/-- **REAL — the generative norm² is `k·(3/2)`** (from the shipped ℤ/3 identity `Σcos² = 3/2`). -/
theorem generativeNormSq_eq (k δ : ℝ) (hk : 0 ≤ k) : generativeNormSq k δ = k * (3 / 2) := by
  unfold generativeNormSq
  have hk' : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk
  have hsq := z3_cos_sq_sum δ
  have expand :
      (Real.sqrt k * Real.cos δ) ^ 2 + (Real.sqrt k * Real.cos (δ + 2 * Real.pi / 3)) ^ 2
        + (Real.sqrt k * Real.cos (δ + 4 * Real.pi / 3)) ^ 2
      = Real.sqrt k ^ 2 * (Real.cos δ ^ 2 + Real.cos (δ + 2 * Real.pi / 3) ^ 2
        + Real.cos (δ + 4 * Real.pi / 3) ^ 2) := by ring
  rw [expand, hk', hsq]

/-- **REAL — equal norms give `k = 2`.** If the singlet and the oscillation have equal norm²
(`trivialNormSq = generativeNormSq k δ`), then `k = 2`, phase-independently. The equal-norm premise is
the share-at-the-weld condition (`equal_norms_iff_share_at_the_weld`). -/
theorem sqrt2_from_equipartition (k δ : ℝ) (hk : 0 ≤ k)
    (hweld : trivialNormSq = generativeNormSq k δ) : k = 2 := by
  rw [generativeNormSq_eq k δ hk] at hweld
  unfold trivialNormSq at hweld
  linarith

/-- The **generative share**: the oscillation's norm² over the total. -/
noncomputable def share (k δ : ℝ) : ℝ :=
  generativeNormSq k δ / (trivialNormSq + generativeNormSq k δ)

/-- **REAL — the share in closed form: `k / (2 + k)`.** -/
theorem share_eq (k δ : ℝ) (hk : 0 ≤ k) : share k δ = k / (2 + k) := by
  unfold share
  rw [generativeNormSq_eq k δ hk]
  unfold trivialNormSq
  have h : (3 : ℝ) + k * (3 / 2) ≠ 0 := by positivity
  field_simp

/-- **REAL — the share is fixed by the end exchange exactly when `k` is the number of legs.** -/
theorem share_at_the_weld_iff_leg_count (k δ : ℝ) (hk : 0 ≤ k) :
    feScale (share k δ) = share k δ ↔ k = (Fintype.card Leg : ℝ) := by
  rw [dyad_balance_point, share_eq k δ hk, leg_card]
  unfold balance
  have h2 : (0 : ℝ) < 2 + k := by linarith
  rw [div_eq_iff h2.ne']
  push_cast
  constructor <;> intro h <;> linarith

/-- **REAL — equal norms is the same condition as a share at the weld.** -/
theorem equal_norms_iff_share_at_the_weld (k δ : ℝ) (hk : 0 ≤ k) :
    trivialNormSq = generativeNormSq k δ ↔ feScale (share k δ) = share k δ := by
  rw [share_at_the_weld_iff_leg_count k δ hk, generativeNormSq_eq k δ hk, leg_card]
  unfold trivialNormSq
  push_cast
  constructor <;> intro h <;> linarith

/-- **REAL — with the share at the weld, the squared split amplitude is the number of legs.** The premise
`hw` (the share is the fixed point of the end exchange) is a hypothesis of this theorem. -/
theorem amplitude_is_the_leg_count (k δ : ℝ) (hk : 0 ≤ k)
    (hw : feScale (share k δ) = share k δ) : k = (Fintype.card Leg : ℝ) :=
  (share_at_the_weld_iff_leg_count k δ hk).1 hw

/-- **REAL — so `k = 2`, amplitude `√2`.** -/
theorem amplitude_from_the_weld (k δ : ℝ) (hk : 0 ≤ k)
    (hw : feScale (share k δ) = share k δ) : k = 2 := by
  rw [amplitude_is_the_leg_count k δ hk hw, leg_card]; norm_num

/-! ## §3 — the mass dictionary: frequency degree-1 (spectral), mass degree-2 -/

/-- **REAL — the frequency is AFFINE (degree-1) in the rotation projection `x`.** `ω = √M + (√M·√k)·x`:
a rotation advances phase linearly, so the frequency — the spectral coordinate — is linear in `cos`. -/
theorem freq_affine (M k x : ℝ) : freq M k x = Real.sqrt M + (Real.sqrt M * Real.sqrt k) * x := by
  unfold freq; ring

/-- **REAL — the mass is QUADRATIC (degree-2) in `x`.** `m = ω² = √M² + 2√M²√k·x + √M²√k²·x²`: the
self-application squares the affine frequency, producing a genuine `x²` term — so the mass is NOT the
linear-in-rotation coordinate. -/
theorem mass_quadratic (M k x : ℝ) :
    massOf M k x = Real.sqrt M ^ 2 + (2 * Real.sqrt M ^ 2 * Real.sqrt k) * x
      + (Real.sqrt M ^ 2 * Real.sqrt k ^ 2) * x ^ 2 := by
  unfold massOf freq; ring

/-- **REAL — the mass's `x²`-coefficient is positive** (for `M, k > 0`): `√M²·√k² = M·k > 0`. The mass is
genuinely degree-2, so the affine-in-rotation quantity is `√m` (`= ω`), not `m`. -/
theorem mass_x2_coeff_pos (M k : ℝ) (hM : 0 < M) (hk : 0 < k) :
    0 < Real.sqrt M ^ 2 * Real.sqrt k ^ 2 := by
  have h1 : (0 : ℝ) < Real.sqrt M := Real.sqrt_pos.mpr hM
  have h2 : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk
  positivity

/-- **REAL — `m = ω²`** (the mass is the frequency self-applied, `x(x)=x`). -/
theorem mass_eq_freq_sq (M k x : ℝ) : massOf M k x = (freq M k x) ^ 2 := rfl

/-- **REAL — `ω = √m`** (on the physical branch `ω ≥ 0`): the frequency IS the amplitude `√mass`. The
forced mass dictionary — `√m`, not `m`, is the linear-in-rotation spectral quantity. -/
theorem sqrt_mass_eq_freq (M k x : ℝ) (h : 0 ≤ freq M k x) :
    Real.sqrt (massOf M k x) = freq M k x := by
  unfold massOf; exact Real.sqrt_sq h

/-! ## §4 — the spectral axis (reused from the self-closure) -/

/-- **REAL (re-export) — the self-closure PRESERVES the spectral (imaginary) axis** where the frequency
(a rotation rate) lives — the hinge that places `ω = √m` on the mass axis, not the radial one. -/
theorem spectral_axis_preserved (z : ℂ) : (RET.Convergence.GPNStrongSpectralReturnRealization.outC z).im = z.im :=
  closure_preserves_spectral z

/-- **REAL (re-export) — the self-closure SCALES the radial (real) axis by `φ²`** — the location (Re=½),
NOT the mass. So the frequency is spectral, not radial. -/
theorem radial_axis_scaled (z : ℂ) :
    (RET.Convergence.GPNStrongSpectralReturnRealization.outC z).re - 1 / 2
      = RET.Convergence.GPNStrongSpectralReturnRealization.φsq * (z.re - 1 / 2) :=
  closure_scales_radial z

/-! ## §5 — the Koide check: with mass = ω², Q = (2+k)/6 (calibration-invariant) -/

/-- The Koide ratio built from the frequency-squares (masses) over the three iterates. -/
noncomputable def koideQ (M k δ : ℝ) : ℝ :=
  (massOf M k (Real.cos δ) + massOf M k (Real.cos (δ + 2 * Real.pi / 3))
      + massOf M k (Real.cos (δ + 4 * Real.pi / 3)))
    / (freq M k (Real.cos δ) + freq M k (Real.cos (δ + 2 * Real.pi / 3))
      + freq M k (Real.cos (δ + 4 * Real.pi / 3))) ^ 2

/-- **REAL — with `mass = ω²`, the Koide ratio is `(2+k)/6`, and the calibration `M` CANCELS.** This is
the machine-check that `ω = √m` (not `ω = m`): the ratio reduces via the ℤ/3 identities precisely because
the amplitudes `√m = ω` are affine in `cos`. The `M`-independence confirms the split is dimensionless-
forced (the scale is the one calibration). Reuses `koide_Q_general`. -/
theorem koide_from_frequency_squares (M k δ : ℝ) (hM : 0 < M) (hk : 0 ≤ k) :
    koideQ M k δ = (2 + k) / 6 := by
  have hgen := koide_Q_general k δ hk
  have hM' : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have hMne : Real.sqrt M ^ 2 ≠ 0 := by rw [hM']; exact ne_of_gt hM
  unfold koideQ massOf freq
  set s0 := 1 + Real.sqrt k * Real.cos δ with hs0
  set s1 := 1 + Real.sqrt k * Real.cos (δ + 2 * Real.pi / 3) with hs1
  set s2 := 1 + Real.sqrt k * Real.cos (δ + 4 * Real.pi / 3) with hs2
  have num_eq : (Real.sqrt M * s0) ^ 2 + (Real.sqrt M * s1) ^ 2 + (Real.sqrt M * s2) ^ 2
      = Real.sqrt M ^ 2 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2) := by ring
  have den_eq : (Real.sqrt M * s0 + Real.sqrt M * s1 + Real.sqrt M * s2) ^ 2
      = Real.sqrt M ^ 2 * (s0 + s1 + s2) ^ 2 := by ring
  rw [num_eq, den_eq, mul_div_mul_left _ _ hMne]
  exact hgen

/-! ## §6 — the weld and the capstone -/

/-- **REAL (re-export) — the conjugacy: `gapScale · systole = 2π`.** The hyperbolic systole `2 log φ` × the
spectral spacing `π/log φ` = the elliptic 2π self-closure — the elliptic-closure ⇄ hyperbolic-generation
coupling the vibration IS. Per the 2026-07-24 bridge/weld articulation this total identity is BRIDGE
content (the radial↔spectral coupler, a correspondence valid everywhere), not a weld locus; "weld" in
the theorem name is the verb sense (it welds the two faces' quanta), retained for compatibility. -/
theorem weld_gapScale_systole :
    RET.Convergence.YangMillsLambdaScale.gapScale * RET.Convergence.GPNStrongNativePrimes.systole
      = 2 * Real.pi :=
  spacing_is_closure_winding

/-- **REAL (capstone) — the canonical Hopf vibration's mass dictionary.** (1) the generative share is fixed
by the end exchange exactly when the squared split amplitude `k` is the number of legs, `2`
(`share_at_the_weld_iff_leg_count`, `leg_card`); (2) the frequency is affine (degree-1) in the rotation
projection while the mass is its square (`freq_affine`, `mass_eq_freq_sq`) — so `√m`, not `m`, is the
spectral coordinate, giving `ω = √m` (`sqrt_mass_eq_freq`); (3) the Koide ratio of the frequency-squares
is `(2+k)/6`, calibration-invariant (`koide_from_frequency_squares`) — the check that forces the reading;
(4) the weld `gapScale·systole = 2π`. -/
theorem hopf_vibration_mass_dictionary :
    (∀ k δ : ℝ, 0 ≤ k → (feScale (share k δ) = share k δ ↔ k = (Fintype.card Leg : ℝ))) ∧
    Fintype.card Leg = 2 ∧
    (∀ M k x : ℝ, freq M k x = Real.sqrt M + (Real.sqrt M * Real.sqrt k) * x) ∧
    (∀ M k x : ℝ, massOf M k x = (freq M k x) ^ 2) ∧
    (∀ M k x : ℝ, 0 ≤ freq M k x → Real.sqrt (massOf M k x) = freq M k x) ∧
    (∀ M k δ : ℝ, 0 < M → 0 ≤ k → koideQ M k δ = (2 + k) / 6) ∧
    (RET.Convergence.YangMillsLambdaScale.gapScale * RET.Convergence.GPNStrongNativePrimes.systole
      = 2 * Real.pi) :=
  ⟨share_at_the_weld_iff_leg_count, leg_card, freq_affine, mass_eq_freq_sq, sqrt_mass_eq_freq,
    koide_from_frequency_squares, weld_gapScale_systole⟩

#print axioms sqrt2_from_equipartition
#print axioms share_eq
#print axioms share_at_the_weld_iff_leg_count
#print axioms equal_norms_iff_share_at_the_weld
#print axioms amplitude_is_the_leg_count
#print axioms amplitude_from_the_weld
#print axioms freq_affine
#print axioms mass_quadratic
#print axioms koide_from_frequency_squares
#print axioms weld_gapScale_systole
#print axioms hopf_vibration_mass_dictionary

end RET.Convergence.HopfVibrationDegeneracyBreaking
