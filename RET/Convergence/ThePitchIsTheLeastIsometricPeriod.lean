/-
Copyright (c) 2026 RET program. GPL-3.0.

# ThePitchIsTheLeastIsometricPeriod — the spiral reading's isometric periods are exactly the integer
  multiples of the pitch, which are exactly the return's isometric displacements; the pitch is the
  least positive one, and it is the displacement of one forward step; and a depth-2 element squares to
  an element of zero central part exactly when its central part squared equals the pairing of its pure
  part

## §1 — the isometric periods

`spiralRead z = exp (systole · z)` (`BridgeCompositionIsProduct.spiralRead`) returns to `1` exactly on
`ℤ · (pitch · i)` (`spiralRead_eq_one_iff`). A real `κ` is an **isometric period** when
`spiralRead (z + κ i) = spiralRead z` for every `z`. Since the reading turns sums into products and
never vanishes,

  > `isometric_period_iff` — `κ` is an isometric period exactly when `κ = n · pitch` for an integer
  > `n`,

that is, exactly when `κ ∈ AddSubgroup.zmultiples pitch` (`isometric_period_iff_lattice`), which by
`TheReturnClosesTheIsometricRegister.range_isoCoord_eq_lattice` is exactly the set of the return's
isometric displacements `isoCoord g` (`isometric_periods_are_the_return_displacements`).

## §2 — the pitch is the least one

  > `pitch_is_the_least_isometric_period` — for `κ > 0`: `κ` is an isometric period and no positive
  > isometric period is smaller **iff** `κ = pitch`.

One forward step of the return displaces the isometric coordinate by exactly that least period
(`one_forward_step_is_the_least_period`, from `TheReturnClosesTheIsometricRegister.isoCoord_fwd`).

## §3 — the null condition at depth 2

By `TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge.square_splits_central_and_pairing`,
the central part of `x · x` for `x = ⟨⟨a, b⟩, ⟨c, d⟩⟩` is `a² − pairing v v` with `v = pureQ b c d`. So

  > `null_iff_square_has_zero_central_part` — `(x · x).re.re = 0 ↔ a² = b² + c² + d²`,

which is `a² = pairing v v` (`null_iff_central_squared_is_the_pairing`).

0-sorry, no `native_decide`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Convergence.TheReturnClosesTheIsometricRegister
import RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ThePitchIsTheLeastIsometricPeriod

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead spiralRead_add spiralRead_eq_one_iff pitch pitch_pos)
open RET.Convergence.TheReturnClosesTheIsometricRegister
  (isoCoord isoCoord_fwd range_isoCoord_eq_lattice)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (CD)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (pureQ)
open RET.Convergence.TheSymmetricPartIsThePairingAndTheAntisymmetricPartIsTheBridge
  (pairing pairing_pure square_splits_central_and_pairing)

/-! ## §1 — the isometric periods -/

/-- `κ` is an **isometric period** of the spiral reading. -/
def IsometricPeriod (κ : ℝ) : Prop := ∀ z : ℂ, spiralRead (z + κ * Complex.I) = spiralRead z

theorem spiralRead_ne_zero (z : ℂ) : spiralRead z ≠ 0 := by
  unfold spiralRead; exact Complex.exp_ne_zero _

/-- **F — `κ` is an isometric period exactly when the reading returns to `1` at `κ i`.** -/
theorem isometric_period_iff_return (κ : ℝ) :
    IsometricPeriod κ ↔ spiralRead (κ * Complex.I) = 1 := by
  constructor
  · intro h
    have h0 := h 0
    rw [zero_add] at h0
    rw [h0]; unfold spiralRead; simp
  · intro h z
    rw [spiralRead_add, h, mul_one]

/-- **F — THE ISOMETRIC PERIODS ARE EXACTLY THE INTEGER MULTIPLES OF THE PITCH.** -/
theorem isometric_period_iff (κ : ℝ) : IsometricPeriod κ ↔ ∃ n : ℤ, κ = n * pitch := by
  rw [isometric_period_iff_return, spiralRead_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : ((κ : ℂ)) = (n : ℂ) * (pitch : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero (by rw [hn]; ring)
    exact_mod_cast h
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]; push_cast; ring

/-- **F — so they are the lattice `pitch · ℤ`.** -/
theorem isometric_period_iff_lattice (κ : ℝ) :
    IsometricPeriod κ ↔ κ ∈ AddSubgroup.zmultiples pitch := by
  rw [isometric_period_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, by rw [zsmul_eq_mul]⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by rw [zsmul_eq_mul]⟩

/-- **F — THE ISOMETRIC PERIODS ARE EXACTLY THE RETURN'S ISOMETRIC DISPLACEMENTS.** -/
theorem isometric_periods_are_the_return_displacements {α : Type} (κ : ℝ) :
    IsometricPeriod κ ↔ κ ∈ Set.range (isoCoord : GenC α → ℝ) := by
  rw [isometric_period_iff_lattice, range_isoCoord_eq_lattice]; rfl

/-! ## §2 — the pitch is the least one -/

/-- **F — the pitch is an isometric period.** -/
theorem pitch_is_a_period : IsometricPeriod pitch :=
  (isometric_period_iff pitch).mpr ⟨1, by push_cast; ring⟩

/-- **F — every positive isometric period is at least the pitch.** -/
theorem pitch_le_of_period (κ : ℝ) (hκ : 0 < κ) (h : IsometricPeriod κ) : pitch ≤ κ := by
  obtain ⟨n, rfl⟩ := (isometric_period_iff κ).mp h
  have hp := pitch_pos
  have hn : (0 : ℝ) < n := by
    by_contra hc
    have hc' : (n : ℝ) ≤ 0 := not_lt.mp hc
    nlinarith
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  nlinarith

/-- **F — THE PITCH IS THE LEAST POSITIVE ISOMETRIC PERIOD.** For `κ > 0`: `κ` is an isometric period
and no positive isometric period is smaller exactly when `κ = pitch`. -/
theorem pitch_is_the_least_isometric_period (κ : ℝ) (hκ : 0 < κ) :
    ((∀ z : ℂ, spiralRead (z + κ * Complex.I) = spiralRead z) ∧
      ∀ κ' : ℝ, 0 < κ' → (∀ z : ℂ, spiralRead (z + κ' * Complex.I) = spiralRead z) → κ ≤ κ') ↔
    κ = pitch := by
  constructor
  · rintro ⟨hp, hmin⟩
    exact le_antisymm (hmin pitch pitch_pos pitch_is_a_period) (pitch_le_of_period κ hκ hp)
  · rintro rfl
    exact ⟨pitch_is_a_period, fun κ' hκ' h => pitch_le_of_period κ' hκ' h⟩

/-- **F — ONE FORWARD STEP DISPLACES THE ISOMETRIC COORDINATE BY THE LEAST PERIOD.** -/
theorem one_forward_step_is_the_least_period {α : Type} (L : TowerLevel) (x : GenC α) :
    IsometricPeriod (isoCoord (GenC.fwd L x) - isoCoord x) ∧
    isoCoord (GenC.fwd L x) - isoCoord x = pitch := by
  have h : isoCoord (GenC.fwd L x) - isoCoord x = pitch := by rw [isoCoord_fwd]; ring
  exact ⟨h ▸ pitch_is_a_period, h⟩

/-! ## §3 — the null condition at depth 2 -/

/-- **F — A DEPTH-2 ELEMENT SQUARES TO ZERO CENTRAL PART EXACTLY WHEN `a² = b² + c² + d²`.** -/
theorem null_iff_square_has_zero_central_part (a b c d : ℝ) :
    ((⟨⟨a, b⟩, ⟨c, d⟩⟩ : CD (CD ℝ)) * ⟨⟨a, b⟩, ⟨c, d⟩⟩).re.re = 0 ↔ a ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [square_splits_central_and_pairing, pairing_pure]
  constructor <;> intro h <;> nlinarith [h]

/-- **F — that is, exactly when its central part squared is the pairing of its pure part with
itself.** -/
theorem null_iff_central_squared_is_the_pairing (a b c d : ℝ) :
    ((⟨⟨a, b⟩, ⟨c, d⟩⟩ : CD (CD ℝ)) * ⟨⟨a, b⟩, ⟨c, d⟩⟩).re.re = 0 ↔
      a ^ 2 = pairing (pureQ b c d) (pureQ b c d) := by
  rw [square_splits_central_and_pairing, sub_eq_zero]

/-! ## §4 — capstone -/

/-- **F (capstone) — the pitch is the least isometric period.**

(i) The spiral reading's isometric periods are exactly the integer multiples of the pitch, and these
are exactly the return's isometric displacements.
(ii) The pitch is the least positive isometric period, and one forward step of the return displaces
the isometric coordinate by it.
(iii) A depth-2 element squares to zero central part exactly when `a² = b² + c² + d²`, which is its
central part squared equalling the pairing of its pure part. -/
theorem the_pitch_is_the_least_isometric_period :
    (∀ κ : ℝ, IsometricPeriod κ ↔ ∃ n : ℤ, κ = n * pitch) ∧
    (∀ κ : ℝ, IsometricPeriod κ ↔ κ ∈ Set.range (isoCoord : GenC Empty → ℝ)) ∧
    (∀ κ : ℝ, 0 < κ →
      (((∀ z : ℂ, spiralRead (z + κ * Complex.I) = spiralRead z) ∧
        ∀ κ' : ℝ, 0 < κ' → (∀ z : ℂ, spiralRead (z + κ' * Complex.I) = spiralRead z) → κ ≤ κ') ↔
      κ = pitch)) ∧
    (∀ (L : TowerLevel) (x : GenC Empty), isoCoord (GenC.fwd L x) - isoCoord x = pitch) ∧
    (∀ a b c d : ℝ, ((⟨⟨a, b⟩, ⟨c, d⟩⟩ : CD (CD ℝ)) * ⟨⟨a, b⟩, ⟨c, d⟩⟩).re.re = 0 ↔
      a ^ 2 = b ^ 2 + c ^ 2 + d ^ 2) ∧
    (∀ a b c d : ℝ, ((⟨⟨a, b⟩, ⟨c, d⟩⟩ : CD (CD ℝ)) * ⟨⟨a, b⟩, ⟨c, d⟩⟩).re.re = 0 ↔
      a ^ 2 = pairing (pureQ b c d) (pureQ b c d)) :=
  ⟨isometric_period_iff, isometric_periods_are_the_return_displacements,
   pitch_is_the_least_isometric_period, fun L x => (one_forward_step_is_the_least_period L x).2,
   null_iff_square_has_zero_central_part, null_iff_central_squared_is_the_pairing⟩

/-! ## Axiom footprint -/

#print axioms spiralRead_ne_zero
#print axioms isometric_period_iff_return
#print axioms isometric_period_iff
#print axioms isometric_period_iff_lattice
#print axioms isometric_periods_are_the_return_displacements
#print axioms pitch_is_a_period
#print axioms pitch_le_of_period
#print axioms pitch_is_the_least_isometric_period
#print axioms one_forward_step_is_the_least_period
#print axioms null_iff_square_has_zero_central_part
#print axioms null_iff_central_squared_is_the_pairing
#print axioms the_pitch_is_the_least_isometric_period

end RET.Convergence.ThePitchIsTheLeastIsometricPeriod
