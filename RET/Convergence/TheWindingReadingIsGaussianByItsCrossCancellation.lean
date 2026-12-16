/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWindingReadingIsGaussianByItsCrossCancellation — a function of the winding whose readings of the
  forward and return composites of two windings add to twice the readings of the two (the
  parallelogram law: the cross terms cancel) and which is directed on the non-negative windings is
  `q 1 · y²`; so if the unit-scale log of a winding reading has that property, the bridge-squared clause
  of `TheCircleForcesTheWindingReading.RulerReading` holds for the first-order reading `y ↦ √(q 1) · y`

## §1 — the parallelogram law

`Parallelogram q`: `q (a + b) + q (a − b) = 2 q a + 2 q b`. Then `q 0 = 0` (`pl_zero`), `q (−b) = q b`
(`pl_even`), `q (n · y) = n² · q y` for natural `n` (`pl_nat_mul`), and `q r = r² · q 1` for non-negative
rationals `r` (`pl_rat`).

## §2 — directed, it is the square

If `q` is monotone or antitone on the non-negative reals, `q y = q 1 · y²` for every real `y`
(`the_cross_cancellation_forces_the_square`): the rationals pinch every non-negative `y`, and evenness
carries the result to the negatives.

## §3 — the winding reading

For a reading `R x y`: if `y ↦ −log (R 1 y)` satisfies the parallelogram law, is directed on the
non-negative windings and is non-negative at `1`, then `log (R 1 y) = −(√(q 1) · y)²`
(`the_bridge_squared_clause_of_parallelogram`), which is the clause `energy_is_the_bridge_squared` of
`RulerReading` for the first-order reading `y ↦ √(q 1) · y`. Given directedness the parallelogram law is
equivalent to that clause; for the energy of any function with the views properties, in particular every
content reading, it is a theorem
(`TheEnergyIsTheSelfCompositionOfTheViewsContent.energy_parallelogram`, cited by name, since that module
imports this one).

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib

namespace RET.Convergence.TheWindingReadingIsGaussianByItsCrossCancellation

/-- The **parallelogram law**: the readings of the forward and return composites of two windings add
to twice the readings of the two. -/
def Parallelogram (q : ℝ → ℝ) : Prop := ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b

section
variable {q : ℝ → ℝ} (h : Parallelogram q)
include h

theorem pl_zero : q 0 = 0 := by have := h 0 0; simp at this; linarith

theorem pl_even (b : ℝ) : q (-b) = q b := by
  have := h 0 b; rw [zero_add, zero_sub, pl_zero h] at this; linarith

theorem pl_nat_mul (n : ℕ) (y : ℝ) : q (n * y) = (n : ℝ) ^ 2 * q y := by
  have key : ∀ n : ℕ, q (n * y) = (n : ℝ) ^ 2 * q y ∧ q ((n + 1 : ℕ) * y) = ((n + 1 : ℕ) : ℝ) ^ 2 * q y := by
    intro n
    induction n with
    | zero => simp [pl_zero h]
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have hp := h ((n + 1 : ℕ) * y) y
        rw [show ((n + 1 : ℕ) : ℝ) * y + y = ((n + 1 + 1 : ℕ) : ℝ) * y by push_cast; ring,
          show ((n + 1 : ℕ) : ℝ) * y - y = (n : ℝ) * y by push_cast; ring, ih.1, ih.2] at hp
        push_cast at hp ⊢
        nlinarith
  exact (key n).1

theorem pl_div_nat (m : ℕ) (hm : 0 < m) (y : ℝ) : q (y / m) = q y / (m : ℝ) ^ 2 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have := pl_nat_mul h m (y / m)
  rw [show (m : ℝ) * (y / m) = y by field_simp] at this
  rw [this]; field_simp

theorem pl_rat (r : ℚ) (hr : 0 ≤ r) : q r = (r : ℝ) ^ 2 * q 1 := by
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnum
  have hden : 0 < r.den := r.den_pos
  have hr' : (r : ℝ) = (k : ℝ) * (1 / r.den) := by
    rw [Rat.cast_def, hk]; push_cast; ring
  rw [hr', pl_nat_mul h k, pl_div_nat h r.den hden]
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  field_simp

/-! ## §2 — directed, it is the square -/

/-- **F — THE CROSS-CANCELLATION FORCES THE SQUARE**: a parallelogram function directed on the
non-negative reals is `q 1 · y²`. -/
theorem the_cross_cancellation_forces_the_square
    (hdir : MonotoneOn q (Set.Ici 0) ∨ AntitoneOn q (Set.Ici 0)) (y : ℝ) : q y = q 1 * y ^ 2 := by
  -- the non-negative case
  have hpos : ∀ y : ℝ, 0 ≤ y → q y = q 1 * y ^ 2 := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hy0
    · simp [pl_zero h]
    -- pinch y between rationals
    have bound : ∀ ε : ℝ, 0 < ε → ε < y →
        |q y - q 1 * y ^ 2| ≤ |q 1| * (2 * y * ε + ε ^ 2) := by
      intro ε hε hεy
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show y - ε < y by linarith)
      obtain ⟨r', hr1', hr2'⟩ := exists_rat_btwn (show y < y + ε by linarith)
      have hr0 : (0 : ℝ) ≤ r := by linarith
      have hr0' : (0 : ℝ) ≤ r' := by linarith
      have qr := pl_rat h r (by exact_mod_cast hr0)
      have qr' := pl_rat h r' (by exact_mod_cast hr0')
      have sq_lo : (r : ℝ) ^ 2 ≥ y ^ 2 - 2 * y * ε := by nlinarith
      have sq_lo' : (r : ℝ) ^ 2 ≤ y ^ 2 := by nlinarith
      have sq_hi : (r' : ℝ) ^ 2 ≤ y ^ 2 + 2 * y * ε + ε ^ 2 := by nlinarith
      have sq_hi' : y ^ 2 ≤ (r' : ℝ) ^ 2 := by nlinarith
      rcases hdir with hm | ha
      · have h1 := hm (Set.mem_Ici.mpr hr0) (Set.mem_Ici.mpr hy) hr2.le
        have h2 := hm (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hr0') hr1'.le
        have hq1 : 0 ≤ q 1 := by
          have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
          rw [pl_zero h] at this; exact this
        rw [qr] at h1; rw [qr'] at h2
        rw [abs_of_nonneg hq1, abs_le]
        constructor <;> nlinarith
      · have h1 := ha (Set.mem_Ici.mpr hr0) (Set.mem_Ici.mpr hy) hr2.le
        have h2 := ha (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hr0') hr1'.le
        have hq1 : q 1 ≤ 0 := by
          have := ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
          rw [pl_zero h] at this; exact this
        rw [qr] at h1; rw [qr'] at h2
        rw [abs_of_nonpos hq1, abs_le]
        constructor <;> nlinarith
    -- the bound vanishes as ε → 0
    by_contra hne
    have hd : 0 < |q y - q 1 * y ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set D := |q y - q 1 * y ^ 2|
    set K := |q 1| * (2 * y + 1) + 1
    have hK : 0 < K := by positivity
    set ε := min (y / 2) (min 1 (D / (2 * K)))
    have hε : 0 < ε := by positivity
    have hεy : ε < y := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε1 : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hεD : ε ≤ D / (2 * K) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hb := bound ε hε hεy
    have : |q 1| * (2 * y * ε + ε ^ 2) ≤ K * ε := by
      have : 2 * y * ε + ε ^ 2 ≤ (2 * y + 1) * ε := by nlinarith
      calc |q 1| * (2 * y * ε + ε ^ 2) ≤ |q 1| * ((2 * y + 1) * ε) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ ≤ K * ε := by nlinarith [abs_nonneg (q 1)]
    have hKε : K * ε ≤ D / 2 := by
      calc K * ε ≤ K * (D / (2 * K)) := mul_le_mul_of_nonneg_left hεD hK.le
        _ = D / 2 := by field_simp
    linarith
  rcases le_total 0 y with hy | hy
  · exact hpos y hy
  · rw [← pl_even h y, hpos (-y) (by linarith)]; ring

end

/-! ## §3 — the winding reading -/

/-- **F — the bridge-squared clause from the parallelogram law.** If the unit-scale log of a winding
reading satisfies the parallelogram law, is directed on the non-negative windings, and is non-negative at
`1`, then `log (R 1 y) = −(√(q 1) · y)²`. -/
theorem the_bridge_squared_clause_of_parallelogram (R : ℝ → ℝ → ℝ)
    (hpl : Parallelogram fun y => -Real.log (R 1 y))
    (hdir : MonotoneOn (fun y => -Real.log (R 1 y)) (Set.Ici 0) ∨
      AntitoneOn (fun y => -Real.log (R 1 y)) (Set.Ici 0))
    (hq1 : 0 ≤ -Real.log (R 1 1)) (y : ℝ) :
    Real.log (R 1 y) = -(Real.sqrt (-Real.log (R 1 1)) * y) ^ 2 := by
  have := the_cross_cancellation_forces_the_square hpl hdir y
  simp only at this
  rw [mul_pow, Real.sq_sqrt hq1]
  linarith

/-- **F — the Gaussian reading meets the parallelogram law**, so the derivation is inhabited. -/
theorem the_gaussian_meets_it (c : ℝ) : Parallelogram fun y => c * y ^ 2 := by
  intro a b; ring

#print axioms the_cross_cancellation_forces_the_square
#print axioms the_bridge_squared_clause_of_parallelogram

end RET.Convergence.TheWindingReadingIsGaussianByItsCrossCancellation
