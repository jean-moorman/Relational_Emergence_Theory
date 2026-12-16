/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCoversAreReadAtTheDoubledExponent — the winding `n` is the first winding moved along the ruler by
  the doubled cover's degree `n²`, so the spectral pole at exponent `w` reads the cover `n` as `n^{−2w}`;
  the covers' exponent is `2w`, and the reading of the covers' trace is the sum of the covers' readings

## The winding is a move

The reading of the winding `n` at scale `x` is `e^{−π n² x}` (`TheWindingEnergyIsTheBridgeSquared`).
It is the first winding's reading `G x = e^{−π x}` taken at `n² · x`
(`the_winding_is_the_first_winding_moved`), and `n²` is the degree of the doubled cover
`frob n ∘ frob n = frob (n·n)` (`the_doubled_cover`). So the winding `n` is the first winding moved
along the ruler by the doubled cover.

## The spectral pole reads a move by its character

A move by `a` multiplies the spectral pole's reading by `a^{−w}`
(`TheSpectralPoleReadingIsForced.the_reading_carries_moves_to_characters`). So the winding `n` reads
as `(n·n)^{−w}` times the first winding's reading (`the_winding_reads_as_its_doubled_cover`), and
`(n·n)^{−w} = n^{−2w}` (`the_doubled_cover_reads_at_twice_the_exponent`). The cover `n` is read at the
exponent `2w`: `n^{−2w} = e^{−2w · ℓ(n)}` with `ℓ(n) = log n` its ruler length
(`the_cover_reading_on_the_ruler`).

The exponent at which every cover reads is forced to be `2w`
(`the_covers_exponent_is_forced`, from `TheSpectralPoleReadsTheCoversAtHalfExponent`).

## The covers' trace is read as the sum of the covers

For `Re w > ½`, every reading at `w` reads the covers' trace as the sum over the covers of the
spectral pole's readings of their windings (`the_covers_trace_reads_as_the_sum_over_the_covers`), and
that reading is `completedRiemannZeta (2w)` (`the_covers_trace_reads_the_completed_zeta_at_2w`) — at
the covers' exponent, off `w = 0, ½`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheSpectralPoleReadingIsUnique
import RET.Convergence.TheSpectralPoleReadsTheCoversAtHalfExponent
import RET.Convergence.TheWindingEnergyIsTheBridgeSquared
import RET.Convergence.TheSpectralPoleReadingIsForced
import RET.Convergence.TheLoopsSelfRelationsAreThePrimes
import Mathlib

namespace RET.Convergence.TheCoversAreReadAtTheDoubledExponent

open Complex MeasureTheory Set
open RET.Convergence.TheSpectralPoleReadingIsUnique
  (IsSpectralReading coverTraceC every_reading_of_the_cover_trace spectralPoleReading_eq_ends
   spectralPoleReading_eq_completedRiemannZeta)
open RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta (endsRemoved)

/-! ## §1 — the winding `n` is the first winding moved by the doubled cover -/

/-- The **first winding's reading** at scale `x`. -/
noncomputable def firstWinding (x : ℝ) : ℂ := ((Real.exp (-Real.pi * x) : ℝ) : ℂ)

/-- The **winding `n`'s reading** at scale `x`. -/
noncomputable def winding (n : ℕ) (x : ℝ) : ℂ := ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) : ℝ) : ℂ)

/-- **F (re-exported) — the doubled cover has degree `n·n`.** -/
theorem the_doubled_cover (n : ℕ) :
    (RET.Convergence.RHAdelicFrobeniusIndexing.frob n).comp
      (RET.Convergence.RHAdelicFrobeniusIndexing.frob n)
      = RET.Convergence.RHAdelicFrobeniusIndexing.frob (n * n) :=
  RET.Convergence.TheWindingEnergyIsTheBridgeSquared.the_doubled_cover n

/-- **F — THE WINDING `n` IS THE FIRST WINDING MOVED ALONG THE RULER BY `n·n`**, the doubled cover's
degree. -/
theorem the_winding_is_the_first_winding_moved (n : ℕ) :
    winding n = fun x => firstWinding (((n * n : ℕ) : ℝ) * x) := by
  funext x
  unfold winding firstWinding
  push_cast
  ring_nf

/-! ## §2 — the spectral pole reads the winding by the doubled cover's character -/

/-- **F — THE WINDING READS AS ITS DOUBLED COVER.** At every exponent `w`, the spectral pole's reading
of the winding `n` is `(n·n)^{−w}` times its reading of the first winding: a move is read by its
character. -/
theorem the_winding_reads_as_its_doubled_cover {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    mellin (winding n) w = (((n * n : ℕ) : ℝ) : ℂ) ^ (-w) * mellin firstWinding w := by
  have ha : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  rw [the_winding_is_the_first_winding_moved,
    RET.Convergence.TheSpectralPoleReadingIsForced.the_reading_carries_moves_to_characters _ _ ha,
    smul_eq_mul]

/-- **F — THE DOUBLED COVER READS AT TWICE THE EXPONENT.** `(n·n)^{−w} = n^{−2w}`. -/
theorem the_doubled_cover_reads_at_twice_the_exponent {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    (((n * n : ℕ) : ℝ) : ℂ) ^ (-w) = (n : ℂ) ^ (-(2 * w)) := by
  have h := RET.Convergence.TheFoldPerCover.sq_cpow_half hn (-(2 * w))
  rw [show -(2 * w) / 2 = -w by ring] at h
  rw [← h]
  push_cast
  ring_nf

/-- **F — so the spectral pole at `w` reads the cover `n` as `n^{−2w}`.** -/
theorem the_cover_reads_at_twice_the_exponent {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    mellin (winding n) w = (n : ℂ) ^ (-(2 * w)) * mellin firstWinding w := by
  rw [the_winding_reads_as_its_doubled_cover hn, the_doubled_cover_reads_at_twice_the_exponent hn]

/-- **F — on the ruler, that reading is `e^{−2w · ℓ(n)}`** with `ℓ(n) = log n` the cover's own ruler
length (`TheLoopsSelfRelationsAreThePrimes.lengthOf`). -/
theorem the_cover_reading_on_the_ruler {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    (n : ℂ) ^ (-(2 * w)) =
      Complex.exp (-(2 * w) *
        ((RET.Convergence.TheLoopsSelfRelationsAreThePrimes.lengthOf (n : ℝ) : ℝ) : ℂ)) := by
  unfold RET.Convergence.TheLoopsSelfRelationsAreThePrimes.lengthOf
  rw [RET.Convergence.TheSpectralPoleReadsTheCoversAtHalfExponent.natCast_cpow_eq_exp hn, mul_comm]

/-- **F — THE COVERS' EXPONENT IS FORCED TO BE `2w`.** The exponent `s` at which every cover's
doubled-cover character reads as `n^{−s}` is exactly `2w`. -/
theorem the_covers_exponent_is_forced (w s : ℂ) :
    (∀ n : ℕ, 1 ≤ n → (((n * n : ℕ) : ℝ) : ℂ) ^ (-w) = (n : ℂ) ^ (-s)) ↔ s = 2 * w := by
  have key : ∀ n : ℕ, 1 ≤ n →
      (((n * n : ℕ) : ℝ) : ℂ) ^ (-w) = ((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w) := by
    intro n _; push_cast; ring_nf
  constructor
  · intro h
    have h' : ∀ n : ℕ, 1 ≤ n → ((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w) = (n : ℂ) ^ (-s) :=
      fun n hn => (key n hn).symm.trans (h n hn)
    have := (RET.Convergence.TheSpectralPoleReadsTheCoversAtHalfExponent.the_half_exponent_is_forced
      w s).mp h'
    linear_combination -2 * this
  · rintro rfl n hn
    rw [the_doubled_cover_reads_at_twice_the_exponent hn]

/-! ## §3 — the covers' trace is read as the sum of the covers -/

/-- **F — the first winding's reading is `Γℝ(2w)`** for `Re w > 0`. -/
theorem firstWinding_mellin {w : ℂ} (hw : 0 < w.re) :
    mellin firstWinding w = Complex.Gammaℝ (2 * w) := by
  have h := RET.Convergence.TheSpectralPoleReadsTheCoversAtHalfExponent.reading_of_one_winding
    (n := 1) le_rfl hw
  have hf : (fun x : ℝ => ((Real.exp (-Real.pi * ((1 : ℕ) : ℝ) ^ 2 * x) : ℝ) : ℂ)) = firstWinding := by
    funext x; unfold firstWinding; push_cast; ring_nf
  rw [hf] at h
  rw [h, Complex.Gammaℝ_def]
  push_cast
  rw [show -(2 * w) / 2 = -w by ring, show 2 * w / 2 = w by ring]
  simp

/-- **F — THE COVERS' TRACE READS THE COMPLETED ZETA AT THE COVERS' EXPONENT.** Every reading at `w`,
off `0` and `½`, reads the covers' trace as `completedRiemannZeta (2w)`. -/
theorem the_covers_trace_reads_the_completed_zeta_at_2w {w : ℂ} {R : (ℝ → ℂ) → ℂ}
    (hR : IsSpectralReading w R) (hw0 : w ≠ 0) (hw1 : w ≠ 1 / 2) :
    R coverTraceC = completedRiemannZeta (2 * w) := by
  have hs0 : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw0
  have hs1 : 2 * w ≠ 1 := fun h => hw1 (by linear_combination h / 2)
  rw [every_reading_of_the_cover_trace hR hw0 hw1,
    ← spectralPoleReading_eq_completedRiemannZeta hs0 hs1, spectralPoleReading_eq_ends hs0 hs1,
    show 2 * w / 2 = w by ring]
  have h1 : 1 - 2 * w ≠ 0 := fun h => hs1 (by linear_combination -h)
  have h2 : w - 1 / 2 ≠ 0 := sub_ne_zero.mpr hw1
  have h3 : -1 + w * 2 ≠ 0 := fun h => hs1 (by linear_combination h)
  field_simp
  linear_combination (-(2 * w)) * inv_mul_cancel₀ h3

/-- **F — THE READING OF THE COVERS' TRACE IS THE SUM OF THE COVERS' READINGS.** For `Re w > ½`,
every reading at `w` reads the covers' trace as the sum, over the covers `n ≥ 1`, of the spectral
pole's readings of their windings — each the cover's `n^{−2w}` times the first winding's reading. -/
theorem the_covers_trace_reads_as_the_sum_over_the_covers {w : ℂ} {R : (ℝ → ℂ) → ℂ}
    (hR : IsSpectralReading w R) (hw : 1 / 2 < w.re) :
    R coverTraceC = ∑' n : ℕ, mellin (winding (n + 1)) w := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; norm_num at hw
  have hw1 : w ≠ 1 / 2 := by intro h; rw [h] at hw; norm_num at hw
  have hre : 1 < (2 * w).re := by simp; linarith
  have hpos : 0 < w.re := by linarith
  have hterm : ∀ n : ℕ, mellin (winding (n + 1)) w
      = Complex.Gammaℝ (2 * w) * (1 / ((n : ℂ) + 1) ^ (2 * w)) := by
    intro n
    rw [the_cover_reads_at_twice_the_exponent (by omega), firstWinding_mellin hpos]
    push_cast
    rw [Complex.cpow_neg, one_div]
    ring
  rw [the_covers_trace_reads_the_completed_zeta_at_2w hR hw0 hw1]
  simp_rw [hterm]
  rw [tsum_mul_left, ← zeta_eq_tsum_one_div_nat_add_one_cpow hre,
    riemannZeta_def_of_ne_zero (mul_ne_zero two_ne_zero hw0)]
  have hG : Complex.Gammaℝ (2 * w) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
  field_simp

/-! ## §4 — capstone -/

/-- **F (capstone) — THE COVERS ARE READ AT THE DOUBLED EXPONENT.**

(i) The winding `n` is the first winding moved along the ruler by the doubled cover's degree `n·n`.
(ii) The spectral pole reads it by that move's character: `(n·n)^{−w} = n^{−2w}` times the first
winding's reading, and on the ruler `n^{−2w} = e^{−2w · log n}`.
(iii) The exponent at which every cover reads is forced to be `2w`.
(iv) Every reading at `w` off `0, ½` reads the covers' trace as `completedRiemannZeta (2w)`, and for
`Re w > ½` as the sum over the covers of their windings' readings. -/
theorem the_covers_are_read_at_the_doubled_exponent :
    (∀ n : ℕ, winding n = fun x => firstWinding (((n * n : ℕ) : ℝ) * x)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ w : ℂ,
      mellin (winding n) w = (n : ℂ) ^ (-(2 * w)) * mellin firstWinding w) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ w : ℂ, (n : ℂ) ^ (-(2 * w)) = Complex.exp (-(2 * w) *
        ((RET.Convergence.TheLoopsSelfRelationsAreThePrimes.lengthOf (n : ℝ) : ℝ) : ℂ))) ∧
    (∀ w s : ℂ,
      (∀ n : ℕ, 1 ≤ n → (((n * n : ℕ) : ℝ) : ℂ) ^ (-w) = (n : ℂ) ^ (-s)) ↔ s = 2 * w) ∧
    (∀ (w : ℂ) (R : (ℝ → ℂ) → ℂ), IsSpectralReading w R → w ≠ 0 → w ≠ 1 / 2 →
      R coverTraceC = completedRiemannZeta (2 * w)) ∧
    (∀ (w : ℂ) (R : (ℝ → ℂ) → ℂ), IsSpectralReading w R → 1 / 2 < w.re →
      R coverTraceC = ∑' n : ℕ, mellin (winding (n + 1)) w) :=
  ⟨the_winding_is_the_first_winding_moved,
   fun _ hn w => the_cover_reads_at_twice_the_exponent hn w,
   fun _ hn w => the_cover_reading_on_the_ruler hn w,
   the_covers_exponent_is_forced,
   fun _ _ hR h0 h1 => the_covers_trace_reads_the_completed_zeta_at_2w hR h0 h1,
   fun _ _ hR hw => the_covers_trace_reads_as_the_sum_over_the_covers hR hw⟩

/-! ## Axiom footprint -/

#print axioms the_winding_is_the_first_winding_moved
#print axioms the_winding_reads_as_its_doubled_cover
#print axioms the_doubled_cover_reads_at_twice_the_exponent
#print axioms the_cover_reads_at_twice_the_exponent
#print axioms the_cover_reading_on_the_ruler
#print axioms the_covers_exponent_is_forced
#print axioms firstWinding_mellin
#print axioms the_covers_trace_reads_the_completed_zeta_at_2w
#print axioms the_covers_trace_reads_as_the_sum_over_the_covers
#print axioms the_covers_are_read_at_the_doubled_exponent

end RET.Convergence.TheCoversAreReadAtTheDoubledExponent
