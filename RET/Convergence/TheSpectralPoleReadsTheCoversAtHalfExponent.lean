/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSpectralPoleReadsTheCoversAtHalfExponent — reading the forced kernel at a scale character, the
  exponent `s/2` is the only one at which every winding reads as its cover's own reading `n^{−s}`

## The reading of one winding

The forced kernel reads the winding `n` at scale `x` as `e^{−π n² x}`
(`TheWindingEnergyIsTheBridgeSquared.the_winding_reading_is_forced`). The spectral pole reads it at the
scale character `x^w`, over the whole scale continuum (`mellin`):

  > `mellin (x ↦ e^{−π n² x}) w = (π n²)^{−w} · Γ(w)` for `Re w > 0` (`reading_of_one_winding`)

The factor `(n²)^{−w}` is the doubled cover `n²` read at `w`; the factor `π^{−w} Γ(w)` is the same for every
winding.

## The exponent is forced

The covers compose, and the cover `n`'s own reading at `s` is `n^{−s}`
(`TheLoopsSelfRelationsAreThePrimes`). The spectral pole's reading of the windings agrees with the covers'
readings — `(n²)^{−w} = n^{−s}` for every cover `n ≥ 1` — **exactly when `w = s/2`**
(`the_half_exponent_is_forced`). One direction is `(n²)^{s/2} = n^s` (`TheFoldPerCover.sq_cpow_half`). For
the other, the covers `2` and `3` alone force it: their agreement puts `(s − 2w) · log 2` and
`(s − 2w) · log 3` in `2πi · ℤ`, and the lengths `log 2` and `log 3` are incommensurate
(`TheJointNodeAnchorsTheNodes.log_three_log_two_incommensurate_int`), so `s = 2w`.

## Capstone

At `w = s/2` the spectral pole reads every winding of the forced kernel as the cover's own reading times
one common factor (`the_spectral_pole_reads_the_covers`):

  > `mellin (x ↦ e^{−π n² x}) (s/2) = n^{−s} · π^{−s/2} Γ(s/2)` for `Re s > 0`

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFoldPerCover
import RET.Convergence.TheJointNodeAnchorsTheNodes
import Mathlib

namespace RET.Convergence.TheSpectralPoleReadsTheCoversAtHalfExponent

open Complex
open RET.Convergence.TheFoldPerCover (sq_cpow_half)
open RET.Convergence.TheJointNodeAnchorsTheNodes (log_three_log_two_incommensurate_int)

/-! ## §1 — the reading of one winding -/

/-- **F — THE READING OF ONE WINDING.** The spectral pole reads the winding `n`'s term of the forced
kernel at the character `x^w` as the doubled cover `n²` read at `w`, times `π^{−w} Γ(w)`. -/
theorem reading_of_one_winding {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : 0 < w.re) :
    mellin (fun x : ℝ => ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) : ℝ) : ℂ)) w
      = ((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w) * ((Real.pi : ℂ) ^ (-w) * Complex.Gamma w) := by
  have ha : (0 : ℝ) < Real.pi * (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have h := mellin_comp_mul_left (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ)) w ha
  have hf : (fun x : ℝ => ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) : ℝ) : ℂ))
      = fun t : ℝ => ((Real.exp (-(Real.pi * (n : ℝ) ^ 2 * t)) : ℝ) : ℂ) := by
    funext t; congr 2; ring
  rw [hf, h, ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hw, smul_eq_mul]
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  rw [show (((Real.pi * (n : ℝ) ^ 2 : ℝ)) : ℂ) = ((Real.pi : ℝ) : ℂ) * (((n : ℝ) ^ 2 : ℝ) : ℂ) by
      push_cast; ring,
    Complex.mul_cpow_ofReal_nonneg hpi hn2]
  ring

/-! ## §2 — the exponent is forced -/

theorem natCast_cpow_eq_exp {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (n : ℂ) ^ z = Complex.exp (((Real.log n : ℝ) : ℂ) * z) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]

/-- A cover agreeing at `w` and `s` puts `(s − 2w) · log n` in `2πi · ℤ`. -/
theorem agreement_on_the_lattice {n : ℕ} (hn : 1 ≤ n) {w s : ℂ}
    (h : ((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w) = (n : ℂ) ^ (-s)) :
    ∃ k : ℤ, (s - 2 * w) * ((Real.log n : ℝ) : ℂ) = k * (2 * Real.pi * I) := by
  have h1 : ((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w) = (n : ℂ) ^ (-(2 * w)) := by
    rw [show -w = (-(2 * w)) / 2 by ring, sq_cpow_half hn]
  rw [h1, natCast_cpow_eq_exp hn, natCast_cpow_eq_exp hn] at h
  have h2 : Complex.exp (((Real.log n : ℝ) : ℂ) * (s - 2 * w)) = 1 := by
    have : Complex.exp (((Real.log n : ℝ) : ℂ) * (s - 2 * w))
        = Complex.exp (((Real.log n : ℝ) : ℂ) * (-(2 * w))) / Complex.exp (((Real.log n : ℝ) : ℂ) * (-s)) := by
      rw [← Complex.exp_sub]; ring_nf
    rw [this, h, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h2
  exact ⟨k, by linear_combination hk⟩

/-- **F — THE HALF EXPONENT IS FORCED.** The spectral pole's reading of the windings at `w` agrees with
the covers' readings at `s` for every cover exactly when `w = s/2`. -/
theorem the_half_exponent_is_forced (w s : ℂ) :
    (∀ n : ℕ, 1 ≤ n → ((((n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w) = (n : ℂ) ^ (-s)) ↔ w = s / 2 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := agreement_on_the_lattice (by norm_num : 1 ≤ 2) (h 2 (by norm_num))
    obtain ⟨m, hm⟩ := agreement_on_the_lattice (by norm_num : 1 ≤ 3) (h 3 (by norm_num))
    have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hl3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have hl2c : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
    have hl3c : ((Real.log 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl3.ne'
    have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    push_cast at hk hm
    have hkm : (k : ℂ) * ((Real.log 3 : ℝ) : ℂ) = (m : ℂ) * ((Real.log 2 : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hπ
      have e1 : (s - 2 * w) * ((Real.log 2 : ℝ) : ℂ) * ((Real.log 3 : ℝ) : ℂ)
          = (k : ℂ) * (2 * Real.pi * I) * ((Real.log 3 : ℝ) : ℂ) := by rw [hk]
      have e2 : (s - 2 * w) * ((Real.log 3 : ℝ) : ℂ) * ((Real.log 2 : ℝ) : ℂ)
          = (m : ℂ) * (2 * Real.pi * I) * ((Real.log 2 : ℝ) : ℂ) := by rw [hm]
      linear_combination e2 - e1
    have hkmR : (k : ℝ) * Real.log 3 = (m : ℝ) * Real.log 2 := by exact_mod_cast hkm
    obtain ⟨hk0, -⟩ := log_three_log_two_incommensurate_int k m hkmR
    subst hk0
    push_cast at hk
    have : s - 2 * w = 0 := by
      rcases mul_eq_zero.mp (show (s - 2 * w) * ((Real.log 2 : ℝ) : ℂ) = 0 by rw [hk]; ring) with h0 | h0
      · exact h0
      · exact absurd h0 hl2c
    linear_combination -this / 2
  · rintro rfl n hn
    rw [show -(s / 2) = (-s) / 2 by ring, sq_cpow_half hn]

/-! ## §3 — capstone -/

/-- **F — THE SPECTRAL POLE READS THE COVERS.** At the forced exponent `s/2`, every winding of the forced
kernel reads as its cover's own reading `n^{−s}`, times the common factor `π^{−s/2} Γ(s/2)`. -/
theorem the_spectral_pole_reads_the_covers {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => ((Real.exp (-Real.pi * (n : ℝ) ^ 2 * x) : ℝ) : ℂ)) (s / 2)
      = (n : ℂ) ^ (-s) * ((Real.pi : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2)) := by
  have hw : 0 < (s / 2).re := by simp; linarith
  rw [reading_of_one_winding hn hw, (the_half_exponent_is_forced (s / 2) s).mpr rfl n hn]

/-! ## Axiom footprint -/

#print axioms reading_of_one_winding
#print axioms agreement_on_the_lattice
#print axioms the_half_exponent_is_forced
#print axioms the_spectral_pole_reads_the_covers

end RET.Convergence.TheSpectralPoleReadsTheCoversAtHalfExponent
