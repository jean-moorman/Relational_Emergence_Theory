/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheOddCouplingIsAPhase — a pair of windings `(m, n)` read at radial offset `β` is the self-pair at
  the mediated count `√|mn|` translated by `log |m/n|`; translating a profile multiplies its phase
  reading by a character; and the characters of finitely many windings, paired, are a norm

## §1 — the odd coupling is a translation

For `m, n ≠ 0`: `m² e^β + n² e^{−β} = 2 |m n| cosh(β + log |m/n|)` (`the_odd_coupling_is_a_translation`).

## §2 — a translation's phase reading is a character

For any profile `f` and any `β₀, t`:
`∫ f(β − β₀) e^{−i t β} dβ = e^{−i t β₀} ∫ f(β) e^{−i t β} dβ`
(`the_translations_phase_reading_is_a_character`).

## §3 — the depth-zero phases are a norm

For a finite set `s` of nonzero windings and weights `c`:
`Σ_{m,n ∈ s} c_m conj(c_n) e^{i t log(m/n)} = ‖Σ_{m ∈ s} c_m e^{i t log m}‖²`
(`the_depth_zero_phases_are_a_norm`).

0-sorry, standard trio, no `native_decide`.
-/

import Mathlib

namespace RET.Convergence.TheOddCouplingIsAPhase

open Complex MeasureTheory
open scoped ComplexConjugate

/-! ## §1 — the odd coupling is a translation -/

/-- **F — THE ODD COUPLING IS A TRANSLATION.** -/
theorem the_odd_coupling_is_a_translation (m n β : ℝ) (hm : m ≠ 0) (hn : n ≠ 0) :
    m ^ 2 * Real.exp β + n ^ 2 * Real.exp (-β) =
      2 * |m * n| * Real.cosh (β + Real.log |m / n|) := by
  have hA : 0 < |m| := abs_pos.mpr hm
  have hB : 0 < |n| := abs_pos.mpr hn
  have hL : Real.exp (Real.log |m / n|) = |m| / |n| := by
    rw [Real.exp_log (abs_pos.mpr (div_ne_zero hm hn)), abs_div]
  rw [Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log |m / n|), hL,
    abs_mul, ← sq_abs m, ← sq_abs n]
  field_simp

/-! ## §2 — a translation's phase reading is a character -/

/-- **F — THE TRANSLATION'S PHASE READING IS A CHARACTER.** -/
theorem the_translations_phase_reading_is_a_character (f : ℝ → ℂ) (β₀ t : ℝ) :
    ∫ β : ℝ, f (β - β₀) * cexp (-((t * β : ℝ) : ℂ) * I) =
      cexp (-((t * β₀ : ℝ) : ℂ) * I) * ∫ β : ℝ, f β * cexp (-((t * β : ℝ) : ℂ) * I) := by
  set h : ℝ → ℂ := fun γ => f γ * cexp (-((t * (γ + β₀) : ℝ) : ℂ) * I)
  have e : (fun β : ℝ => f (β - β₀) * cexp (-((t * β : ℝ) : ℂ) * I)) = fun β => h (β - β₀) := by
    funext β; simp only [h, sub_add_cancel]
  rw [e, integral_sub_right_eq_self h β₀]
  refine Eq.trans ?_ (integral_const_mul _ _)
  congr 1; funext γ
  simp only [h]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-! ## §3 — the depth-zero phases are a norm -/

/-- **F — THE DEPTH-ZERO PHASES ARE A NORM.** -/
theorem the_depth_zero_phases_are_a_norm (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) (c : ℕ → ℂ) (t : ℝ) :
    ∑ m ∈ s, ∑ n ∈ s, c m * conj (c n) *
        cexp (I * ((t * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
      ((‖∑ m ∈ s, c m * cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  set χ : ℕ → ℂ := fun m => cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ))
  have hsplit : ∀ m ∈ s, ∀ n ∈ s, cexp (I * ((t * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
      χ m * conj (χ n) := by
    intro m hm n hn
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hs m hm
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hs n hn
    simp only [χ]
    rw [← Complex.exp_conj, ← Complex.exp_add, Real.log_div hm' hn']
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  have hsum : ∑ m ∈ s, ∑ n ∈ s, c m * conj (c n) *
        cexp (I * ((t * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
      (∑ m ∈ s, c m * χ m) * conj (∑ n ∈ s, c n * χ n) := by
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    rw [hsplit m hm n hn, map_mul]
    ring
  rw [hsum, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ## §4 — capstone -/

/-- **Capstone — the odd coupling is a phase.** -/
theorem the_odd_coupling_is_a_phase :
    (∀ m n β : ℝ, m ≠ 0 → n ≠ 0 → m ^ 2 * Real.exp β + n ^ 2 * Real.exp (-β) =
      2 * |m * n| * Real.cosh (β + Real.log |m / n|)) ∧
    (∀ (f : ℝ → ℂ) (β₀ t : ℝ), ∫ β : ℝ, f (β - β₀) * cexp (-((t * β : ℝ) : ℂ) * I) =
      cexp (-((t * β₀ : ℝ) : ℂ) * I) * ∫ β : ℝ, f β * cexp (-((t * β : ℝ) : ℂ) * I)) ∧
    (∀ (s : Finset ℕ), (∀ m ∈ s, m ≠ 0) → ∀ (c : ℕ → ℂ) (t : ℝ),
      ∑ m ∈ s, ∑ n ∈ s, c m * conj (c n) * cexp (I * ((t * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ)) =
        ((‖∑ m ∈ s, c m * cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ)) :=
  ⟨fun m n β hm hn => the_odd_coupling_is_a_translation m n β hm hn,
   the_translations_phase_reading_is_a_character,
   the_depth_zero_phases_are_a_norm⟩

/-! ## Axiom footprint -/

#print axioms the_odd_coupling_is_a_translation
#print axioms the_translations_phase_reading_is_a_character
#print axioms the_depth_zero_phases_are_a_norm
#print axioms the_odd_coupling_is_a_phase

end RET.Convergence.TheOddCouplingIsAPhase
