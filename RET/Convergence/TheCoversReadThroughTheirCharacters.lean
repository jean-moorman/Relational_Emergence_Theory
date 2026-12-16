/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCoversReadThroughTheirCharacters — each cover's dilation reaches the self-relation-free reading through
  its character; the character has two faces, a radial weight and a winding on the phase circle; the covers'
  characters are exchange-neutral exactly on the weld; and when the covers' readings at the neutral weight
  stay on the phase circle's scale, the free balance sits at the weld

## §1 — each cover acts through its character

In the bedrock at every scale, `∑_d μ(d) ω(d² x) = e^{−π x}`, the cover `d` dilates the scale by `d²`. Read
by the spectral pole (the Mellin reading), the dilation is exactly the character `(d²)^{−w}`
(`each_cover_reads_through_its_character`).

## §2 — the character's two faces

`a^{−w} = a^{−Re w} · a^{−i Im w}`: a radial weight and a winding of modulus one on the phase circle
(`the_character_has_two_faces`, `the_winding_face_is_on_the_circle`, `the_radial_face_is_the_weight`). The
covers' characters are exchange-neutral — the source end's reading at `w` and the sink end's at `½ − w` have
one modulus — exactly when `Re w = ¼` (`the_covers_are_neutral_iff`), i.e. `s = 2w` on the weld
(`the_neutral_covers_are_the_weld`); there each character is the neutral weight times a winding
(`on_the_weld_each_cover_is_neutral_weight_times_winding`).

## §3 — the composite

At the neutral weight the covers' readings compose to `N(D) = ∑_{d ≤ D} μ(d) d^{−½}`. If `N` stays at depth
zero — below every positive power, the phase circle's scale — the free balance sits at the weld
(`the_free_balance_is_at_the_weld_of_the_neutral_composite`), and Mathlib's `RiemannHypothesis` follows
(`riemannHypothesis_of_the_neutral_composite`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheFreeBalanceSplitsAtItsWeld
import RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis
import RET.Convergence.TheSpectralPoleReadsOnTheWeld

open Real Finset

set_option linter.unusedVariables false

namespace RET.Convergence.TheCoversReadThroughTheirCharacters

open RET.Convergence.TheFreeBalanceSplitsAtItsWeld (muR abs_muR_le_one M_cast by_parts)
open RET.Convergence.TheFoldAtTheJointNode (omega)

/-! ## §1 — each cover acts through its character -/

/-- **F — EACH COVER READS THROUGH ITS CHARACTER.** The cover `d` dilates the scale by `d²`; the spectral
pole's reading of the dilated sink half is the character `(d²)^{−w}` times the undilated reading. -/
theorem each_cover_reads_through_its_character (d : ℕ) (hd : 1 ≤ d) (w : ℂ) :
    mellin (fun x : ℝ => ((omega ((d : ℝ) ^ 2 * x) : ℝ) : ℂ)) w
      = (((d : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) • mellin (fun x : ℝ => ((omega x : ℝ) : ℂ)) w := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  exact mellin_comp_mul_left (fun x : ℝ => ((omega x : ℝ) : ℂ)) w hd2

/-! ## §2 — the character's two faces -/

/-- **F — the character has two faces**: a radial weight and a winding. -/
theorem the_character_has_two_faces {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (a : ℂ) ^ (-w) = (a : ℂ) ^ ((-w.re : ℝ) : ℂ) * (a : ℂ) ^ (-(w.im : ℂ) * Complex.I) := by
  rw [← Complex.cpow_add _ _ (by exact_mod_cast ha.ne')]
  congr 1
  apply Complex.ext <;> simp

/-- **F — the winding face is on the phase circle.** -/
theorem the_winding_face_is_on_the_circle {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(a : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]; simp

/-- **F — the radial face is the weight `a^{−Re w}`.** -/
theorem the_radial_face_is_the_weight {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ‖(a : ℂ) ^ (-w)‖ = a ^ (-w.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]; simp

/-- **F — THE COVERS ARE EXCHANGE-NEUTRAL EXACTLY AT `Re w = ¼`.** The source end's reading of every cover
at `w` and the sink end's at `½ − w` have one modulus iff `Re w = ¼`. -/
theorem the_covers_are_neutral_iff (w : ℂ) :
    (∀ d : ℕ, 1 ≤ d →
      ‖((((d : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w)‖ = ‖((((d : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 - w))‖) ↔
      w.re = 1 / 4 := by
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    have ha : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ 2 := by norm_num
    rw [the_radial_face_is_the_weight ha, the_radial_face_is_the_weight ha] at h2
    have hl := congrArg Real.log h2
    rw [Real.log_rpow ha, Real.log_rpow ha] at hl
    have hlog : Real.log (((2 : ℕ) : ℝ) ^ 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have := mul_right_cancel₀ hlog hl
    simp at this
    linarith
  · intro hw d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have ha : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [the_radial_face_is_the_weight ha, the_radial_face_is_the_weight ha]
    congr 1
    simp; linarith

/-- **F — the neutral covers are the weld**: `Re w = ¼` exactly when `s = 2w` has `Re s = ½`. -/
theorem the_neutral_covers_are_the_weld (w : ℂ) : w.re = 1 / 4 ↔ (2 * w).re = 1 / 2 := by
  simp; constructor <;> intro h <;> linarith

/-- **F — on the weld each cover is the neutral weight times a winding.** -/
theorem on_the_weld_each_cover_is_neutral_weight_times_winding (w : ℂ) (hw : w.re = 1 / 4)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧
      ((((d : ℝ) ^ 2 : ℝ)) : ℂ) ^ (-w) = ((((d : ℝ) ^ 2 : ℝ)) : ℂ) ^ (((-(1 / 4 : ℝ)) : ℝ) : ℂ) * θ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  refine ⟨_, the_winding_face_is_on_the_circle ha w.im, ?_⟩
  rw [the_character_has_two_faces ha w, hw]

/-! ## §3 — the composite at the neutral weight -/

/-- The covers' readings composed at the neutral weight: `N(D) = ∑_{d ≤ D} μ(d) d^{−½}`. -/
noncomputable def neutralComposite (D : ℕ) : ℝ := ∑ d ∈ Ioc 0 D, muR d / Real.sqrt d

/-- A reading stays at depth zero: below every positive power. -/
def AtDepthZero (g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |g N| ≤ C * (N : ℝ) ^ ε

theorem sqrt_telescopes (N : ℕ) :
    ∑ d ∈ Ioc 0 N, (Real.sqrt d - Real.sqrt ((d - 1 : ℕ) : ℝ)) = Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le N), ih, Nat.add_sub_cancel]; ring

/-- **F — WHEN THE NEUTRAL COMPOSITE STAYS ON THE CIRCLE'S SCALE, THE FREE BALANCE IS AT THE WELD.**
By parts against the neutral weight `√d`: `M(D) = N(D)√D − ∑_{d ≤ D} N(d−1)(√d − √(d−1))`. -/
theorem the_free_balance_is_at_the_weld_of_the_neutral_composite (h : AtDepthZero neutralComposite) :
    RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis.FreeBalanceAtTheWeld := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  have hC0 : 0 ≤ C := by
    have h1 := hC 1 le_rfl
    simp at h1
    exact le_trans (abs_nonneg _) h1
  refine ⟨2 * C, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- M by parts against the neutral weight
  have hsplit : ∀ d ∈ Ioc 0 N, muR d = (muR d / Real.sqrt d) * Real.sqrt d := by
    intro d hd
    have : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (mem_Ioc.mp hd).1)
    field_simp
  have hM : ((RET.Convergence.TheDriftReturnsToTheWeld.M N : ℤ) : ℝ)
      = neutralComposite N * Real.sqrt N
        - ∑ d ∈ Ioc 0 N, neutralComposite (d - 1) * (Real.sqrt d - Real.sqrt ((d - 1 : ℕ) : ℝ)) := by
    rw [M_cast, sum_congr rfl hsplit]
    exact by_parts (fun d => muR d / Real.sqrt d) (fun d => Real.sqrt d) N
  -- every composite up to N is below C N^ε
  have hbound : ∀ k : ℕ, k ≤ N → |neutralComposite k| ≤ C * (N : ℝ) ^ ε := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [neutralComposite]; positivity
    · refine (hC k hk0).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk) hε.le
  have hsqrt : Real.sqrt N = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hpow : (N : ℝ) ^ ε * Real.sqrt N = (N : ℝ) ^ (1 / 2 + ε) := by
    rw [hsqrt, ← Real.rpow_add hN0]; ring_nf
  rw [hM]
  calc |neutralComposite N * Real.sqrt N
        - ∑ d ∈ Ioc 0 N, neutralComposite (d - 1) * (Real.sqrt d - Real.sqrt ((d - 1 : ℕ) : ℝ))|
      ≤ |neutralComposite N * Real.sqrt N|
        + |∑ d ∈ Ioc 0 N, neutralComposite (d - 1) * (Real.sqrt d - Real.sqrt ((d - 1 : ℕ) : ℝ))| :=
        abs_sub _ _
    _ ≤ C * (N : ℝ) ^ ε * Real.sqrt N
        + ∑ d ∈ Ioc 0 N, C * (N : ℝ) ^ ε * (Real.sqrt d - Real.sqrt ((d - 1 : ℕ) : ℝ)) := by
        gcongr
        · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hbound N le_rfl) (Real.sqrt_nonneg _)
        · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
          have hmono : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt d :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le d 1)
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hmono)]
          exact mul_le_mul_of_nonneg_right
            (hbound (d - 1) (le_trans (Nat.sub_le d 1) (mem_Ioc.mp hd).2)) (sub_nonneg.mpr hmono)
    _ = 2 * C * (N : ℝ) ^ (1 / 2 + ε) := by
        rw [← mul_sum, sqrt_telescopes, mul_assoc, hpow]; ring

/-- **F — the neutral composite on the circle's scale gives Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_the_neutral_composite (h : AtDepthZero neutralComposite) :
    RiemannHypothesis :=
  RET.Convergence.TheFreeBalanceAtTheWeldIsTheRiemannHypothesis.riemannHypothesis_of_freeBalanceAtTheWeld
    (the_free_balance_is_at_the_weld_of_the_neutral_composite h)

#print axioms each_cover_reads_through_its_character
#print axioms the_character_has_two_faces
#print axioms the_covers_are_neutral_iff
#print axioms on_the_weld_each_cover_is_neutral_weight_times_winding
#print axioms the_free_balance_is_at_the_weld_of_the_neutral_composite
#print axioms riemannHypothesis_of_the_neutral_composite

end RET.Convergence.TheCoversReadThroughTheirCharacters
