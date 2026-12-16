/-
Copyright (c) 2026 RET program. GPL-3.0.

# GCCCollapsesBothModesOfTheBinary — the GCC's collapse is the symmetrization of an exchange, and a
  symmetrization is a collapse exactly when its exchange squares to the identity and is the half-turn;
  on the closure coordinate the half-turn class is the half-return lattice, which the spiral reading
  sends to the outward leg; and collapsing then reading sends that lattice onto the two values of the
  binary, with the full-closure lattice as its kernel

## §1 — the two modes, forced by the collapse's two properties

An exchange `σ` acting on the radial displacement by `c` has symmetrization `½(id + σ)` acting by
`(1 + c)/2` (`sym_actsOnDisp`). That multiplier is idempotent exactly when `c² = 1`
(`symMult_idem_iff`): the exchange applied twice is the identity. It is `1` exactly when `c = 1`
(`symMult_eq_one_iff`) and `0` exactly when `c = −1` (`symMult_eq_zero_iff`). So an idempotent
symmetrization that is not the identity has `c² = 1` and `c = −1` (`collapse_forces_both_modes`).

The GCC's collapse is idempotent (`gccCollapse_idempotent`) and welds two distinct points
(`gccCollapse_welds_prior_posterior`), so it is not the identity (`gccCollapse_ne_id`). Any exchange
whose symmetrization is the collapse therefore acts on the displacement by `−1`
(`exchange_of_the_collapse_is_the_half_turn`), and by `+1` when applied twice. The shipped exchange
`zUnifier` does both (`zUnifier_outward`, `zUnifier_sq_downward`).

## §2 — the half-return lattice

`shearGen = ½ + (pitch/2)·i` (`TheProductPresentationIsTheRegisterSplit`) is half a rung and half a
winding. The spiral reading sends it to `−φ` (`spiralRead_shearGen`), the half closure
`exp(log φ + iπ)`, and its double `rungGen + windGen` to `φ²` (`spiralRead_two_shearGen`). Its
integer multiples read `(−φ)ⁿ` (`spiralRead_int_mul_shearGen`).

The shear lattice contains the register-pure lattice (`isLatticePoint_is_shear`), and a shear point
`m + n·shearGen` is a register-pure lattice point exactly when `n` is even
(`shear_point_isLatticePoint_iff_even`).

## §3 — collapse, then read

`collapseRead z := spiralRead (gccCollapse z)`.
- It ignores the radial coordinate (`collapseRead_add_real`).
- It is unchanged by one winding (`collapseRead_add_windGen`).
- Half a winding negates it (`collapseRead_add_half_winding`).
- At the origin it is `φ` (`collapseRead_zero`).

On the shear lattice `collapseRead (m + n·shearGen) = (−1)ⁿ·φ` (`collapseRead_shear_point`), and it
equals `collapseRead 0` exactly at the register-pure lattice points
(`collapseRead_eq_origin_iff_isLatticePoint`). The reading of the half-return lattice has modulus
`φⁿ` (`norm_spiralRead_int_mul_shearGen`), while its collapsed reading has modulus `φ` at every point
(`norm_collapseRead`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheProductPresentationIsTheRegisterSplit
import RET.Convergence.CouplingOutwardLegInstantiation
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.GCCCollapsesBothModesOfTheBinary

open Complex
open RET.Convergence.GCCSpectralCollapse
  (gccCollapse gccCollapse_idempotent gccCollapse_welds_prior_posterior zUnifier_involution)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp collapse_overwrites_radial)
open RET.Convergence.CouplingOutwardLegInstantiation (ActsOnDisp zUnifier_outward zUnifier_sq_downward)
open RET.Convergence.ReturnFaceIsTheSymmetrization (sym sym_zUnifier_eq_gccCollapse)
open RET.Convergence.ArenaIsTheTwoRegisterLattice (rungGen windGen IsLatticePoint)
open RET.Convergence.TheProductPresentationIsTheRegisterSplit
  (shearGen IsShearLatticePoint lattice_splits_componentwise)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead spiralRead_add spiralRead_ofReal pitch pitch_pos pitch_weld)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (scaleAddress_half phi_pos)

/-! ## §1 — the two modes, forced by the collapse's two properties -/

/-- The displacement multiplier of the symmetrization of an exchange with multiplier `c`. -/
noncomputable def symMult (c : ℝ) : ℝ := (1 + c) / 2

/-- **F — the symmetrization of an exchange acting by `c` acts by `(1 + c)/2`.** -/
theorem sym_actsOnDisp {σ : ℂ → ℂ} {c : ℝ} (h : ActsOnDisp σ c) : ActsOnDisp (sym σ) (symMult c) := by
  intro s
  have hs := h s
  unfold radialDisp at hs ⊢
  simp only [sym, symMult, Complex.mul_re, Complex.add_re] at hs ⊢
  norm_num at hs ⊢
  linarith

/-- **F — the symmetrization multiplier is idempotent exactly when the exchange squares to one.** -/
theorem symMult_idem_iff (c : ℝ) : symMult c * symMult c = symMult c ↔ c ^ 2 = 1 := by
  unfold symMult
  constructor
  · intro h; nlinarith [h]
  · intro h; nlinarith [h]

/-- **F — it is the identity multiplier exactly at `c = 1`.** -/
theorem symMult_eq_one_iff (c : ℝ) : symMult c = 1 ↔ c = 1 := by
  unfold symMult; constructor <;> intro h <;> linarith

/-- **F — it annihilates exactly at `c = −1`.** -/
theorem symMult_eq_zero_iff (c : ℝ) : symMult c = 0 ↔ c = -1 := by
  unfold symMult; constructor <;> intro h <;> linarith

/-- **F — AN IDEMPOTENT SYMMETRIZATION THAT IS NOT THE IDENTITY FORCES BOTH MODES.** The exchange
squares to one, and it is the half-turn `−1`. -/
theorem collapse_forces_both_modes (c : ℝ) (hidem : symMult c * symMult c = symMult c)
    (hne : symMult c ≠ 1) : c ^ 2 = 1 ∧ c = -1 := by
  have h2 : c ^ 2 = 1 := (symMult_idem_iff c).mp hidem
  refine ⟨h2, ?_⟩
  have hc1 : c ≠ 1 := fun h => hne ((symMult_eq_one_iff c).mpr h)
  have hfac : (c - 1) * (c + 1) = 0 := by nlinarith [h2]
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (by linarith) hc1
  · linarith

/-- **F — the collapse is not the identity**: it welds `0` and `1`, which are distinct. -/
theorem gccCollapse_ne_id : gccCollapse ≠ id := by
  intro h
  have h01 := gccCollapse_welds_prior_posterior
  rw [h] at h01
  exact zero_ne_one h01

/-- **F — ANY EXCHANGE WHOSE SYMMETRIZATION IS THE COLLAPSE ACTS ON THE DISPLACEMENT BY `−1`, AND ITS
SQUARE BY `+1`.** -/
theorem exchange_of_the_collapse_is_the_half_turn {σ : ℂ → ℂ} {c : ℝ} (hσ : ActsOnDisp σ c)
    (hsym : ∀ s, sym σ s = gccCollapse s) : c = -1 ∧ c ^ 2 = 1 := by
  have h1 := sym_actsOnDisp hσ 1
  rw [hsym, collapse_overwrites_radial] at h1
  have hr : radialDisp (1 : ℂ) = 1 / 2 := by unfold radialDisp; norm_num
  rw [hr] at h1
  have h0 : symMult c = 0 := by linarith
  have hc : c = -1 := (symMult_eq_zero_iff c).mp h0
  exact ⟨hc, by rw [hc]; norm_num⟩

/-- **F — the shipped exchange `zUnifier` is that exchange**: its symmetrization is the collapse, it
acts by `−1`, and applied twice it acts by `+1`. -/
theorem zUnifier_carries_both_modes :
    (∀ s, sym zUnifier s = gccCollapse s) ∧ ActsOnDisp zUnifier (-1) ∧
    ActsOnDisp (zUnifier ∘ zUnifier) 1 ∧ (∀ s, zUnifier (zUnifier s) = s) :=
  ⟨sym_zUnifier_eq_gccCollapse, zUnifier_outward, zUnifier_sq_downward, zUnifier_involution⟩

/-! ## §2 — the half-return lattice -/

theorem systole_eq : systole = 2 * Real.log phi := rfl

theorem systole_mul_half_pitch : systole * (pitch / 2) = Real.pi := by
  have hw := pitch_weld; linarith

/-- **F — half a winding reads `−1`.** -/
theorem spiralRead_half_winding : spiralRead (((pitch / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
  unfold spiralRead
  have h : (systole : ℂ) * (((pitch / 2 : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
    rw [← mul_assoc, ← Complex.ofReal_mul, systole_mul_half_pitch]
  rw [h, Complex.exp_pi_mul_I]

/-- **F — one winding reads `1`.** -/
theorem spiralRead_windGen : spiralRead windGen = 1 := by
  have h : windGen = ((pitch / 2 : ℝ) : ℂ) * Complex.I + ((pitch / 2 : ℝ) : ℂ) * Complex.I := by
    unfold windGen; push_cast; ring
  rw [h, spiralRead_add, spiralRead_half_winding]; norm_num

/-- **F — `shearGen` is half a rung plus half a winding.** -/
theorem shearGen_split : shearGen = ((1 / 2 : ℝ) : ℂ) + ((pitch / 2 : ℝ) : ℂ) * Complex.I := rfl

/-- **F — THE HALF STEP READS THE OUTWARD LEG `−φ`.** -/
theorem spiralRead_shearGen : spiralRead shearGen = -((phi : ℝ) : ℂ) := by
  rw [shearGen_split, spiralRead_add, spiralRead_ofReal, scaleAddress_half, spiralRead_half_winding]
  ring

/-- **F — its double is one rung plus one winding.** -/
theorem two_shearGen : (2 : ℂ) * shearGen = rungGen + windGen := by
  unfold shearGen rungGen windGen; push_cast; ring

/-- **F — and reads the downward leg `φ²`.** -/
theorem spiralRead_two_shearGen : spiralRead ((2 : ℂ) * shearGen) = ((phi ^ 2 : ℝ) : ℂ) := by
  rw [two_mul, spiralRead_add, spiralRead_shearGen]; push_cast; ring

/-- **F — the integer multiples of the half step read `(−φ)ⁿ`.** -/
theorem spiralRead_int_mul_shearGen (n : ℤ) :
    spiralRead ((n : ℂ) * shearGen) = (-((phi : ℝ) : ℂ)) ^ n := by
  unfold spiralRead
  rw [show (systole : ℂ) * ((n : ℂ) * shearGen) = (n : ℂ) * ((systole : ℂ) * shearGen) by ring,
    Complex.exp_int_mul]
  congr 1
  exact spiralRead_shearGen

/-- **F — so the reading of the half-return lattice has modulus `φⁿ`.** -/
theorem norm_spiralRead_int_mul_shearGen (n : ℤ) :
    ‖spiralRead ((n : ℂ) * shearGen)‖ = phi ^ n := by
  rw [spiralRead_int_mul_shearGen, norm_zpow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos phi_pos]

/-- **F — the register-pure lattice lies in the shear lattice.** -/
theorem isLatticePoint_is_shear {z : ℂ} (h : IsLatticePoint z) : IsShearLatticePoint z := by
  obtain ⟨m, n, rfl⟩ := h
  refine ⟨m - n, 2 * n, ?_⟩
  unfold rungGen windGen shearGen; push_cast; ring

/-- **F — a shear point is register-pure exactly when its half-step count is even.** -/
theorem shear_point_isLatticePoint_iff_even (m n : ℤ) :
    IsLatticePoint ((m : ℂ) * rungGen + (n : ℂ) * shearGen) ↔ Even n := by
  rw [lattice_splits_componentwise]
  have hre : ((m : ℂ) * rungGen + (n : ℂ) * shearGen).re = m + n / 2 := by
    simp [rungGen, shearGen]; ring
  have him : ((m : ℂ) * rungGen + (n : ℂ) * shearGen).im = n * (pitch / 2) := by
    simp [rungGen, shearGen]
  rw [hre, him]
  have hp : pitch ≠ 0 := pitch_pos.ne'
  constructor
  · rintro ⟨-, ⟨k, hk⟩⟩
    have : (n : ℝ) = 2 * k := by
      have := mul_right_cancel₀ hp (show (n : ℝ) / 2 * pitch = k * pitch by linarith)
      linarith
    exact ⟨k, by exact_mod_cast (show (n : ℝ) = k + k by linarith)⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨m + k, by push_cast; ring⟩, ⟨k, by push_cast; ring⟩⟩

/-- **F — the half step is not register-pure, and its double is.** -/
theorem the_half_step_has_index_two :
    ¬ IsLatticePoint shearGen ∧ IsLatticePoint ((2 : ℂ) * shearGen) := by
  constructor
  · have h := (shear_point_isLatticePoint_iff_even 0 1).not.mpr (by decide)
    simpa using h
  · rw [two_shearGen]; exact ⟨1, 1, by simp⟩

/-! ## §3 — collapse, then read -/

/-- The collapse followed by the spiral reading. -/
noncomputable def collapseRead (z : ℂ) : ℂ := spiralRead (gccCollapse z)

/-- **F — the collapse, as a sum.** -/
theorem gccCollapse_as_sum (z : ℂ) :
    gccCollapse z = ((1 / 2 : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [gccCollapse]

/-- **F — collapse-then-read is `φ` times the winding of the isometric coordinate.** -/
theorem collapseRead_factors (z : ℂ) :
    collapseRead z = ((phi : ℝ) : ℂ) * spiralRead (((z.im : ℝ) : ℂ) * Complex.I) := by
  unfold collapseRead
  rw [gccCollapse_as_sum, spiralRead_add, spiralRead_ofReal, scaleAddress_half]

/-- **F — it ignores the radial coordinate.** -/
theorem collapseRead_add_real (z : ℂ) (t : ℝ) : collapseRead (z + t) = collapseRead z := by
  rw [collapseRead_factors, collapseRead_factors]; simp

/-- **F — one winding leaves it unchanged.** -/
theorem collapseRead_add_windGen (z : ℂ) : collapseRead (z + windGen) = collapseRead z := by
  rw [collapseRead_factors, collapseRead_factors]
  have h : (((z + windGen).im : ℝ) : ℂ) * Complex.I = ((z.im : ℝ) : ℂ) * Complex.I + windGen := by
    simp [windGen]; ring
  rw [h, spiralRead_add, spiralRead_windGen, mul_one]

/-- **F — half a winding negates it.** -/
theorem collapseRead_add_half_winding (z : ℂ) :
    collapseRead (z + ((pitch / 2 : ℝ) : ℂ) * Complex.I) = -collapseRead z := by
  rw [collapseRead_factors, collapseRead_factors]
  have h : (((z + ((pitch / 2 : ℝ) : ℂ) * Complex.I).im : ℝ) : ℂ) * Complex.I
      = ((z.im : ℝ) : ℂ) * Complex.I + ((pitch / 2 : ℝ) : ℂ) * Complex.I := by
    simp; ring
  rw [h, spiralRead_add, spiralRead_half_winding]; ring

/-- **F — the half step negates it.** -/
theorem collapseRead_add_shearGen (z : ℂ) : collapseRead (z + shearGen) = -collapseRead z := by
  rw [shearGen_split, ← add_assoc, collapseRead_add_half_winding, collapseRead_add_real]

/-- **F — at the origin it is `φ`.** -/
theorem collapseRead_zero : collapseRead 0 = ((phi : ℝ) : ℂ) := by
  rw [collapseRead_factors]; simp [spiralRead]

/-- **F — its modulus is `φ` everywhere.** -/
theorem norm_collapseRead (z : ℂ) : ‖collapseRead z‖ = phi := by
  rw [collapseRead_factors, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos phi_pos]
  unfold spiralRead
  rw [Complex.norm_exp]
  simp

/-- **F — ON THE SHEAR LATTICE, COLLAPSE-THEN-READ IS `(−1)ⁿ·φ`.** -/
theorem collapseRead_shear_point (m n : ℤ) :
    collapseRead ((m : ℂ) * rungGen + (n : ℂ) * shearGen) = (-1 : ℂ) ^ n * ((phi : ℝ) : ℂ) := by
  have hsplit : (m : ℂ) * rungGen + (n : ℂ) * shearGen
      = (((m + n / 2 : ℝ)) : ℂ) + ((n * (pitch / 2) : ℝ) : ℂ) * Complex.I := by
    unfold rungGen shearGen; push_cast; ring
  rw [hsplit, add_comm, collapseRead_add_real, collapseRead_factors]
  have him : ((((n * (pitch / 2) : ℝ) : ℂ) * Complex.I).im : ℝ) = n * (pitch / 2) := by simp
  rw [him]
  unfold spiralRead
  rw [show (systole : ℂ) * (((n * (pitch / 2) : ℝ) : ℂ) * Complex.I)
      = (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by
    rw [show (systole : ℂ) * (((n * (pitch / 2) : ℝ) : ℂ) * Complex.I)
        = (n : ℂ) * (((systole * (pitch / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      systole_mul_half_pitch],
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  ring

/-- **F — ON THE SHEAR LATTICE, COLLAPSE-THEN-READ RETURNS ITS ORIGIN VALUE EXACTLY AT THE
REGISTER-PURE LATTICE POINTS.** -/
theorem collapseRead_eq_origin_iff_isLatticePoint (m n : ℤ) :
    collapseRead ((m : ℂ) * rungGen + (n : ℂ) * shearGen) = collapseRead 0 ↔
      IsLatticePoint ((m : ℂ) * rungGen + (n : ℂ) * shearGen) := by
  rw [shear_point_isLatticePoint_iff_even, collapseRead_shear_point, collapseRead_zero]
  have hφ : ((phi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast phi_pos.ne'
  constructor
  · intro h
    have h1 : (-1 : ℂ) ^ n = 1 := by
      have := mul_right_cancel₀ hφ (h.trans (one_mul _).symm)
      exact this
    rcases Int.even_or_odd n with he | ho
    · exact he
    · rw [ho.neg_one_zpow] at h1; norm_num at h1
  · intro he; rw [he.neg_one_zpow, one_mul]

/-! ## §4 — capstone -/

/-- **F (capstone).**

(i) The symmetrization of an exchange acting by `c` acts by `(1 + c)/2`; it is idempotent exactly
when `c² = 1` and annihilates exactly when `c = −1`; so an idempotent symmetrization that is not the
identity has `c² = 1` and `c = −1`.
(ii) The collapse is not the identity, and any exchange whose symmetrization is the collapse acts by
`−1`, with square `+1`.
(iii) The half step reads `−φ` and its double, one rung plus one winding, reads `φ²`; it is not a
register-pure lattice point and its double is.
(iv) Collapse-then-read ignores the radial coordinate, is unchanged by a winding, is negated by the
half step, has modulus `φ` everywhere, and on the shear lattice is `(−1)ⁿ·φ`, returning its origin
value exactly at the register-pure lattice points. -/
theorem gcc_collapses_both_modes_of_the_binary :
    (∀ c : ℝ, symMult c * symMult c = symMult c ↔ c ^ 2 = 1) ∧
    (∀ c : ℝ, symMult c * symMult c = symMult c → symMult c ≠ 1 → c ^ 2 = 1 ∧ c = -1) ∧
    gccCollapse ≠ id ∧
    (∀ (σ : ℂ → ℂ) (c : ℝ), ActsOnDisp σ c → (∀ s, sym σ s = gccCollapse s) → c = -1 ∧ c ^ 2 = 1) ∧
    (spiralRead shearGen = -((phi : ℝ) : ℂ) ∧ spiralRead ((2 : ℂ) * shearGen) = ((phi ^ 2 : ℝ) : ℂ)) ∧
    (¬ IsLatticePoint shearGen ∧ IsLatticePoint ((2 : ℂ) * shearGen)) ∧
    (∀ (z : ℂ) (t : ℝ), collapseRead (z + t) = collapseRead z) ∧
    (∀ z : ℂ, collapseRead (z + windGen) = collapseRead z) ∧
    (∀ z : ℂ, collapseRead (z + shearGen) = -collapseRead z) ∧
    (∀ z : ℂ, ‖collapseRead z‖ = phi) ∧
    (∀ m n : ℤ, collapseRead ((m : ℂ) * rungGen + (n : ℂ) * shearGen) = (-1 : ℂ) ^ n * ((phi : ℝ) : ℂ)) ∧
    (∀ m n : ℤ, collapseRead ((m : ℂ) * rungGen + (n : ℂ) * shearGen) = collapseRead 0 ↔
      IsLatticePoint ((m : ℂ) * rungGen + (n : ℂ) * shearGen)) :=
  ⟨symMult_idem_iff, collapse_forces_both_modes, gccCollapse_ne_id,
   fun _ _ hσ hsym => exchange_of_the_collapse_is_the_half_turn hσ hsym,
   ⟨spiralRead_shearGen, spiralRead_two_shearGen⟩, the_half_step_has_index_two,
   collapseRead_add_real, collapseRead_add_windGen, collapseRead_add_shearGen, norm_collapseRead,
   collapseRead_shear_point, collapseRead_eq_origin_iff_isLatticePoint⟩

/-! ## Axiom footprint -/

#print axioms sym_actsOnDisp
#print axioms collapse_forces_both_modes
#print axioms gccCollapse_ne_id
#print axioms exchange_of_the_collapse_is_the_half_turn
#print axioms spiralRead_shearGen
#print axioms spiralRead_int_mul_shearGen
#print axioms shear_point_isLatticePoint_iff_even
#print axioms the_half_step_has_index_two
#print axioms collapseRead_add_shearGen
#print axioms collapseRead_shear_point
#print axioms collapseRead_eq_origin_iff_isLatticePoint
#print axioms gcc_collapses_both_modes_of_the_binary

end RET.Convergence.GCCCollapsesBothModesOfTheBinary
