/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLegRestsOnlyAtTheOrigin — a map of the arena rests only at the origin exactly when its
  displacement is unimodular; a leg reversing orientation and resting only at the origin has trace
  `±1`, so its generator has trace `3` and expansion `φ²`

## §1 — resting only at the origin is a unimodular displacement

A map `M` of the arena (`2 × 2` integer matrices) **rests only at the origin** when every rational
point it returns to itself up to whole lattice quanta is a lattice point (`RestsOnlyAtTheOrigin`).
This holds exactly when `det (M − 1) = ±1` (`restsOnlyAtTheOrigin_iff`), and
`det (M − 1) = det M − tr M + 1` (`det_sub_one`).

## §2 — the leg's trace is a unit; the generator's trace is three

With `det L = −1`, `det (L − 1) = −tr L`, so a leg resting only at the origin has `tr L = ±1`
(`the_legs_trace_is_a_unit`), and its generator `L · L` has trace `3`
(`the_generators_trace_is_three`). The generator's displacement determinant is `−(tr L)²`
(`det_generator_sub_one`), so the generator rests only at the origin exactly when the leg does
(`the_generator_rests_only_where_the_leg_does`).

## §3 — the witnesses

`Mφ` rests only at the origin (`Mφ_rests_only_at_the_origin`). `!![2, 1; 1, 0]` has determinant `−1`
and does not rest only at the origin (`the_wider_leg_rests_elsewhere`): it returns `(½, ½)` to
itself up to the lattice quantum `(1, 0)` (`the_wider_leg_rests_at_the_half_point`).

## §4 — the generator's expansion is `φ²`

An eigenvalue `λ ≥ 1` of the generator of a leg with `det L = −1` resting only at the origin is `φ²`
(`the_expansion_is_phi_sq`).

A real `r` is **a leg's generator stretch** (`IsALegsGeneratorStretch`) when it is an eigenvalue of
`L · L` for some `L` with `det L = −1` resting only at the origin. `Mφ · Mφ` stretches `(φ, 1)` by `φ²`
(`Mφ_expands_by_phi_sq`), and for `r ≥ 1` being a leg's generator stretch is being `φ²`
(`isALegsGeneratorStretch_iff`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheGeneratorIsTheSquareOfALeg
import RET.Convergence.TheGoldenEquationIsTheSelfRelationWithItsLift
import Mathlib

namespace RET.Convergence.TheLegRestsOnlyAtTheOrigin

open RET.Convergence.GL2ZMobiusOrbits (Mat Mφ phi psi phi_add_psi phi_mul_psi one_lt_phi det_Mφ trace_Mφ)
open RET.Convergence.TheGeneratorIsTheSquareOfALeg (the_generators_trace_is_a_square_plus_two)

/-! ## §1 — resting only at the origin is a unimodular displacement -/

/-- A map of the arena **rests only at the origin**: a point it returns to itself up to whole
lattice quanta is a lattice point. -/
def RestsOnlyAtTheOrigin (M : Mat) : Prop :=
  ∀ x : Fin 2 → ℚ, (∀ i, ∃ n : ℤ, ((M.map (Int.cast : ℤ → ℚ)).mulVec x - x) i = n) →
    ∀ i, ∃ n : ℤ, x i = n

/-- **F — the displacement's determinant.** `det (M − 1) = det M − tr M + 1`. -/
theorem det_sub_one (M : Mat) : (M - 1).det = M.det - M.trace + 1 := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply]; ring

theorem map_sub_one_mulVec (M : Mat) (x : Fin 2 → ℚ) :
    (M.map (Int.cast : ℤ → ℚ)).mulVec x - x = ((M - 1).map (Int.cast : ℤ → ℚ)).mulVec x := by
  rw [Matrix.map_sub _ (fun a b => Int.cast_sub a b),
    Matrix.map_one (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- **F — RESTING ONLY AT THE ORIGIN IS A UNIMODULAR DISPLACEMENT.** -/
theorem restsOnlyAtTheOrigin_iff (M : Mat) :
    RestsOnlyAtTheOrigin M ↔ (M - 1).det = 1 ∨ (M - 1).det = -1 := by
  set N : Mat := M - 1 with hN
  set NQ : Matrix (Fin 2) (Fin 2) ℚ := N.map (Int.cast : ℤ → ℚ) with hNQ
  constructor
  · intro h
    have h' : ∀ x : Fin 2 → ℚ, (∀ i, ∃ n : ℤ, NQ.mulVec x i = n) → ∀ i, ∃ n : ℤ, x i = n := by
      intro x hx; apply h x; intro i; rw [map_sub_one_mulVec]; exact hx i
    have hne : NQ.det ≠ 0 := by
      intro h0
      obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      obtain ⟨n, hn⟩ :=
        h' ((1 / (2 * v i)) • v) (fun j => ⟨0, by rw [Matrix.mulVec_smul, hv0]; simp⟩) i
      have hhalf : ((1 / (2 * v i)) • v) i = 1 / 2 := by
        have hi' : v i ≠ 0 := hi
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp
      rw [hhalf] at hn
      have h2 : (2 * n : ℚ) = 1 := by linarith
      have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
      omega
    have hint : ∀ i j, ∃ n : ℤ, NQ⁻¹ i j = n := by
      intro i j
      have hu : IsUnit NQ.det := isUnit_iff_ne_zero.mpr hne
      have := h' (NQ⁻¹.mulVec (Pi.single j 1)) (fun k => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
        by_cases hk : k = j
        · subst hk; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hk]⟩) i
      simpa [Matrix.mulVec_single] using this
    choose B0 hB using hint
    set B : Mat := Matrix.of B0 with hBdef
    have hBQ : B.map (Int.cast : ℤ → ℚ) = NQ⁻¹ := by ext i j; simp [hBdef, hB]
    have hmul : N * B = 1 := by
      have h1 : (Int.castRingHom ℚ).mapMatrix (N * B) = (Int.castRingHom ℚ).mapMatrix 1 := by
        rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
        have e1 : N.map (Int.castRingHom ℚ) = NQ := rfl
        have e2 : B.map (Int.castRingHom ℚ) = NQ⁻¹ := hBQ
        rw [e1, e2, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne)]
      exact Matrix.map_injective (Int.cast_injective (α := ℚ)) h1
    have hu : IsUnit N.det :=
      IsUnit.of_mul_eq_one (b := B.det) (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
    exact Int.isUnit_iff.mp hu
  · intro hd x hx
    have hsq : N.det * N.det = 1 := by rcases hd with h | h <;> rw [h] <;> norm_num
    set B : Mat := N.det • N.adjugate with hB
    have hBN : B * N = 1 := by
      rw [hB, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]
    choose y hy using fun i => hx i
    have hyx : NQ.mulVec x = fun i => (y i : ℚ) := by
      ext i; rw [← hy i, map_sub_one_mulVec]
    have hmap : (B.map (Int.cast : ℤ → ℚ)) * NQ = 1 := by
      have : (Int.castRingHom ℚ).mapMatrix (B * N) = 1 := by rw [hBN, map_one]
      rw [map_mul] at this; exact this
    have hx' : x = (B.map (Int.cast : ℤ → ℚ)).mulVec (NQ.mulVec x) := by
      rw [Matrix.mulVec_mulVec, hmap, Matrix.one_mulVec]
    intro i
    refine ⟨B.mulVec y i, ?_⟩
    rw [hx', hyx]
    have := RingHom.map_mulVec (Int.castRingHom ℚ) B y i
    simpa using this.symm

/-! ## §2 — a leg resting only at the origin has unit trace; the generator's trace is three -/

/-- **F — A LEG RESTING ONLY AT THE ORIGIN HAS UNIT TRACE.** With `det L = −1`,
`det (L − 1) = −tr L`. -/
theorem the_legs_trace_is_a_unit (L : Mat) (hdet : L.det = -1) (h : RestsOnlyAtTheOrigin L) :
    L.trace = 1 ∨ L.trace = -1 := by
  have := (restsOnlyAtTheOrigin_iff L).mp h
  rw [det_sub_one, hdet] at this
  omega

/-- **F — THE GENERATOR'S TRACE IS THREE.** -/
theorem the_generators_trace_is_three (L : Mat) (hdet : L.det = -1) (h : RestsOnlyAtTheOrigin L) :
    (L * L).trace = 3 := by
  rw [the_generators_trace_is_a_square_plus_two L hdet]
  rcases the_legs_trace_is_a_unit L hdet h with h1 | h1 <;> rw [h1] <;> norm_num

/-- **F — the generator's displacement determinant is minus the square of the leg's trace.** -/
theorem det_generator_sub_one (L : Mat) (hdet : L.det = -1) :
    (L * L - 1).det = -L.trace ^ 2 := by
  rw [det_sub_one, Matrix.det_mul, hdet, the_generators_trace_is_a_square_plus_two L hdet]; ring

/-- **F — THE GENERATOR RESTS ONLY WHERE THE LEG DOES.** -/
theorem the_generator_rests_only_where_the_leg_does (L : Mat) (hdet : L.det = -1) :
    RestsOnlyAtTheOrigin (L * L) ↔ RestsOnlyAtTheOrigin L := by
  rw [restsOnlyAtTheOrigin_iff, restsOnlyAtTheOrigin_iff, det_generator_sub_one L hdet,
    det_sub_one, hdet]
  constructor
  · rintro (h | h)
    · nlinarith [sq_nonneg L.trace]
    · have : (L.trace - 1) * (L.trace + 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h1 | h1
      · right; linarith
      · left; linarith
  · rintro (h | h)
    · right; have : L.trace = -1 := by linarith
      rw [this]; norm_num
    · right; have : L.trace = 1 := by linarith
      rw [this]; norm_num

/-! ## §3 — the witnesses -/

/-- **F — `Mφ` rests only at the origin.** -/
theorem Mφ_rests_only_at_the_origin : RestsOnlyAtTheOrigin Mφ := by
  rw [restsOnlyAtTheOrigin_iff, det_sub_one, det_Mφ, trace_Mφ]; right; norm_num

/-- **F — THE WIDER LEG RESTS ELSEWHERE.** `!![2, 1; 1, 0]` reverses orientation and does not rest
only at the origin. -/
theorem the_wider_leg_rests_elsewhere :
    (!![2, 1; 1, 0] : Mat).det = -1 ∧ ¬ RestsOnlyAtTheOrigin !![2, 1; 1, 0] := by
  have hdet : (!![2, 1; 1, 0] : Mat).det = -1 := by simp [Matrix.det_fin_two]
  have htr : (!![2, 1; 1, 0] : Mat).trace = 2 := by simp [Matrix.trace_fin_two]
  refine ⟨hdet, ?_⟩
  rw [restsOnlyAtTheOrigin_iff, det_sub_one, hdet, htr]; norm_num

/-- **F — and it rests at the half-point `(½, ½)`.** -/
theorem the_wider_leg_rests_at_the_half_point :
    ((!![2, 1; 1, 0] : Mat).map (Int.cast : ℤ → ℚ)).mulVec ![1 / 2, 1 / 2] - ![1 / 2, 1 / 2] =
      fun i => ((![1, 0] : Fin 2 → ℤ) i : ℚ) := by
  ext i; fin_cases i <;> simp

/-! ## §4 — the generator's expansion is `φ²` -/

/-- The arena's `φ` is the scale address's `φ`. -/
theorem phi_eq : phi = RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi := rfl

/-- **F — THE GENERATOR'S EXPANSION IS `φ²`.** An eigenvalue `λ ≥ 1` of the generator of a leg
reversing orientation and resting only at the origin is `φ²`. -/
theorem the_expansion_is_phi_sq (L : Mat) (hdet : L.det = -1) (h : RestsOnlyAtTheOrigin L)
    (lam : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0)
    (hev : ((L * L).map (Int.cast : ℤ → ℝ)).mulVec v = lam • v) (h1 : 1 ≤ lam) :
    lam = phi ^ 2 := by
  set G : Matrix (Fin 2) (Fin 2) ℝ := (L * L).map (Int.cast : ℤ → ℝ) with hG
  have htr : G.trace = 3 := by
    have := AddMonoidHom.map_trace (Int.castAddHom ℝ) (L * L)
    rw [the_generators_trace_is_three L hdet h] at this
    simpa [hG] using this.symm
  have hdG : G.det = 1 := by
    have := RingHom.map_det (Int.castRingHom ℝ) (L * L)
    rw [Matrix.det_mul, hdet] at this
    simpa [hG] using this.symm
  have hch := RET.Convergence.TheGoldenEquationIsTheSelfRelationWithItsLift.cayley_hamilton_two G
  rw [htr, hdG] at hch
  have e1 : (G * G).mulVec v = (lam * lam) • v := by
    rw [← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, hev, smul_smul]
  have e2 : (G * G).mulVec v = (3 * lam - 1) • v := by
    rw [hch, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hev, Matrix.one_mulVec,
      smul_smul, one_smul, sub_smul, one_smul]
  have e3 : (lam * lam - (3 * lam - 1)) • v = 0 := by rw [sub_smul, ← e1, ← e2, sub_self]
  have hq : lam * lam = 3 * lam - 1 := by
    rcases smul_eq_zero.mp e3 with h4 | h4
    · linarith
    · exact absurd h4 hv
  have hs := phi_add_psi
  have hp := phi_mul_psi
  have hfac : (lam - phi ^ 2) * (lam - psi ^ 2) = 0 := by
    have hsq : phi ^ 2 + psi ^ 2 = 3 := by nlinarith
    have hpp : phi ^ 2 * psi ^ 2 = 1 := by rw [← mul_pow, hp]; norm_num
    linear_combination hq - lam * hsq + hpp
  rcases mul_eq_zero.mp hfac with h2 | h2
  · linarith
  · exfalso
    have hpsi2 : psi ^ 2 < 1 := by
      have := one_lt_phi
      have hpsi : psi = 1 - phi := by linarith
      rw [hpsi]; nlinarith
    linarith

/-- A real `r` is **a leg's generator stretch**: an eigenvalue of `L · L` for some `L` with
`det L = −1` resting only at the origin. -/
def IsALegsGeneratorStretch (r : ℝ) : Prop :=
  ∃ (L : Mat) (v : Fin 2 → ℝ), L.det = -1 ∧ RestsOnlyAtTheOrigin L ∧ v ≠ 0 ∧
    ((L * L).map (Int.cast : ℤ → ℝ)).mulVec v = r • v

/-- **F — `Mφ · Mφ` stretches `(φ, 1)` by `φ²`.** -/
theorem Mφ_expands_by_phi_sq :
    ((Mφ * Mφ).map (Int.cast : ℤ → ℝ)).mulVec ![phi, 1] = phi ^ 2 • ![phi, 1] := by
  have hphi : phi * phi = phi + 1 := by
    have := (RET.Convergence.TheGoldenEquationIsTheSelfRelationWithItsLift.at_the_sink_the_solutions_are_phi_and_psi
      phi).mpr (Or.inl rfl)
    rwa [RET.Convergence.TheGoldenEquationIsTheSelfRelationWithItsLift.sink_deg] at this
  rw [RET.Convergence.GL2ZMobiusOrbits.Mφ_sq_explicit]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [hphi]

/-- **F — A STRETCH AT LEAST ONE IS A LEG'S GENERATOR STRETCH EXACTLY WHEN IT IS `φ²`.** -/
theorem isALegsGeneratorStretch_iff {r : ℝ} (hr : 1 ≤ r) : IsALegsGeneratorStretch r ↔ r = phi ^ 2 := by
  constructor
  · rintro ⟨L, v, hdet, hrest, hv, hev⟩
    exact the_expansion_is_phi_sq L hdet hrest r v hv hev hr
  · rintro rfl
    exact ⟨Mφ, ![phi, 1], det_Mφ, Mφ_rests_only_at_the_origin,
      fun h0 => by simpa using congrFun h0 1, Mφ_expands_by_phi_sq⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the leg rests only at the origin, and the rung is its generator's expansion.**
(i) A map of the arena rests only at the origin exactly when its displacement `M − 1` is unimodular.
(ii) A leg reversing orientation and resting only at the origin has trace `±1`, its generator has
trace `3`, and the generator rests only at the origin exactly when the leg does.
(iii) `Mφ` is such a leg; `!![2, 1; 1, 0]` reverses orientation and does not rest only at the origin.
(iv) An eigenvalue `λ ≥ 1` of such a generator is `φ²`; a stretch `r ≥ 1` is a leg's generator stretch
exactly when `r = φ²`. -/
theorem the_leg_rests_only_at_the_origin :
    (∀ M : Mat, RestsOnlyAtTheOrigin M ↔ (M - 1).det = 1 ∨ (M - 1).det = -1) ∧
    (∀ L : Mat, L.det = -1 → RestsOnlyAtTheOrigin L →
      (L.trace = 1 ∨ L.trace = -1) ∧ (L * L).trace = 3) ∧
    (∀ L : Mat, L.det = -1 → (RestsOnlyAtTheOrigin (L * L) ↔ RestsOnlyAtTheOrigin L)) ∧
    RestsOnlyAtTheOrigin Mφ ∧
    ((!![2, 1; 1, 0] : Mat).det = -1 ∧ ¬ RestsOnlyAtTheOrigin !![2, 1; 1, 0]) ∧
    (∀ L : Mat, L.det = -1 → RestsOnlyAtTheOrigin L → ∀ (lam : ℝ) (v : Fin 2 → ℝ), v ≠ 0 →
      ((L * L).map (Int.cast : ℤ → ℝ)).mulVec v = lam • v → 1 ≤ lam → lam = phi ^ 2) ∧
    (∀ r : ℝ, 1 ≤ r → (IsALegsGeneratorStretch r ↔ r = phi ^ 2)) :=
  ⟨restsOnlyAtTheOrigin_iff,
   fun L hdet h => ⟨the_legs_trace_is_a_unit L hdet h, the_generators_trace_is_three L hdet h⟩,
   the_generator_rests_only_where_the_leg_does, Mφ_rests_only_at_the_origin,
   the_wider_leg_rests_elsewhere, the_expansion_is_phi_sq, fun _ hr => isALegsGeneratorStretch_iff hr⟩

/-! ## Axiom footprint -/

#print axioms restsOnlyAtTheOrigin_iff
#print axioms the_legs_trace_is_a_unit
#print axioms the_generators_trace_is_three
#print axioms the_generator_rests_only_where_the_leg_does
#print axioms the_wider_leg_rests_elsewhere
#print axioms the_expansion_is_phi_sq
#print axioms Mφ_expands_by_phi_sq
#print axioms isALegsGeneratorStretch_iff
#print axioms the_leg_rests_only_at_the_origin

end RET.Convergence.TheLegRestsOnlyAtTheOrigin
