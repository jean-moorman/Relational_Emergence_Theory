/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDFourCoxeterHalfTurnLiftsThroughTheHurwitzReflections — the reflection in a Hurwitz unit root `u`
  is `x ↦ −u x̄ u`, which scales norms by `|u|⁴` and fixes what is orthogonal to `u`; the four simple
  reflections of `wD` in `ω², 1, i, j` compose to `x ↦ a x b` with `a = (−1 + i − j + k)/2` of order `3`
  and `b = (1 + i − j − k)/2` of order `6`, and the cube is `−1`; the other two reflections fix the
  half-turn plane `−1 + i`, `−1 + j` of `wD` pointwise, so `wD` negates it through the quaternionic part
  alone, while `wD` itself carries the order into the hyperbolic plane; the half-turn of that plane (`−1`
  on it, `1` on its orthogonal complement) is `x ↦ p x q / 3` with `p = −i + j − k`, `q = −i + j + k`;
  every integer pair inducing a non-zero multiple of it is an integer multiple of `(p, q)`, so has no real
  part and squares to minus its norm; no integer pair, in particular no pair of Hurwitz units, induces
  it exactly; and the pairs of Hurwitz units acting as `−1` on the plane are exactly `±(1, −1)`,
  `±(a, b)`, `±(ā, b̄)`

## §1 — the product on integer 4-vectors

`hmul` is the quaternion product on `ℤ⁴`; on doubled coordinates it is the shipped unhalved product
(`rawMul_eq_hmul`), and on units twice the shipped `mul` (`hmul_units`).

## §2 — reflections

For all `U, X`: `−U X̄ U = |U|² X − 2 (X·U) U` (`refl_identity`), `|U X̄ U|² = |U|⁴ |X|²` (`refl_norm`),
`−U X̄ U = |U|² X` when `X·U = 0` (`refl_fixes_perp`), `−U Ū U = −|U|² U` (`refl_negates_root`), and two
reflections compose to `U V̄ X V̄ U` (`two_reflections`). In the doubled coordinates `Bc` of the
Hurwitz part of `ℤ⁴ ⊕ U`, the simple reflection of `wD` in the root `u ∈ {ω², 1, i, j}` satisfies
`4 · Bc (s n) = −U (Bc n)‾ U` (`simple_reflections_are_quaternionic`).

## §3 — the finite Coxeter element

`cD := s₀ s₁ s₂ s₃`. `4 · Bc (cD n) = A (Bc n) B` with `A = 2a`, `B = 2b`, and `cD` fixes the
hyperbolic coordinates (`finite_coxeter_is_a_unit_pair`); `a = ω² · 1̄ · i · j̄`, `b = j̄ · i · 1̄ · ω²`,
of orders `3` and `6`, with `a³ = 1`, `b³ = −1`, and `cD³` is `−1` on the Hurwitz part
(`the_unit_pair`). `wD = cD s₄ s₅`; `s₄`, `s₅` fix the plane of `−1 + i`, `−1 + j` and `cD` negates it,
while `wD` does not preserve the Hurwitz summand (`wD_is_quaternionic_on_the_plane`).

## §4 — the half-turn of the plane

`H = 3 R` with `R` the half-turn of the plane: `H² = 9`, `H` is `−3` on `−1 + i`, `−1 + j` and `3` on
`1 + i + j`, `k` (`H_is_three_half_turns`), and `p X q = H X` (`the_half_turn_lift`); `p`, `q` have
norm `3`, no real part, and square to `−3` (`the_lift_squares_to_minus_its_norm`). Every integer pair
with `p' X q' = m · H X`, `m ≠ 0`, is `(s p, t q)` with `s t = m` (`every_lift_is_a_multiple`), so has no
real part and squares to minus its norm (`every_lift_is_non_split`). No integer pair satisfies
`3 · p' X q' = 4 · H X` (`no_unit_pair_gives_the_half_turn`), which is what a pair of Hurwitz units
inducing the half-turn would satisfy. The pairs of Hurwitz units with `U P V = −4 P` on both plane
vectors are exactly six (`unit_pairs_negating_the_plane`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheHalfTurnsOfTheCoxeterReturns

set_option linter.unusedVariables false

namespace RET.Convergence.TheDFourCoxeterHalfTurnLiftsThroughTheHurwitzReflections

open Matrix hiding vec
open RET.Neuro.BinaryTetrahedralUnits
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.AxisGateGroupIsCyclic (npow)
open RET.Convergence.TheHurwitzUnitsAreTheNormFourVectors (vec rawMul rawMul_halves)
open RET.Convergence.TheHurwitzUnitsAreTheAffineDFourRoots (dRoot comb sD wD)
open RET.Convergence.TheHalfTurnsOfTheCoxeterReturns (planeD)

/-! ## §1 — the product on integer 4-vectors -/

/-- Integer 4-vectors. -/
abbrev V4 : Type := Fin 4 → ℤ

/-- The quaternion product. -/
def hmul (x y : V4) : V4 :=
  ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1,
    x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0]

/-- The conjugate. -/
def hconj (x : V4) : V4 := ![x 0, -x 1, -x 2, -x 3]

/-- The dot product. -/
def dot4 (x y : V4) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- The norm. -/
def nrm (x : V4) : ℤ := dot4 x x

/-- The real unit. -/
def e0 : V4 := ![1, 0, 0, 0]

/-- **F — on doubled coordinates `hmul` is the shipped unhalved product.** -/
theorem rawMul_eq_hmul (x y : HQ) : rawMul x y = hmul (vec x) (vec y) := by
  funext i; fin_cases i <;> rfl

/-- **F — on units `hmul` is twice the shipped product.** -/
theorem hmul_units : ∀ x ∈ units, ∀ y ∈ units, hmul (vec x) (vec y) = fun i => 2 * vec (mul x y) i := by
  intro x hx y hy
  rw [← rawMul_eq_hmul, rawMul_halves x hx y hy]

/-! ## §2 — reflections -/

/-- **F — `−U X̄ U = |U|² X − 2 (X·U) U`.** -/
theorem refl_identity (U X : V4) :
    -(hmul (hmul U (hconj X)) U) = nrm U • X - (2 * dot4 X U) • U := by
  funext i; fin_cases i <;> simp [hmul, hconj, nrm, dot4] <;> ring

/-- **F — `|U X̄ U|² = |U|⁴ |X|²`.** -/
theorem refl_norm (U X : V4) : nrm (hmul (hmul U (hconj X)) U) = nrm U ^ 2 * nrm X := by
  simp [nrm, dot4, hmul, hconj]; ring

/-- **F — `−U X̄ U = |U|² X` when `X` is orthogonal to `U`.** -/
theorem refl_fixes_perp (U X : V4) (h : dot4 X U = 0) : -(hmul (hmul U (hconj X)) U) = nrm U • X := by
  rw [refl_identity, h]; simp

/-- **F — `−U Ū U = −|U|² U`.** -/
theorem refl_negates_root (U : V4) : -(hmul (hmul U (hconj U)) U) = -(nrm U • U) := by
  rw [refl_identity]
  have : dot4 U U = nrm U := rfl
  rw [this]; funext i; simp; ring

/-- **F — two reflections compose to `X ↦ U V̄ X V̄ U`.** -/
theorem two_reflections (U V X : V4) :
    hmul (hmul U (hconj (-(hmul (hmul V (hconj X)) V)))) U =
      -(hmul (hmul (hmul U (hconj V)) X) (hmul (hconj V) U)) := by
  funext i; fin_cases i <;> simp [hmul, hconj] <;> ring

/-- **F — the four simple roots have norm `4` in doubled coordinates.** -/
theorem dRoot_norm : ∀ i : Fin 4, nrm (vec (dRoot i)) = 4 := by decide

/-- The doubled coordinates of the Hurwitz part of `ℤ⁴ ⊕ U`, in the basis `ω², 1, i, j`. -/
def Bc : Matrix (Fin 4) (Fin 6) ℤ :=
  !![-1, 2, 0, 0, 0, 0; -1, 0, 2, 0, 0, 0; -1, 0, 0, 2, 0, 0; -1, 0, 0, 0, 0, 0]

/-- **F — `Bc` reads the shipped `comb`.** -/
theorem Bc_is_comb (n : Fin 6 → ℤ) : Bc *ᵥ n = vec (comb ![n 0, n 1, n 2, n 3]) := by
  funext i; fin_cases i <;> simp [Bc, vec, comb, mulVec, dotProduct, Fin.sum_univ_succ]

/-- `4 − 2 U Uᵀ`. -/
def reflMat (U : V4) : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b => (if a = b then 4 else 0) - 2 * U a * U b

theorem reflMat_mulVec (U X : V4) : reflMat U *ᵥ X = (4 : ℤ) • X - (2 * dot4 X U) • U := by
  funext a; fin_cases a <;> simp [reflMat, mulVec, dotProduct, Fin.sum_univ_four, dot4] <;> ring

theorem simple_reflection_matrices :
    ∀ i : Fin 4, (4 : ℤ) • (Bc * sD (Fin.castLE (by norm_num) i)) = reflMat (vec (dRoot i)) * Bc := by
  decide +kernel

/-- **F — THE SIMPLE REFLECTIONS ARE QUATERNIONIC**: on the Hurwitz part the reflection of `wD` in
`u ∈ {ω², 1, i, j}` is `X ↦ −U X̄ U / 4`. -/
theorem simple_reflections_are_quaternionic (i : Fin 4) (n : Fin 6 → ℤ) :
    (4 : ℤ) • (Bc *ᵥ (sD (Fin.castLE (by norm_num) i) *ᵥ n)) =
      -(hmul (hmul (vec (dRoot i)) (hconj (Bc *ᵥ n))) (vec (dRoot i))) := by
  rw [refl_identity, dRoot_norm, ← reflMat_mulVec, mulVec_mulVec, ← smul_mulVec, mulVec_mulVec,
    ← mulVec_mulVec, simple_reflection_matrices, ← mulVec_mulVec]

/-! ## §3 — the finite Coxeter element -/

/-- The product of the four simple reflections in `ω², 1, i, j`. -/
def cD : Matrix (Fin 6) (Fin 6) ℤ := sD 0 * sD 1 * sD 2 * sD 3

theorem cD_eq : cD = !![2, -1, -1, -1, 0, 0; 1, -1, 0, 0, 0, 0; 1, 0, -1, 0, 0, 0; 1, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1] := by decide +kernel

/-- `a = (−1 + i − j + k)/2`. -/
def aQ : HQ := ⟨-1, 1, -1, 1⟩
/-- `b = (1 + i − j − k)/2`. -/
def bQ : HQ := ⟨1, 1, -1, -1⟩

/-- **F — THE FINITE COXETER ELEMENT IS A UNIT PAIR**: `4 · Bc (cD n) = A (Bc n) B`, and `cD` fixes the
two hyperbolic coordinates. -/
theorem finite_coxeter_is_a_unit_pair (n : Fin 6 → ℤ) :
    (4 : ℤ) • (Bc *ᵥ (cD *ᵥ n)) = hmul (hmul (vec aQ) (Bc *ᵥ n)) (vec bQ) ∧
    (cD *ᵥ n) 4 = n 4 ∧ (cD *ᵥ n) 5 = n 5 := by
  rw [cD_eq]
  refine ⟨?_, ?_, ?_⟩
  · funext i; fin_cases i <;>
      simp [Bc, hmul, vec, aQ, bQ, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · simp [mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [mulVec, dotProduct, Fin.sum_univ_succ]

/-- **F — the unit pair: `a = ω² · 1̄ · i · j̄`, `b = j̄ · i · 1̄ · ω²`, of orders `3` and `6`, with
`a³ = 1`, `b³ = −1`; and `cD³` is `−1` on the Hurwitz part and `1` on the hyperbolic plane.** -/
theorem the_unit_pair :
    aQ = mul (mul (mul (dRoot 0) (conj (dRoot 1))) (dRoot 2)) (conj (dRoot 3)) ∧
    bQ = mul (mul (mul (conj (dRoot 3)) (dRoot 2)) (conj (dRoot 1))) (dRoot 0) ∧
    aQ ∈ units ∧ bQ ∈ units ∧ order aQ = 3 ∧ order bQ = 6 ∧
    npow 3 aQ = one ∧ npow 3 bQ = negOne ∧
    cD ^ 3 = !![-1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; 0, 0, 0, -1, 0, 0;
      0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [cD_eq]; decide +kernel

/-- **F — `wD = cD s₄ s₅`; `s₄` and `s₅` fix the plane pointwise and `cD` negates it; `wD` does not
preserve the Hurwitz summand.** -/
theorem wD_is_quaternionic_on_the_plane :
    wD = cD * sD 4 * sD 5 ∧ sD 4 * planeD = planeD ∧ sD 5 * planeD = planeD ∧
    cD * planeD = -planeD ∧ wD 5 0 ≠ 0 := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## §4 — the half-turn of the plane -/

/-- Three times the half-turn of the plane of `−1 + i`, `−1 + j`, in doubled coordinates. -/
def H : Matrix (Fin 4) (Fin 4) ℤ := !![-1, 2, 2, 0; 2, -1, 2, 0; 2, 2, -1, 0; 0, 0, 0, 3]

/-- **F — `H² = 9`; `H` is `−3` on `−1 + i`, `−1 + j` and `3` on `1 + i + j`, `k`.** -/
theorem H_is_three_half_turns :
    H * H = (9 : ℤ) • 1 ∧ H *ᵥ ![-2, 2, 0, 0] = (-3 : ℤ) • ![-2, 2, 0, 0] ∧
    H *ᵥ ![-2, 0, 2, 0] = (-3 : ℤ) • ![-2, 0, 2, 0] ∧ H *ᵥ ![2, 2, 2, 0] = (3 : ℤ) • ![2, 2, 2, 0] ∧
    H *ᵥ ![0, 0, 0, 2] = (3 : ℤ) • ![0, 0, 0, 2] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **F — the plane vectors are `Bc` of the shipped plane.** -/
theorem the_plane_in_doubled_coordinates :
    Bc *ᵥ (fun r => planeD r 0) = ![-2, 2, 0, 0] ∧ Bc *ᵥ (fun r => planeD r 1) = ![-2, 0, 2, 0] := by
  decide

/-- `−i + j − k`. -/
def pL : V4 := ![0, -1, 1, -1]
/-- `−i + j + k`. -/
def qL : V4 := ![0, -1, 1, 1]

/-- **F — THE HALF-TURN LIFT: `p X q = H X` for all `X`.** -/
theorem the_half_turn_lift (X : V4) : hmul (hmul pL X) qL = H *ᵥ X := by
  funext i; fin_cases i <;> simp [hmul, pL, qL, H, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- **F — `p` and `q` have norm `3`, no real part, and square to `−3`.** -/
theorem the_lift_squares_to_minus_its_norm :
    nrm pL = 3 ∧ nrm qL = 3 ∧ pL 0 = 0 ∧ qL 0 = 0 ∧
    hmul pL pL = (-nrm pL) • e0 ∧ hmul qL qL = (-nrm qL) • e0 := by
  decide

theorem hmul_smul_right (m : ℤ) (x y : V4) : hmul x (m • y) = m • hmul x y := by
  funext i; fin_cases i <;> simp [hmul] <;> ring

theorem hmul_smul_left (m : ℤ) (x y : V4) : hmul (m • x) y = m • hmul x y := by
  funext i; fin_cases i <;> simp [hmul] <;> ring

theorem left_identity (p q x : V4) :
    hmul (hmul x (hconj p)) (hmul (hmul p e0) q) = hmul (hconj p) (hmul (hmul p x) q) := by
  funext i; fin_cases i <;> simp [hmul, hconj, e0] <;> ring

theorem right_identity (p q x : V4) :
    hmul (hmul (hmul p e0) q) (hmul (hconj q) x) = hmul (hmul (hmul p x) q) (hconj q) := by
  funext i; fin_cases i <;> simp [hmul, hconj, e0] <;> ring

theorem smul_cancel4 {m : ℤ} (hm : m ≠ 0) {u v : V4} (h : m • u = m • v) : u = v := by
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hm this

/-- **F — EVERY INTEGER LIFT IS A MULTIPLE**: if `p' X q' = m · H X` for all `X` with `m ≠ 0`, then
`p' = s p`, `q' = t q` with `s t = m`. -/
theorem every_lift_is_a_multiple (p q : V4) (m : ℤ) (hm : m ≠ 0)
    (h : ∀ X, hmul (hmul p X) q = m • (H *ᵥ X)) :
    ∃ s t : ℤ, p = s • pL ∧ q = t • qL ∧ s * t = m := by
  have hL : ∀ x, hmul (hmul x (hconj p)) (H *ᵥ e0) = hmul (hconj p) (H *ᵥ x) := by
    intro x
    have e := left_identity p q x
    rw [h, h, hmul_smul_right, hmul_smul_right] at e
    exact smul_cancel4 hm e
  have hR : ∀ x, hmul (H *ᵥ e0) (hmul (hconj q) x) = hmul (H *ᵥ x) (hconj q) := by
    intro x
    have e := right_identity p q x
    rw [h, h, hmul_smul_left, hmul_smul_left] at e
    exact smul_cancel4 hm e
  have l1 := hL ![0, 1, 0, 0]
  have l3 := hL ![0, 0, 0, 1]
  have r1 := hR ![0, 1, 0, 0]
  have r3 := hR ![0, 0, 0, 1]
  have a1 := congrFun l1 0; have a2 := congrFun l1 1; have a3 := congrFun l1 2
  have a4 := congrFun l1 3
  have b1 := congrFun l3 0; have b2 := congrFun l3 1; have b3 := congrFun l3 2
  have b4 := congrFun l3 3
  have c1 := congrFun r1 0; have c2 := congrFun r1 1; have c3 := congrFun r1 2
  have c4 := congrFun r1 3
  have d1 := congrFun r3 0; have d2 := congrFun r3 1; have d3 := congrFun r3 2
  have d4 := congrFun r3 3
  simp [hmul, hconj, H, e0, mulVec, dotProduct, Fin.sum_univ_four] at a1 a2 a3 a4 b1 b2 b3 b4
  simp [hmul, hconj, H, e0, mulVec, dotProduct, Fin.sum_univ_four] at c1 c2 c3 c4 d1 d2 d3 d4
  have hp0 : p 0 = 0 := by omega
  have hp1 : p 1 = -p 2 := by omega
  have hp3 : p 3 = -p 2 := by omega
  have hq0 : q 0 = 0 := by omega
  have hq1 : q 1 = -q 2 := by omega
  have hq3 : q 3 = q 2 := by omega
  have hpe : p = p 2 • pL := by
    funext i; fin_cases i <;> simp [pL, hp0, hp1, hp3]
  have hqe : q = q 2 • qL := by
    funext i; fin_cases i <;> simp [qL, hq0, hq1, hq3]
  refine ⟨p 2, q 2, hpe, hqe, ?_⟩
  have e := congrFun (h e0) 0
  rw [hpe, hqe] at e
  simp [hmul, pL, qL, H, e0] at e
  linarith

/-- **F — EVERY INTEGER LIFT IS NON-SPLIT**: both members have no real part and square to minus their
norms. -/
theorem every_lift_is_non_split (p q : V4) (m : ℤ) (hm : m ≠ 0)
    (h : ∀ X, hmul (hmul p X) q = m • (H *ᵥ X)) :
    p 0 = 0 ∧ q 0 = 0 ∧ hmul p p = (-nrm p) • e0 ∧ hmul q q = (-nrm q) • e0 := by
  obtain ⟨s, t, rfl, rfl, -⟩ := every_lift_is_a_multiple p q m hm h
  refine ⟨by simp [pL], by simp [qL], ?_, ?_⟩
  · funext i; fin_cases i <;> simp [hmul, pL, nrm, dot4, e0]; ring
  · funext i; fin_cases i <;> simp [hmul, qL, nrm, dot4, e0]; ring

/-- **F — NO INTEGER PAIR GIVES THE HALF-TURN WITH THE UNIT SCALE**: no `p', q'` satisfy
`3 · p' X q' = 4 · H X` for all `X`. A pair of Hurwitz units `u, v` inducing the half-turn on doubled
coordinates would: `x ↦ u x v` is `X ↦ U X V / 4` and the half-turn is `X ↦ H X / 3`. -/
theorem no_unit_pair_gives_the_half_turn (p q : V4) :
    ¬ ∀ X, (3 : ℤ) • hmul (hmul p X) q = (4 : ℤ) • (H *ᵥ X) := by
  intro h
  have e := congrFun (h e0) 0
  simp [hmul, H, e0] at e
  omega

/-- `−1 + i` and `−1 + j`, doubled. -/
def p1 : V4 := ![-2, 2, 0, 0]
def p2 : V4 := ![-2, 0, 2, 0]

/-- **F — THE UNIT PAIRS NEGATING THE PLANE**: a pair of Hurwitz units `u, v` with `U P V = −4 P` on
`−1 + i` and `−1 + j` is one of `±(1, −1)`, `±(a, b)`, `±(ā, b̄)`. -/
theorem unit_pairs_negating_the_plane :
    ∀ u ∈ units, ∀ v ∈ units,
      (hmul (hmul (vec u) p1) (vec v) = -((4 : ℤ) • p1) ∧
        hmul (hmul (vec u) p2) (vec v) = -((4 : ℤ) • p2)) ↔
      (u, v) ∈ [(one, negOne), (negOne, one), (aQ, bQ), (mul negOne aQ, mul negOne bQ),
        (conj aQ, conj bQ), (mul negOne (conj aQ), mul negOne (conj bQ))] := by
  decide

/-- **F — the orders in those pairs: `1, 2` for `(1, −1)`, `3, 6` for `(a, b)` and `(ā, b̄)`.** -/
theorem the_orders_of_the_negating_pairs :
    order one = 1 ∧ order negOne = 2 ∧ order aQ = 3 ∧ order bQ = 6 ∧
    order (conj aQ) = 3 ∧ order (conj bQ) = 6 := by
  decide

/-! ## §5 — capstone -/

/-- **F (capstone) — the `D₄` Coxeter half-turn and the Hurwitz reflections.**
(i) `−U X̄ U = |U|² X − 2 (X·U) U`; it scales norms by `|U|⁴`, fixes `U^⊥`, negates `U`; on the Hurwitz
part the simple reflections of `wD` in `ω², 1, i, j` are `X ↦ −U X̄ U / 4`.
(ii) Their product `cD` is `X ↦ A X B / 4` with `a = ω² 1̄ i j̄` of order `3`, `b = j̄ i 1̄ ω²` of order `6`,
fixing the hyperbolic plane; `cD³` is `−1` on the Hurwitz part.
(iii) `wD = cD s₄ s₅`, the last two fixing the plane of `−1 + i`, `−1 + j` and `cD` negating it; `wD`
does not preserve the Hurwitz summand.
(iv) The half-turn of the plane is `X ↦ p X q / 3`, `p = −i + j − k`, `q = −i + j + k`; every integer
pair inducing a non-zero multiple of it is `(s p, t q)` and has no real part and squares to minus its
norm; no integer pair induces it with the scale of a unit pair.
(v) The unit pairs acting as `−1` on the plane are `±(1, −1)`, `±(a, b)`, `±(ā, b̄)`. -/
theorem the_d_four_coxeter_half_turn_lifts_through_the_hurwitz_reflections :
    (∀ U X : V4, -(hmul (hmul U (hconj X)) U) = nrm U • X - (2 * dot4 X U) • U) ∧
    (∀ U X : V4, nrm (hmul (hmul U (hconj X)) U) = nrm U ^ 2 * nrm X) ∧
    (∀ (i : Fin 4) (n : Fin 6 → ℤ), (4 : ℤ) • (Bc *ᵥ (sD (Fin.castLE (by norm_num) i) *ᵥ n)) =
      -(hmul (hmul (vec (dRoot i)) (hconj (Bc *ᵥ n))) (vec (dRoot i)))) ∧
    (∀ n : Fin 6 → ℤ, (4 : ℤ) • (Bc *ᵥ (cD *ᵥ n)) = hmul (hmul (vec aQ) (Bc *ᵥ n)) (vec bQ) ∧
      (cD *ᵥ n) 4 = n 4 ∧ (cD *ᵥ n) 5 = n 5) ∧
    (aQ = mul (mul (mul (dRoot 0) (conj (dRoot 1))) (dRoot 2)) (conj (dRoot 3)) ∧
      bQ = mul (mul (mul (conj (dRoot 3)) (dRoot 2)) (conj (dRoot 1))) (dRoot 0) ∧
      order aQ = 3 ∧ order bQ = 6) ∧
    (wD = cD * sD 4 * sD 5 ∧ sD 4 * planeD = planeD ∧ sD 5 * planeD = planeD ∧
      cD * planeD = -planeD ∧ wD 5 0 ≠ 0) ∧
    (∀ X : V4, hmul (hmul pL X) qL = H *ᵥ X) ∧
    (∀ (p q : V4) (m : ℤ), m ≠ 0 → (∀ X, hmul (hmul p X) q = m • (H *ᵥ X)) →
      (∃ s t : ℤ, p = s • pL ∧ q = t • qL ∧ s * t = m) ∧
      p 0 = 0 ∧ q 0 = 0 ∧ hmul p p = (-nrm p) • e0 ∧ hmul q q = (-nrm q) • e0) ∧
    (∀ p q : V4, ¬ ∀ X, (3 : ℤ) • hmul (hmul p X) q = (4 : ℤ) • (H *ᵥ X)) ∧
    (∀ u ∈ units, ∀ v ∈ units,
      (hmul (hmul (vec u) p1) (vec v) = -((4 : ℤ) • p1) ∧
        hmul (hmul (vec u) p2) (vec v) = -((4 : ℤ) • p2)) ↔
      (u, v) ∈ [(one, negOne), (negOne, one), (aQ, bQ), (mul negOne aQ, mul negOne bQ),
        (conj aQ, conj bQ), (mul negOne (conj aQ), mul negOne (conj bQ))]) :=
  ⟨refl_identity, refl_norm, simple_reflections_are_quaternionic, finite_coxeter_is_a_unit_pair,
   ⟨the_unit_pair.1, the_unit_pair.2.1, the_unit_pair.2.2.2.2.1, the_unit_pair.2.2.2.2.2.1⟩,
   wD_is_quaternionic_on_the_plane, the_half_turn_lift,
   fun p q m hm h => ⟨every_lift_is_a_multiple p q m hm h, every_lift_is_non_split p q m hm h⟩,
   no_unit_pair_gives_the_half_turn, unit_pairs_negating_the_plane⟩

#print axioms rawMul_eq_hmul
#print axioms hmul_units
#print axioms refl_identity
#print axioms refl_norm
#print axioms refl_fixes_perp
#print axioms refl_negates_root
#print axioms two_reflections
#print axioms dRoot_norm
#print axioms Bc_is_comb
#print axioms reflMat_mulVec
#print axioms simple_reflection_matrices
#print axioms simple_reflections_are_quaternionic
#print axioms cD_eq
#print axioms finite_coxeter_is_a_unit_pair
#print axioms the_unit_pair
#print axioms wD_is_quaternionic_on_the_plane
#print axioms H_is_three_half_turns
#print axioms the_plane_in_doubled_coordinates
#print axioms the_half_turn_lift
#print axioms the_lift_squares_to_minus_its_norm
#print axioms every_lift_is_a_multiple
#print axioms every_lift_is_non_split
#print axioms no_unit_pair_gives_the_half_turn
#print axioms unit_pairs_negating_the_plane
#print axioms the_orders_of_the_negating_pairs
#print axioms the_d_four_coxeter_half_turn_lifts_through_the_hurwitz_reflections

end RET.Convergence.TheDFourCoxeterHalfTurnLiftsThroughTheHurwitzReflections
