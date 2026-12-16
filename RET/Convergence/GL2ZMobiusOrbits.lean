/-
  RET/Convergence/GL2ZMobiusOrbits.lean

  The GL₂(ℤ)-Möbius θ-moduli skeleton, 0-sorry — the discrete combinatorial image
  of the noncommutative-torus moduli (the infinite-cyclic "body" of the conjunction
  program).

  Context (substrate). WSG-geom §72.2(IV) + §72.3 supplied, at combinatorial-image
  grade, the GL₂(ℤ)-Möbius action on the θ-line ℝ ⊂ ∂ℍ as the noncommutative
  boundary of X(1), with a three-stratum orbit-type table:
    · rational θ ∈ ℚ ∪ {∞}            → a SINGLE GL₂(ℤ)-orbit  (classical cusp)
    · real-quadratic θ ∈ ℚ(√D)        → h(D)-many orbits        (closed-geodesic skeleton)
    · generic irrational θ            → uncountably many        (ergodic completion)
  and the seven-way bijection extending the §71.3 closed-geodesic skeleton to the
  Morita-class of the real-multiplication A_θ, with combinatorial generator M_θ.
  WSG-geom flagged the GL₂(ℤ)-Möbius `MulAction` + SL₂(ℤ) transitivity on ℚ ∪ {∞}
  as commit-ready candidate Lean modules (parallel to the (ℤ/n)* skeleton already
  shipped in `VortexDoublingZMod9`). This module pins that finite-arithmetic skeleton
  as 0-sorry facts.

  Substrate-of-origin: WSG-geom §72.2(IV) (Möbius orbit-table + Lean-tractability
  assessment) + §72.3 (real-quadratic ↔ closed-geodesic ↔ real-multiplication-A_θ
  seven-way bijection); standard math (SL₂(ℤ) generators S,T per Mathlib
  `NumberTheory.Modular`; Bézout; the Fibonacci/golden-ratio matrix).

  Honest-scope: ships the finite-arithmetic image — the SL₂(ℤ) generator orders
  (Block 1), the cusp-transitivity / single-rational-orbit fact via Bézout (Block 2),
  and the real-multiplication generator M_φ = the Fibonacci matrix with the
  fundamental-unit relation M_φ² = M_φ + I (Block 3, the D = 5 case). The ANALYTIC
  content — the noncommutative torus A_θ as a C*-algebra, Morita-equivalence, and the
  Rieffel–Schwarz "Morita ⟺ GL₂(ℤ)-orbit" theorem — is out-of-vein per WSG-geom
  §71.1(A), routed to WS17, and stays RED (not formalized here).
-/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace RET.Convergence.GL2ZMobiusOrbits

/-- 2×2 integer matrices — the carrier of the GL₂(ℤ)/SL₂(ℤ) action. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

/-- `S = [[0,-1],[1,0]]` — the order-4 modular generator (`ModularGroup.S`). -/
def S : Mat := !![0, -1; 1, 0]

/-- `T = [[1,1],[0,1]]` — the parabolic generator (`ModularGroup.T`). -/
def T : Mat := !![1, 1; 0, 1]

/-- `ST = S·T` — the order-6 generator of SL₂(ℤ). -/
def ST : Mat := S * T

/-! ### Block 1 — the SL₂(ℤ) generator skeleton

`S` and `T` lie in SL₂(ℤ) (det 1); `S` has order 4 (`S² = -I`, `S⁴ = I`) and
`ST` has order 6 (`(ST)³ = -I`). These are the orders in the classical presentation
SL₂(ℤ) = ⟨S, T | S⁴ = 1, (ST)⁶ = 1, S² = (ST)³⟩ — the discrete skeleton acting on
the θ-line. -/

/-- `det S = 1`: `S ∈ SL₂(ℤ)`. -/
theorem det_S : Matrix.det S = 1 := by
  simp only [S, Matrix.det_fin_two_of]; norm_num

/-- `det T = 1`: `T ∈ SL₂(ℤ)`. -/
theorem det_T : Matrix.det T = 1 := by
  simp only [T, Matrix.det_fin_two_of]; norm_num

/-- `S² = -I`. -/
theorem S_sq : S * S = !![-1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S, Matrix.mul_apply, Fin.sum_univ_two]

/-- `S⁴ = I`: `S` has order 4. -/
theorem S_pow_four : (S * S) * (S * S) = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S, Matrix.mul_apply, Fin.sum_univ_two]

/-- `(ST)³ = -I`: `ST` has order 6 (and `(ST)³ = S²`, the central element). -/
theorem ST_cubed : ST * (ST * ST) = !![-1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ST, S, T, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Block 2 — Möbius action on ℙ¹(ℚ) and cusp-transitivity

The rational row of the orbit-table: SL₂(ℤ) acts transitively on the rational cusps
ℚ ∪ {∞}, represented as coprime pairs `(p, q)`. Every coprime `(p, q)` is the image
of `∞ = (1 : 0)` under an SL₂(ℤ) element — exhibited as the first column of a
determinant-1 integer matrix, which exists by Bézout. So the rational θ form a
single GL₂(ℤ)-orbit (WSG-geom §72.2(II), row 1). -/

/-- **Cusp-transitivity (rational single-orbit).** For coprime `p, q`, there is an
`SL₂(ℤ)` matrix `!![p, a; q, b]` (det 1) whose first column is `(p, q)` — i.e. every
rational cusp is in the SL₂(ℤ)-orbit of `∞ = (1, 0)`. -/
theorem cusp_orbit_of_coprime (p q : ℤ) (h : IsCoprime p q) :
    ∃ a b : ℤ, Matrix.det !![p, a; q, b] = 1 := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨-v, u, by rw [Matrix.det_fin_two_of]; linear_combination huv⟩

/-- The witnessing matrix's first column is exactly `(p, q)` — the explicit image of
`∞ = (1, 0)`. -/
theorem cusp_witness_first_col (p q a b : ℤ) :
    (!![p, a; q, b] : Mat) 0 0 = p ∧ (!![p, a; q, b] : Mat) 1 0 = q := by
  constructor <;> simp

/-! ### Block 3 — the real-multiplication generator `M_φ`

The real-quadratic row of the orbit-table (D = 5, the simplest real-multiplication
case): the generator `M_φ = [[1,1],[1,0]]` is the Fibonacci matrix. It lies in
GL₂(ℤ) with `det = -1`, has the golden ratio φ as its Möbius fixed point, and
satisfies the fundamental-unit relation `M_φ² = M_φ + I` (Cayley–Hamilton for
`λ² − λ − 1`, whose larger root φ is the fundamental unit of `ℤ[(1+√5)/2]`). This is
the combinatorial generator `M_θ` of WSG-geom §72.3, in-vein at image grade. -/

/-- `M_φ = [[1,1],[1,0]]` — the Fibonacci / real-multiplication generator. -/
def Mφ : Mat := !![1, 1; 1, 0]

/-- `det M_φ = -1`: `M_φ ∈ GL₂(ℤ) \ SL₂(ℤ)` (the fundamental unit has norm `-1`). -/
theorem det_Mφ : Matrix.det Mφ = -1 := by
  simp only [Mφ, Matrix.det_fin_two_of]; norm_num

/-- `M_φ² = [[2,1],[1,1]]` — the next Fibonacci matrix. -/
theorem Mφ_sq_explicit : Mφ * Mφ = !![2, 1; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mφ, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The fundamental-unit relation** `M_φ² = M_φ + I` — the matrix form of
`φ² = φ + 1`. The eigenvalues of `M_φ` are the fundamental unit `φ = (1+√5)/2` and
its conjugate; this relation is Cayley–Hamilton for `λ² − λ − 1`. -/
theorem Mφ_sq : Mφ * Mφ = Mφ + 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Mφ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]

/-! ### Block 4 — `M_φ` as the Arnold cat map: spectral radius = fundamental unit

`M_φ` is *not* a rotation but a **hyperbolic toral automorphism** of T² — the Arnold
cat map. (This is the second, distinct ℤ-action on the torus: Blocks 1–3's `A_θ` story
is the *rotation*; this is the *automorphism*.) Its eigenvalues are the fundamental
unit `φ = (1+√5)/2` of ℚ(√5) and its conjugate `ψ = (1−√5)/2 = −1/φ` — the roots of the
characteristic polynomial `λ² − λ − 1`, matching `trace = 1`, `det = −1`; the spectral
radius is `φ`. By Bowen's formula the topological entropy of the automorphism is
`h = log(spectral radius) = log φ` (`> 0` ⟺ hyperbolic); by Selberg / WSG-geom §71.3
the corresponding closed geodesic on `X(1)` has length `ℓ = 2 log ε_D = 2 log φ`. Hence
`ℓ = 2·h` — **the factor-of-2 reappearing as a dynamical invariant** (geodesic length =
twice the entropy), tying the §72.3 real-multiplication generator to the §71.3
closed-geodesic skeleton.

Honest-scope: this block ships the finite spectral/arithmetic IMAGE — `φ` as eigenvalue,
spectral radius, and fundamental unit, with `log φ > 0`. The DYNAMICAL identities —
Bowen (entropy = log spectral radius) and Selberg/§71.3 (geodesic length = `2 log ε_D`)
— are R-α-imported interpretations, NOT proved here; `entropy` and `geodesicLength` are
defined as those imported quantities, so `ℓ = 2·h` is their bookkeeping and the
substantive content is the spectral-radius = fundamental-unit identity. The cat-map
dynamics proper (Anosov diffeomorphism, measure entropy) is substrate-of-origin at
WSF / WS17, not formalized here. -/

/-- `trace M_φ = 1` — with `det M_φ = −1` (`det_Mφ`) this fixes the characteristic
polynomial `λ² − λ − 1`, whose roots are the eigenvalues `φ`, `ψ` below. -/
theorem trace_Mφ : Matrix.trace Mφ = 1 := by
  simp [Mφ, Matrix.trace_fin_two]

/-- The fundamental unit `φ = (1+√5)/2` of ℚ(√5) — the larger eigenvalue of `M_φ`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The conjugate `ψ = (1−√5)/2 = −1/φ` — the smaller eigenvalue of `M_φ`. -/
noncomputable def psi : ℝ := (1 - Real.sqrt 5) / 2

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- `φ + ψ = 1 = trace M_φ`. -/
theorem phi_add_psi : phi + psi = 1 := by unfold phi psi; ring

/-- `φ · ψ = −1 = det M_φ`: so `φ, ψ` are exactly the eigenvalues of `M_φ` (the roots
of `λ² − λ − 1`). -/
theorem phi_mul_psi : phi * psi = -1 := by
  unfold phi psi; linear_combination (-1 / 4 : ℝ) * sqrt5_sq

/-- The golden / eigenvalue relation `φ² = φ + 1` — the real-spectral shadow of the
matrix identity `Mφ_sq : M_φ² = M_φ + I`. -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi; linear_combination (1 / 4 : ℝ) * sqrt5_sq

/-- `φ` is the **fundamental unit** of ℤ[φ]: `φ·(φ−1) = 1` (its inverse is `φ − 1`). -/
theorem phi_unit : phi * (phi - 1) = 1 := by
  linear_combination phi_sq

/-- `1 < φ`: the spectral radius exceeds 1 — `M_φ` is hyperbolic / expanding. -/
theorem one_lt_phi : 1 < phi := by
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold phi; linarith

/-- `|ψ| < 1`: the conjugate eigenvalue is contracting, so the spectral radius is `φ`. -/
theorem abs_psi_lt_one : |psi| < 1 := by
  unfold psi
  rw [abs_lt]
  refine ⟨?_, ?_⟩ <;> nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]

/-- Topological entropy of the cat map `M_φ` (Bowen: `h = log` of the spectral radius). -/
noncomputable def entropy : ℝ := Real.log phi

/-- Length of the closed geodesic on `X(1)` for the `M_φ`-conjugacy class
(Selberg / §71.3: `ℓ = 2 log ε_D`). -/
noncomputable def geodesicLength : ℝ := 2 * Real.log phi

/-- Positive entropy ⟺ hyperbolic: `h = log φ > 0`. -/
theorem entropy_pos : 0 < entropy := Real.log_pos one_lt_phi

/-- **The factor-of-2 as a dynamical invariant:** `ℓ = 2·h` — the closed-geodesic
length is twice the topological entropy, since `2 log φ = 2·(log φ)`. -/
theorem geodesicLength_eq_two_mul_entropy : geodesicLength = 2 * entropy := by
  unfold geodesicLength entropy; ring

/-! ### Block 5 — the det-discriminant for σ-class hosting (WS17 §412/§413 image)

WS17 §412/§413 (operator-algebra substrate, RED at WS17-of-origin) computed
`KO_*(B_Mℝ)` for the cat-map crossed product `B_M = C(T²) ⋊_{F_M} ℤ` via the real
Pimsner–Voiculescu sequence. At the σ-relevant degree the SES collapses (since
`KO₇(C(T²;ℝ)) = 0`) to

  `KO₇(B_Mℝ) ≅ ker( (1 − det M)· : ℤ → ℤ )`,

where the `ℤ` is `KO₆(C(T²;ℝ))`, generated by the `[T²]` fundamental class, on which
the toral automorphism `F_M` acts by `det M`. This block ships the finite-arithmetic
IMAGE of that computation — the elementary kernel/cokernel facts that decide σ-hosting
by orientation `det M = ±1` — with the operator-algebra / real-K content staying RED.

  · `det M = +1` (orientation-preserving, SL₂) → twist `0` → ker `ℤ` → σ HOSTED (free).
  · `det M = −1` (orientation-reversing)        → twist `2` → ker `0`, coker `ℤ/2`
       → σ NOT hosted at degree 7 (Bockstein-shadow at degree 6).

The discriminant is `det M` alone — independent of which hyperbolic representative — the
no-menu (Principle XI) content of WS17 §413. -/

/-- The PV degree-7 twist coefficient `1 − det M`: the multiplier acting on the `[T²]`
fundamental class in the WS17 §413 boundary map. -/
def detTwist (M : Mat) : ℤ := 1 - Matrix.det M

/-- Orientation-preserving (`det = +1`) ⟹ the twist coefficient vanishes. -/
theorem detTwist_det_one {M : Mat} (h : Matrix.det M = 1) : detTwist M = 0 := by
  unfold detTwist; rw [h]; norm_num

/-- Orientation-reversing (`det = −1`) ⟹ the twist coefficient is `2`. -/
theorem detTwist_det_neg_one {M : Mat} (h : Matrix.det M = -1) : detTwist M = 2 := by
  unfold detTwist; rw [h]; norm_num

/-- **σ-hosting at degree 7 ⟺ orientation-preserving.** Reading
`KO₇(B_Mℝ) ≅ ker((1 − det M)· : ℤ → ℤ)` (WS17 §413, with `KO₇(C(T²;ℝ)) = 0`): the
kernel is all of `ℤ` (the multiplication map is identically zero — σ hosted as a free
rank-1 class) **iff** `det M = +1`, for any `M` with `det M = ±1`. The det-discriminant
of WS17 §412/§413, at finite-arithmetic image grade. -/
theorem sigma_hosted_iff_det_pos {M : Mat} (hM : Matrix.det M = 1 ∨ Matrix.det M = -1) :
    (∀ n : ℤ, detTwist M * n = 0) ↔ Matrix.det M = 1 := by
  constructor
  · intro h
    rcases hM with h1 | h2
    · exact h1
    · have h2' := h 1
      rw [detTwist_det_neg_one h2] at h2'
      norm_num at h2'
  · intro h n
    rw [detTwist_det_one h, zero_mul]

/-- For `det M = −1` the degree-7 kernel is trivial (`(1 − det M) = 2` and
`2·n = 0 ⟹ n = 0` on `ℤ`): σ is NOT hosted at degree 7. -/
theorem sigma_kernel_trivial_of_det_neg_one {M : Mat} (h : Matrix.det M = -1) {n : ℤ}
    (hn : detTwist M * n = 0) : n = 0 := by
  rw [detTwist_det_neg_one h] at hn; omega

/-- The degree-6 Bockstein-shadow cokernel at `det = −1` has order `2`
(`|coker(2· : ℤ → ℤ)| = |ℤ/2ℤ| = 2`): the σ-content survives as a `ℤ/2`-twist one
degree down. -/
theorem shadow_order_det_neg_one {M : Mat} (h : Matrix.det M = -1) :
    (detTwist M).natAbs = 2 := by
  rw [detTwist_det_neg_one h]; rfl

/-- The det-discriminant applied to the Fibonacci cat map `M_φ`: `M_φ` is
orientation-reversing (`det_Mφ : det M_φ = −1`), so it does NOT host the free-ℤ
σ-class at degree 7 — the canonical real-multiplication cat map gives the `ℤ/2`-shadow
at degree 6. The free σ requires an `SL₂(ℤ)` (`det = +1`) hyperbolic representative. -/
theorem Mφ_does_not_host_sigma {n : ℤ} (hn : detTwist Mφ * n = 0) : n = 0 :=
  sigma_kernel_trivial_of_det_neg_one det_Mφ hn

/-- `M_φ`'s Bockstein-shadow cokernel has order `2`. -/
theorem Mφ_shadow_order : (detTwist Mφ).natAbs = 2 :=
  shadow_order_det_neg_one det_Mφ

/-! ### Block 6 — the hyperbolic-sector arithmetic (WS17 §413 no-menu audit image)

Block 5's `det`-discriminant governs degree 7. The rest of the §413 real-PV table —
the `ℤ²` S¹-generator part — is governed by `(1 − M)` acting on `ℤ²`, whose cokernel
order is `|det(I − M)| = |1 − tr M + det M|`. For the orientation-preserving sector
(`det M = +1`) this is `|2 − tr M|`, a function of the **trace alone**: the M-dependent
(GL₂(ℤ)/Morita-gauge) content of §413 that varies over the hyperbolic sector
`Hyp₊ = {|tr M| > 2}` but never touches degree 7 (Block 5). -/

/-- `det(I − M) = 1 − tr M + det M` — the characteristic polynomial of `M` evaluated at
`1` (the 2×2 case). -/
theorem det_one_sub (M : Mat) :
    Matrix.det (1 - M) = 1 - Matrix.trace M + Matrix.det M := by
  have e00 : (1 - M) 0 0 = 1 - M 0 0 := by simp
  have e01 : (1 - M) 0 1 = - M 0 1 := by simp
  have e10 : (1 - M) 1 0 = - M 1 0 := by simp
  have e11 : (1 - M) 1 1 = 1 - M 1 1 := by simp
  rw [Matrix.det_fin_two, e00, e01, e10, e11, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- Orientation-preserving sector: `det(I − M) = 2 − tr M`. The S¹-generator cokernel
order is `|2 − tr M|`, a function of the trace alone (the §413 Morita-gauge content). -/
theorem det_one_sub_det_pos {M : Mat} (h : Matrix.det M = 1) :
    Matrix.det (1 - M) = 2 - Matrix.trace M := by
  rw [det_one_sub, h]; ring

/-- Hyperbolicity (`tr M ≠ 2`, implied by `|tr M| > 2`) at `det = +1` ⟹
`det(I − M) ≠ 0`: the `ℤ²` S¹-generator part has no free kernel — a finite cokernel of
order `|2 − tr M| ≥ 1`, so σ-content at degrees 1/5 never leaks to a free class. -/
theorem det_one_sub_ne_zero_of_det_pos {M : Mat} (h : Matrix.det M = 1)
    (htr : Matrix.trace M ≠ 2) : Matrix.det (1 - M) ≠ 0 := by
  rw [det_one_sub_det_pos h]; intro hc; exact htr (by omega)

/-- The Fibonacci cat map: `det(I − M_φ) = −1` (`tr = 1`, `det = −1`), so its S¹-generator
cokernel is trivial — `M_φ` sits at the `|2 − tr| = 1` (unimodular) point of the family. -/
theorem det_one_sub_Mφ : Matrix.det (1 - Mφ) = -1 := by
  rw [det_one_sub, trace_Mφ, det_Mφ]; ring

/-! ### Block 7 — the mod-2 reduction strata (WS17 §413 ℤ/2-torsion audit, A3)

The `ℤ/2`-torsion part of the §413 real-PV table is governed by `M̄ = M mod 2 ∈
SL₂(𝔽₂) ≅ S₃`, whose three conjugacy classes (identity / transposition / 3-cycle)
give `(1 − M̄)` of rank `0 / 1 / 2`, i.e. `det(1 − M̄) = 0 / 0 / 1` over `𝔽₂`. The
3-cycle class has `(1 − M̄)` invertible (trivial ℤ/2-kernel); the others do not. -/

/-- 2×2 matrices over `𝔽₂` — the carrier of the mod-2 reduction `M̄`. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- Transposition-class representative `T̄ = [[1,1],[0,1]] ∈ SL₂(𝔽₂)` (order 2). -/
def Tbar : Mat2 := !![1, 1; 0, 1]

/-- 3-cycle-class representative `S̄T̄ = [[0,1],[1,1]] ∈ SL₂(𝔽₂)` (order 3). -/
def STbar : Mat2 := !![0, 1; 1, 1]

/-- Identity class: `det(1 − I) = 0` over `𝔽₂` — `(1 − M̄)` vanishes, `ker = (ℤ/2)²`. -/
theorem det_one_sub_id_F2 : Matrix.det ((1 : Mat2) - 1) = 0 := by decide

/-- Transposition class: `det(1 − T̄) = 0` over `𝔽₂` — `(1 − M̄)` has rank 1, `ker = ℤ/2`. -/
theorem det_one_sub_Tbar : Matrix.det ((1 : Mat2) - Tbar) = 0 := by decide

/-- 3-cycle class: `det(1 − S̄T̄) = 1` over `𝔽₂` — `(1 − M̄)` invertible, `ker = 0`,
`coker = 0`; the only class with no `ℤ/2`-torsion contribution. -/
theorem det_one_sub_STbar : Matrix.det ((1 : Mat2) - STbar) = 1 := by decide

/-! ### Block 8 — a second rigid-θ cat map: the `D = 2` Pell unit `1 + √2` (C1)

Block 4 shipped the `D = 5` cat map `M_φ` (entropy `log φ`). This block ships a SECOND
member of the rigid-θ family — `D = 2`, `M₂ = [[2,1],[1,0]]` (`tr = 2`, `det = −1`,
hyperbolic since `det = −1` makes eigenvalues `1 ± √2` with `|1+√2| > 1`). Its larger
eigenvalue is the fundamental unit `ε₂ = 1 + √2` of `ℤ[√2]` (norm `−1`); entropy
`= log ε₂ > 0`. (The general real-quadratic `D` family via `Pell.IsFundamental` is the
YELLOW extension — this concrete second instance demonstrates the family.) -/

/-- `M₂ = [[2,1],[1,0]]` — the `D = 2` real-multiplication / cat-map generator. -/
def M2 : Mat := !![2, 1; 1, 0]

/-- `det M₂ = −1`. -/
theorem det_M2 : Matrix.det M2 = -1 := by simp only [M2, Matrix.det_fin_two_of]; norm_num

/-- `trace M₂ = 2` — with `det = −1` the characteristic polynomial is `λ² − 2λ − 1`,
roots `1 ± √2` (hyperbolic: `det = −1`). -/
theorem trace_M2 : Matrix.trace M2 = 2 := by simp [M2, Matrix.trace_fin_two]

/-- The fundamental unit `ε₂ = 1 + √2` of `ℤ[√2]` — the larger eigenvalue of `M₂`. -/
noncomputable def eps2 : ℝ := 1 + Real.sqrt 2

private lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- The eigenvalue relation `ε₂² = 2·ε₂ + 1` — the matrix shadow of `λ² − 2λ − 1`. -/
theorem eps2_sq : eps2 ^ 2 = 2 * eps2 + 1 := by
  unfold eps2; linear_combination sqrt2_sq

/-- `ε₂` is a unit of `ℤ[√2]`: `ε₂·(√2 − 1) = 1` (norm `−1`, inverse `√2 − 1`). -/
theorem eps2_unit : eps2 * (Real.sqrt 2 - 1) = 1 := by
  unfold eps2; linear_combination sqrt2_sq

/-- `1 < ε₂`: the spectral radius exceeds 1 — `M₂` is hyperbolic / expanding. -/
theorem one_lt_eps2 : 1 < eps2 := by
  have h : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold eps2; linarith

/-- Topological entropy of the `D = 2` cat map: `h = log ε₂ > 0`. -/
noncomputable def entropy2 : ℝ := Real.log eps2

theorem entropy2_pos : 0 < entropy2 := Real.log_pos one_lt_eps2

/-! ### Block 9 — the general hyperbolic-trace entropy family (C2)

Blocks 4 & 8 ship the `D = 5`/`D = 2` cat maps. This block ships the entropy of the
WHOLE orientation-preserving (`det = +1`) hyperbolic sector parametrically: for an
`SL₂(ℤ)` trace `t > 2`, the larger eigenvalue `λ₊(t) = (t + √(t²−4))/2` (root of
`λ² − t·λ + 1`, the `det = +1` characteristic polynomial) is the spectral radius, `> 1`,
and the topological entropy is `log λ₊(t) > 0`. This is exactly the **σ-hosting sector**
(`det = +1`, Block 5) — entropy `log λ₊` is the dynamical invariant of the geometry that
hosts the free-ℤ σ-class. -/

/-- The larger eigenvalue of a `det = +1`, trace-`t` hyperbolic matrix: the root
`(t + √(t²−4))/2` of `λ² − t·λ + 1`. -/
noncomputable def lambdaPlus (t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 - 4)) / 2

private lemma sq_sqrt_disc {t : ℝ} (ht : 2 ≤ t) :
    Real.sqrt (t ^ 2 - 4) ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)

/-- Eigenvalue relation `λ₊² = t·λ₊ − 1` — the `det = +1` characteristic polynomial
`λ² − t·λ + 1` satisfied by the spectral radius. -/
theorem lambdaPlus_sq {t : ℝ} (ht : 2 ≤ t) : lambdaPlus t ^ 2 = t * lambdaPlus t - 1 := by
  unfold lambdaPlus
  linear_combination (1 / 4 : ℝ) * sq_sqrt_disc ht

/-- `1 < λ₊(t)` for `t > 2`: the spectral radius exceeds 1 — hyperbolic / expanding. -/
theorem one_lt_lambdaPlus {t : ℝ} (ht : 2 < t) : 1 < lambdaPlus t := by
  have h0 : (0 : ℝ) ≤ Real.sqrt (t ^ 2 - 4) := Real.sqrt_nonneg _
  unfold lambdaPlus; linarith

/-- Topological entropy of the trace-`t` (`det = +1`) hyperbolic cat map. -/
noncomputable def entropyOfTrace (t : ℝ) : ℝ := Real.log (lambdaPlus t)

/-- Positive entropy for every `det = +1` hyperbolic trace `t > 2` — the whole
σ-hosting sector has `log λ₊(t) > 0`. -/
theorem entropyOfTrace_pos {t : ℝ} (ht : 2 < t) : 0 < entropyOfTrace t :=
  Real.log_pos (one_lt_lambdaPlus ht)

end RET.Convergence.GL2ZMobiusOrbits
