/-
  RET/Convergence/DetFibration.lean

  The det fibration `GL₂(ℤ) → ℤ/2` (A5) — the conjugation-ℤ/2 orientation sign-twist
  at the matrix-group level. `det : GL₂(ℤ) →* ℤˣ` is the orientation homomorphism; its
  target `ℤˣ = {±1}` is the two-element group (≅ ℤ/2); `SL₂(ℤ)` is the
  orientation-preserving kernel; the nontrivial coset (`det = −1`) is the
  orientation-reversing / Pin-twisted sector. This is the SES
  `1 → SL₂(ℤ) → GL₂(ℤ) → ℤ/2 → 1` whose `det = ±1` distinction is the WS17 §413 /
  A001+A002 conjugation-ℤ/2 (the discriminant that flips σ between free-ℤ and ℤ/2-shadow,
  Block 5 of `GL2ZMobiusOrbits`).

  Substrate-of-origin: WS6 (conjugation-ℤ/2 / A001+A002) + WS17 §413; standard math
  (`Matrix.det` multiplicativity, `Int.units_eq_one_or`). Finite-arithmetic image grade.
-/
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

namespace RET.Convergence.DetFibration

abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The det fibration `GL₂(ℤ) →* ℤˣ` — the orientation homomorphism (conjugation-ℤ/2). -/
noncomputable def detHom : GL2 →* ℤˣ := Matrix.GeneralLinearGroup.det

/-- The orientation target `ℤˣ` is the two-element group `{±1}` (≅ ℤ/2). -/
theorem orientation_two_element (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- The orientation map is a homomorphism: `det(AB) = det A · det B` (the basis of the
ℤ/2 group law on orientations). -/
theorem detHom_mul (A B : GL2) : detHom (A * B) = detHom A * detHom B := map_mul detHom A B

/-- **The ℤ/2 group law on orientations.** Orientation-reversing ∘ orientation-reversing
= orientation-preserving: `det A = −1` and `det B = −1` ⟹ `det(AB) = +1`. This is the
`(−1)·(−1) = 1` of the conjugation-ℤ/2. -/
theorem reversing_comp_reversing {A B : GL2} (hA : detHom A = -1) (hB : detHom B = -1) :
    detHom (A * B) = 1 := by rw [detHom_mul, hA, hB]; decide

/-- `SL₂(ℤ)` is orientation-preserving: the underlying matrix has `det = 1` — the
det=+1 kernel of the SES `1 → SL₂(ℤ) → GL₂(ℤ) → ℤ/2 → 1`. -/
theorem sl2_det_one (g : SL2) : (↑g : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := g.2

end RET.Convergence.DetFibration
