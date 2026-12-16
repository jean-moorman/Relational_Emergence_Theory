/-
  RET/Convergence/AdamsPsiHeight1Coherence.lean

  Height-1 power-operation (Adams ψ^k) coherence — the finite-cyclic shadow.

  Context (substrate). The non-dualizable LMIL gate's E_∞-operad coherence is
  height-stratified (WS9 §135). At chromatic HEIGHT 1 (= the multiplicative formal
  group 𝔾_m = K(1) = the circle/torus) the power operations ARE the Adams
  operations ψ^k, and this stratum is GREEN (grounded, mathlib-near). ψ^k is the
  k-th power map = the k-fold winding of the circle = multiplication-by-k on 𝔾_m;
  on roots of unity / the unit groups (ℤ/n)* it is x ↦ x^k. The defining
  COHERENCE of the power operations is

      ψ^k ∘ ψ^ℓ = ψ^{kℓ}            (composition law)
      ψ^k(x · y) = ψ^k(x) · ψ^k(y)  (multiplicativity)

  This module ships exactly that coherence, at the finite-cyclic / commutative-
  monoid level, 0-sorry. For k coprime to n the family {ψ^k} on (ℤ/n)* is the
  Galois/Hecke action, and the composition law ψ^k ψ^ℓ = ψ^{kℓ} IS the group law
  of Ẑ* = lim_n (ℤ/n)* — the finite-place / discrete-arithmetic symmetry of the
  conjunction-object (the ρ_s Hecke face of the GL₂ system's commuting ℝ²-flow,
  WS17 §399). This is the bottom rung (height 1) of the conjunction's coherence.

  Substrate-of-origin (cited, NOT re-derived):
    - WS9 §135 / §136 — height-1 GREEN; chromatic power-operation route.
    - WSG-num — the (ℤ/n)* vortex / mult-by-primitive-root residue; the
      "super coherence of cyclic integer groups."
    - WS3 — Adams operations ψ^k at-of-origin.
    - WS17 §398/§399 — the GL₂ conjunction-object; ρ_s Hecke ℝ-action = the
      discrete-arithmetic face; ψ^k coherence = Ẑ*-Galois symmetry.
    - WSH §OO — conjunction-not-coincidence reframe (RATIFIED, candidate-derivation).

  Honest-scope (binding per Principle XXIII + Principle 7 drift-watch):
    - Ships the finite-cyclic / commutative-monoid ARITHMETIC SHADOW of the
      height-1 power-operation coherence at 0-sorry. This is image-grade for the
      GREEN height-1 stratum.
    - It does NOT ship the full K-theory Adams-operation E_∞-ring structure (KU /
      KO power operations as topological operations); that needs K-theory +
      stable-homotopy machinery in Mathlib4 (24+ months upstream).
    - The σ_t (archimedean/Tomita-Takesaki) face of the ℝ²-flow and the
      heights ≥ 2 (Rezk isogeny-algebra) content are upstream / candidate-grade.
-/

import Mathlib.Data.ZMod.Basic

namespace RET.Convergence.AdamsPsiHeight1Coherence

variable {M : Type*} [CommMonoid M]

/-- The height-1 Adams / power operation: ψ^k sends x to x^k.
    On 𝔾_m / roots of unity this is the k-fold winding of the circle. -/
def psi (k : ℕ) (x : M) : M := x ^ k

@[simp] theorem psi_apply (k : ℕ) (x : M) : psi k x = x ^ k := rfl

/-- ψ^1 = identity. -/
@[simp] theorem psi_one (x : M) : psi 1 x = x := by simp [psi]

/-- ψ^0 = the augmentation (collapses to the unit). -/
@[simp] theorem psi_zero (x : M) : psi 0 x = 1 := by simp [psi]

/-- ψ^k fixes the unit. -/
@[simp] theorem psi_map_one (k : ℕ) : psi k (1 : M) = 1 := by simp [psi]

/-- **Multiplicativity**: ψ^k is a monoid endomorphism. -/
theorem psi_mul (k : ℕ) (x y : M) : psi k (x * y) = psi k x * psi k y := by
  simp [psi, mul_pow]

/-- **The power-operation coherence law** ψ^k ∘ ψ^ℓ = ψ^{kℓ}.
    This is the defining higher-coherence relation of the Adams operations,
    realized at the finite-cyclic / commutative-monoid level. -/
theorem psi_comp (k l : ℕ) (x : M) : psi k (psi l x) = psi (k * l) x := by
  simp only [psi]
  rw [← pow_mul, Nat.mul_comm]

/-- ψ^k packaged as a monoid endomorphism `M →* M`. -/
def psiHom (k : ℕ) : M →* M where
  toFun := psi k
  map_one' := psi_map_one k
  map_mul' := psi_mul k

@[simp] theorem psiHom_apply (k : ℕ) (x : M) : psiHom k x = x ^ k := rfl

/-- The coherence law at the morphism level: composing the ψ-endomorphisms
    multiplies the indices — `ψ^k ∘ ψ^ℓ = ψ^{kℓ}`. The assignment k ↦ ψ^k is
    therefore a multiplicative map (ℕ, ·) → (End M, ∘): the index monoid acts. -/
theorem psiHom_comp (k l : ℕ) :
    (psiHom k).comp (psiHom (M := M) l) = psiHom (k * l) := by
  ext x
  simpa using psi_comp k l x

/-- ψ^1 is the identity endomorphism. -/
@[simp] theorem psiHom_one : psiHom (1 : ℕ) = MonoidHom.id M := by
  ext x; simp

/-! ### Finite-cyclic instantiation: the (ℤ/n)* vortex group.

The unit group `(ZMod n)ˣ` is the finite-cyclic substrate of WSG-num's
vortex residue. The Adams family {ψ^k} acts on it, and `psi_comp` gives the
Ẑ*-Galois composition law on the finite-place tower. The vortex modulus n = 9
((ℤ/9)* = the 1→2→4→8→7→5 doubling circuit) has unit-group order φ(9) = 6. -/

/-- Adams coherence on the vortex unit group `(ZMod 9)ˣ`: ψ² ∘ ψ³ = ψ⁶. -/
theorem psi_comp_zmod9 (x : (ZMod 9)ˣ) : psi 2 (psi 3 x) = psi 6 x :=
  psi_comp 2 3 x

/-- The vortex modulus: |(ℤ/9)*| = 6 (the doubling-circuit length). -/
theorem card_units_zmod9 : Fintype.card (ZMod 9)ˣ = 6 := by decide

end RET.Convergence.AdamsPsiHeight1Coherence
