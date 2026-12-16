/-
  RET/Convergence/PsiKCoherence.lean

  WSG-num §62 — Height-1 power-operation coherence shadow of E_∞-coherence.

  At chromatic height 1 = 𝔾_m = the torus, the E_∞-power operations specialize
  to Adams operations ψ^k. On the cyclic group (ZMod n)ˣ (the finite-arithmetic
  shadow of S¹ at level n), ψ^k acts as "raise to the k-th power" = "k-fold
  winding" of the discrete circle.

  This module ships the coherence law of the windings — distinct from the
  Im(J) / Bernoulli cardinality content shipped at `RET/Convergence/ImJBernoulli`
  (route-c, Component I, underlying-spectrum shadow). This is Component
  (II-non-HZ): coherence, NOT cardinality.

  What ships at height 1, 0-sorry:
    * `psi n k`: the k-th-power map on (ZMod n)ˣ.
    * `psi_comp`: ψ^k ∘ ψ^ℓ = ψ^{k·ℓ}.
    * `psi_one`: ψ^1 = id.
    * `psi_zero`: ψ^0 = constant 1.
    * `psiEnd n k`: ψ^k packaged as a monoid endomorphism of (ZMod n)ˣ.
    * `psiHom n`: the monoid homomorphism (ℕ, ·) → Monoid.End ((ZMod n)ˣ)
      whose value at k is ψ^k. (This packages the coherence as a monoid action,
      which IS the height-1 power-operation structure.)
    * `psi_p_eq_id_on_units`: at p prime, ψ^p restricted to (ZMod p)ˣ is the
      identity (Fermat's little theorem) — the height-1 shadow of ψ^p =
      Frobenius lift that defines power operations in the E_∞ tower.

  What does NOT ship (per binding honest-scope from wake):
    * Adams ψ^k on K(1)-local spectra (24+ months Mathlib-out).
    * Rezk's isogeny algebra at higher heights (chromatic extension; WS9 LEAD).
    * The full E_∞-operad coherence at non-HZ heights ≥ 2.
    * Closure of the last non-dualizable residual via this route (this is a
      candidate functor, not a closure claim).

  Per wake: "this is a NEW grounded functor to try (coherence via power
  operations), not a claim it closes the gate. Do NOT conflate with route-c."
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.End
import Mathlib.FieldTheory.Finite.Basic

namespace RET.Convergence.PsiKCoherence

/-! ### §62.A — The height-1 Adams operation. -/

/-- The k-th-power map on units of `ZMod n`. At height 1 = 𝔾_m, this is the
    finite-arithmetic shadow of the chromatic Adams operation ψ^k. Concretely
    it is "k-fold winding" of the discrete circle (ZMod n)ˣ. -/
def psi (n : ℕ) (k : ℕ) : (ZMod n)ˣ → (ZMod n)ˣ := fun x => x ^ k

/-! ### §62.B — Coherence laws of the windings (the new content). -/

/-- Composition: ψ^k ∘ ψ^ℓ = ψ^{k·ℓ}. The coherence of the windings as a
    multiplicative monoid action of (ℕ, ·) on (ZMod n)ˣ. This is the height-1
    power-operation coherence. -/
theorem psi_comp (n k ℓ : ℕ) (x : (ZMod n)ˣ) :
    psi n k (psi n ℓ x) = psi n (k * ℓ) x := by
  unfold psi
  rw [← pow_mul, Nat.mul_comm]

/-- Identity: ψ^1 = id. The 1-fold winding is the trivial winding. -/
theorem psi_one (n : ℕ) (x : (ZMod n)ˣ) : psi n 1 x = x := by
  unfold psi; exact pow_one x

/-- Zero: ψ^0 = constant 1. The 0-fold winding collapses to the basepoint. -/
theorem psi_zero (n : ℕ) (x : (ZMod n)ˣ) : psi n 0 x = 1 := by
  unfold psi; exact pow_zero x

/-! ### §62.C — Packaging as a monoid homomorphism into the endo-monoid.

The coherence law `psi_comp` says that `psi n` is a monoid homomorphism
`(ℕ, *, 1) → Monoid.End ((ZMod n)ˣ)`. We package this directly. The endo-monoid
of any monoid is itself a monoid under composition; this is the structural
form of "ψ^k is a power operation indexed by k". -/

/-- `psi n k` viewed as a monoid endomorphism of `(ZMod n)ˣ`. -/
def psiEnd (n : ℕ) (k : ℕ) : Monoid.End ((ZMod n)ˣ) where
  toFun := psi n k
  map_one' := by unfold psi; exact one_pow k
  map_mul' := by intro x y; unfold psi; exact mul_pow x y k

/-- The monoid homomorphism `(ℕ, *) → Monoid.End ((ZMod n)ˣ)` indexing the
    Adams operations. This IS the height-1 power-operation structure: a
    coherent family of endomorphisms indexed multiplicatively. -/
def psiHom (n : ℕ) : ℕ →* Monoid.End ((ZMod n)ˣ) where
  toFun := psiEnd n
  map_one' := by
    apply MonoidHom.ext
    intro x
    exact psi_one n x
  map_mul' := by
    intro k ℓ
    apply MonoidHom.ext
    intro x
    -- ψ^{k*ℓ}(x) = ψ^k(ψ^ℓ(x))
    exact (psi_comp n k ℓ x).symm

/-! ### §62.D — Frobenius/Fermat: ψ^p = id on (ZMod p)ˣ at prime p.

This is the structural-shape signature of the power-operation route. In the
chromatic tower, the identity "ψ^p = Frobenius" defines power operations as
lifts of Frobenius. At height 1, this specializes to Fermat's little theorem
on (ZMod p)ˣ.
-/

/-- At p prime, ψ^p is the identity on (ZMod p)ˣ. This is the height-1
    Fermat-shadow of the structural identity "ψ^p = Frobenius" defining
    chromatic power operations. -/
theorem psi_p_eq_id_on_units (p : ℕ) [Fact p.Prime] (x : (ZMod p)ˣ) :
    psi p p x = x := by
  unfold psi
  -- Fermat's little theorem (units form): x^p = x in (ZMod p)ˣ since the
  -- group has order p - 1, hence x^(p-1) = 1 by Lagrange / pow_card_eq_one.
  have hp_pos : 0 < p := (Fact.out (p := p.Prime)).pos
  have h1 : x ^ (p - 1) = 1 := by
    have key : x ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
    -- ZMod.card_units: card (ZMod p)ˣ = p - 1 for p prime.
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    rwa [hcard] at key
  -- x^p = x^(p-1) * x = 1 * x = x.
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  calc x ^ p = x ^ (p - 1 + 1) := by rw [hsub]
    _ = x ^ (p - 1) * x := by rw [pow_succ]
    _ = 1 * x := by rw [h1]
    _ = x := one_mul x

end RET.Convergence.PsiKCoherence
