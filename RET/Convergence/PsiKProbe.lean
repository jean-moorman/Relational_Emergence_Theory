/-
  RET/Convergence/PsiKProbe.lean — probe for the ψ^k composition law via ZMod units.
-/

import Mathlib.Data.ZMod.Basic

namespace RET.Convergence.PsiKProbe

/-- The k-th-power map on units of ZMod n. -/
def psi (n : ℕ) (k : ℕ) : (ZMod n)ˣ → (ZMod n)ˣ := fun x => x ^ k

/-- Composition law: ψ^k ∘ ψ^ℓ = ψ^{k·ℓ}. -/
theorem psi_comp (n k ℓ : ℕ) (x : (ZMod n)ˣ) :
    psi n k (psi n ℓ x) = psi n (k * ℓ) x := by
  unfold psi
  rw [← pow_mul, Nat.mul_comm]

/-- ψ^1 = id. -/
theorem psi_one (n : ℕ) (x : (ZMod n)ˣ) : psi n 1 x = x := by
  unfold psi; exact pow_one x

/-- ψ^0 = constant 1. -/
theorem psi_zero (n : ℕ) (x : (ZMod n)ˣ) : psi n 0 x = 1 := by
  unfold psi; exact pow_zero x

end RET.Convergence.PsiKProbe
