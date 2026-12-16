/-
  RET/Convergence/CRTPlaceDecomposition.lean

  The CRT place-decomposition `(ℤ/n)* ≅ ∏_p (ℤ/pᵏ)*` (B2) — the finite-arithmetic
  shadow of the adelic restricted product. The intra-coherence "completion-of-one"
  assembles the finite-cyclic skeleton; the Chinese Remainder factorization is its
  place-by-place (prime-by-prime) decomposition: each prime power is one "place," and
  the ring / unit group splits as the product over places. This is the discrete /
  finite shadow of the adelic `𝔸_f = ∏'_p ℚ_p` restricted-product structure.

  Substrate-of-origin: WSG-num (vortex / `(ℤ/n)*`) + WS9 (profinite / `𝔸_f`); standard
  math (`ZMod.chineseRemainder`). Finite-arithmetic image grade.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace RET.Convergence.CRTPlaceDecomposition

/-- **CRT, ring form.** For coprime `m, n`, the ring `ℤ/mn ≅ ℤ/m × ℤ/n` — splitting the
modulus into its (coprime) places. The finite shadow of the adelic restricted product. -/
noncomputable def crtRing (m n : ℕ) (h : Nat.Coprime m n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- **CRT, unit-group form.** The unit groups factor accordingly:
`(ℤ/mn)* ≅ (ℤ/m)* × (ℤ/n)*` — the place-by-place decomposition of `(ℤ/n)*` (the
vortex/`(ℤ/n)*` skeleton). -/
noncomputable def crtUnits (m n : ℕ) (h : Nat.Coprime m n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

/-- Smallest multi-place instance: `ℤ/6 ≅ ℤ/2 × ℤ/3` (the two-place decomposition). -/
noncomputable def crt_6 : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
  ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)

/-- A three-place instance: `ℤ/30 ≅ ℤ/2 × ℤ/15` then `ℤ/15 ≅ ℤ/3 × ℤ/5` — the modulus
`30 = 2·3·5` decomposes place-by-place. -/
noncomputable def crt_30 : ZMod 30 ≃+* ZMod 2 × ZMod 15 :=
  ZMod.chineseRemainder (show Nat.Coprime 2 15 by decide)

end RET.Convergence.CRTPlaceDecomposition
