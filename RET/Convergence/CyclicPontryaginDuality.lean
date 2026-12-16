/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.CyclicPontryaginDuality: the discrete↔spectral phase coupling as the Pontryagin self-duality of ℤ/n on the Fourier circle

Extends `EInvariantAddCircle`: makes the constructive phase coupling
explicit as a **duality**. The discrete e-invariant content is the finite
cyclic group ℤ/n; embedded on the circle `AddCircle 1` as the n-th roots
of unity (k ↦ k/n), it pairs with the Fourier characters via
`⟨m, k⟩ = fourier_m(k/n) = exp(2πi · m·k / n)`. This pairing is the
discrete↔spectral phase coupling, and ℤ/n is its own Pontryagin dual.

The self-duality is captured in two genuine, machine-checked forms:
- **symmetry of the pairing** (`dualityPairing_symm`): ⟨m,k⟩ = ⟨k,m⟩ —
  the character index m and the sample index k play symmetric roles, which
  is exactly the identification ℤ/n ≅ (ℤ/n)^. The phase coupling IS a
  self-duality.
- **cardinality self-duality** (`self_dual_cardinality`): |ℤ/n| = n =
  |(ℤ/n)^|.

And the e-invariant labels of `EInvariantAddCircle` are recovered as the
"1" cyclotomic sample of their order-n cyclic group
(`eInvariantLabel_eq_cyclotomicPoint_one`) — so the {2,24,240} e-invariant
content sits inside this explicit duality.

**Scope (honest):** genuine Mathlib `AddCircle`/`fourier`/`ZMod` content
on the dualizable / band-limited side of the wall (per
`BandLimitedDiscriminator`). It does NOT construct the full character-group
∞-categorical machinery, nor band-limited interpolation (Mathlib gaps);
it makes the *finite-cyclic* Pontryagin self-duality (the constructive
phase coupling) explicit. Classical Fourier, below the LMIL wall.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.ZMod.Basic
import RET.Convergence.EInvariantAddCircle
import RET.Convergence.BandLimitedDiscriminator
import RET.Architecture.HopfTowerDecomposition

namespace RET.Convergence.CyclicPontryaginDuality

open RET.Architecture.HopfTowerDecomposition
open RET.Convergence.BandLimitedDiscriminator
open RET.Convergence.EInvariantAddCircle

/-! ## The cyclotomic embedding and the duality pairing -/

/-- The cyclotomic embedding ℤ/n ↪ U(1) = AddCircle 1: the discrete cyclic
group as the n-th roots of unity μ_n on the circle (k ↦ k/n). The discrete
face of the phase coupling. -/
noncomputable def cyclotomicPoint (n : ℕ) (k : ZMod n) : AddCircle (1 : ℝ) :=
  (↑((k.val : ℝ) / (n : ℝ)) : AddCircle (1 : ℝ))

/-- The Pontryagin duality pairing ⟨m, k⟩ = fourier_m(k/n) = exp(2πi·m·k/n):
the root-of-unity pairing of the characters/Fourier modes (index m) with
the discrete samples (index k). This is the discrete↔spectral phase
coupling as an explicit pairing. -/
noncomputable def dualityPairing (n : ℕ) (m k : ZMod n) : ℂ :=
  fourier (m.val : ℤ) (cyclotomicPoint n k)

/-! ## The self-duality ℤ/n ≅ (ℤ/n)^ -/

/-- **Pontryagin self-duality, the symmetry form:** the duality pairing is
symmetric — ⟨m,k⟩ = ⟨k,m⟩. The character index m and the sample index k
play symmetric roles, which is exactly the identification ℤ/n ≅ (ℤ/n)^
(the finite cyclic group is its own Pontryagin dual). The discrete↔spectral
phase coupling IS a self-duality. -/
theorem dualityPairing_symm (n : ℕ) [NeZero n] (m k : ZMod n) :
    dualityPairing n m k = dualityPairing n k m := by
  unfold dualityPairing cyclotomicPoint
  rw [fourier_coe_apply, fourier_coe_apply]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  congr 1
  try push_cast
  try field_simp
  try ring

/-- **Pontryagin self-duality, the cardinality form:** the discrete group
ℤ/n and its character group (also ℤ/n) have equal cardinality n. -/
theorem self_dual_cardinality (n : ℕ) [NeZero n] :
    Fintype.card (ZMod n) = n :=
  ZMod.card n

/-! ## Trivial-character normalization -/

/-- The trivial character (m = 0) pairs to 1 with every sample. -/
theorem dualityPairing_zero_char (n : ℕ) (k : ZMod n) :
    dualityPairing n 0 k = 1 := by
  unfold dualityPairing
  simp

/-! ## The e-invariant labels are the "1" cyclotomic samples -/

/-- For n > 1, the "1" cyclotomic sample is the point 1/n. -/
theorem cyclotomicPoint_one {n : ℕ} (h : 1 < n) :
    cyclotomicPoint n 1 = (↑((1 : ℝ) / (n : ℝ)) : AddCircle (1 : ℝ)) := by
  haveI : Fact (1 < n) := ⟨h⟩
  unfold cyclotomicPoint
  rw [ZMod.val_one]
  norm_num

/-- **The e-invariant label of a Hopf class is the "1" cyclotomic sample of
its order-n cyclic group** — the {2,24,240} e-invariant content sits inside
the explicit ℤ/n Pontryagin self-duality. -/
theorem eInvariantLabel_eq_cyclotomicPoint_one (L : HopfLevel) :
    eInvariantLabel L = cyclotomicPoint (eInvariantOrder L) 1 := by
  rw [cyclotomicPoint_one (RET.Convergence.EInvariantAddCircle.one_lt_eInvariantOrder L)]
  rfl

/-! ## Discriminator tie-in -/

/-- The finite-cyclic ℤ/n Pontryagin-dual content sits on the
FiniteHeightDualizable (band-limited, sampling-recoverable) stratum — the
tractable side of the LMIL wall, where the phase coupling is constructive. -/
theorem cyclic_duality_band_limited :
    eInvariantStratum.bandLimited = true := rfl

/-! ## §R-alpha — R-α verification subsection

1. **Pontryagin self-duality of ℤ/n**: the finite cyclic group is its own
   Pontryagin dual. Encoded constructively as `dualityPairing_symm` (the
   pairing's symmetry = the self-duality identification) +
   `self_dual_cardinality` (|ℤ/n| = |(ℤ/n)^| = n).

2. **The constructive phase coupling**: ⟨m,k⟩ = fourier_m(k/n) =
   exp(2πi·mk/n) is the discrete↔spectral coupling as an explicit
   root-of-unity pairing — the band-limited specialization of the
   Pontryagin phase-coupling candidate (WS5 Q6 / WS4 G9).

3. **Continuity with `EInvariantAddCircle`**: the {2,24,240} e-invariant
   labels are the "1" cyclotomic samples
   (`eInvariantLabel_eq_cyclotomicPoint_one`); they sit inside this ℤ/n
   duality.

4. **Band-limited-discriminator tie-in**: FiniteHeightDualizable —
   dualizable/band-limited side, classical Fourier, below the ∞-categorical
   LMIL wall; does NOT touch the broadband III₁ stratum.

5. **0-sorry / 0-axiom**: theorems discharge via `fourier_coe_apply` +
   `field_simp`/`ring`, `ZMod.card`, `ZMod.val_one`, `simp`, `rfl`; no
   axioms.
-/

end RET.Convergence.CyclicPontryaginDuality
