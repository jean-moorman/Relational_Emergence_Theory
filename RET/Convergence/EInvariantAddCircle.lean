/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.EInvariantAddCircle: the discrete e-invariant content as cyclotomic points on the Fourier circle

The constructive phase coupling on the **dualizable / band-limited side**
of the wall (per `BandLimitedDiscriminator` + the 2026-05-26/27
band-limited-flows investigation): the Adams e-invariant takes values in
ℚ/ℤ ⊂ ℝ/ℤ = U(1), and its labels are **finite-cyclic (cyclotomic) points**
on the circle — exactly the band-limited samples Shannon-Nyquist /
Pontryagin duality govern, and exactly the content that is Mathlib-
tractable (classical `AddCircle` Fourier, BELOW the ∞-categorical LMIL
wall).

This module uses Mathlib's genuine `AddCircle (1:ℝ)` = ℝ/ℤ and its Fourier
characters `fourier n`, placing `hopfCard` at a level's code-depth
(`HopfCardinalityFromBernoulli`: `2`, `24`, `240` at code-depths `1, 2, 3`) as the orders of the labels
1/n ∈ ℚ/ℤ.

**The sampling-closure content (the genuine AddCircle-Fourier fact):** the
order-n Fourier character completes a full cycle at the 1/n e-invariant
label — `fourier n (1/n) = exp(2πi · n/n) = exp(2πi) = 1` — i.e. the
e-invariant labels are precisely the finite-cyclic sample points where the
n-th Fourier mode aliases to the trivial character. This is the
discrete↔spectral (sampling↔interpolation) phase coupling made constructive
on the dualizable stratum.

**Scope (honest):** genuine-finite + structural-shape. It proves real
Mathlib-`AddCircle`/`fourier` facts about the cyclotomic e-invariant
labels; it does NOT construct band-limited interpolation (Whittaker-Shannon
/ Paley-Wiener are Mathlib gaps) and does NOT derive the e-invariant
homomorphism itself (Adams 1960, cited). It is the dualizable-side win the
`BandLimitedDiscriminator` scopes; it does NOT touch the broadband III₁
wall.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Analysis.Fourier.AddCircle
import RET.Architecture.HopfTowerDecomposition
import RET.Convergence.HopfCardinalityFromBernoulli
import RET.Convergence.BandLimitedDiscriminator

namespace RET.Convergence.EInvariantAddCircle

open RET.Architecture.HopfTowerDecomposition
open RET.Convergence.BandLimitedDiscriminator
open RET.Convergence.HopfCardinalityFromBernoulli (hopfCard hopfCard_eta hopfCard_nu hopfCard_sigma)

/-! ## The e-invariant circle and labels -/

/-- The e-invariant circle U(1) = ℝ/ℤ (Mathlib `AddCircle (1:ℝ)`); the
Adams e-invariant takes values in ℚ/ℤ ⊂ here. -/
abbrev EInvariantCircle : Type := AddCircle (1 : ℝ)

/-- The order of a level's label: `hopfCard` at the level's code-depth. -/
noncomputable def eInvariantOrder (L : HopfLevel) : ℕ := hopfCard L.depth

/-- The e-invariant label of a Hopf class as a cyclotomic point on the
circle: 1/order ∈ ℚ/ℤ (the canonical generator of the order-n cyclic
subgroup μ_n ⊂ U(1)). -/
noncomputable def eInvariantLabel (L : HopfLevel) : EInvariantCircle :=
  (↑((1 : ℝ) / (eInvariantOrder L : ℝ)) : AddCircle (1 : ℝ))

/-! ## The cascade orders (reused, established) -/

theorem eInvariantOrder_eta : eInvariantOrder .Eta = 2 := hopfCard_eta
theorem eInvariantOrder_nu : eInvariantOrder .Nu = 24 := hopfCard_nu
theorem eInvariantOrder_sigma : eInvariantOrder .Sigma = 240 := hopfCard_sigma

/-- **F — every level's order exceeds `1`.** -/
theorem one_lt_eInvariantOrder (L : HopfLevel) : 1 < eInvariantOrder L := by
  rcases HopfLevel.cases L with rfl | rfl | rfl
  · rw [eInvariantOrder_eta]; decide
  · rw [eInvariantOrder_nu]; decide
  · rw [eInvariantOrder_sigma]; decide

/-- **F — so it is nonzero.** -/
theorem eInvariantOrder_ne_zero (L : HopfLevel) : eInvariantOrder L ≠ 0 :=
  Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_eInvariantOrder L))

/-! ## Tie-in to the band-limited discriminator -/

/-- The e-invariant content sits on the FiniteHeightDualizable stratum
(finite-cyclic torsion points = band-limited = sampling-recoverable). -/
def eInvariantStratum : SpectralStratum := .FiniteHeightDualizable

theorem eInvariant_content_band_limited :
    eInvariantStratum.bandLimited = true := rfl

theorem eInvariant_content_sampling_recoverable :
    eInvariantStratum.samplingRecoverable = true := rfl

/-! ## The Fourier characters at the e-invariant labels -/

/-- The trivial (0-th) Fourier character is `1` at every e-invariant label. -/
theorem fourier_zero_at_label (L : HopfLevel) :
    fourier 0 (eInvariantLabel L) = 1 := by
  simp

/-- **The band-limited sampling closure (the genuine AddCircle-Fourier
fact):** the order-n Fourier character is trivial at the 1/n e-invariant
label — `fourier n (1/n) = exp(2πi) = 1`. The e-invariant labels are the
finite-cyclic sample points where the n-th Fourier mode aliases to the
trivial character; this is the discrete↔spectral phase coupling made
constructive on the dualizable stratum. -/
theorem fourier_order_closes_at_label (L : HopfLevel) :
    fourier (eInvariantOrder L : ℤ) (eInvariantLabel L) = 1 := by
  have hneC : (eInvariantOrder L : ℂ) ≠ 0 := by
    have h : eInvariantOrder L ≠ 0 := eInvariantOrder_ne_zero L
    exact_mod_cast h
  rw [eInvariantLabel, fourier_coe_apply, ← Complex.exp_two_pi_mul_I]
  congr 1
  try push_cast
  try field_simp
  try ring

/-! ## §R-alpha — R-α verification subsection

1. **The orders**: `hopfCard` at the level's code-depth (`HopfCardinalityFromBernoulli`), computed as
   `2`, `24`, `240`.

2. **Band-limited-discriminator tie-in**: the e-invariant content is
   FiniteHeightDualizable (`eInvariant_content_band_limited`) — the
   dualizable/band-limited/sampling-recoverable side of the LMIL wall, NOT
   the broadband III₁ stratum.

3. **Genuine AddCircle-Fourier content**: `fourier_order_closes_at_label`
   is a real Mathlib theorem (`fourier_coe_apply` + `Complex.exp_two_pi_mul_I`):
   the n-th Fourier mode aliases to 1 at the 1/n cyclotomic label — the
   constructive sampling↔interpolation phase coupling on the dualizable
   stratum.

4. **No-conflation / scope**: classical `AddCircle` Fourier (below the
   ∞-categorical LMIL wall); does NOT construct Whittaker-Shannon /
   Paley-Wiener (Mathlib gaps), does NOT derive the e-invariant
   homomorphism (Adams, cited), does NOT touch the broadband III₁ wall.

5. **0-sorry / 0-axiom**: theorems discharge via `simp` / `rfl` / the
   `fourier_coe_apply`+`exp_two_pi_mul_I`+`field_simp`+`ring` route; no
   axioms.
-/

end RET.Convergence.EInvariantAddCircle
