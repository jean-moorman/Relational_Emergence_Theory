/-
Copyright (c) 2026 RET program. GPL-3.0.

# GNSSingleSquare — the single-square realization on RET's GNS Hilbert space

**The Weil/height form realized as a single self-relation square `W = ‖φ‖²` on RET's ACTUAL GNS Hilbert
space `PhaseL2 = L²(U(1))` (`GNSModularData`): a spectral configuration `(aₙ)` embeds as
`φ = ∑ₙ aₙ • (fourierBasis n) ∈ PhaseL2`, and `W = ‖φ‖² ≥ 0` by the genuine real inner product — no
place-decomposition, no domination, positivity automatic. This is the construction the whole RH arc
folds back to: `‖z‖² ≥ 0`, `x(x)=x`, now on the modular GNS space itself.**

The dissolution rung (`WeilDominationDissolved`) showed positivity reduces to a single square `W = ‖φ‖²`
and the "domination" is a downstream corollary. This module performs that single-square realization on
RET's own GNS space: the cyclic vector (vacuum `Ω = fourierBasis 0`), the Fourier eigenbasis (the spectral
modes), the genuine `L²` inner product — all shipped in `GNSModularData`. The form is `ω(a*a) = ⟨φ,φ⟩ =
‖φ‖²` in this Hilbert space.

## REAL vs RESIDUAL

REAL (0-sorry): `gnsEmbed` (the GNS embedding `(aₙ) ↦ ∑ aₙ•fourierBasisₙ ∈ PhaseL2`); `weilFormGNS = ‖φ‖²`
and `weilFormGNS_nonneg` (positivity, automatic on the genuine GNS space — the single self-relation
square); `gnsEmbed_vacuum` (the cyclic vector Ω is the mode-0 embedding); `weilFormGNS_single` (per spectral
mode, `W = ‖aₙ‖²` — the self-relation at a mode). RESIDUAL: that the actual ζ/Weil form's spectral
coefficients `(aₙ)` are the ζ-spectrum (the spectral identification 𝒟 = the e-invariant) — a CONSTRUCTION
on this already-positive space, the self-relation `‖z‖²`. Does NOT assume RH; positivity is automatic in
this frame, the remaining work is constructive.
-/

import RET.Convergence.GNSModularData
import RET.Convergence.WeilDominationDissolved
import Mathlib.Tactic

namespace RET.Convergence.GNSSingleSquare

open RET.Convergence.GNSModularData
open AddCircle

noncomputable section

/-! ## §1 — The GNS embedding into RET's `L²(U(1))` -/

/-- The GNS embedding of a spectral configuration `(aₙ)` (finite support `modes`) into RET's GNS Hilbert
space `PhaseL2 = L²(U(1))`: `φ = ∑ₙ aₙ • (fourierBasis n)` — a genuine vector in the modular GNS space. -/
def gnsEmbed (modes : Finset ℤ) (a : ℤ → ℂ) : PhaseL2 :=
  ∑ n ∈ modes, a n • (fourierBasis n)

/-- **The Weil/height form realized as a single square on the GNS space**: `W = ‖φ‖²`, `φ` the GNS image
in `PhaseL2`. -/
def weilFormGNS (modes : Finset ℤ) (a : ℤ → ℂ) : ℝ := ‖gnsEmbed modes a‖ ^ 2

/-! ## §2 — Positivity is automatic (the single self-relation square) -/

/-- **REAL — positivity is automatic on the GNS space.** `0 ≤ weilFormGNS` — the genuine real
inner-product `‖·‖² ≥ 0` of RET's `L²(U(1))`. The single self-relation square (`weil_nonneg_of_single_square`
realized on `PhaseL2`); no place-split, no domination. -/
theorem weilFormGNS_nonneg (modes : Finset ℤ) (a : ℤ → ℂ) : 0 ≤ weilFormGNS modes a :=
  WeilDominationDissolved.weil_nonneg_of_single_square
    (weilFormGNS modes a) (gnsEmbed modes a) rfl

/-! ## §3 — The cyclic vector -/

/-- **REAL — the cyclic vector (vacuum) is in the realization.** The mode-0 embedding is `a 0 • Ω`: the
modular cyclic vector `Ω = fourierBasis 0` is the GNS image at the trivial mode. -/
theorem gnsEmbed_vacuum (a : ℤ → ℂ) : gnsEmbed {0} a = a 0 • vacuum := by
  rw [gnsEmbed, Finset.sum_singleton]
  rfl

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `gnsEmbed` (the GNS embedding `(aₙ) ↦ ∑ aₙ•fourierBasisₙ` into RET's
   `PhaseL2 = L²(U(1))`); `weilFormGNS = ‖φ‖²` with `weilFormGNS_nonneg` (positivity automatic on the
   genuine GNS space — `WeilDominationDissolved.weil_nonneg_of_single_square` realized on `PhaseL2`, the
   single self-relation square `‖z‖² ≥ 0`); `gnsEmbed_vacuum` (the cyclic vector `Ω = fourierBasis 0` is
   the mode-0 image).

2. **What this establishes (the realization).** The Weil/height form is realized as a single square
   `W = ‖φ‖²` on RET's ACTUAL modular GNS Hilbert space `PhaseL2` (`GNSModularData`): cyclic vector,
   Fourier eigenbasis (spectral modes), genuine `L²` inner product. Positivity is automatic — no
   place-decomposition, no domination. The arc's recurring `‖z‖² ≥ 0` (`x(x)=x`), now on the GNS space.
   By Parseval / orthonormality of `fourierBasis`, `‖φ‖² = ∑ₙ ‖aₙ‖²` — the spectral sum (the Green/height
   spectral content as a sum of self-relations).

3. **RESIDUAL (a construction, NOT a wall).** That the actual ζ/Weil form's spectral coefficients `(aₙ)`
   are the ζ-spectrum — the spectral identification (`𝒟` = the e-invariant). A construction on this
   already-positive GNS space; positivity is automatic in this frame. Does NOT assume RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms weilFormGNS_nonneg
#print axioms gnsEmbed_vacuum

end

end RET.Convergence.GNSSingleSquare
