/-
Copyright (c) 2026 RET program. GPL-3.0.

# ArithmeticHeightPositivity — the height-as-norm reduction (toward Néron–Tate positivity over 𝔽₁)

**The arithmetic positivity `ĥ ≥ 0` (Néron–Tate height positivity = the arithmetic Hodge index) IS
`‖φ‖² ≥ 0` — the height realized as a squared Hilbert/lattice norm — the same self-relation `‖z‖² ≥ 0`
that opened this RH arc (`x(x)=x`, `RHWeilTermSelfRelation`). So the residual reduces to constructing the
height-metric embedding `φ`; once the height is a squared norm, positivity is manifest. No RH assumed;
the embedding is NOT fabricated.**

The previous rung (`ArithmeticCastelnuovoSeveri`) pinned RH-over-ℤ to Néron–Tate height positivity
`0 ≤ arithHeight ρ` (`arithHeight ρ = −2·disp ρ`, the self-intersection of the primitive ρ-cycle). This
module takes the next step into that positivity, following how Néron–Tate positivity is actually realized
(the height is the squared norm of the embedding `E(ℚ)/tors ↪ E(ℚ)⊗ℝ` under the height metric — the same
Gram/covolume `BSDRegulatorBridge` ships).

## §1 — Height as a squared norm ⟹ positivity (the self-relation)

`height_nonneg_of_normSq`: if the height is `‖φ v‖²` for an embedding `φ` into a normed space (the
height-metric / Arakelov realization), then `0 ≤ height v` — `‖·‖² ≥ 0`, self-relation positivity. This
is the genuine structure of Néron–Tate positivity (the canonical height IS a squared norm), and it is
the `‖z‖² ≥ 0` of `RHCrossRelationDefiniteness` at the height level.

## §2 — The regulator / Gram covolume (connection to `BSDRegulatorBridge`)

`height_regulator_nonneg`: a positive-semidefinite height pairing (`b² ≤ ad`) has non-negative regulator
(Gram determinant `= BSDRegulatorBridge.regulator`). The arithmetic Hodge index in BSD-regulator form —
the lattice covolume of the height pairing is `≥ 0`. The same Néron–Tate pairing object `BSDRegulatorBridge`
ships (`R = det` of the height-pairing Gram on the Mordell–Weil lattice).

## §3 — The chain to RH

`height_norm_closes_RH`: a height-metric embedding `φ` with `arithHeight (ρ i) = ‖φ i‖²` (the Néron–Tate
realization) + the functional-equation symmetry (a theorem) ⟹ RH. The positivity is `‖φ‖² ≥ 0`. The
embedding implies RH; it is not constructed. Such an embedding (into `ℝ`, say) exists exactly when every
`arithHeight ρ ≥ 0`, so given the FE its existence is equivalent to RH.

## Honest disposition — the residual, sharpest form

Néron–Tate height positivity is NOT proven here (it cannot be — it is the arithmetic Hodge index, the
frontier). What is shipped: the genuine reduction "height = squared norm ⟹ positivity" (the self-relation
`‖z‖²≥0`), the BSD-regulator covolume connection, and the chain to RH. The residual is now the **height-
metric embedding** `arithHeight ρ = ‖φ(ρ-cycle)‖²` — the Arakelov/Néron–Tate metric realizing the
ρ-cycle self-height as a squared lattice norm over 𝔽₁. For abelian varieties this embedding (and hence
positivity) is the proven Néron–Tate construction; the `Spec ℤ ×_{𝔽₁} Spec ℤ` analog is the open piece.
The whole RH arc's positivity has folded back to its opening move: `‖z‖² ≥ 0`, self-relation, `x(x)=x`.

## REAL vs RESIDUAL

REAL (0-sorry): `height_nonneg_of_normSq` (height = ‖φ‖² ⟹ ≥ 0), `height_regulator_nonneg` (PSD pairing
⟹ regulator ≥ 0, via `BSDRegulatorBridge`), `height_norm_closes_RH` (embedding + FE ⟹ RH). RESIDUAL:
the height-metric embedding `arithHeight ρ = ‖φ ρ‖²` for the actual ζ-zero ρ-cycles (the Néron–Tate /
Arakelov realization over 𝔽₁). Does NOT assume RH; the embedding is not fabricated.
-/

import RET.Convergence.ArithmeticCastelnuovoSeveri
import RET.Foundations.GroundedRoutes.Correspondences.BSDRegulatorBridge
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ArithmeticHeightPositivity

open RET.Convergence.ArithmeticCastelnuovoSeveri
  (arithHeight height_positivity_closes_RH)
open RET.Foundations.GroundedRoutes.Correspondences.BSDRegulatorBridge (regulator regulator_rank2)

/-! ## §1 — Height as a squared norm ⟹ positivity (the self-relation `‖z‖² ≥ 0`) -/

/-- **REAL — height-as-norm gives positivity.** If a height is the squared norm `‖φ v‖²` of an embedding
`φ` into a normed space (the height-metric / Arakelov realization), it is `≥ 0`. This is the genuine
structure of Néron–Tate positivity, and it is the self-relation `‖z‖² ≥ 0` (`x(x)=x`) at the height
level. -/
theorem height_nonneg_of_normSq {V W : Type*} [NormedAddCommGroup W]
    (φ : V → W) (heightOf : V → ℝ) (hemb : ∀ v, heightOf v = ‖φ v‖ ^ 2) (v : V) :
    0 ≤ heightOf v := by
  rw [hemb]; exact sq_nonneg _

/-! ## §2 — The regulator / Gram covolume (connection to `BSDRegulatorBridge`) -/

/-- **REAL — the arithmetic Hodge index in BSD-regulator form.** A positive-semidefinite height pairing
(`b² ≤ ad`) has non-negative regulator (the Gram determinant `BSDRegulatorBridge.regulator`): the lattice
covolume of the Néron–Tate height pairing is `≥ 0`. -/
theorem height_regulator_nonneg (a b d : ℝ) (hpsd : b * b ≤ a * d) :
    0 ≤ regulator !![a, b; b, d] := by
  rw [regulator_rank2]; linarith

/-! ## §3 — The chain to RH -/

variable {ι : Type*}

/-- **REAL — the height-metric embedding implies RH; it is not constructed.** If there is a height-metric embedding `φ` (into a
normed space) realizing each ρ-cycle self-height as a squared norm, `arithHeight (ρ i) = ‖φ i‖²` (the
Néron–Tate / Arakelov realization), AND the functional-equation symmetry holds (a theorem about ζ), then
RH (`Re = ½` for all zeros). The positivity is `‖φ‖² ≥ 0` (self-relation). No RH is assumed, but given the
FE the embedding's existence is equivalent to RH. Via `ArithmeticCastelnuovoSeveri.height_positivity_closes_RH`. -/
theorem height_norm_closes_RH {W : Type*} [NormedAddCommGroup W]
    (ρ : ι → ℂ) (φ : ι → W)
    (hemb : ∀ i, arithHeight (ρ i) = ‖φ i‖ ^ 2)
    (hfe : ∀ i, ∃ j, ρ j = 1 - (starRingEnd ℂ) (ρ i)) :
    ∀ i, (ρ i).re = 1 / 2 :=
  height_positivity_closes_RH ρ (fun i => by rw [hemb i]; exact sq_nonneg _) hfe

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `height_nonneg_of_normSq` (height = `‖φ‖²` ⟹ `≥ 0` — the self-relation
   `‖z‖² ≥ 0` at the height level, the genuine Néron–Tate-positivity structure); `height_regulator_nonneg`
   (a PSD height pairing has non-negative regulator/Gram-covolume, via `BSDRegulatorBridge.regulator`);
   `height_norm_closes_RH` (a height-metric embedding `arithHeight = ‖φ‖²` + the FE symmetry ⟹ RH).

2. **What this establishes (into the positivity).** Néron–Tate height positivity — the arithmetic Hodge
   index, the RH residual from the prior rung — is realized as `‖φ‖² ≥ 0` (the height as a squared
   lattice/Hilbert norm), the same self-relation `‖z‖² ≥ 0` (`x(x)=x`) that opened this RH arc. The
   residual folds back to the arc's opening move; the BSD-regulator covolume gives its lattice form.

3. **RESIDUAL (the height-metric embedding — the named frontier; equivalent to RH given the FE, open).** Construct
   `φ` with `arithHeight ρ = ‖φ ρ‖²` for the actual ζ-zero ρ-cycles: the Néron–Tate / Arakelov height
   metric on `Spec ℤ ×_{𝔽₁} Spec ℤ` realizing the primitive ρ-cycle self-height as a squared norm (RET
   lever `𝕊 = K(𝔽₁)`, diagonal `x(x)=x`; the same height pairing `BSDRegulatorBridge` ships for the
   Mordell–Weil lattice, where it is the proven Néron–Tate positivity). Does NOT assume RH; not fabricated.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms height_nonneg_of_normSq
#print axioms height_regulator_nonneg
#print axioms height_norm_closes_RH

end RET.Convergence.ArithmeticHeightPositivity
