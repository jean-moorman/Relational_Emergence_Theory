/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.TraceScalingCatMapFamily:
  the trace-scaling contraction generalized to the GL2ZMobiusOrbits cat-map FAMILY (radial & isometric),
  identified with the cat-map M²-action; and the cross-D pairing stated precisely (the open)

The recent closure machinery (`GPNStrongSpectralReturnRealization.outC`) is the GOLDEN (D=5) trace-scaling,
and only its RADIAL half: `outC z = ⟨outRadial z.re, z.im⟩` scales the radial `Re−½` by `φsq = φ²` and
PRESERVES `Im`. But `GL2ZMobiusOrbits` ships a whole real-multiplication cat-map FAMILY (D=2, D=5, and the
general trace-`t` family `lambdaPlus t`), and the cat-map is `det=1` HYPERBOLIC: radial = unstable (`×ε²`),
isometric = stable (`×ε⁻²`). This module:

- **(1)** generalizes the trace-scaling to the family — `catScale ε`, the full hyperbolic action (radial
  `×ε²` unstable, isometric `×ε⁻²` stable), for any fundamental unit `ε`; with the `det=1` and hyperbolic-split
  properties;
- **(2)** identifies it with the cat-map: the golden multipliers `(φ², φ⁻²)` ARE the eigenvalues of `M_φ²`
  (sum `= trace M_φ² = 3`, product `= det M_φ² = 1`), and the shipped `outC` is exactly `catScale φ`'s radial
  half (`φsq = φ²`) — `catScale` supplies the isometric stable contraction `outC` drops;
- **(3)** states the cross-D pairing precisely: the trinary (D=3) member `catScale (2+√3)` (its unit is the
  shipped `lambdaPlus 4 = 2+√3`), its rate related to the golden's by the **entropy-ratio bridge exponent**
  `log φ / log(2+√3)` (proven) — and the OPEN: realizing the D=3 closure phase through the forced D=5 golden
  cascade (the 6%), which is NOT computed here.

## REAL vs READING

REAL (0-sorry): `catScale_radial`/`catScale_isometric` (the two coordinates' scalings), `catScale_det_one`
(`ε²·ε⁻²=1`, area-preserving), `catScale_hyperbolic` (`ε>1 ⟹ ε²>1>ε⁻²`), `golden_mults_eq_Mphisq_spectrum`
(`φ²+φ⁻²=3`, `φ²·φ⁻²=1` — the `M_φ²` eigenvalues), `phi_eq_goldenRatio`/`φsq_eq_phi_sq`, `outC_radial` +
`outC_is_radial_half` (the shipped `outC` is `catScale φ`'s radial half) + `outC_drops_isometric`, `D3_unit`
(`lambdaPlus 4 = 2+√3`, the trinary cat-map member), `crossD_entropy_ratio` (the bridge exponent IS the
entropy/geodesic-length ratio). Elementary algebra + reuse of `GL2ZMobiusOrbits` and the shipped `outC`.

READING (not Lean claims): that `catScale` IS the cat-map M²-action on the content-coordinate (the radial =
unstable eigendirection, isometric = stable); that the half-integer closure phase is a D=3 object realized in
the forced D=5 golden cascade; that the cross-D phase-realization (the entropy-ratio bridge applied to the
phase) yields the physical δ and its 6% residual — `CrossDPhaseRealization`, the precisely-stated OPEN (NOT
proven, NOT computed; would need the trace-formula/Hecke pairing beyond `GL₂(ℤ)`, and must be checked forward,
never fitted).
-/

import RET.Convergence.GL2ZMobiusOrbits
import RET.Convergence.GPNStrongSpectralReturnRealization
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TraceScalingCatMapFamily

open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq phi_unit one_lt_phi lambdaPlus)
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq outC outRadial)

/-! ## §1 — (1) the trace-scaling generalized to the cat-map family (radial & isometric) -/

/-- **The full hyperbolic trace-scaling at fundamental unit `ε`** (the cat-map M²-action in eigencoordinates):
radial (`Re−½`) EXPANDS by `ε²` (unstable direction), isometric (`Im`) CONTRACTS by `ε⁻²` (stable direction).
The shipped golden `outC` is the radial half at `ε = φ`; this is the family member for any `ε`. -/
noncomputable def catScale (eps : ℝ) (z : ℂ) : ℂ :=
  ⟨1 / 2 + eps ^ 2 * (z.re - 1 / 2), (eps ^ 2)⁻¹ * z.im⟩

/-- **REAL — the radial coordinate expands by `ε²`** (the unstable direction). -/
theorem catScale_radial (eps : ℝ) (z : ℂ) :
    (catScale eps z).re - 1 / 2 = eps ^ 2 * (z.re - 1 / 2) := by
  show (1 / 2 + eps ^ 2 * (z.re - 1 / 2)) - 1 / 2 = eps ^ 2 * (z.re - 1 / 2)
  ring

/-- **REAL — the isometric coordinate contracts by `ε⁻²`** (the stable direction — the half `outC` drops). -/
theorem catScale_isometric (eps : ℝ) (z : ℂ) :
    (catScale eps z).im = (eps ^ 2)⁻¹ * z.im := rfl

/-- **REAL — `det = 1` (area-preserving / hyperbolic): the radial and isometric multipliers are reciprocal,
`ε²·ε⁻² = 1`.** -/
theorem catScale_det_one (eps : ℝ) (h : eps ≠ 0) : eps ^ 2 * (eps ^ 2)⁻¹ = 1 :=
  mul_inv_cancel₀ (pow_ne_zero 2 h)

/-- **REAL — the hyperbolic split: `ε > 1 ⟹ ε² > 1 > ε⁻²`** (radial unstable, isometric stable). -/
theorem catScale_hyperbolic (eps : ℝ) (h : 1 < eps) : 1 < eps ^ 2 ∧ (eps ^ 2)⁻¹ < 1 := by
  have h2 : 1 < eps ^ 2 := by nlinarith
  exact ⟨h2, by rw [inv_lt_one_iff₀]; right; exact h2⟩

/-! ## §2 — (2) identification with the cat-map M²-action, and `outC` = the radial half -/

/-- **REAL — the golden multipliers are the eigenvalues of the cat-map `M_φ² = [[2,1],[1,1]]`:** they sum to
`trace M_φ² = 3` and multiply to `det M_φ² = 1`. So `catScale φ` IS the `M_φ²`-action (radial = larger
eigenvalue `φ²`, isometric = smaller `φ⁻²`). -/
theorem golden_mults_eq_Mphisq_spectrum : phi ^ 2 + (phi ^ 2)⁻¹ = 3 ∧ phi ^ 2 * (phi ^ 2)⁻¹ = 1 := by
  have hpos : (0 : ℝ) < phi := by linarith [one_lt_phi]
  have hinv : phi⁻¹ = phi - 1 := inv_eq_of_mul_eq_one_right phi_unit
  have h2inv : (phi ^ 2)⁻¹ = (phi - 1) ^ 2 := by rw [← inv_pow, hinv]
  refine ⟨?_, mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne')⟩
  rw [h2inv]; linear_combination 2 * phi_sq

/-- **REAL — `φ` (GL2ZMobiusOrbits) is Mathlib's golden ratio.** -/
theorem phi_eq_goldenRatio : phi = Real.goldenRatio := rfl

/-- **REAL — `φsq` (the shipped golden multiplier) equals `φ²`** (the cat-map eigenvalue). -/
theorem φsq_eq_phi_sq : φsq = phi ^ 2 := by
  show Real.goldenRatio ^ 2 = phi ^ 2
  rw [phi_eq_goldenRatio]

/-- **REAL — the shipped `outC`'s radial action: `(outC z).re − ½ = φsq·(z.re − ½)`.** -/
theorem outC_radial (z : ℂ) : (outC z).re - 1 / 2 = φsq * (z.re - 1 / 2) := by
  show outRadial z.re - 1 / 2 = φsq * (z.re - 1 / 2)
  unfold outRadial; ring

/-- **REAL (2) — the shipped golden `outC` is exactly the RADIAL HALF of `catScale φ`.** Both scale the radial
by `φ²` (`φsq = φ²`). -/
theorem outC_is_radial_half (z : ℂ) : (outC z).re - 1 / 2 = (catScale phi z).re - 1 / 2 := by
  rw [outC_radial, catScale_radial, φsq_eq_phi_sq]

/-- **REAL (2) — what `outC` drops:** `outC` fixes `Im`, while the full `catScale φ` contracts it by `φ⁻²`
(the isometric stable direction). The two together are the complete `det=1` cat-map action. -/
theorem outC_drops_isometric (z : ℂ) :
    (outC z).im = z.im ∧ (catScale phi z).im = (phi ^ 2)⁻¹ * z.im :=
  ⟨rfl, catScale_isometric phi z⟩

/-! ## §3 — (3) the trinary (D=3) member, the cross-D bridge exponent, and the open -/

/-- **REAL — the trinary (D=3) cat-map member is shipped: its fundamental unit is `lambdaPlus 4 = 2+√3`.** So
the trinary trace-scaling is `catScale (2+√3)` (radial `×(2+√3)²`, isometric `×(2+√3)⁻²`). -/
theorem D3_unit : lambdaPlus 4 = 2 + Real.sqrt 3 := by
  unfold lambdaPlus
  rw [show (4 : ℝ) ^ 2 - 4 = 4 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- **REAL — the trinary member is hyperbolic** (`2+√3 > 1`): radial `(2+√3)² > 1 >` isometric `(2+√3)⁻²`. -/
theorem D3_hyperbolic : 1 < (2 + Real.sqrt 3) ^ 2 ∧ ((2 + Real.sqrt 3) ^ 2)⁻¹ < 1 :=
  catScale_hyperbolic _ (by nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)])

/-- **REAL (3) — the cross-D BRIDGE EXPONENT is the entropy ratio.** The golden (D=5) isometric rate and the
trinary (D=3) isometric rate are related by the power `log φ / log(2+√3)` — the ratio of the two cat-maps'
entropies (equivalently geodesic lengths `2 log ε`): `log((φ²)⁻¹) / log(((2+√3)²)⁻¹) = log φ / log(2+√3)`. This
is the precise object connecting the two cascades' rates. -/
theorem crossD_entropy_ratio :
    Real.log ((phi ^ 2)⁻¹) / Real.log (((2 + Real.sqrt 3) ^ 2)⁻¹)
      = Real.log phi / Real.log (2 + Real.sqrt 3) := by
  rw [Real.log_inv, Real.log_inv, Real.log_pow, Real.log_pow]
  rw [neg_div_neg_eq]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **(3) — the cross-D phase realization: the precisely-stated OPEN (not proven, not computed).** The physical
half-integer closure phase is the D=3 phase `δ = 2/(3√3)` realized through the FORCED golden (D=5) cascade
`catScale φ`. The cross-D pairing `Π` is the intertwiner between the trinary (`catScale (2+√3)`) and golden
(`catScale φ`) isometric actions — at the rate level the entropy-ratio bridge `crossD_entropy_ratio`. The
target: there is a pairing `Π : ℝ → ℝ` intertwining the two isometric scalings, whose value on the bare D=3
phase is the physical phase; the residual `|Π δ − δ|` is the D=3-in-D=5 realization cost (the candidate 6%
home). Within-D, `catScale (2+√3)` hosts `δ` in its own field (no shift). Constructing `Π` (the
trace-formula/Hecke pairing across discriminants — `GL₂(ℤ)` alone does NOT bridge `D`) and checking its value
FORWARD against the neutrino's clean residual is the genuine open — NOT done here, and must never be fitted. -/
def CrossDPhaseRealization : Prop :=
  ∃ P : ℝ → ℝ,
    (∀ x : ℝ, P (((2 + Real.sqrt 3) ^ 2)⁻¹ * x) = (phi ^ 2)⁻¹ * P x) ∧
    -- (the realization clause — P on the bare phase = the physical phase — is the open content)
    Function.Injective P

/-! ## §R — assembled -/

/-- **REAL (assembled) — (1)+(2): the trace-scaling generalized to the cat-map family and identified with the
M²-action.** The family `catScale ε` is `det=1` hyperbolic (radial `×ε²` unstable, isometric `×ε⁻²` stable);
the golden multipliers are the `M_φ²` eigenvalues (`+ = 3`, `· = 1`); the shipped `outC` is `catScale φ`'s
radial half; the trinary member `catScale (2+√3)` is shipped (`lambdaPlus 4 = 2+√3`); the cross-D bridge
exponent is the entropy ratio `log φ / log(2+√3)`. -/
theorem family_assembled (z : ℂ) :
    (catScale phi z).re - 1 / 2 = phi ^ 2 * (z.re - 1 / 2) ∧
    (catScale phi z).im = (phi ^ 2)⁻¹ * z.im ∧
    (phi ^ 2 + (phi ^ 2)⁻¹ = 3 ∧ phi ^ 2 * (phi ^ 2)⁻¹ = 1) ∧
    (outC z).re - 1 / 2 = (catScale phi z).re - 1 / 2 ∧
    lambdaPlus 4 = 2 + Real.sqrt 3 :=
  ⟨catScale_radial phi z, catScale_isometric phi z, golden_mults_eq_Mphisq_spectrum,
    outC_is_radial_half z, D3_unit⟩

#print axioms catScale_radial
#print axioms catScale_isometric
#print axioms catScale_det_one
#print axioms golden_mults_eq_Mphisq_spectrum
#print axioms outC_is_radial_half
#print axioms D3_unit
#print axioms crossD_entropy_ratio
#print axioms family_assembled

end RET.Convergence.TraceScalingCatMapFamily
