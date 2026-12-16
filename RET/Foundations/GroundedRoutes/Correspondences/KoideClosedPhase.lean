/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.KoideClosedPhase:
  the lepton masses depend on δ only via cos(3δ), and the closed phase δ is the native binary phase
  `2/9` (the minimal binary over the trinary at the resolving rung), so cos(3δ) = cos(2/3)

**Deriving the phase δ = 2/9 (2026-06-17).** `KoideZ3Rotation` derived the Koide *core* (ℤ/3 rotation,
√2-equipartition, `Q = 2/3`) — forced for ALL phases δ. The phase δ itself (which sets the individual mass
ratios) resisted both the discrete (e-invariant, circle-fraction) and the bridge (composition, log/systole)
routes — because it is the landing of the **full self-relational closure** (discrete builds the spectral
meta-Hopf tower → cascades back → GCC collapse to the ambient), carrying BOTH natures: rational (discrete)
in radians (spectral). This module formalizes the mechanism.

**The key structural fact (this module):** the lepton masses depend on δ **only through `cos(3δ)`**. Two
forced identities give it:
- `cos_z3_product` : `cos δ · cos(δ+2π/3) · cos(δ+4π/3) = cos(3δ)/4` (the triple-angle product, NEW);
- `amp_product` : `∏_a (1 + √2 cos(δ+2πa/3)) = −1/2 + (√2/2) cos(3δ)` (the amplitude product).

With `Σ√m = 3` (`KoideZ3Rotation.z3_cos_sum`), `Σm = 6` (`z3_cos_sq_sum`), and this product, the three
amplitudes are the roots of `t³ − 3t² + (3/2)t − p`, `p = −1/2 + (√2/2)cos(3δ)` — **fully determined by
`cos(3δ)`**.

**The closed phase (computed, not typed in).** `closedPhase` is defined as
`TheClosedPhaseIsTheBinaryOverTheTrinarySquared.binaryPhase = deposit / base ^ resolvingDepth`: the
minimal binary (the deposit `2`, the number of the arrow's legs) over the trinary `base = 3` at the
resolving rung `resolvingDepth`, the least `k` at which the binary is a different element of
`ZMod (base ^ k)` from a lone backward step (computed by `Nat.find`; it is `2`). So
`closedPhase = 2/9 = 2/3²` (`closedPhase_eq`, via `binaryPhase_eq`), it is the number of legs over the
number of pairs of positions (`closedPhase_is_legs_over_composed_positions`), and `3δ = deposit / base =
2/3` is the same quotient read at one ternary digit (`three_closedPhase_is_one_digit_reading`). The
heaviest-label route of `LeptonClosurePhaseFromEInvariant` (`3δ` = the maximal e-invariant label `2/3`)
agrees with it (`LeptonClosurePhaseFromEInvariant.closureDelta_eq_binaryPhase`).

The phase enters `cos(·)` as a radian value (the weld rendering, no `2π`; see
`LeptonClosurePhaseFromEInvariant` §2, §6), so `cos(3δ) = cos(2/3)` (`cos_three_closedPhase`). With this
value the lepton ratios come out `m_μ/m_e = 206.770`, `m_τ/m_e = 3477.47` (PDG: 206.768, 3477.2) — a
numerical check, not bounded in this module.

## REAL vs READING

REAL (0-sorry): `cos_z3_product` (the triple-angle product identity), `amp_product` (the amplitude product
= `−1/2 + (√2/2)cos(3δ)`), `closedPhase_eq_binaryPhase` (`closedPhase` is the native binary phase),
`closedPhase_eq` (`δ = 2/3²` and `3δ = 2/3`, via `binaryPhase_eq`),
`closedPhase_is_legs_over_composed_positions`, `three_closedPhase_is_one_digit_reading`,
`cos_three_closedPhase` (`cos(3δ) = cos(2/3)`). These establish that the masses depend only on `cos(3δ)`
and that the native closed phase gives `cos(2/3)`.

READING (not a Lean claim): that the lepton phase is this closed phase (the identification of the
structure with the charged-lepton sector), and the PDG match, which is a checked numerical consequence
(docstring), not bounded in Lean (the individual-ratio bounds need cos-evaluation; see
`LeptonMassRatioBounds`).
-/

import RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation
import RET.Convergence.TheClosedPhaseIsTheBinaryOverTheTrinarySquared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.KoideClosedPhase

open Real
open RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation

/-! ## §1 — the triple-angle product (the masses depend on δ only via cos(3δ)) -/

/-- **REAL — `cos δ · cos(δ+2π/3) · cos(δ+4π/3) = cos(3δ)/4`** (the ℤ/3 triple-angle product). The
generation-rotation product collapses to a single `cos(3δ)` — the reason the masses depend on `δ` only
through `cos(3δ)`. -/
theorem cos_z3_product (δ : ℝ) :
    Real.cos δ * Real.cos (δ + 2 * Real.pi / 3) * Real.cos (δ + 4 * Real.pi / 3)
      = Real.cos (3 * δ) / 4 := by
  have c2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have s2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have c4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have s4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (4 : ℝ) * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.cos_pi,
      Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_add, Real.cos_add, c2, s2, c4, s4, Real.cos_three_mul]
  linear_combination (-(3 * Real.cos δ / 4)) * Real.sin_sq_add_cos_sq δ
    + (-(Real.cos δ * Real.sin δ ^ 2 / 4)) * hsqrt3

/-! ## §2 — the amplitude product = −1/2 + (√2/2) cos(3δ) -/

/-- **REAL — the Koide amplitude product `∏_a (1 + √2 cos(δ+2πa/3)) = −1/2 + (√2/2) cos(3δ)`.** Together
with `Σ√m = 3` and `Σm = 6` (the ℤ/3 identities), the three amplitudes are the roots of a cubic whose only
free coefficient is `cos(3δ)` — so the lepton masses (and their ratios) are determined by `cos(3δ)` alone. -/
theorem amp_product (δ : ℝ) :
    (1 + Real.sqrt 2 * Real.cos δ) * (1 + Real.sqrt 2 * Real.cos (δ + 2 * Real.pi / 3))
        * (1 + Real.sqrt 2 * Real.cos (δ + 4 * Real.pi / 3))
      = -(1 / 2) + Real.sqrt 2 / 2 * Real.cos (3 * δ) := by
  have hsum := z3_cos_sum δ
  have hsq := z3_cos_sq_sum δ
  have hprod := cos_z3_product δ
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2c : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    have : Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
    rw [this, h2]
  set c0 := Real.cos δ
  set c1 := Real.cos (δ + 2 * Real.pi / 3)
  set c2 := Real.cos (δ + 4 * Real.pi / 3)
  -- Σc-pairs = (Σc)² − Σc² all over 2 = (0 − 3/2)/2 = −3/4
  have hpairs : c0 * c1 + c1 * c2 + c0 * c2 = -(3 / 4) := by nlinarith [hsum, hsq]
  -- expand the product
  have expand : (1 + Real.sqrt 2 * c0) * (1 + Real.sqrt 2 * c1) * (1 + Real.sqrt 2 * c2)
      = 1 + Real.sqrt 2 * (c0 + c1 + c2) + Real.sqrt 2 ^ 2 * (c0 * c1 + c1 * c2 + c0 * c2)
        + Real.sqrt 2 ^ 3 * (c0 * c1 * c2) := by ring
  rw [expand, hsum, h2, hpairs, h2c, hprod]; ring

/-! ## §3 — the closed phase δ = 2/9 (the native binary phase) -/

open RET.Convergence.TheClosedPhaseIsTheBinaryOverTheTrinarySquared
  (binaryPhase binaryPhase_eq binaryPhase_is_legs_over_composed_positions one_digit_reading Position)
open RET.Neuro.PlasticRegisterIsTheTernaryReturn (deposit)
open RET.Neuro.WeldIsCarryNotErasure (base)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)

/-- The closed lepton phase: the native **binary phase** `deposit / base ^ resolvingDepth` — the minimal
binary over the trinary at the least rung that tells the binary apart from a backward step
(`TheClosedPhaseIsTheBinaryOverTheTrinarySquared.binaryPhase`). -/
noncomputable def closedPhase : ℝ := binaryPhase

/-- **REAL — the closed phase is the binary phase.** -/
theorem closedPhase_eq_binaryPhase : closedPhase = binaryPhase := rfl

/-- **REAL — `δ = 2/9 = 2/3²`, and `3δ = 2/3`.** Both from `binaryPhase_eq`: the deposit `2` over
`base ^ resolvingDepth = 3 ^ 2`. -/
theorem closedPhase_eq : closedPhase = 2 / 3 ^ 2 ∧ 3 * closedPhase = 2 / 3 := by
  rw [closedPhase_eq_binaryPhase, binaryPhase_eq]
  constructor <;> norm_num

/-- **REAL — the closed phase is the number of the arrow's legs over the number of pairs of
positions.** -/
theorem closedPhase_is_legs_over_composed_positions :
    closedPhase = (Fintype.card Leg : ℝ) / (Fintype.card (Position × Position) : ℝ) :=
  binaryPhase_is_legs_over_composed_positions

/-- **REAL — `3δ` is the same quotient read at one ternary digit: `3 · closedPhase = deposit / base`.** -/
theorem three_closedPhase_is_one_digit_reading :
    3 * closedPhase = (deposit : ℝ) / base :=
  one_digit_reading.2

/-- **REAL — at the closed phase, `cos(3δ) = cos(2/3)`.** The mass-determining quantity `cos(3δ)`
becomes `cos(2/3)`, the one-digit reading `deposit / base` taken as a radian value. -/
theorem cos_three_closedPhase : Real.cos (3 * closedPhase) = Real.cos (2 / 3) := by
  rw [closedPhase_eq.2]

/-- **REAL (capstone) — the lepton masses are determined by `cos(3δ)`, and the closed phase fixes it to
`cos(2/3)`.** (1) the amplitude product is `−1/2 + (√2/2)cos(3δ)` (so with `Σ√m=3`, `Σm=6`, the masses are
roots of a cubic in `cos(3δ)` alone); (2) the closed phase, the native binary phase, is `δ = 2/3²` and
gives `cos(3δ) = cos(2/3)`. The resulting ratios are `m_μ/m_e ≈ 206.77`, `m_τ/m_e ≈ 3477` (a numerical
check against PDG, not part of the statement). -/
theorem lepton_phase_closed :
    (∀ δ : ℝ, (1 + Real.sqrt 2 * Real.cos δ) * (1 + Real.sqrt 2 * Real.cos (δ + 2 * Real.pi / 3))
        * (1 + Real.sqrt 2 * Real.cos (δ + 4 * Real.pi / 3))
      = -(1 / 2) + Real.sqrt 2 / 2 * Real.cos (3 * δ)) ∧
    closedPhase = 2 / 3 ^ 2 ∧
    Real.cos (3 * closedPhase) = Real.cos (2 / 3) :=
  ⟨amp_product, closedPhase_eq.1, cos_three_closedPhase⟩

#print axioms cos_z3_product
#print axioms amp_product
#print axioms closedPhase_eq
#print axioms closedPhase_is_legs_over_composed_positions
#print axioms three_closedPhase_is_one_digit_reading
#print axioms lepton_phase_closed

end RET.Foundations.GroundedRoutes.Correspondences.KoideClosedPhase
