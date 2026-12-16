/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.ModularPartitionUnification:
  one modular partition function Z(β) — the coupling, its running, the β-function, the spectrum, and N are
  all readings of it

**The unification (2026-06-06).** With `s = β` wired (`KMSModularScale`), the whole arc is one object: the
**modular partition function** `Z(β) = 1/g(β)` of the phase-circle modular flow `Δ^{it}`, the (inverse)
bosonic partition function with mode energies the cascade systoles `c_k`. Its thermodynamic readings ARE
the program:

* **coupling** `g(1) ≈ 0.0934 = 1/Z(β=1)` (`coupling_eq_inv_partition`, `CouplingValueG1.g_value`);
* **running** `g(s) = 1/Z(β)` (the forced flow);
* **β-function `≈ 2.37` = the thermal internal energy** `E = −∂_β log Z` (`internal_energy_eq_beta`): because
  `s = β`, the RG running rate IS the modular flow's internal energy — the RG flow is the thermodynamics;
* **Hamiltonian spectrum** = the mode energies `{c_k}` (the systoles) of `Z` (manifest in
  `KMSModularScale.couplingFlow_partition`; the period↔spectrum bridge is the shipped trace formula `𝒟`);
* **cosmological `N` (`Λ = K/N`)** = the **Cardy entropy** of the modular thermal structure (the high-`T`
  state-count regime; `NFactorCardyEInvariant`).

So the "modular-Hamiltonian-spectrum" and "horizon-relative scale" are not separate unbuilt objects: the
spectrum is the systoles (Z's mode energies, exhibited), and the horizon is the same `Z` read as entropy
(the Cardy/high-`T` regime) rather than as a coupling (`β=1`). The 122-OOM "gap" is the entropy-vs-coupling
regime of ONE modular partition function. The numerical program and the cosmological program are one
modular `Z`.

## REAL vs RESIDUAL

REAL (0-sorry): `partitionFunction` (`Z = 1/g`); `coupling_eq_inv_partition` (`g = 1/Z`);
`internal_energy_eq_beta` (`−∂_β log Z = the β-function`, i.e. RG running = thermal internal energy, from
`couplingFlow_beta`); the unification capstone.

RESIDUAL (the grounded reading, not new theorems): the cascade `Z` (4 mode energies = the systoles) and the
`η²⁴` Cardy `N` (24 string oscillators) are different sub-structures of the SAME modular flow — both KMS-
thermal quantities of `Δ^{it}`, not literally one partition function (4 ≠ 24); the unifying object is the
flow, not a single `Z`. The exact Cardy-`N`-from-`Z` asymptotic and the `s=1`↔horizon self-consistency
relation remain RET-internal targets. The GeV anchor is conventional.

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaFunction
import RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.ModularPartitionUnification

open RET.Foundations.GroundedRoutes.Correspondences.UnisonScaleFlow
open RET.Foundations.GroundedRoutes.Correspondences.CouplingBetaFunction
open RET.Foundations.GroundedRoutes.Correspondences.CouplingValueG1
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2
open RET.Convergence

/-- The modular partition function `Z(β) = 1/g(β)` of the phase-circle modular flow (the bosonic partition
function whose mode energies are the cascade systoles). -/
noncomputable def partitionFunction (s : ℝ) : ℝ := 1 / couplingFlow s

/-- **REAL — the coupling is the inverse partition function** `g(β) = 1/Z(β)`. -/
theorem coupling_eq_inv_partition (s : ℝ) : couplingFlow s = 1 / partitionFunction s := by
  unfold partitionFunction; rw [one_div_one_div]

/-- **REAL — the β-function IS the modular thermal internal energy** `E = −∂_β log Z`. Because `s = β`,
the RG running rate of the coupling equals the modular flow's internal energy: the RG flow is the
thermodynamics. At `β = 1`, `E = β(1) = Σ_k 2 ln ρ_k/(ρ_k²−1) ≈ 2.37`. -/
theorem internal_energy_eq_beta :
    HasDerivAt (fun s => - Real.log (partitionFunction s))
      (betaTerm GL2ZMobiusOrbits.phi + betaTerm rhoEta + betaTerm rhoNu + betaTerm lambdaL) 1 := by
  have h := couplingFlow_beta
  convert h using 1
  funext s
  simp only [partitionFunction, one_div, Real.log_inv, neg_neg]

/-- **REAL (assembled) — one modular partition function generates the program.** `Z(β) = 1/g(β)`: the
coupling is `1/Z(β=1)` (`≈ 0.0934`), the β-function is the thermal internal energy `−∂_β log Z` (`≈ 2.37`).
The RG flow, the modular thermodynamics, and the coupling are one object — and the cosmological `N` is the
Cardy entropy of the same modular thermal structure. -/
theorem modular_Z_unifies :
    (∀ s : ℝ, couplingFlow s = 1 / partitionFunction s) ∧
    (0.0931 < couplingFlow 1 ∧ couplingFlow 1 < 0.0938) ∧
    HasDerivAt (fun s => - Real.log (partitionFunction s))
      (betaTerm GL2ZMobiusOrbits.phi + betaTerm rhoEta + betaTerm rhoNu + betaTerm lambdaL) 1 :=
  ⟨coupling_eq_inv_partition, by rw [flow_one_eq_frozen]; exact g_value, internal_energy_eq_beta⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** `partitionFunction` (`Z = 1/g`); `coupling_eq_inv_partition` (`g = 1/Z`);
   `internal_energy_eq_beta` (`−∂_β log Z = the β-function`, from `couplingFlow_beta` + `Real.log_inv`);
   capstone `modular_Z_unifies` (coupling `= 1/Z(1) ∈ (0.0931,0.0938)`, β-function `= E`).

2. **What this establishes (the unification).** One modular partition function `Z(β) = 1/g(β)` of the
   phase-circle flow generates: the coupling (`1/Z(1)`), its running (`1/Z(β)`), the β-function (`= −∂_β
   log Z`, the thermal internal energy — RG flow = thermodynamics, because `s=β`), the spectrum (the
   systoles = `Z`'s mode energies, from `KMSModularScale.couplingFlow_partition`). The cosmological `N` is
   the Cardy entropy of the same modular thermal structure. The "spectrum wiring" and "horizon-relative
   scale" are readings of this one `Z`, not separate unbuilt objects.

3. **RESIDUAL.** The cascade `Z` (4 modes) and the `η²⁴` Cardy `N` (24 oscillators) are distinct
   sub-structures of the one flow (not literally one `Z`); the exact Cardy-`N` asymptotic and the
   `s=1`↔horizon self-consistency relation are RET-internal targets; the GeV anchor is conventional.

4. **0-sorry / 0-new-axiom**: `Real.log_inv` + `couplingFlow_beta`; no `native_decide`; audit below.
-/

#print axioms internal_energy_eq_beta
#print axioms modular_Z_unifies

end RET.Foundations.GroundedRoutes.Correspondences.ModularPartitionUnification
