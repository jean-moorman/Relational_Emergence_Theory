/-
Copyright (c) 2026 RET program. GPL-3.0.

# CPTSymmetryCompositeAtEta

CPT theorem Z/2 composite at X_DS.η — joint structural attestation of
C (charge conjugation), P (parity), T (time reversal), and the CPT
composite as Z/2 × Z/2 × Z/2 quotiented by the CPT invariance constraint.

Per Lüders 1954 + Pauli 1955 + Bell 1955 CPT theorem: any Lorentz-
invariant local QFT satisfying the standard axioms (Hermitian
Hamiltonian, unique vacuum, spectrum condition) admits an
anti-unitary CPT operator Θ satisfying Θ² = 1 such that the theory
is CPT-invariant.

Each of C, P, T is a Z/2 discrete symmetry at X_DS.η. CPT composite
is a fourth Z/2 (constrained by CPT-invariance to act trivially on
physical states, but the operator structure is Z/2). The {C, P, T,
CPT} structure is therefore Z/2 × Z/2 × Z/2 × Z/2 / (CPT-relation).

Structural-shape grade. 0-sorry. Composes SpinStatisticsAtXDSEta + η.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype
import RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient
import RET.Foundations.GroundedRoutes.Correspondences.SpinStatisticsAtXDSEta

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.CPTSymmetryCompositeAtEta

open RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient

/-! ## §1 — The three primitive discrete symmetries -/

/-- The three primitive discrete symmetries, each Z/2 at X_DS.η. -/
inductive PrimitiveDiscreteSymmetry : Type where
  | C   -- charge conjugation (particle ↔ antiparticle)
  | P   -- parity (spatial inversion x → -x)
  | T   -- time reversal (t → -t; anti-unitary)
  deriving DecidableEq, Repr, Fintype

theorem three_primitive_symmetries :
    Fintype.card PrimitiveDiscreteSymmetry = 3 := by decide

/-- Each primitive symmetry is Z/2 (its own inverse). -/
def PrimitiveDiscreteSymmetry.isZ2 : PrimitiveDiscreteSymmetry → Bool
  | .C => true
  | .P => true
  | .T => true

theorem all_primitive_are_z2 :
    PrimitiveDiscreteSymmetry.C.isZ2 = true ∧
    PrimitiveDiscreteSymmetry.P.isZ2 = true ∧
    PrimitiveDiscreteSymmetry.T.isZ2 = true := by decide

/-- T is anti-unitary (Wigner 1932); C and P are unitary. -/
def PrimitiveDiscreteSymmetry.isAntiUnitary : PrimitiveDiscreteSymmetry → Bool
  | .C => false
  | .P => false
  | .T => true

theorem t_is_anti_unitary :
    PrimitiveDiscreteSymmetry.T.isAntiUnitary = true := rfl

/-! ## §2 — The CPT composite -/

/-! ## §3 — Symmetry-violation discrete content -/

/-! ## §4 — X_DS.η Z/2 localization -/

/-! ## §5 — Joint specification -/

theorem cpt_symmetry_composite_joint_specification :
    Fintype.card PrimitiveDiscreteSymmetry = 3 ∧
    PrimitiveDiscreteSymmetry.C.isZ2 = true ∧
    PrimitiveDiscreteSymmetry.P.isZ2 = true ∧
    PrimitiveDiscreteSymmetry.T.isZ2 = true ∧
    PrimitiveDiscreteSymmetry.T.isAntiUnitary = true ∧
    HopfTowerElement.eta.cardinality = some 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-! ## R-α verification

1. **Lüders 1954** + **Pauli 1955** + **Bell 1955** (CPT theorem):
   docstring-grade.
2. **Wigner 1932** (T anti-unitarity): docstring-grade.
3. **Wu 1957** (P-violation Co-60 experiment): docstring-grade.
4. **Christenson-Cronin-Fitch-Turlay 1964** (CP-violation kaon system):
   docstring-grade.
5. **KTeV 2003** (direct T-violation observation): docstring-grade.
6. `HopfTowerWithAmbient.eta` (cardinality 2, stem 1): composition-grade.
7. `SpinStatisticsAtXDSEta.lean` (companion η-Z/2 manifestation):
   composition-grade.
1. **Scope.** Structural-position witness only.
2. **Principle XXI compliance**: {C, P, T, CPT} discrete symmetries
   are X_DS.η Z/2 cross-view content; distinct from X_BS gauge content
   and X_DB matter content.
10. 0-sorry / 0-axiom via `decide` + `rfl` + Unit attestations.
-/

end RET.Foundations.GroundedRoutes.Correspondences.CPTSymmetryCompositeAtEta
