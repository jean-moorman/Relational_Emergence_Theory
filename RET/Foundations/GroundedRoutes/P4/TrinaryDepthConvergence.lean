/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.P4.TrinaryDepthConvergence: `depthHopfMap ∘ depthOf` agrees with
  `RoleTrinaryMatrix.hopfOf` at `Discrete` and `Bridge`; at `Spectral` it gives `Sigma` and `hopfOf`
  gives no level

**Depth count: code-depth** (`Eta` = 1, `Nu` = 2, `Sigma` = 3).

`TrinaryDepth` declares `depthOf : Trinary → CategoricalDepth` and `depthHopfMap : CategoricalDepth →
HopfClass` as tables. `RoleTrinaryMatrix.hopfOf` is the level landing on a trinary's vertex by its
closing address (`TheLevelsLandOnTheViews.positionView`). This module compares them
(`depth_meets_hopf`, `depth_at_spectral`).
-/

import RET.Foundations.GroundedRoutes.P4.TrinaryDepth
import RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix

namespace RET.Foundations.GroundedRoutes.P4.TrinaryDepthConvergence

open RET.Architecture.Trinaries (Trinary)
open RET.Foundations.GroundedRoutes.P4.TrinaryDepth
  (CategoricalDepth depthOf depthHopfMap depthOf_bijective depthHopfMap_bijective)
open RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix (HopfClass hopfOf hopfOf_values)

/-- **F — at `Discrete` and `Bridge`, `hopfOf` is the depth table's level.** -/
theorem depth_meets_hopf (t : Trinary) (ht : t ≠ .Spectral) :
    hopfOf t = some (depthHopfMap (depthOf t)) := by
  cases t
  · exact hopfOf_values.1
  · exact hopfOf_values.2.1
  · exact absurd rfl ht

/-- **F — at `Spectral` the depth table gives `Sigma` and `hopfOf` gives no level.** -/
theorem depth_at_spectral :
    depthHopfMap (depthOf .Spectral) = .Sigma ∧ hopfOf .Spectral = none :=
  ⟨rfl, hopfOf_values.2.2⟩

/-- **Trinary ≃ CategoricalDepth via depthOf** (`TrinaryDepth`). -/
theorem trinary_equiv_depth : Function.Bijective depthOf := depthOf_bijective

/-- **CategoricalDepth ≃ HopfClass via depthHopfMap** (`TrinaryDepth`). -/
theorem depth_equiv_hopf : Function.Bijective depthHopfMap := depthHopfMap_bijective

/-- **F (capstone).** The depth table and `hopfOf` agree at `Discrete` and `Bridge`; at `Spectral`
the table gives `Sigma` and `hopfOf` no level; both tables are bijections. -/
theorem L49_convergence :
    (∀ t : Trinary, t ≠ .Spectral → hopfOf t = some (depthHopfMap (depthOf t))) ∧
    (depthHopfMap (depthOf .Spectral) = .Sigma ∧ hopfOf .Spectral = none) ∧
    Function.Bijective depthOf ∧ Function.Bijective depthHopfMap :=
  ⟨depth_meets_hopf, depth_at_spectral, depthOf_bijective, depthHopfMap_bijective⟩

#print axioms depth_meets_hopf
#print axioms depth_at_spectral
#print axioms L49_convergence

end RET.Foundations.GroundedRoutes.P4.TrinaryDepthConvergence
