/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.WS1.TrinaryArticulationCollapse: the three trinaries and the three
  levels — equal in number, `levelByStep` a bijection between them, and `hopfOf` sending `Discrete` to
  `Eta` and `Bridge` to `Nu`

**Depth count: code-depth** (`Eta` = 1, `Nu` = 2, `Sigma` = 3).

The two landings of `RoleTrinaryMatrix` are read on the trinaries: by the step landing
(`levelByStep`) the trinaries and the levels are in bijection (`trinary_hopf_bijective`); by the
position landing (`hopfOf`) `Discrete` collapses to `Eta` and `Bridge` to `Nu`
(`discrete_collapses_to_eta`, `bridge_collapses_to_nu`). At `Spectral` the step landing gives `Nu`
and the position landing no level (`RoleTrinaryMatrix.the_landings_on_the_trinaries`).
-/

import RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix
import RET.Foundations.GroundedRoutes.P4.TrinaryDepth
import RET.Architecture.Trinaries
import Mathlib.Data.Fintype.Card

namespace RET.Foundations.GroundedRoutes.WS1.TrinaryArticulationCollapse

open RET.Architecture.Trinaries (Trinary)
open RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix
  (HopfClass hopfOf hopfOf_values levelByStep levelByStep_bijective)

/-- **F — by the step landing the trinaries and the levels are in bijection.** -/
theorem trinary_hopf_bijective : Function.Bijective levelByStep := levelByStep_bijective

/-- **F — as many trinaries as levels.** -/
theorem trinary_hopf_card_match :
    Fintype.card Trinary = Fintype.card HopfClass := by
  rw [RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix.hopf_class_card]
  decide

/-- **F — by the position landing `Discrete` collapses to `Eta`.** -/
theorem discrete_collapses_to_eta : hopfOf .Discrete = some .Eta := hopfOf_values.1

/-- **F — by the position landing `Bridge` collapses to `Nu`.** -/
theorem bridge_collapses_to_nu : hopfOf .Bridge = some .Nu := hopfOf_values.2.1

/-- **F (capstone).** -/
theorem A044_three_way_collapse_capstone :
    Function.Bijective levelByStep
    ∧ Fintype.card Trinary = Fintype.card HopfClass
    ∧ hopfOf .Discrete = some .Eta
    ∧ hopfOf .Bridge = some .Nu :=
  ⟨trinary_hopf_bijective, trinary_hopf_card_match, discrete_collapses_to_eta,
   bridge_collapses_to_nu⟩

#print axioms A044_three_way_collapse_capstone

end RET.Foundations.GroundedRoutes.WS1.TrinaryArticulationCollapse
