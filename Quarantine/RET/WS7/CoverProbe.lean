/-
WS7 S33 probe: superseded by `RET/WS7/LCoverHarvest.lean`.

This file recorded the iteration history of trying candidate Mathlib4
names for the quotient-by-discrete-normal-subgroup covering-map lemma.
None resolved:
  * Subgroup.isQuotientCoveringMap                    — unknown
  * isQuotientCoveringMap_of_isDiscrete_ker_monoidHom — unknown
  * IsCoveringMap.quotientGroup_mk                    — unknown constant
  * QuotientGroup.isCoveringMap_mk                    — unknown
  * QuotientGroup.isCoveringMap                       — unknown
  * isCoveringMap_quotientGroup_mk                    — unknown

The directive's cited anchor names do not exist in the current Mathlib4
snapshot. The general theorem
  "topological group quotient by discrete normal subgroup is a covering map"
is the precise residual recorded as HSF-S33.1 in `LCoverHarvest.lean`.
-/

import Mathlib.Topology.Covering.Basic

-- Smoke-check that the only Mathlib API actually used in LCoverHarvest is
-- `IsCoveringMap.of_discreteTopology`. The shipped module depends on nothing
-- else from the topological-group / quotient-group side at S33.
#check @IsCoveringMap.of_discreteTopology
