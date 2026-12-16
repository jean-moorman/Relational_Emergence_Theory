/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheForwardContentIsOnePassageOfEachViewsFour — the drives' content is each view's passage count, its
  drives times its return faces, times the forward content

`drivesK` (unit windings along every passage through every view,
`TheAmbientsContentIsItsDrivesComposedWithTheirReturns`) is `(drives T).card · (returns T).card` times
`forwardK` (unit windings on the three views, each view's closure once,
`TheAmbientsContentIsItsViewsClosuresSelfComposed`), for every view `T`
(`drivesK_eq_passages_mul_forwardK`); so `forwardK` is `drivesK` over one view's passages
(`forwardK_eq_drivesK_div_passages`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheAmbientsContentIsItsDrivesComposedWithTheirReturns

namespace RET.Convergence.TheForwardContentIsOnePassageOfEachViewsFour

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.TheAmbientsContentIsItsDrivesComposedWithTheirReturns
  (drives returns passages drives_card returns_eq_drives passages_card drivesK drivesK_eq)
open RET.Convergence.TheAmbientsContentIsItsViewsClosuresSelfComposed (forwardK forwardK_eq)

/-- **F — the drives' content is each view's drives times its return faces, times the forward
content.** -/
theorem drivesK_eq_passages_mul_forwardK (T : Vertex) (hT : T ≠ Vertex.A) :
    drivesK = (((drives T).card * (returns T).card : ℕ) : ℝ) * forwardK := by
  rw [returns_eq_drives, drives_card T hT, drivesK_eq, forwardK_eq]
  push_cast
  ring

/-- **F — so the forward content is the drives' content over one view's passages.** -/
theorem forwardK_eq_drivesK_div_passages (T : Vertex) (hT : T ≠ Vertex.A) :
    forwardK = drivesK / ((passages T).card : ℝ) := by
  rw [passages_card T hT, drivesK_eq, forwardK_eq]
  push_cast
  ring

#print axioms drivesK_eq_passages_mul_forwardK
#print axioms forwardK_eq_drivesK_div_passages

end RET.Convergence.TheForwardContentIsOnePassageOfEachViewsFour
