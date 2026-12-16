/- QUARANTINED 2026-12-13, moved out of the build from lean/RET/Foundations/GroundedRoutes/F1/PiOneStable.lean; never delete.
Bookkeeping: header-only after its stable-stem table was removed; its users re-point to Convergence/StemsAreTheReturnDegree.
Justification: drafts/2026-12-12_cleanup-orchestrator/STEP3_REVIEW.md. -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.F1.PiOneStable — no declarations

This module carried a three-case lookup `StableStem : ℤ → Type` (`ℤ` at `0`, `ZMod 2` at `1`, `Unit`
elsewhere) and theorems that were `rfl` against it. They are removed (Phase B, 2026-12-13). The return
loop's degree spectrum and its parity spectrum, with their equivalences to `ℤ` and `ZMod 2`, are in
`RET.Convergence.StemsAreTheReturnDegree`.
-/
