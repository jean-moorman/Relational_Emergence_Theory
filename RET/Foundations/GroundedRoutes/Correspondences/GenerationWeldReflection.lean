/-
Copyright (c) 2026 RET program. GPL-3.0.

# GenerationWeldReflection — ONE weld (the GCC weld), TWO antipodal presentations on the cover: the
  ambient presentation (`s=0`, self-dual value `1`) and the generation presentation (`s=½`, self-dual
  value the systole `φ²`)

Native projection-architecture content. The scale axis (`scaleAddress s = φ^{2s}`,
`UniversalScaleAddressOneParameter`) is the **universal cover** of the GCC-closed scale: the GCC welds the
endpoints (`GCCSpectralCollapse.gccCollapse_welds_prior_posterior`, `C(0)=C(1)`) and the return closes the
open line into the compact circle (`ClosedScaleGroundIsometry`). On the systole-normalized closed scale
`ℝ/ℤ` the reflections `s ↦ −s` and `s ↦ 1−s` are the **same map** (`1 ≡ 0`), with fixed set `{0, ½}` —
**one reflection, one weld, two antipodal fixed points**, as any reflection of a circle must have.

The closed-scale fixed set is shipped downstream of this module — cited, not imported:
`Convergence.PhaseCircleDoubleCoverSqrt.two_torsion` proves that on `ℝ/ℤ` the points with `z + z = 0`, the
fixed points of `s ↦ −s`, are exactly `0` and `½`.

What this module proves are the cover-level (open-axis) faces of that one weld:

  · **the AMBIENT presentation at `s = 0`:** `scaleAddress 0 = 1` — pre-generative Nothing; the
    reflection `scaleAddress(s)·scaleAddress(−s) = 1` has self-dual value `1`.
  · **the GENERATION presentation at `s = ½`:** `scaleAddress ½ = φ`; the reflection
    `scaleAddress(½+u)·scaleAddress(½−u) = scaleAddress 1 = φ²` has self-dual value the **systole `φ²`** (one
    full closure = the generative quantum).

One RH source=sink reflection, two centerings on the cover: the bare-ambient axis (matter/cosmology,
`MacroMicroProjectionOffset.crossOffsetCosmo`) reflects about `s=0` (value `1`, Nothing); generative content —
generation being a *within-rung* event — reflects about the half-systole seam `s=½` (value `φ²`, the systole).
The offset between the two presentations is exactly one half-systole (factor `φ`) — antipodality on the closed
circle — and the geometric-mean self-dual structure of the ambient reflection
(`MacroMicroProjectionOffset.geometric_mean_is_self_dual`) recurs at the generation presentation
(`scaleAddress ½ = √(φ²) = φ`, `generation_weld_geometric_mean`).

The self-dual values `1` vs `φ²` (`generation_selfdual_ne_ambient`) distinguish the **presentations on the
cover, not the weld on the circle**: the closure preserves the spectral coordinate while trace-scaling the
radial by `φ²` per winding (`YangMillsGapAsSpacing.closure_scales_radial` / `closure_preserves_spectral`), so
`scaleAddress` is not circle-periodic and the antipodal presentation one half-systole up carries the winding
factor `φ²`. On the closed scale the two fixed points are rotation-symmetric — neither privileged (Principle
XI); the weld is the one GCC prior=posterior identification, caught at its two antipodal presentations.

The half-systole traverse between the two presentations has a geometric realization, likewise downstream:
`Convergence.JitterbugHalfSystolePassage` derives the vector-equilibrium ↔ golden flex as exactly this
passage. Twelve concyclic points as three perpendicular rectangles of aspect ratio `t`: the equilibrium
condition (radial extent = connective extent) forces `t = 1` (`equilibrium_iff`) and the all-edges-equal
condition forces `t² = t + 1`, hence `t = φ` (`allEdgesEqual_iff_golden`, `allEdgesEqual_iff_phi` — the
golden equation arising AS the regularity condition, φ an output). Those are the two presentation values
here, and `passage_is_half_systole` gives their separation as `systole/2`, with `midpoint_is_neither`
showing the quarter-systole mediator `√φ = scaleAddress ¼` satisfies neither condition — no configuration at
the middle of the passage, matching `MutualForcingNoSelfMediation.quarter_off_presentation_lattice`.

**No observable claim.** This is scale-axis / projection structure only. (These theorems are the native residue
of a retracted intermittency draft — the "intermittency" *observable* framing was baseline-relative, so dropped;
the reflection/weld structure below is pure RET projection architecture, independent of it.)

F (0-sorry): all theorems below. Axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`.
-/
import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter

theorem phi_pos : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi

theorem scaleAddress_zero' : scaleAddress 0 = 1 := by
  unfold scaleAddress; rw [mul_zero, Real.exp_zero]

/-- `scaleAddress ½ = φ` — the within-rung (half-systole) generation factor. -/
theorem scaleAddress_half : scaleAddress (1 / 2) = phi := by
  unfold scaleAddress systole
  rw [show 2 * Real.log phi * (1 / 2) = Real.log phi by ring, Real.exp_log phi_pos]

/-- `scaleAddress 1 = φ²` — the full systole (the generative quantum). -/
theorem scaleAddress_one : scaleAddress 1 = phi ^ 2 := by
  unfold scaleAddress systole
  rw [mul_one, show (2 : ℝ) * Real.log phi = Real.log (phi ^ 2) by
    rw [Real.log_pow]; push_cast; ring]
  exact Real.exp_log (pow_pos phi_pos 2)

/-- **F — the AMBIENT presentation of the GCC weld:** reflection about `s = 0`, self-dual value `1`
(pre-generative Nothing). -/
theorem ambient_reflection (s : ℝ) : scaleAddress s * scaleAddress (-s) = 1 := by
  rw [← group_law, add_neg_cancel, scaleAddress_zero']

/-- **F — the GENERATION presentation of the GCC weld:** reflection about `s = ½`, self-dual value the
systole `φ²` — the same weld one half-systole up the cover (the antipodal fixed point on the closed scale). -/
theorem generation_reflection (u : ℝ) :
    scaleAddress (1 / 2 + u) * scaleAddress (1 / 2 - u) = phi ^ 2 := by
  rw [← group_law, show (1 / 2 + u) + (1 / 2 - u) = (1 : ℝ) by ring, scaleAddress_one]

/-- **F — the generation presentation `s = ½` is the geometric-mean self-dual point:** `scaleAddress ½ =
√(φ²) = φ` — the same geometric-mean self-dual structure as the ambient presentation, one half-systole up. -/
theorem generation_weld_geometric_mean : scaleAddress (1 / 2) = Real.sqrt (phi ^ 2) := by
  rw [scaleAddress_half, Real.sqrt_sq phi_pos.le]

/-- **F — the lift distinguisher: the two presentations differ on the cover** — the generation
presentation's self-dual value is `φ² ≠ 1` (where the ambient presentation's is `1`). This distinguishes
the antipodal presentations on the cover (the winding factor of the radial trace-scaling), NOT two welds:
on the closed scale the weld is one. -/
theorem generation_selfdual_ne_ambient : (phi ^ 2 : ℝ) ≠ 1 := by
  have := one_lt_phi; nlinarith

/-- **F (capstone) — one weld, two antipodal presentations on the cover, offset by the half-systole.** The
ambient presentation (about `s=0`, value `1`) and the generation presentation (about `s=½`, value the systole
`φ²`) of the one GCC weld, the generation presentation the geometric-mean self-dual point `√(φ²)=φ`, the
presentations distinguished on the cover by the winding factor `φ²≠1`. -/
theorem one_weld_two_presentations :
    (∀ s, scaleAddress s * scaleAddress (-s) = 1) ∧
    (∀ u, scaleAddress (1 / 2 + u) * scaleAddress (1 / 2 - u) = phi ^ 2) ∧
    scaleAddress (1 / 2) = Real.sqrt (phi ^ 2) ∧
    (phi ^ 2 : ℝ) ≠ 1 :=
  ⟨ambient_reflection, generation_reflection, generation_weld_geometric_mean,
   generation_selfdual_ne_ambient⟩

#print axioms ambient_reflection
#print axioms generation_reflection
#print axioms one_weld_two_presentations

end RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
