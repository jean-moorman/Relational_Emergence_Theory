/-
Copyright (c) 2026 RET program. GPL-3.0.

# CrossViewMirror — the cross-view coupling carries `modeReconciliation`

The cross-view relates the *discrete* self-dual locus (the **unit circle**, `‖·‖ = 1`, where the
discrete primordial is intrinsically unimodular, `CrossViewIdentityForcesLine.primordial_unimodular`)
to the *spectral* self-dual locus (the **critical line**, `Re = ½`). `resonance_modulus`
(`‖exp(s(z−½))‖ = exp(s·(Re z−½))`) shows the two are the same locus:

  * **`crossview_unimodular_iff_onLine`** — `‖exp(s(z−½))‖ = 1 ↔ Re z = ½`, for `s > 0`, over
    arbitrary `z`;
  * **`crossview_forward_meets_mirror`** — `‖exp(s(z−½))‖ = 1 ↔ reconcile zUnifier z = z`: the
    cross-view's self-dual face meets the shared reconciliation of `MirrorFaceReconciliation`.

With the other couplings' faces (`IRCForwardMeetsMirror`; `reconcile_FE_eq_gccCollapse` for GCC;
`MirrorFaceReconciliation.forward_meets_mirror`; `GranularAndIntegrationMirror` for granular and
integration; the phase coupling is the reconciliation itself), `modeReconciliation` is carried by all
seven as their shared return face. That generated content reaches this locus is the native closure
(`TheReturnRetractsToTheWeld`, `RETRiemannClosureNative`).

No statement takes a `completedRiemannZeta` hypothesis; `0 < s` is the scale. 0-sorry / 0-new-axiom;
no `native_decide`.
-/

import RET.Convergence.CompressedTraceReduction
import RET.Convergence.MirrorFaceReconciliation
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CrossViewMirror

open Complex
open RET.Convergence.CompressedTraceReduction (resonance_modulus)
open RET.Convergence.MirrorFaceReconciliation (reconcile mirror_closedLocus_onLine)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)

/-! ## §1 — The cross-view self-dual locus (unimodular) IS the critical line -/

/-- **F — the discrete self-dual locus (unimodular) is the critical line.** `‖exp(s(z−½))‖ = 1 ↔
Re z = ½` (for `s > 0`): the spectral eigenvalue is unimodular (on the discrete primordial's self-dual
locus, the unit circle — `primordial_unimodular`) exactly when its content is on the critical line.
Via `resonance_modulus` (`‖exp(s(z−½))‖ = exp(s·(Re z−½))`). Location-blind, over arbitrary `z`. -/
theorem crossview_unimodular_iff_onLine (s : ℝ) (hs : 0 < s) (z : ℂ) :
    ‖Complex.exp ((s : ℂ) * (z - 1 / 2))‖ = 1 ↔ z.re = 1 / 2 := by
  rw [resonance_modulus]
  constructor
  · intro h
    have he : Real.exp (s * (z.re - 1 / 2)) = Real.exp 0 := by rw [Real.exp_zero]; exact h
    have hz := Real.exp_eq_exp.mp he
    rcases mul_eq_zero.mp hz with h0 | hre
    · exact absurd h0 (ne_of_gt hs)
    · linarith
  · intro h; rw [h]; simp

/-! ## §2 — the cross-view self-dual face meets the mirror -/

/-- **F — the cross-view coupling carries `modeReconciliation`.** `‖exp(s(z−½))‖ = 1 ↔ reconcile
zUnifier z = z`: the cross-view's self-dual face (the spectral eigenvalue unimodular = on the discrete
self-dual locus = the two views agreeing) ⟺ the `modeReconciliation` reconciliation. Both ⟺ `Re z = ½`. -/
theorem crossview_forward_meets_mirror (s : ℝ) (hs : 0 < s) (z : ℂ) :
    ‖Complex.exp ((s : ℂ) * (z - 1 / 2))‖ = 1 ↔ reconcile zUnifier z = z :=
  (crossview_unimodular_iff_onLine s hs z).trans (mirror_closedLocus_onLine z).symm

/-! ## §3 — Capstone -/

/-- **F (assembled) — the cross-view coupling realizes `modeReconciliation`.** The cross-view
self-dual locus (unimodular spectral eigenvalue) is the critical line, which is the mirror's closed
locus. -/
theorem crossview_realizes_modeReconciliation (s : ℝ) (hs : 0 < s) :
    (∀ z, ‖Complex.exp ((s : ℂ) * (z - 1 / 2))‖ = 1 ↔ z.re = 1 / 2) ∧
    (∀ z, ‖Complex.exp ((s : ℂ) * (z - 1 / 2))‖ = 1 ↔ reconcile zUnifier z = z) :=
  ⟨fun z => crossview_unimodular_iff_onLine s hs z,
   fun z => crossview_forward_meets_mirror s hs z⟩

#print axioms crossview_unimodular_iff_onLine
#print axioms crossview_forward_meets_mirror
#print axioms crossview_realizes_modeReconciliation

end RET.Convergence.CrossViewMirror
