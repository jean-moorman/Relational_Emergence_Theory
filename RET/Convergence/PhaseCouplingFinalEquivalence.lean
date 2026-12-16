/-
Copyright (c) 2026 RET program. GPL-3.0.

# PhaseCouplingFinalEquivalence — M3: the same phase coupling enforces the final equivalence (idempotence).

The synthesis mechanism, stated in its native RET form. The phase coupling that forces the discrete and
spectral views to be equivalent on the **first** pass (projecting content onto the self-dual locus = the
critical line) is the **same** map that enforces the **final** equivalence on the second pass — because the
phase coupling is **idempotent**: `returnP ∘ returnP = returnP`. Applying it a second time, now to the
*completed* (already-returned) content, gives the same projection it gave the first time. The logic is
identical; only the content differs — naive layers-1–4 inputs the first time, the fully completed closed
cascade the second.

## What is built (0-sorry)

* `phase_coupling_idempotent` — `returnP ∘ returnP = returnP`: the second pass IS the first.
* `phase_coupling_projects_to_line` — the phase coupling sends ALL content onto its self-dual locus
  `closedLocus returnP` (= the critical line): the first-pass equivalence mechanism.
* `second_pass_identity_on_completed` — on the completed content (the returned content `∈ range returnP`),
  the phase coupling is the **identity** (idempotence): the second pass fixes what the first returned.
* `completed_content_on_critical_line` — hence the completed content lies on the critical line `Re = 0`: the
  final equivalence, by the same phase coupling.
* `both_views_meet_on_critical_line` — both views, projected by the one phase coupling, land on the single
  self-dual locus where they are equated.

## Honest scope

This builds the synthesis MECHANISM — the idempotent phase coupling re-applied to the completed content,
landing it on the one critical-line locus where the views meet. What it does NOT yet build is the concrete
identification of the phase-circle source/sink content (`PhaseCircleDualSynthesis`: `frob` / `flowU2`) with
points of this parameter-plane locus — the circle↔parameter-plane wiring that would make
`both_views_meet_on_critical_line` a literal equation of the Frobenius (discrete) and flow (spectral) content.
That last wiring is the remaining piece of the full 1→7→1→5 embodiment.
-/

import RET.Convergence.ReturnClosureLaw
import RET.Convergence.ReturnProjectionCriticalLine
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.PhaseCouplingFinalEquivalence

open RET.Convergence.ReturnClosureLaw
open RET.Convergence.ReturnProjectionCriticalLine

/-! ## §1 — The phase coupling is idempotent: the second pass IS the first -/

/-- **REAL — the same phase coupling, both passes.** `returnP ∘ returnP = returnP`: applying the phase
coupling a second time (to the completed content) is the same as applying it once (to the naive content). The
mechanism is identical across passes; only the content changes. -/
theorem phase_coupling_idempotent : returnP ∘ₗ returnP = returnP :=
  returnP_idem

/-- **REAL — the first-pass equivalence mechanism.** The phase coupling sends ALL content onto its self-dual
locus `closedLocus returnP` (the critical line) — the locus where the discrete and spectral views are
equated. -/
theorem phase_coupling_projects_to_line (z : ℂ) : returnP z ∈ closedLocus returnP := by
  show returnP (returnP z) = returnP z
  simpa using LinearMap.congr_fun returnP_idem z

/-! ## §2 — The second pass on the completed content -/

/-- **REAL — on the completed content the phase coupling is the identity.** The completed content is the
returned content (`∈ range returnP`); the phase coupling fixes it (`returnP z = z`) by idempotence
(`mem_range_iff_fixed`). The second pass confirms what the first returned — same logic, completed content. -/
theorem second_pass_identity_on_completed (z : ℂ) (hz : z ∈ LinearMap.range returnP) :
    returnP z = z :=
  (mem_range_iff_fixed returnP_idem z).mp hz

/-- **REAL — the final equivalence: the completed content is on the critical line.** Being returned content,
fixed by the phase coupling, the completed content lies on `Re = 0` (the critical line) — the same self-dual
locus the first pass projects onto, now inhabited by the completed cascade. -/
theorem completed_content_on_critical_line (z : ℂ) (hz : z ∈ LinearMap.range returnP) :
    z.re = 0 := by
  have hfix : z ∈ closedLocus returnP := second_pass_identity_on_completed z hz
  rw [closedLocus_returnP_eq_critical_line] at hfix
  exact hfix

/-! ## §3 — Both views meet on the one self-dual locus -/

/-- **REAL — the phase coupling equates the views on one locus.** Both the source content `z_s` and the sink
content `z_k`, projected by the single phase coupling `returnP`, land on the same self-dual locus
`closedLocus returnP` (= the critical line). The one phase coupling is the common projection that equates the
discrete and spectral views — the synthesis at phase 5. -/
theorem both_views_meet_on_critical_line (zs zk : ℂ) :
    returnP zs ∈ closedLocus returnP ∧ returnP zk ∈ closedLocus returnP :=
  ⟨phase_coupling_projects_to_line zs, phase_coupling_projects_to_line zk⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `phase_coupling_idempotent` (`returnP∘returnP=returnP` — second pass IS first);
   `phase_coupling_projects_to_line` (projects all content onto the self-dual locus — first-pass mechanism);
   `second_pass_identity_on_completed` (completed/returned content is fixed — second pass = identity);
   `completed_content_on_critical_line` (completed content on `Re=0` — the final equivalence);
   `both_views_meet_on_critical_line` (both views land on the one self-dual locus).

2. **What this builds (M3 mechanism).** The phase coupling enforces the FINAL discrete↔spectral equivalence by
   the SAME mechanism as the first pass — idempotence: re-applied to the completed content it gives the same
   critical-line projection, and the completed (returned) content is fixed there. Same logic, completed
   content, exactly as specified.

3. **Honest scope.** This is the synthesis MECHANISM (idempotent phase coupling on completed content). The
   concrete identification of the phase-circle source/sink content (`frob`/`flowU2`,
   `PhaseCircleDualSynthesis`) with points of this locus — the circle↔parameter wiring making the view-meeting
   a literal Frobenius=flow equation — is the remaining piece of the full 1→7→1→5 embodiment.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms phase_coupling_idempotent
#print axioms completed_content_on_critical_line
#print axioms both_views_meet_on_critical_line

end RET.Convergence.PhaseCouplingFinalEquivalence
