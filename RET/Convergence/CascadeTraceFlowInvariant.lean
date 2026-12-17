/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Convergence.CascadeTraceFlowInvariant — the composition law's invariant:
  the cascade trace flows monotonically toward the parabolic/unification boundary `t = 2`.

Sub-part (b) of the bridge's **composition leg** (the inter-level transfer of the cascade).
`ForcedTransferTraceReduction` established: (i) the per-level half-trace reductions
`P_k(x) = x^{d/2}·Q_k(x+1/x)` with trace-poly degrees `1,2,3,5`; (ii) the negative result that
there is **no forced scalar transfer** `ρ_{k+1}=T(ρ_k)` (the doubling is lattice-level, not
scalar). What it left open (`ForcedTransferIsLatticeLevel`) is the full lattice-level recurrence
across the depth-3 break — a genuine open.

This module establishes the **invariant of that composition law**, rigorously: the trace
`t_k = ρ_k + 1/ρ_k` is in **strict monotone descent** down the division-algebra cascade
`ι/A1 → η/A2 → ν/D4 → σ/Lehmer`, staying above and flowing toward the parabolic floor `t = 2`:

    t₀ = 3  >  t_η  >  t_ν  >  t_L  >  2.

`t = 2` is `ρ = 1` (spectral radius one, zero entropy) — the **unification boundary** where the
mixing vanishes and the systole → 0. So the doubling is a *directed* composition: each level's
trace lies strictly below the previous and strictly above the floor. This is the "running rate"
(the flow of the trace toward `2`) made a theorem — the composition law's monotone invariant,
independent of the (open) closed-form recurrence.

## Native reading (candidate)

The descent toward `t = 2` (entropy → 0, systole → 0) is the cascade's **descent toward the
purely-spectral domain**: as the levels stack (the meta-recursion), the mixing weakens and the
discrete radii crowd toward the continuous boundary — the discrete face thinning into the
spectral face. The composition law's *direction* is this thinning; its closed form is the open.

## R-α verification: see §R-alpha subsection at module bottom

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.ForcedTransferTraceReduction
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CascadeTraceFlowInvariant

open RET.Convergence.ForcedTransferTraceReduction
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Convergence.OctonionSystoleCoxeterRoute
open RET.Convergence.SystoleCascadeRecursionProbe

/-- **REAL — the trace `x ↦ x + 1/x` is strictly increasing for `x > 1`.** Hence a larger
spectral radius (`> 1`) gives a larger trace: the forced monotonicity behind the descent. -/
theorem trace_lt {a b : ℝ} (hb : 1 < b) (hab : b < a) : b + 1 / b < a + 1 / a := by
  have hb0 : (0 : ℝ) < b := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have heq : a + 1 / a - (b + 1 / b) = (a - b) * (a * b - 1) / (a * b) := by
    field_simp; ring
  have hnum : 0 < (a - b) * (a * b - 1) :=
    mul_pos (by linarith)
      (by nlinarith [mul_pos (show (0 : ℝ) < a - 1 by linarith) (show (0 : ℝ) < b - 1 by linarith)])
  have hgt : 0 < a + 1 / a - (b + 1 / b) := by
    rw [heq]; exact div_pos hnum (mul_pos ha0 hb0)
  linarith

/-- **REAL (the composition law's invariant) — the cascade trace is in strict monotone descent
toward the parabolic floor `t = 2`.** For the four division-algebra cascade radii (roots in the
shipped tight brackets, `cat_tight`/`eta_tight`/`nu_tight`/`lehmer_tight`):

    2  <  t_L  <  t_ν  <  t_η  <  t₀   where  t_k = ρ_k + 1/ρ_k.

The doubling drives the trace strictly downward, level by level, never reaching the floor
`t = 2` (`ρ = 1`, zero entropy = unification). This is the "running rate" as a theorem. -/
theorem cascade_trace_descent :
    ∃ r0 re rn rl : ℝ,
      P0 r0 = 0 ∧ PA2 re = 0 ∧ PD4 rn = 0 ∧ lehmer rl = 0 ∧
      2 < rl + 1 / rl ∧
      rl + 1 / rl < rn + 1 / rn ∧
      rn + 1 / rn < re + 1 / re ∧
      re + 1 / re < r0 + 1 / r0 := by
  obtain ⟨r0, ⟨hr0l, hr0u⟩, h0⟩ := cat_tight
  obtain ⟨re, ⟨hrel, hreu⟩, he⟩ := eta_tight
  obtain ⟨rn, ⟨hrnl, hrnu⟩, hn⟩ := nu_tight
  obtain ⟨rl, ⟨hrll, hrlu⟩, hl⟩ := lehmer_tight
  have h1l : (1 : ℝ) < rl := lt_trans (by norm_num) hrll
  have h1n : (1 : ℝ) < rn := lt_trans (by norm_num) hrnl
  have h1e : (1 : ℝ) < re := lt_trans (by norm_num) hrel
  have hln : rl < rn := lt_trans hrlu (lt_trans (by norm_num : (59 : ℝ) / 50 < 43 / 25) hrnl)
  have hne : rn < re := lt_trans hrnu (lt_trans (by norm_num : (173 : ℝ) / 100 < 59 / 25) hrel)
  have her : re < r0 := lt_trans hreu (lt_trans (by norm_num : (237 : ℝ) / 100 < 13 / 5) hr0l)
  exact ⟨r0, re, rn, rl, h0, he, hn, hl,
    trace_gt_two rl h1l, trace_lt h1l hln, trace_lt h1n hne, trace_lt h1e her⟩

#print axioms cascade_trace_descent

/-!
## §R-alpha verification

**REAL (0-sorry, 0-new-axiom; expect only `propext, Classical.choice, Quot.sound`):**
`trace_lt` (the half-trace `x+1/x` is strictly increasing for `x>1`), `cascade_trace_descent`
(the four division-algebra cascade radii — roots in the shipped tight brackets — have traces in
strict monotone descent `2 < t_L < t_ν < t_η < t₀`, flowing toward but never reaching the
parabolic floor `t=2`). Built on the shipped `cat_tight`/`eta_tight`/`nu_tight`/`lehmer_tight` and
`trace_gt_two` from `ForcedTransferTraceReduction`.

**What this establishes (composition leg, sub-part (b)).** The inter-level transfer is the
Cayley–Dickson doubling acting at the lattice level; this module pins its **invariant** — the
trace's strict monotone descent toward the unification floor `t=2`. The doubling is therefore a
*directed* composition (the running rate), not an arbitrary one.

**Open (named, NOT here).** The full closed-form lattice-level recurrence — the cross-category
transfer of the trace-polynomial data `Q_k` (degrees `1,2,3,5`) across the depth-3 break, the
`T_{2,3,n}` ↔ division-algebra-slice relation — remains `ForcedTransferIsLatticeLevel`. This
module gives the invariant/direction, not the recurrence. And it is composition-leg work only:
the trace identity (sub-part (a)) and the bridge's higher-coherence leg (the FE-orbit forcing =
RH) are downstream and not touched here. Does NOT prove RH.
-/

end RET.Convergence.CascadeTraceFlowInvariant
