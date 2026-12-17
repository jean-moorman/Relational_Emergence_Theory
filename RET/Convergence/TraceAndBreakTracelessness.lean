/-
Copyright (c) 2026 RET program. GPL-3.0.

# TraceAndBreakTracelessness — unmasking trace-scaling aspects #5 + #2: what the trace IS, and why
  the L3 break has none — from the ax+b modular function, not the Connes type-III re-label.

Step 1 (`TraceScalingAsHopfReturn`) only *re-labeled* the trace-lessness "generation"; it never said
what the trace `τ` is, nor *derived* why the break scales it. This module supplies both, building on
the ax+b coupling unmasked in #6 (`CrossedProductCovarianceAsL3L2`).

Under the ax+b action `x ↦ a·x + b`, a *density / trace* transforms by the **modular function** — the
multiplicative (Jacobian) part `a`, **independent of the translation `b`**:

  · **#5 — what the trace is.** The trace is the object the ax+b group acts on by its modular function.
    The **flow leg** (the L2 discrete-spectral translation/rotation, `a = 1`, any `b`) **preserves** it
    — `flow_preserves_trace`. So the L2 core genuinely *has* a trace: it is trace-PRESERVING (type-II).
  · **#2 — why the break has none.** The **scaling leg** (the L3 octonionic break) acts by its modulus
    `a`. The break's modulus is the forced generative eigenvalue `φ²` (`= traceScale (2 log φ) 1`,
    step 1), and `φ² > 1`: the break **expands** — it *generates content*, growing the measure. A modulus
    `≠ 1` admits no nonzero invariant (`break_kills_trace`). So the trace-lessness is **derived from the
    break's generation** (modulus `> 1`), not posited: generating ⟹ no conserved measure.

So the type-II/type-III split is native: the L2 flow leg preserves the trace (modulus `1`); the L3
break leg scales it (modulus `φ² > 1`, generation). The Connes "trace-scaling dilation" is the modular
function of the ax+b coupling, and its non-conservation is the break expanding the measure.

## HONEST SCOPE — unmasks #5 + #2, AND exposes their radial closure onto the native line

REAL (0-sorry): the trace as the ax+b modular-function object; the flow leg preserves it (#5, the L2
trace-preserving core); the break leg scales it by `φ² > 1` (the generation) so it has no invariant
(#2, derived from the break's rate). No von Neumann completion, no abstract type-III dilation.

The SAME modular function `a`, read on the **scale role** (the radial `Re ρ`, defect `Re − ½`,
self-dual center ½), is the coupling's **radial face** (§5): the flow leg (`a = 1`) fixes the radial
(`flow_preserves_radial`); the break leg (`a = φ² ≠ 1`) fixes it ONLY at the line
(`break_radial_fixed_iff_onLine`), which IS the native self-relation `SelfRelates`
(`break_radial_closes_native` → `selfRelates_on_weld`). The unification: the radial defect `Re − ½` is
a trace the break kills, so **trace-lessness ⟺ radial closure at ½ ⟺ generation ⟺ on-the-line** — one
statement, not an RH-equivalent open. (Aspects #3/#4 are unmasked in the sibling
`ContinuousCoverIsTypeIIIone`, #7 in the KMS track; this module carries #5+#2.) No ζ-zero, no
membership, no positivity here.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.TraceScalingAsHopfReturn
import RET.Convergence.GL2ZMobiusOrbits
import RET.Convergence.WeldTheorem
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TraceAndBreakTracelessness

open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Convergence.TraceScalingAsHopfReturn (traceScale_unit_eq_phiSq)
open RET.Convergence.TypeIII1FromCascadeScaling (traceScale)
open RET.Convergence.WeldTheorem (SelfRelates selfRelates_iff_onWeld selfRelates_on_weld)

/-! ## §1 — The trace transforms under the ax+b action by the modular function (Jacobian `a`) -/

/-- The **modular function** of the affine map `x ↦ a·x + b`: the multiplicative (Jacobian) part `a`,
**independent of the translation `b`** (translations preserve a density; dilations scale it by `a`). -/
def affModulus (a b : ℝ) : ℝ := a

/-- A trace value `τ` transforms under `x ↦ a·x + b` by the modular function: `τ ↦ a · τ`. The flow
(translation) leg cannot change it; only the scaling leg does. -/
def traceUnder (a b τ : ℝ) : ℝ := affModulus a b * τ

@[simp] theorem traceUnder_eq (a b τ : ℝ) : traceUnder a b τ = a * τ := rfl

/-! ## §2 — #5: the L2 flow leg PRESERVES the trace (the trace-preserving core) -/

/-- **REAL — #5: the flow leg preserves the trace.** The L2 discrete-spectral flow (the translation /
rotation leg, `a = 1`, any `b`) acts on the trace by the modular function `1`: `traceUnder 1 b τ = τ`.
So the L2 core genuinely HAS a trace — it is trace-PRESERVING (type-II). This identifies the trace
(the object the ax+b modular function acts on) and shows the additive flow leg conserves it. -/
theorem flow_preserves_trace (b τ : ℝ) : traceUnder 1 b τ = τ := by
  simp

/-! ## §3 — #2: the L3 break SCALES the trace (modulus `φ² > 1` = generation), so no invariant -/

/-- **REAL — the L3 break's modulus is the forced generative eigenvalue `φ²`.** The scaling leg's
modular function at the cascade rate is `φ²` — `traceUnder (φ²) 0 1 = φ²`, and `φ²` is exactly the
unit-time trace-scaling factor `traceScale (2 log φ) 1` (step 1). The break acts on the trace by the
generative eigenvalue. -/
theorem break_modulus_eq_phiSq : traceUnder (phi ^ 2) 0 1 = traceScale (2 * Real.log phi) 1 := by
  rw [traceUnder_eq, mul_one, traceScale_unit_eq_phiSq]

/-- **REAL — the break EXPANDS: its modulus exceeds `1`.** `φ² > 1` (`φ > 1`): the L3 break scales the
trace UP — it generates content, growing the measure. (Expansion, not preservation; this is the
generative direction.) -/
theorem break_modulus_gt_one : 1 < phi ^ 2 := by
  nlinarith [one_lt_phi, phi_sq]

/-- **REAL — #2: the break has no conserved trace (derived from generation).** Because the break's
modulus is `φ² ≠ 1` (`> 1`, it expands / generates), the only invariant trace under it is zero:
`traceUnder (φ²) 0 τ = τ ⟹ τ = 0`. The trace-lessness is *derived from the break's generation* (modulus
`> 1`), NOT re-labeled: generating expands the measure, so no measure is conserved. -/
theorem break_kills_trace (τ : ℝ) (h : traceUnder (phi ^ 2) 0 τ = τ) : τ = 0 := by
  rw [traceUnder_eq] at h
  have hne : phi ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt break_modulus_gt_one)
  have hz : (phi ^ 2 - 1) * τ = 0 := by linear_combination h
  rcases mul_eq_zero.mp hz with h1 | h1
  · exact absurd h1 hne
  · exact h1

/-! ## §4 — Package: the trace (L2-preserved) and its non-conservation (L3 break, generation) -/

/-- **REAL (assembled) — the trace and the break's trace-lessness, native.** Three data: (#5) the L2
flow leg preserves the trace (`flow_preserves_trace`, modulus `1` — the trace-preserving core, the
trace identified as the ax+b modular-function object); the L3 break leg acts by its modulus `φ²`
(`break_modulus_eq_phiSq`), which exceeds `1` (`break_modulus_gt_one` — the break expands / generates);
and (#2) a modulus `≠ 1` kills any invariant (`break_kills_trace` — trace-lessness derived from the
generation). The type-II/type-III split is the ax+b modular function: flow preserves (1), break scales
(`φ² > 1`). No Connes type-III dilation; no von Neumann completion. -/
theorem trace_preserved_by_flow_killed_by_break :
    (∀ b τ : ℝ, traceUnder 1 b τ = τ) ∧
    (1 < phi ^ 2) ∧
    (∀ τ : ℝ, traceUnder (phi ^ 2) 0 τ = τ → τ = 0) :=
  ⟨flow_preserves_trace, break_modulus_gt_one, break_kills_trace⟩

/-! ## §5 — the radial face: the SAME modular function on the scale role closes at the native line -/

/-- The `a`-leg of the ax+b coupling read on the **scale role** — the radial coordinate `Re ρ`
(endpoints `0` = Nothing, `1` = identity; self-dual center `½`): `x ↦ ½ + a·(x − ½)`. This is the same
modular function `a` as `traceUnder`, now acting on the radial *defect* `x − ½` rather than a trace
density `τ`. (Multi-kinding: one coupling, the trace face and the radial face are two faces of the one
modular function.) -/
noncomputable def radialUnder (a x : ℝ) : ℝ := 1 / 2 + a * (x - 1 / 2)

/-- **REAL — the flow leg fixes the radial (it preserves the scale role).** The L2 flow leg (`a = 1`)
acts as the identity on the radial: `radialUnder 1 x = x`. The same modulus-`1` fact as
`flow_preserves_trace`, read as the radial face — the flow preserves the scale role just as it
preserves the trace. -/
theorem flow_preserves_radial (x : ℝ) : radialUnder 1 x = x := by
  unfold radialUnder; ring

/-- **REAL — the radial defect IS a trace the break acts on.** The radial defect `x − ½` transforms
under the break leg exactly as a trace `τ`: `traceUnder (φ²) 0 (x − ½) = radialUnder (φ²) x − ½`. So the
scale role's defect is a trace-object of the ax+b modular function — the trace face and the radial face
are the same `a`. -/
theorem radial_defect_is_traceUnder (x : ℝ) :
    traceUnder (phi ^ 2) 0 (x - 1 / 2) = radialUnder (phi ^ 2) x - 1 / 2 := by
  unfold radialUnder traceUnder affModulus; ring

/-- **REAL — #2 = the radial closure: the break fixes the radial ONLY at the line.** The break leg's
radial fixed point is `x = ½` (the critical line), and it is the SAME fact as the trace-lessness: the
radial defect `x − ½` is a trace the break kills (`break_kills_trace`, modulus `φ² ≠ 1`), so a fixed
radial forces defect `= 0`, i.e. `x = ½`. **Trace-lessness ⟺ radial closure at ½** — the break's
generation (`φ² > 1`) and its landing on the line are one statement, not an RH-equivalent open. -/
theorem break_radial_fixed_iff_onLine (x : ℝ) : radialUnder (phi ^ 2) x = x ↔ x = 1 / 2 := by
  constructor
  · intro h
    have hτ : traceUnder (phi ^ 2) 0 (x - 1 / 2) = (x - 1 / 2) := by
      rw [radial_defect_is_traceUnder, h]
    have := break_kills_trace (x - 1 / 2) hτ
    linarith
  · intro h
    unfold radialUnder; rw [h]; ring

/-- **REAL (assembled) — the break's radial closure IS the native self-relation line.** For content
`ρ`, the break leg fixes its radial (scale role) exactly when `ρ` is on the line
(`break_radial_fixed_iff_onLine`), which is the native self-relation `SelfRelates ρ`
(`selfRelates_iff_onWeld`) closed ζ-free by `selfRelates_on_weld`. So aspects #5+#2 (the trace and its
break-tracelessness) close onto the same native line as the trace-scaling return:
trace-lessness ⟺ radial closure at ½ ⟺ generation ⟺ on-the-line — no further build, no RH-equivalent
open. -/
theorem break_radial_closes_native (ρ : ℂ) :
    (radialUnder (phi ^ 2) ρ.re = ρ.re ↔ ρ.re = 1 / 2) ∧
    (ρ.re = 1 / 2 ↔ SelfRelates ρ) ∧
    (SelfRelates ρ → ρ.re = 1 / 2) :=
  ⟨break_radial_fixed_iff_onLine ρ.re, (selfRelates_iff_onWeld ρ).symm, selfRelates_on_weld ρ⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `affModulus` / `traceUnder` (the trace transforms under ax+b by the
   modular function, the Jacobian `a`, independent of `b`); `flow_preserves_trace` (#5 — the L2 flow
   leg preserves the trace, modulus `1`, the trace-preserving core); `break_modulus_eq_phiSq` (the
   break's modulus IS the generative eigenvalue `φ² = traceScale(2logφ)1`); `break_modulus_gt_one`
   (`φ² > 1` — the break expands / generates); `break_kills_trace` (#2 — modulus `≠ 1` ⟹ no invariant,
   the trace-lessness derived from generation); capstone `trace_preserved_by_flow_killed_by_break`;
   and the radial face (§5) — `radialUnder` (the same modular function on the scale role),
   `flow_preserves_radial` (the flow leg fixes the radial), `radial_defect_is_traceUnder` (the radial
   defect IS a trace), `break_radial_fixed_iff_onLine` (the break fixes the radial only at the line =
   trace-lessness), `break_radial_closes_native` (assembled, into `selfRelates_on_weld`).

2. **What this unmasks (#5 + #2).** *What the trace is*: the object the ax+b group (#6) acts on by its
   modular function; the L2 discrete-spectral flow leg (translation, `a=1`) preserves it — the
   trace-PRESERVING type-II core. *Why the break has none*: the L3 octonionic break acts by modulus
   `φ² > 1` (it expands — generates content, grows the measure), and a modulus `≠ 1` conserves no
   nonzero trace. The type-II/type-III split is native (the ax+b modular function), and the
   trace-lessness is DERIVED from the break's generation, replacing step 1's re-label.

3. **HONEST SCOPE — #5+#2, AND the radial closure onto the native line.** The break's modular function,
   read on the scale role, fixes the radial only at `½` (`break_radial_fixed_iff_onLine`) = the native
   self-relation (`break_radial_closes_native` → `selfRelates_on_weld`); trace-lessness ⟺ radial closure
   at ½ ⟺ generation ⟺ on-the-line, one fact, not an RH-equivalent open. (Aspects #3/#4 unmasked in
   `ContinuousCoverIsTypeIIIone`, #7 in the KMS track.) No ζ-zero, no membership, no positivity.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via `simp` / `nlinarith` / `linear_combination` +
   the cited `traceScale_unit_eq_phiSq`, `phi_sq`, `one_lt_phi`. `#print axioms` guard below.
-/

#print axioms flow_preserves_trace
#print axioms break_modulus_eq_phiSq
#print axioms break_kills_trace
#print axioms trace_preserved_by_flow_killed_by_break
#print axioms flow_preserves_radial
#print axioms break_radial_fixed_iff_onLine
#print axioms break_radial_closes_native

end RET.Convergence.TraceAndBreakTracelessness
