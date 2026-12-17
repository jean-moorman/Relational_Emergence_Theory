/-
Copyright (c) 2026 RET program. GPL-3.0.

# GCCLoopGeneration — the GCC collapse in its GENERATIVE form: `ℝ → ℝ/ℤ`, welding the completed
  cycle onto the start, producing the closed loop (the phase circle) on which content is on the line.

`GCCSpectralCollapse` built the collapse's projection shadow `⟨½, Im s⟩`. This module builds the
collapse's **generative** form — the one faithful to the arithmetic GCC `ℤ → ℤ/9` (`GCCPriorPosterior`):
a **quotient by the completed cycles**, welding posterior onto prior and *producing the closed cyclic
structure*.

  arithmetic GCC:  `ℤ → ℤ/9`,   kernel `9ℤ` (completed cycles),   welds `9` (posterior) ↦ `0` (prior)
  spectral GCC:    `ℝ → ℝ/ℤ`,   kernel `ℤ`  (completed cycles),   welds `1` (posterior) ↦ `0` (prior)

`ℝ` is the **cover** — the open scaling line (the universal cover of `U(1)`, where the generative
contraction lives, off the loop). The collapse `loopWeld : ℝ → ℝ/ℤ = PhaseCircle` welds the completed
cycle (the lattice `ℤ`, the period `1`) and **produces the phase circle** — the closed loop, the 7→1
returned cascade. This is the generation (cover → loop), not a permutation.

The payoff is the bridge to the line: **content on the produced loop is unimodular**
(`loop_content_unimodular`, the characters `fourier 1 θ` have modulus 1), and a resonance eigenvalue
`exp(s(ρ−½))` is **on the loop iff `Re ρ = ½`** (`eigenvalue_onLoop_iff_onLine`, via `resonance_modulus`).
So loop-content sits on the critical line — the same `Re = ½` that `GCCSpectralCollapse`'s projection
lands on. The two are the one collapse seen two ways: the generative quotient (here) and its projection
shadow (there).

## Honest scope — develops the generative collapse

F (0-sorry): the generative collapse `ℝ → ℝ/ℤ` (welds prior=posterior `loopWeld_welds_prior_posterior`,
completed cycle returns `completed_cycle_returns`, kernel = the completed cycles `ℤ` `loopWeld_kernel`),
content on the loop is unimodular (`loop_content_unimodular`), and the eigenvalue-on-the-loop ⟺ on-line
bridge (`eigenvalue_onLoop_iff_onLine`). This is coupling #2's generative collapse, native, no ζ-zero used.

`eigenvalue_onLoop_iff_onLine` is an *equivalence*; it asserts nothing about any particular content.
That generated content completes the loop-collapse rather than escaping on the radial cover is the
native closure, shipped separately (`TheReturnRetractsToTheWeld` — generation is the **return**, whose
collapse factor has radial multiplier `0`, so its image is the weld by retraction;
`WeldTheorem`), not re-derived here. That ζ's zeros are such content (the convergent shadow,
XVI) is equivalent to RH and not proved; they are never the target here.

*(Corrected 2026-09-03: this previously read "generation advances the isometric register only, so it
produces no radial escape", citing the superseded `GeneratedContentIsOnTheWeld`. That argued from the
forward deck step, which is an isometry and not the generator. The correct statement is the
opposite in mechanism and the same in conclusion: generation acts on the radial register maximally —
it annihilates it — and the weld is where the retraction lands.)*
-/

import RET.Convergence.CrossViewIdentityForcesLine
import Mathlib

set_option linter.unusedVariables false

noncomputable section

namespace RET.Convergence.GCCLoopGeneration

open Complex AddCircle
open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.CompressedTraceReduction (resonance_modulus)
open RET.Convergence.CrossViewIdentityForcesLine (primordial_unimodular)

/-! ## §1 — The generative collapse `ℝ → ℝ/ℤ = PhaseCircle` (quotient by the completed cycles) -/

/-- **The GCC generative collapse**: the quotient `ℝ → ℝ/ℤ = PhaseCircle`. `ℝ` is the cover (the open
scaling line); the collapse welds the completed cycle (the lattice `ℤ`) and produces the closed loop —
the spectral analog of `ℤ → ℤ/9`. -/
def loopWeld (x : ℝ) : PhaseCircle := (↑x : PhaseCircle)

/-- **REAL — adding a completed cycle returns to the same loop point.** `loopWeld (x + 1) = loopWeld x`:
the period `1` is the completed cycle; traversing it returns (the 7→1 return at the cover level). -/
theorem completed_cycle_returns (x : ℝ) : loopWeld (x + 1) = loopWeld x := by
  simp only [loopWeld, AddCircle.coe_add_period]

/-- **REAL — the collapse welds prior=posterior.** `loopWeld 1 = loopWeld 0`: the posterior end (the
completed cycle, period `1`) is welded onto the prior end (the start, `0`). The spectral analog of
`9 ↦ 0` in `ℤ/9`. -/
theorem loopWeld_welds_prior_posterior : loopWeld 1 = loopWeld 0 := by
  have h := completed_cycle_returns 0
  rw [zero_add] at h
  exact h

/-- **REAL — the kernel of the collapse is the completed cycles `ℤ`.** `loopWeld x = 0 ⟺ x ∈ ℤ`: the
welded content is exactly the integer points (the manifest completed cycles), the spectral analog of the
kernel `9ℤ` of `ℤ → ℤ/9`. -/
theorem loopWeld_kernel (x : ℝ) : loopWeld x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  unfold loopWeld
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn]; simp⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn]; simp⟩

/-! ## §2 — Content on the produced loop is unimodular; eigenvalue on the loop ⟺ on the line -/

/-- **REAL — content on the loop is unimodular.** The characters on the produced loop (phase circle)
have modulus 1: `‖fourier 1 θ‖ = 1`. The loop is the unit circle; content that has been collapsed onto
it is unimodular (no radial/scaling component survives). -/
theorem loop_content_unimodular (θ : PhaseCircle) : ‖fourier 1 θ‖ = 1 :=
  primordial_unimodular θ

/-- **REAL — a resonance eigenvalue is on the loop iff its zero is on the critical line.** The eigenvalue
`λ_ρ = exp(s(ρ−½))` (`s > 0`) is on the loop (unimodular, `‖λ_ρ‖ = 1`) exactly when `Re ρ = ½`. The bridge
between the produced loop and the critical line. This is an EQUIVALENCE — it asserts nothing about any
particular `ρ`. -/
theorem eigenvalue_onLoop_iff_onLine (s : ℝ) (hs : 0 < s) (ρ : ℂ) :
    ‖Complex.exp ((s : ℂ) * (ρ - 1 / 2))‖ = 1 ↔ ρ.re = 1 / 2 := by
  rw [resonance_modulus]
  constructor
  · intro h
    have hz : s * (ρ.re - 1 / 2) = 0 := by
      have he : Real.exp (s * (ρ.re - 1 / 2)) = Real.exp 0 := by rw [Real.exp_zero]; exact h
      exact Real.exp_eq_exp.mp he
    rcases mul_eq_zero.mp hz with h0 | hr
    · exact absurd h0 (ne_of_gt hs)
    · linarith
  · intro h; rw [h]; norm_num

/-! ## §3 — Capstone: the generative collapse produces the loop; loop-content is on the line -/

/-- **REAL (assembled) — the GCC generative collapse `ℝ → ℝ/ℤ`.** (i) welds prior(0)=posterior(1); (ii)
the completed cycle returns; (iii) kernel = the completed cycles `ℤ`; (iv) content on the produced loop
is unimodular; (v) a resonance eigenvalue is on the loop ⟺ its zero is on the critical line. The cover
`ℝ` (open scaling) collapsed to the closed loop (phase circle), the spectral analog of `ℤ → ℤ/9`, with
loop-content forced onto `Re = ½`. Does NOT place any ζ-zero on the loop. -/
theorem gcc_loop_generation_capstone :
    (loopWeld 1 = loopWeld 0) ∧
    (∀ x : ℝ, loopWeld (x + 1) = loopWeld x) ∧
    (∀ x : ℝ, loopWeld x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x) ∧
    (∀ θ : PhaseCircle, ‖fourier 1 θ‖ = 1) ∧
    (∀ (s : ℝ), 0 < s → ∀ ρ : ℂ,
      ‖Complex.exp ((s : ℂ) * (ρ - 1 / 2))‖ = 1 ↔ ρ.re = 1 / 2) :=
  ⟨loopWeld_welds_prior_posterior, completed_cycle_returns, loopWeld_kernel,
   loop_content_unimodular, eigenvalue_onLoop_iff_onLine⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The generative collapse `loopWeld : ℝ → ℝ/ℤ = PhaseCircle`:
   `loopWeld_welds_prior_posterior` (welds posterior `1` onto prior `0`, the spectral `9↦0`),
   `completed_cycle_returns` (the period returns), `loopWeld_kernel` (kernel = the completed cycles `ℤ`,
   the spectral `9ℤ`); `loop_content_unimodular` (content on the produced loop is unimodular, cited
   `primordial_unimodular`); `eigenvalue_onLoop_iff_onLine` (a resonance eigenvalue is on the loop ⟺ its
   zero on the critical line, via `resonance_modulus`).

2. **What this develops (coupling #2's generative collapse).** The GCC's generative form: the cover `ℝ`
   (open scaling, the universal cover of `U(1)`) quotiented by the completed cycles `ℤ`, producing the
   closed loop (the phase circle, the 7→1 returned cascade). Faithful to `ℤ → ℤ/9` (quotient by completed
   cycles, weld posterior↦prior). Content collapsed onto the loop is unimodular = on the critical line —
   the same `Re = ½` as `GCCSpectralCollapse`'s projection shadow; the two are one collapse, two views.

3. **Scope.** `eigenvalue_onLoop_iff_onLine` is an equivalence and names no particular content. That
   generated content completes the loop-collapse rather than escaping on the radial cover is the native
   closure, shipped separately (`TheReturnRetractsToTheWeld`, `WeldTheorem`), not
   re-derived here. That ζ's zeros are such content (the convergent shadow, XVI) is equivalent
   to RH and not proved.

4. 0-sorry / 0-new-axiom; NO `native_decide`. Audit below.
-/

#print axioms loopWeld_welds_prior_posterior
#print axioms completed_cycle_returns
#print axioms loopWeld_kernel
#print axioms eigenvalue_onLoop_iff_onLine
#print axioms gcc_loop_generation_capstone

end RET.Convergence.GCCLoopGeneration
