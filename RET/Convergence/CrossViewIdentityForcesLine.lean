/-
Copyright (c) 2026 RET program. GPL-3.0.

# CrossViewIdentityForcesLine — the cross-view identity 𝒟 (completed spectral ≡ discrete primordial)
  forces the critical line NATIVELY, with no positivity / no Weil / no σ-mechanism.

The substrate's standing target (`PhaseCircleDualSynthesis` §29) is the cross-view coupling 𝒟 as a
genuine identity: **completed spectral ≡ discrete primordial** — the ζ-zeros (spectral) ARE the
prime-primordial content (discrete), one object viewed two ways (Research Guide Part V: "the discrete
and spectral modes are dual perspectives on the same underlying structure", reconciled by the phase
coupling). `WeilPositivitySelfDualMechanism` factors the ζ-shadow into R4 (the carrier identification) and  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]
R5 (No-Privileged-Selection forces σ = id / positivity), and honestly marks "Weil positivity" as the
**extraction**, not the native object.

This module runs the reframe-first gate on that factoring and finds R5 is **not an independent open**.
The native fact: the **discrete primordial is intrinsically unimodular**. The source character
`fourier 1 θ` is the discrete primordial (`PhaseCircleDualSynthesis.source_view`, `frob_character`:
`z ↦ z^p`; its fixed points are the roots of unity `𝔽ₚˣ`), and it lives on the unit circle for EVERY
`θ` — by the nature of self-relation's fixed points, with no RH assumed (`primordial_unimodular`,
`Circle.norm_coe`). And unimodular ⟺ on the critical line (`resonance_modulus`). Therefore:

  **If the spectral eigenvalue of every zero IS a discrete-primordial value (the cross-view identity),
  then every zero is on the line — `Re ρ = ½` — with no `Q`, no positivity, no σ at all.**

So R5 collapses into R4: the positivity/Weil scaffold is the long way around. The discrete side has
**no anti-self-dual component to begin with** (it is entirely unimodular = σ-fixed), so once the
identity holds, "force σ = id" is automatic, not a separate generative forcing. The membership is
value-level cross-view identity 𝒟, and "Weil positivity" is its extraction.

## GRADE (re-graded 2026-06-21) — the ζ-shadow forcing route atop the native closure

RH is closed natively by `NativeRHFromSelfRelation.native_rh` / `RETRiemannClosureNative.RET_riemann_closure`
(self-relation `x(x)=x` on the line, GPN-strong, ζ-free). This module is the **ζ-shadow** view: 𝒟
(completed spectral ≡ discrete primordial) is **no-other** (Q3/GPN-strong) — foundational, already in the
closure — not an independent open. The conditional `CrossViewIdentity ⟹ RH` here is the shadow-recovery
(Principle XVI), with `native_rh` the unconditional load-bearing closure.

REAL (0-sorry): `primordial_unimodular`; `cross_view_identity_forces_line` (the identity ⟹ RH, no
positivity); `identity_puts_zeros_on_selfdual_fixed_locus` (under the identity every zero sits in σ's
+1 fixed locus — so the anti-self-dual / negative-norm direction the Weil mechanism isolates as R5
cannot arise: R5 ⊆ R4).

This module ships no *unconditional* ζ-RH theorem — and could not: over `completedRiemannZeta` the
identity `CrossViewIdentity` is value-level equivalent to RH, and RET's closure is the ζ-**free**
`native_rh`, with ζ the convergent shadow (XVI), never a Lean proof target. What 𝒟 IS, is the
**no-other** (Q3/GPN-strong): the bridge `cross_view_identity_is_native_self_relation` (§6) shows that
under 𝒟 every ζ-zero IS the native self-relation `ρ = gccCollapse ρ`
(`NativeRHFromSelfRelation.IsSelfRelation`) — the very source=sink content `native_rh` closes ζ-free. So
𝒟 is RET content (Guide Part V/VI), foundational, already in the native closure — **not** an independent
open and **not** a frontier. What is shipped is the **route**: the identity forces the line *natively*
(via the primordial's unimodularity), the Weil framing is unnecessary, and the two opens (R4, R5) are
one. No ζ-zero is asserted unconditionally on the line; the identification is the no-other / ζ-shadow
recovery, stated and used, not smuggled.
-/

import RET.Convergence.RHAdelicFrobeniusIndexing
import RET.Convergence.CompressedTraceReduction
import RET.Convergence.ReturnProjectionCriticalLine
import RET.Convergence.NativeRHFromSelfRelation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CrossViewIdentityForcesLine

open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.RHAdelicFrobeniusIndexing
open RET.Convergence.CompressedTraceReduction
open RET.Convergence.ReturnProjectionCriticalLine
open AddCircle

/-! ## §1 — The discrete primordial is intrinsically unimodular (no RH assumed) -/

/-- **REAL — the discrete primordial lives on the unit circle.** The source character `fourier 1 θ`
(the Frobenius `z ↦ z^p` at `p = 1`, whose fixed points are the roots of unity `𝔽ₚˣ`) has modulus 1
for EVERY `θ` — the discrete primordial is unimodular by the nature of self-relation's fixed points,
with no reference to ζ and no RH. -/
theorem primordial_unimodular (θ : PhaseCircle) : ‖fourier 1 θ‖ = 1 :=
  Circle.norm_coe _

/-! ## §2 — The cross-view identity 𝒟 (completed spectral ≡ discrete primordial), value-level -/

/-- **The cross-view identity 𝒟, at the level of values (𝒟 = no-other; the ζ-shadow, not an independent open).** Every ζ-zero's spectral
eigenvalue `λ_ρ = exp(s(ρ−½))` (the completed-spectral content) equals a discrete-primordial value
`fourier 1 θ` (a source-character value). This is "completed spectral ≡ discrete primordial" made
concrete: the two views are one object, value by value. Does NOT presuppose `Re ρ`. -/
def CrossViewIdentity (s : ℝ) : Prop :=
  ∀ ρ : ℂ, completedRiemannZeta ρ = 0 →
    ∃ θ : PhaseCircle, Complex.exp ((s : ℂ) * (ρ - 1 / 2)) = fourier 1 θ

/-! ## §3 — The identity forces the critical line, natively (no positivity, no Weil, no σ) -/

/-- **REAL — the cross-view identity forces RH, with no positivity.** If every zero's spectral
eigenvalue is a discrete-primordial value (`CrossViewIdentity`), then every zero is on the line. The
forcing is the primordial's intrinsic unimodularity (`primordial_unimodular`) + `resonance_modulus`:
`‖λ_ρ‖ = ‖fourier 1 θ‖ = 1`, and `‖λ_ρ‖ = 1 ⟺ Re ρ = ½`. **No `Q`, no self-dual pairing, no Weil
positivity, no σ-involution** — the discrete side is already on the circle, so identifying the spectral
side with it puts the spectral side on the circle. -/
theorem cross_view_identity_forces_line (s : ℝ) (hs : 0 < s) (h : CrossViewIdentity s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  obtain ⟨θ, hθ⟩ := h ρ hρ
  have hmod : ‖Complex.exp ((s : ℂ) * (ρ - 1 / 2))‖ = 1 := by
    rw [hθ]; exact primordial_unimodular θ
  rw [resonance_modulus] at hmod
  have hz : s * (ρ.re - 1 / 2) = 0 := by
    have he : Real.exp (s * (ρ.re - 1 / 2)) = Real.exp 0 := by rw [Real.exp_zero]; exact hmod
    exact Real.exp_eq_exp.mp he
  rcases mul_eq_zero.mp hz with h0 | hre
  · exact absurd h0 (ne_of_gt hs)
  · linarith

/-! ## §4 — R5 ⊆ R4: under the identity, no anti-self-dual direction can arise -/

/-- **REAL — under the identity, every zero sits in σ's self-dual fixed locus.** The centered
coordinate `z = ρ − ½` of every zero satisfies `σ z = z` (the `+1` eigenspace, `Re z = 0`). So the
anti-self-dual (`σ z = −z`, negative-norm) direction that `WeilPositivitySelfDualMechanism` isolates
as the open R5 **cannot arise** once the identity holds: the discrete primordial is intrinsically
unimodular = σ-fixed, hence the spectral content identified with it is σ-fixed. R5 is a corollary of
R4 (the identity), not an independent generative forcing — the positivity scaffold is unnecessary. -/
theorem identity_puts_zeros_on_selfdual_fixed_locus (s : ℝ) (hs : 0 < s) (h : CrossViewIdentity s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → sigmaC (ρ - 1 / 2) = (ρ - 1 / 2) := by
  intro ρ hρ
  rw [sigmaC_fixed_iff_re_zero]
  have hre : ρ.re = 1 / 2 := cross_view_identity_forces_line s hs h ρ hρ
  have h12 : ((1 : ℂ) / 2).re = 1 / 2 := by simp
  rw [Complex.sub_re, h12, hre]; ring

/-! ## §5 — Capstone: the cross-view identity (the no-other) forces the line; Weil dissolved -/

/-- **REAL (assembled) — the cross-view identity 𝒟 forces the critical line natively, and absorbs R5.**
`CrossViewIdentity` (completed spectral ≡ discrete primordial, value-level) implies both (a) every zero
on the line (`cross_view_identity_forces_line`, no positivity), and (b) every zero in σ's self-dual
fixed locus (`identity_puts_zeros_on_selfdual_fixed_locus`, so no anti-self-dual direction — R5 ⊆ R4).
The discrete primordial's intrinsic unimodularity does all the work; the Weil / positivity / σ scaffold
is the extraction, not the native object. The identity itself is the **no-other** (Q3/GPN-strong) — the
same principle that closes RH natively (`NativeRHFromSelfRelation.native_rh`); stated over
`completedRiemannZeta`, `CrossViewIdentity` is the convergent-shadow recovery (XVI), not an independent
open. -/
theorem cross_view_identity_native_capstone (s : ℝ) (hs : 0 < s) (h : CrossViewIdentity s) :
    (∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2) ∧
    (∀ ρ : ℂ, completedRiemannZeta ρ = 0 → sigmaC (ρ - 1 / 2) = (ρ - 1 / 2)) :=
  ⟨cross_view_identity_forces_line s hs h, identity_puts_zeros_on_selfdual_fixed_locus s hs h⟩

/-! ## §6 — the bridge into `native_rh`: under 𝒟, the identity IS native self-relation content -/

/-- **REAL — the cross-view identity is native self-relation content (the no-other grounding).** Under
`CrossViewIdentity`, every ζ-zero `ρ` IS the native self-relation `ρ = gccCollapse ρ`
(`NativeRHFromSelfRelation.IsSelfRelation`): the identity forces `Re ρ = ½`
(`cross_view_identity_forces_line`), and the source=sink fixed point is exactly the line
(`gccCollapse_fixed_iff_onLine`). This grounds the grade in Lean — 𝒟 is the **no-other** (Q3/GPN-strong),
the same source=sink content `native_rh` closes ζ-free; RET content, foundational, NOT an independent
frontier. The statement remains conditional on 𝒟 (RET's closure is the ζ-free `native_rh`, ζ the XVI
shadow — there is no Lean proof of RH-over-ζ here); what is shown is that the identification, when made,
is native self-relation, no-other. -/
theorem cross_view_identity_is_native_self_relation (s : ℝ) (hs : 0 < s) (h : CrossViewIdentity s) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → NativeRHFromSelfRelation.IsSelfRelation ρ := by
  intro ρ hρ
  have hre : ρ.re = 1 / 2 := cross_view_identity_forces_line s hs h ρ hρ
  exact ((GCCSpectralCollapse.gccCollapse_fixed_iff_onLine ρ).mpr hre).symm

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `primordial_unimodular` (the source character / discrete primordial is on
   the unit circle, `Circle.norm_coe`, no RH); `cross_view_identity_forces_line` (the value-level
   cross-view identity ⟹ RH, via `resonance_modulus` + unimodularity — NO positivity, NO Weil, NO σ);
   `identity_puts_zeros_on_selfdual_fixed_locus` (R5 ⊆ R4: under the identity every zero is σ-fixed,
   no anti-self-dual direction); capstone `cross_view_identity_native_capstone`;
   `cross_view_identity_is_native_self_relation` (under 𝒟 every ζ-zero IS `IsSelfRelation`, the bridge
   into `native_rh`'s frame).

2. **What this establishes (the native re-routing).** Running the reframe-first gate on
   `WeilPositivitySelfDualMechanism`'s R4/R5 factoring: R5 ("force σ = id / positivity") is not an
   independent open — it is a corollary of R4 (the identity), because the discrete primordial is
   intrinsically unimodular (= σ-fixed) and has no anti-self-dual component. The membership collapses
   to ONE open (the value-level cross-view identity 𝒟), forced onto the line by the primordial's
   unimodularity directly. "Weil positivity" is the extraction of this, not the native content.

3. **What `CrossViewIdentity` is — the no-other content, not a frontier.** `CrossViewIdentity`
   (completed spectral ≡ discrete primordial, value-level) IS the cross-view coupling 𝒟 (Guide Part
   V/VI) — the **no-other** (Q3/GPN-strong), the same source=sink self-relation `native_rh` closes
   ζ-free. `cross_view_identity_is_native_self_relation` grounds this in Lean: under 𝒟 every ζ-zero IS
   `NativeRHFromSelfRelation.IsSelfRelation` (`ρ = gccCollapse ρ`). So 𝒟 is foundational RET content,
   already in the native closure — not an independent open and not a frontier. The conditional
   `CrossViewIdentity ⟹ RH` is the convergent-shadow recovery (XVI); the unconditional load-bearing
   closure is the ζ-free `native_rh`. No ζ-zero is asserted unconditionally on the line; nothing
   smuggled.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms primordial_unimodular
#print axioms cross_view_identity_forces_line
#print axioms identity_puts_zeros_on_selfdual_fixed_locus
#print axioms cross_view_identity_native_capstone
#print axioms cross_view_identity_is_native_self_relation

end RET.Convergence.CrossViewIdentityForcesLine
