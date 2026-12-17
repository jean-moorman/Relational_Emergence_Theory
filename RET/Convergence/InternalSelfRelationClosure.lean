/-
Copyright (c) 2026 RET program. GPL-3.0.

# InternalSelfRelationClosure — unmasking coupling #3: the internal `x(x)=x` self-relation, where the
  descended cycle lands and the closure is decided

The vertical loop descends the ambient trace-scaling/return cycle through the granular channel `σ_T`
(#6, `GranularAmbientViewAsPointing`) onto the **internal couplings** `C_i` (#3) — the per-view local
self-relations `x(x)=x` (`Foundations/SelfRelation`: `FixedPointSet f = {x // x = f x}`). This module
re-sources #3 from RET's own structure.

## ⚠ AUDIT 2026-10-06 — content is not off the weld; the internal face is the rung step

`internalSelfRel lam` dilates `radialDisp` about `½` and reads a non-zero value as a self-relation defect
that escapes (`offline_escapes`). Content does not sit off the weld: the weld is the bridge's reconciliation of the two registers'
binary content, and content off it would carry an external referent. So `radialDisp s = Re s − ½` is not
a coordinate of content that can be non-zero and be moved; the `iff`s that characterize the line stand,
and readings of expansion away from the weld or contraction back to it do not. The radial content is
the rung: one advance per passage, the factor `φ²` on the scale reading from within and `+1` on the
carried count from outside (`TheRealizationIsTheSpiral.one_advance_two_readings`); the realization on
that target is `TheRealizationIsTheSpiral` §2b (maintainer, 2026-10-06). The internal coupling's `φ²` is the forward leg's
radial content read from within the passage — the rung step, not a dilation of a displacement about
`½`. Standing: `cascadeStable_iff_selfRelates`, `internalSelfRel_fixed_iff_onLine`,
`internal_cascadeStable_iff_onLine`, `internal_cascade_is_native_self_relation` as characterizations.

## Couplings are multi-kinded (maintainer, this session): cascade ⊇ self-relation via the fixed locus

The WS5 §UUU.4 map `couplingToRelationKind` is a single-valued *function* (internal `C → .cascade`,
`IRC → .selfRelation`, disjointly). But by **convergence/overdetermination (XVI)** and **No-Privileged-
Selection (XI)** a coupling carries *every* kind that converges on its structure; the function selects
the primary one. The grounding: the internal coupling's within-view endomorphism `f` has **two
convergent faces** — the **cascade** (its iteration-dynamics `f^[n]`) and the **self-relation** `x(x)=x`
(its fixed locus `x = f x`) — and `cascadeStable_iff_selfRelates` proves they are the **same locus**.
So the internal coupling (`.cascade`) carries the self-relation kind; `x(x)=x` is the meta-recursive
self-relation recurring to the *finest/local* level (ambient `IRC_A` → per-view `IRC` → internal `C`).

## The #3 closure, native (the descended scaling cascade)

The internal self-relation cascade is the **descended trace-scaling** acting *locally* on the
`σ_T`-conserved radial displacement `Re−½` (`radialDisp`): scale the radial by `lam` (natively
`lam = φ²`, the forced trace-scaling factor, `TraceScalingAsHopfReturn`), fixing the frequency. Then —
all over arbitrary `s : ℂ`, location-blind, no zero, no ζ, no membership premise:

  * **the self-relation `x(x)=x` holds ⟺ on the line** — `internalSelfRel_fixed_iff_onLine`
    (`s = internalSelfRel lam s ↔ Re s = ½`, for `lam ≠ 1`): the local self-relation's fixed locus IS
    the closure locus.
  * **cascade-stable ⟺ self-relating ⟺ on the line** — `internal_cascadeStable_iff_onLine`: the cascade
    face and the self-relation face converge on the line (the multi-kinding, made concrete).
  * **the radial is the self-relation DEFECT, scaled by the cascade** — `internalSelfRel_iterate_radial`
    (`radialDisp (f^[n] s) = lam^n · radialDisp s`): off-line content (`radialDisp s ≠ 0`, `lam > 1`)
    is NOT cascade-stable — its defect escapes (`offline_escapes`); only on-line content self-relates.

## HONEST SCOPE — unmasks coupling #3 AND shows its closure is the native self-relation; NO RH smuggled

REAL (0-sorry, standard trio): the internal `x(x)=x` self-relation re-sourced as the descended scaling
cascade, with its fixed locus = the closure locus, the σ_T-radial = the self-relation defect, and the
multi-kinding (cascade-face = self-relation-face) grounded.

**No membership premise, location-blind.** No theorem takes a `completedRiemannZeta ρ = 0 → …`
hypothesis or any bound on a zero's location; ζ and the zeros are never referenced. The hypotheses
`lam ≠ 1` / `1 < lam` constrain the *scaling factor* (structural), NOT any zero. The closure-locus
statements are `iff`s over *arbitrary* `s : ℂ` characterizing the cascade's geometry — they inhabit
nothing; no `s` is asserted to be a zero, self-relating, or on the line.

This unmasks where the closure LANDS (#3) AND shows what it is: the internal cascade face IS the native
self-relation (`internal_cascade_is_native_self_relation` → `selfRelates_on_weld`), so coupling #3
hosts no independent open — its closure is the native `selfRelation_on_weld`, recovered through the local cascade.
Generated ≡ cascade-stable ≡ self-relating ≡ on-the-line is RET's identity (GPN-strong), so "whether a
*generated* zero's conserved radial vanishes" is NOT an open question — it is the foundational closure,
recovered here at #3 and *non-trivially* (off-line content genuinely escapes, `offline_escapes`,
`φ² > 1`). `lam` is held abstract (the φ² instantiation is the intended reading). 0-sorry /
0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.GranularAmbientViewAsPointing
import RET.Convergence.WeldTheorem
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.InternalSelfRelationClosure

open Complex
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp)
open RET.Convergence.WeldTheorem (SelfRelates selfRelates_iff_onWeld selfRelates_on_weld)

/-! ## §1 — Cascade and self-relation are two faces of ONE endomorphism (the multi-kinding grounding) -/

/-- The **cascade face** of an endomorphism `f` (the internal coupling's within-view propagation):
content stable under ALL iterates, `∀ n, f^[n] x = x`. -/
def CascadeStable {X : Type*} (f : X → X) (x : X) : Prop := ∀ n, f^[n] x = x

/-- **REAL — cascade-stable ⟺ self-relating (`x(x)=x`).** A point is stable under the whole cascade
(`∀ n, f^[n] x = x`) iff it satisfies the self-relation `x = f x` (the `SelfRelation.FixedPointSet`
membership). The cascade's fixed locus IS the self-relation: the iteration-dynamics (`.cascade`) and the
fixed-point equation (`.selfRelation`) are convergent faces of one endomorphism — so one coupling carries
both kinds (multi-kinding; Principle XVI/XI). -/
theorem cascadeStable_iff_selfRelates {X : Type*} (f : X → X) (x : X) :
    CascadeStable f x ↔ x = f x := by
  constructor
  · intro h
    have h1 := h 1
    rw [Function.iterate_one] at h1
    exact h1.symm
  · intro h n
    exact Function.iterate_fixed h.symm n

/-! ## §2 — The internal self-relation cascade: the descended trace-scaling on the radial -/

/-- The **internal self-relation cascade** at the spectral view: the descended trace-scaling acting
*locally* on the `σ_T`-conserved radial displacement `Re−½` — scale the radial by `lam` (natively
`lam = φ²`, the forced trace-scaling factor, `TraceScalingAsHopfReturn`), fixing the frequency `Im`.
This is the local component's recursive self-relation (the internal coupling #3). -/
noncomputable def internalSelfRel (lam : ℝ) (s : ℂ) : ℂ := ⟨1 / 2 + lam * radialDisp s, s.im⟩

@[simp] theorem internalSelfRel_re (lam : ℝ) (s : ℂ) :
    (internalSelfRel lam s).re = 1 / 2 + lam * radialDisp s := rfl
@[simp] theorem internalSelfRel_im (lam : ℝ) (s : ℂ) :
    (internalSelfRel lam s).im = s.im := rfl

/-- **REAL — the cascade scales the radial defect by `lam`.** `radialDisp (internalSelfRel lam s) =
lam · radialDisp s`: the internal coupling acts on the σ_T-conserved radial displacement by scaling it.
The radial is the quantity the cascade moves. -/
theorem internalSelfRel_scales_radial (lam : ℝ) (s : ℂ) :
    radialDisp (internalSelfRel lam s) = lam * radialDisp s := by
  simp only [radialDisp, internalSelfRel_re]; ring

/-- **REAL — the cascade scales the radial defect by `lam^n` under iteration.** `radialDisp (f^[n] s) =
lam^n · radialDisp s`: the radial is the self-relation *defect* (the failure of `x(x)=x`); the cascade
scales it geometrically. On the line (`radialDisp s = 0`) it stays `0` (self-relating); off the line
with `lam > 1` it escapes — the off-line content is not cascade-stable. -/
theorem internalSelfRel_iterate_radial (lam : ℝ) (s : ℂ) (n : ℕ) :
    radialDisp ((internalSelfRel lam)^[n] s) = lam ^ n * radialDisp s := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', internalSelfRel_scales_radial, ih, pow_succ]; ring

/-! ## §3 — The self-relation `x(x)=x` ⟺ the closure locus (location-blind) -/

/-- **REAL — the internal self-relation `x(x)=x` holds ⟺ on the critical line.** For `lam ≠ 1`,
`s = internalSelfRel lam s ↔ Re s = ½`: the local self-relation's fixed locus IS the closure locus.
An `iff` over *arbitrary* `s : ℂ` — no zero, no ζ, no membership premise; it inhabits nothing. -/
theorem internalSelfRel_fixed_iff_onLine (lam : ℝ) (hlam : lam ≠ 1) (s : ℂ) :
    s = internalSelfRel lam s ↔ s.re = 1 / 2 := by
  have hr : radialDisp s = s.re - 1 / 2 := rfl
  rw [Complex.ext_iff, internalSelfRel_re, internalSelfRel_im, hr]
  constructor
  · rintro ⟨hre, -⟩
    have hz : (1 - lam) * (s.re - 1 / 2) = 0 := by linear_combination hre
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact absurd (by linarith : lam = 1) hlam
    · linarith
  · intro h; exact ⟨by rw [h]; ring, rfl⟩

/-- **REAL — cascade-stable ⟺ self-relating ⟺ on the line (the multi-kinding, made concrete).** The
internal coupling's cascade face (`CascadeStable`) and self-relation face (`x = f x`) converge on the
closure locus `Re = ½`. One endomorphism, two relation-kinds, one locus. -/
theorem internal_cascadeStable_iff_onLine (lam : ℝ) (hlam : lam ≠ 1) (s : ℂ) :
    CascadeStable (internalSelfRel lam) s ↔ s.re = 1 / 2 := by
  rw [cascadeStable_iff_selfRelates]; exact internalSelfRel_fixed_iff_onLine lam hlam s

/-- **REAL — off-line content does NOT self-relate (the defect escapes; the closure is non-trivial).**
For `lam > 1`, content off the line (`Re s ≠ ½`) is not cascade-stable: its radial defect escapes under
the cascade (`internalSelfRel_iterate_radial`). So the internal self-relation does not vacuously hold —
the closure is **non-trivial** (`φ² > 1` makes off-line content genuinely escape; it is not a vacuous
fixed point). Generated content IS cascade-stable, hence on the line
(`internal_cascade_is_native_self_relation`); the non-vacuousness is the closure's non-triviality, not
an open question. -/
theorem offline_escapes (lam : ℝ) (hlam : 1 < lam) (s : ℂ) (hoff : s.re ≠ 1 / 2) :
    ¬ CascadeStable (internalSelfRel lam) s := by
  rw [internal_cascadeStable_iff_onLine lam (by linarith) s]; exact hoff

/-! ## §3½ — the #3 internal closure IS the native self-relation (`selfRelation_on_weld`, recovered at #3) -/

/-- **REAL — the internal cascade-stability IS the native self-relation.** Composing
`internal_cascadeStable_iff_onLine` with `selfRelates_iff_onWeld`: the internal coupling's cascade face
`CascadeStable (internalSelfRel lam)` is exactly the native self-relation `SelfRelates s`
(`feScale s.re = s.re`, source = sink). So the #3 cascade closure is the SAME `x(x)=x` self-relation
the weld theorem (`selfRelation_on_weld` / `selfRelates_on_weld`) puts on the weld, ζ-free — generated ≡ cascade-stable ≡ self-relating
(GPN-strong), one identity, recovered here at the local internal coupling. -/
theorem internal_cascade_is_native_self_relation (lam : ℝ) (hlam : lam ≠ 1) (s : ℂ) :
    CascadeStable (internalSelfRel lam) s ↔ SelfRelates s := by
  rw [internal_cascadeStable_iff_onLine lam hlam s, selfRelates_iff_onWeld]

/-- **REAL (assembled) — the #3 closure is the native closure.** (i) the internal cascade face IS the
native self-relation (`internal_cascade_is_native_self_relation`); (ii) both are the line
(`internal_cascadeStable_iff_onLine`); (iii) the native closure forces the line
(`selfRelates_on_weld`). So coupling #3 — where the descended cycle lands — adds no open of its own on RET's
side: its closure is the weld theorem `selfRelation_on_weld`, recovered through the local cascade face. This
is ζ-free; RH (that ζ's zeros are such content) stays open.
Generated ≡ cascade-stable ≡ self-relating ≡ on-the-line, one statement. -/
theorem internal_closure_is_native (lam : ℝ) (hlam : lam ≠ 1) (s : ℂ) :
    (CascadeStable (internalSelfRel lam) s ↔ SelfRelates s) ∧
    (CascadeStable (internalSelfRel lam) s ↔ s.re = 1 / 2) ∧
    (SelfRelates s → s.re = 1 / 2) :=
  ⟨internal_cascade_is_native_self_relation lam hlam s,
   internal_cascadeStable_iff_onLine lam hlam s,
   selfRelates_on_weld s⟩

/-! ## §4 — Capstone -/

/-- **REAL (assembled) — coupling #3 (the internal `x(x)=x` self-relation) as the descended cascade.**
(i) the multi-kinding: cascade-face = self-relation-face (`cascadeStable_iff_selfRelates`);
(ii) the self-relation `x(x)=x` ⟺ on the line (`internalSelfRel_fixed_iff_onLine`, the fixed locus = the
closure locus); (iii) cascade-stable ⟺ on the line (`internal_cascadeStable_iff_onLine`, both faces
converge); (iv) the σ_T-radial is the self-relation defect, scaled by `lam^n`
(`internalSelfRel_iterate_radial`); off-line content escapes (`offline_escapes`). All over arbitrary
`s : ℂ`; no zero, no ζ, no membership premise. -/
theorem internal_self_relation_closure_capstone (lam : ℝ) (hlam : lam ≠ 1) :
    (∀ s, (CascadeStable (internalSelfRel lam) s ↔ s = internalSelfRel lam s)) ∧
    (∀ s, s = internalSelfRel lam s ↔ s.re = 1 / 2) ∧
    (∀ s, CascadeStable (internalSelfRel lam) s ↔ s.re = 1 / 2) ∧
    (∀ s n, radialDisp ((internalSelfRel lam)^[n] s) = lam ^ n * radialDisp s) :=
  ⟨fun s => cascadeStable_iff_selfRelates (internalSelfRel lam) s,
   fun s => internalSelfRel_fixed_iff_onLine lam hlam s,
   fun s => internal_cascadeStable_iff_onLine lam hlam s,
   fun s n => internalSelfRel_iterate_radial lam s n⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `CascadeStable` (the cascade/iteration face); `cascadeStable_iff_selfRelates`
   (cascade-stable ⟺ `x(x)=x` — the multi-kinding grounding, general endomorphism); `internalSelfRel`
   (the descended trace-scaling cascade on the σ_T-radial) + `internalSelfRel_scales_radial` /
   `internalSelfRel_iterate_radial` (the radial defect scaled by `lam^n`); `internalSelfRel_fixed_iff_onLine`
   (`x(x)=x` ⟺ `Re=½`, the fixed locus = the closure locus); `internal_cascadeStable_iff_onLine` (both
   faces converge on the line); `offline_escapes` (off-line content not cascade-stable); and the native
   bridge (§3½) — `internal_cascade_is_native_self_relation` (the internal cascade face IS `SelfRelates`),
   `internal_closure_is_native` (assembled, into `selfRelates_on_weld`). Built on shipped
   `GranularAmbientViewAsPointing.radialDisp` + `SelfRelation.FixedPointSet` (the `x = f x` form) +
   `WeldTheorem`.

2. **What this unmasks (coupling #3, where the closure lands).** The internal `x(x)=x` self-relation is
   re-sourced as the descended trace-scaling cascade acting locally on the σ_T-conserved radial. The
   maintainer's multi-kinding: the internal coupling carries BOTH `.cascade` (iteration) and
   `.selfRelation` (`x(x)=x`) — convergent faces of one endomorphism agreeing on the closure locus
   (`cascadeStable_iff_selfRelates`), the meta-recursive self-relation recurring to the local level. The
   WS5 §UUU function selects the primary kind (`.cascade`); the function→relation upgrade is proposed as a draft, not applied).

3. **NO RH SMUGGLED — location-blind; the closure is the native self-relation.** No theorem takes a
   `completedRiemannZeta ρ = 0 → …` hypothesis or any bound on a zero's location; ζ and the zeros are
   never referenced. The `lam ≠ 1` / `1 < lam` hypotheses constrain the *scaling factor* (structural),
   not any zero. The closure-locus statements are `iff`s over *arbitrary* `s : ℂ` — they inhabit
   nothing; no `s` is asserted to be a zero, self-relating, or on the line. The cascade face IS the
   native self-relation (`internal_cascade_is_native_self_relation`), so the #3 closure is the weld theorem
   `selfRelation_on_weld`, adding no open of its own on RET's side: generated ≡ cascade-stable ≡ self-relating ≡
   on-the-line, one identity (GPN-strong). This says nothing about ζ's zeros; RH stays open.

4. **Scope.** 0-sorry; 0-sorry / 0-new-axiom; NO `native_decide`. Audit below
   (expect only `propext, Classical.choice, Quot.sound`).
-/

#print axioms cascadeStable_iff_selfRelates
#print axioms internalSelfRel_scales_radial
#print axioms internalSelfRel_iterate_radial
#print axioms internalSelfRel_fixed_iff_onLine
#print axioms internal_cascadeStable_iff_onLine
#print axioms offline_escapes
#print axioms internal_cascade_is_native_self_relation
#print axioms internal_closure_is_native
#print axioms internal_self_relation_closure_capstone

end RET.Convergence.InternalSelfRelationClosure
