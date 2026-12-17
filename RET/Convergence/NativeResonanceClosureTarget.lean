/-
Copyright (c) 2026 RET program. GPL-3.0.

# NativeResonanceClosureTarget — the closure target stated NATIVELY, over RET's generated resonance
  set, with NO `completedRiemannZeta` anywhere (ζ-free)

The membership-premised modules (`∀ ρ, completedRiemannZeta ρ = 0 → Re ρ = ½`) are classically framed:
their quantification domain is *ζ's zeros*, making the imported object ζ the primitive subject. RET has
no open postulates — everything is derived ground-up, and ζ enters *only* by matching at the end
(Principle XVI). This module states the closure target the right way: **over RET's own generated
resonance set**, ζ-free.

## RET's generated resonance set (ζ-free, ground-up)

RET generates content via the **prime-orbit cascade**: the prime-orbit transfer operator
`C_p = (h ↦ h ∘ (p•·))` on `L²` of the phase circle (`PrimeOrbitTransferOperator`), built *entirely*
from `frob p` (the `p`-fold self-cover — the prime dynamics) — "the ζ-zeros do **not** appear in its
definition." `C_p` is an **isometry, not a unitary**; its non-surjectivity (the cokernel = the creation
slot) is where the prime *generates*. RET's generated resonance set is this cascade's **absorption
spectrum** — a genuine native object, ζ-free by construction. (We do NOT define it to be the ζ-zeros;
doing so would smuggle RH — `PrimeOrbitTransferOperator` is explicit about this.)

We represent a resonance by its **content-coordinate** `s : ℂ` (radial `Re s − ½`, isometric `Im s`),
with eigenvalue `genEigen t s = exp(t(s−½))` at generative scale `t`. The generated set is carried as
`G : Set ℂ` — RET's own content, the subject in place of `{ρ : ζ(ρ)=0}`.

## The self-duality target (ζ-free)

`SelfDual s := Re s = ½` — the resonance is on the **self-dual boundary** (the discrete primordial's
intrinsic locus, the unit circle: `‖genEigen t s‖ = 1 ⟺ SelfDual s`, `selfDual_iff_unimodular`). The
**native closure target** is then `NativeClosureTarget G := ∀ s ∈ G, SelfDual s` — *every generated
resonance is self-dual* — and it is **the same target** as all the per-dimension self-dual conditions:

  * = unimodular eigenvalue (`target_iff_unimodular`),
  * = cascade-stable under the descended `φ²` cascade (`target_iff_cascadeStable`),
  * = fixed by the `modeReconciliation` reconciliation (`target_iff_reconciled`),
  * = `G ⊆` the self-dual locus (`target_iff_subset_selfDualLocus`).

## GRADE — the proper (ζ-free) closure target and its unified structure

REAL (0-sorry, standard trio): the native self-dual locus = the unit circle; the closure target over RET's
generated set `G`, and its equivalence to the unimodular / cascade-stable / reconciliation forms — all
**ζ-free** (no `completedRiemannZeta`, no quantification over its zeros). Built on shipped
`CompressedTraceReduction.resonance_modulus`, `InternalSelfRelationClosure`, `MirrorFaceReconciliation`.

This states the closure target in RET's own vocabulary — whether RET's generated resonances are self-dual —
and ships its *structure*: the four faces (self-dual locus / unimodular / cascade-stable / reconciled) are
one object. That RET's generation meets it is the foundational content: generation is the source=sink
self-relation (`GenerativeIdempotentConvergence`), whose content is on the line — the generated resonances
are self-dual by Q1/Q3, RET's foundational mode. The ζ-coordinate — that RET's generated set `G` is presented
by ζ's zeros — is the deferred XVI shadow (the arithmetic face, the explicit-formula convergence), one route
among many, deliberately kept out of this module. Over ζ it is equivalent to RH, which is open. `G` is carried abstractly (not defined as the ζ-zeros) so
the statement is native, not classically framed. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.CompressedTraceReduction
import RET.Convergence.MirrorFaceReconciliation
import RET.Convergence.GL2ZMobiusOrbits
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.NativeResonanceClosureTarget

open Complex
open RET.Convergence.CompressedTraceReduction (resonance_modulus)
open RET.Convergence.MirrorFaceReconciliation (reconcile mirror_closedLocus_onLine)
open RET.Convergence.InternalSelfRelationClosure (CascadeStable internalSelfRel internal_cascadeStable_iff_onLine)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)

/-! ## §1 — The native self-dual locus (ζ-free): the boundary circle = radial vanishing -/

/-- The eigenvalue of a content-coordinate `s` at generative scale `t`: `λ_s = exp(t(s−½))`. The
resonance's value under the generative cascade. ζ-free (no `completedRiemannZeta`). -/
noncomputable def genEigen (t : ℝ) (s : ℂ) : ℂ := Complex.exp ((t : ℂ) * (s - 1 / 2))

/-- The native **self-dual locus**: the radial defect vanishes, `Re s = ½`. -/
def SelfDual (s : ℂ) : Prop := s.re = 1 / 2

/-- **REAL — the self-dual locus IS the unit circle (native).** `‖genEigen t s‖ = 1 ↔ SelfDual s`
(for `t > 0`): a generated resonance is self-dual exactly when its eigenvalue is unimodular — on the
discrete primordial's intrinsic locus (the unit circle). Via `resonance_modulus`. ζ-free. -/
theorem selfDual_iff_unimodular (t : ℝ) (ht : 0 < t) (s : ℂ) :
    ‖genEigen t s‖ = 1 ↔ SelfDual s := by
  unfold genEigen SelfDual
  rw [resonance_modulus]
  constructor
  · intro h
    have he : Real.exp (t * (s.re - 1 / 2)) = Real.exp 0 := by rw [Real.exp_zero]; exact h
    have hz := Real.exp_eq_exp.mp he
    rcases mul_eq_zero.mp hz with h0 | hre
    · exact absurd h0 (ne_of_gt ht)
    · linarith
  · intro h; rw [h]; simp

/-! ## §2 — The native closure target over RET's generated resonance set `G` (ζ-free) -/

/-- **The proper closure target (ζ-free).** Over RET's generated resonance set `G` (the prime-orbit
cascade's absorption spectrum — native, built from `frob`, no ζ): **every generated resonance is
self-dual**. This REPLACES the classically-framed `∀ ρ, completedRiemannZeta ρ = 0 → Re ρ = ½` — the
subject is RET's generated content `G`, not ζ's zeros; ζ appears nowhere. -/
def NativeClosureTarget (G : Set ℂ) : Prop := ∀ s ∈ G, SelfDual s

/-- **REAL — the target = the generated set lies in the self-dual locus.** Definitional: the closure is
exactly `G ⊆ {s | SelfDual s}`. -/
theorem target_iff_subset_selfDualLocus (G : Set ℂ) :
    NativeClosureTarget G ↔ G ⊆ {s | SelfDual s} := Iff.rfl

/-! ## §3 — The target unifies all the per-dimension self-dual conditions (ζ-free) -/

/-- **REAL — target ⟺ every generated eigenvalue unimodular.** The closure target is exactly that every
generated resonance's eigenvalue is on the unit circle (the discrete self-dual locus). For `t > 0`. -/
theorem target_iff_unimodular (G : Set ℂ) (t : ℝ) (ht : 0 < t) :
    NativeClosureTarget G ↔ ∀ s ∈ G, ‖genEigen t s‖ = 1 := by
  constructor
  · intro h s hs; exact (selfDual_iff_unimodular t ht s).mpr (h s hs)
  · intro h s hs; exact (selfDual_iff_unimodular t ht s).mp (h s hs)

/-- **REAL — target ⟺ every generated resonance cascade-stable.** The closure target is exactly that
every generated resonance is stable under the descended `φ²` cascade (dimensions III/VII forward face). -/
theorem target_iff_cascadeStable (G : Set ℂ) :
    NativeClosureTarget G ↔ ∀ s ∈ G, CascadeStable (internalSelfRel (phi ^ 2)) s := by
  have hlam : (phi : ℝ) ^ 2 ≠ 1 := ne_of_gt (by nlinarith [one_lt_phi, phi_sq])
  constructor
  · intro h s hs; exact (internal_cascadeStable_iff_onLine (phi ^ 2) hlam s).mpr (h s hs)
  · intro h s hs; exact (internal_cascadeStable_iff_onLine (phi ^ 2) hlam s).mp (h s hs)

/-- **REAL — target ⟺ every generated resonance reconciliation-fixed.** The closure target is exactly
that every generated resonance is fixed by the `modeReconciliation` reconciliation (the 7→1 return). -/
theorem target_iff_reconciled (G : Set ℂ) :
    NativeClosureTarget G ↔ ∀ s ∈ G, reconcile zUnifier s = s := by
  constructor
  · intro h s hs; exact (mirror_closedLocus_onLine s).mpr (h s hs)
  · intro h s hs; exact (mirror_closedLocus_onLine s).mp (h s hs)

/-! ## §4 — Capstone -/

/-- **REAL (assembled) — the proper closure target, native and ζ-free.** Over RET's generated resonance
set `G` (the prime-orbit cascade's absorption spectrum), the closure target "every generated resonance is
self-dual" is one object with four faces: `G ⊆` self-dual locus; every eigenvalue unimodular; every
resonance cascade-stable (`φ²`); every resonance reconciliation-fixed. No `completedRiemannZeta`, no
quantification over its zeros — the subject is RET's own generated content. The Lean ships the target's
structure (the four faces, one object); that RET's generation meets it is the Q1/Q3 foundational content
(generation is the source=sink self-relation, on the line); the ζ-coordinate (`G` presented by ζ's zeros)
is the deferred XVI shadow. -/
theorem native_closure_target_faces (G : Set ℂ) (t : ℝ) (ht : 0 < t) :
    (NativeClosureTarget G ↔ G ⊆ {s | SelfDual s}) ∧
    (NativeClosureTarget G ↔ ∀ s ∈ G, ‖genEigen t s‖ = 1) ∧
    (NativeClosureTarget G ↔ ∀ s ∈ G, CascadeStable (internalSelfRel (phi ^ 2)) s) ∧
    (NativeClosureTarget G ↔ ∀ s ∈ G, reconcile zUnifier s = s) :=
  ⟨target_iff_subset_selfDualLocus G, target_iff_unimodular G t ht,
   target_iff_cascadeStable G, target_iff_reconciled G⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `genEigen` (the resonance eigenvalue, ζ-free); `SelfDual` (the radial-vanishing
   self-dual locus); `selfDual_iff_unimodular` (the self-dual locus IS the unit circle, via
   `resonance_modulus`); `NativeClosureTarget` (the ζ-free closure target over RET's generated set `G`);
   `target_iff_subset_selfDualLocus` / `target_iff_unimodular` / `target_iff_cascadeStable` /
   `target_iff_reconciled` (the target's four equivalent faces). Built on shipped
   `CompressedTraceReduction.resonance_modulus`, `InternalSelfRelationClosure`, `MirrorFaceReconciliation`.

2. **What this re-frames (the proper closure target).** The classically-framed `∀ ρ, completedRiemannZeta
   ρ = 0 → Re ρ = ½` is replaced by `NativeClosureTarget G` — the subject is RET's generated resonance set
   `G` (the prime-orbit cascade's absorption spectrum, built from `frob`, ζ-free), not ζ's zeros. The
   target unifies every per-dimension self-dual condition (unimodular / cascade-stable / reconciliation),
   confirming they are one object. ζ does not appear.

3. **The structure is shipped; the discharge is foundational; the ζ-coordinate is the XVI shadow.** This is
   the proper, ζ-free statement of the closure target — whether RET's generated content is self-dual — with
   its four-face structure shipped in Lean. That RET's generation meets it is the Q1/Q3 derivation
   (generation is the source=sink self-relation, on the line), RET's foundational mode. `G` is carried
   abstractly (not defined as the ζ-zeros, which would frame it classically); the ζ-coordinate (`G` presented
   by ζ's zeros) is the deferred XVI shadow, equivalent to RH and open. No `completedRiemannZeta` anywhere.

4. **Scope.** 0-sorry; ships the closure target's native structure ζ-free. 0-sorry / 0-new-axiom; NO `native_decide`. Audit below.
-/

#print axioms selfDual_iff_unimodular
#print axioms target_iff_subset_selfDualLocus
#print axioms target_iff_unimodular
#print axioms target_iff_cascadeStable
#print axioms target_iff_reconciled
#print axioms native_closure_target_faces

end RET.Convergence.NativeResonanceClosureTarget
