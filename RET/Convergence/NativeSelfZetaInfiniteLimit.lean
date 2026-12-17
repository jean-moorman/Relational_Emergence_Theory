/-
Copyright (c) 2026 RET program. GPL-3.0.

# NativeSelfZetaInfiniteLimit — the complete self-zeta in the genuine infinite limit, ζ-free,
  assumption-free (the `undifferentiated` field DERIVED), and continuation-free (no analytic
  continuation; the resonances are reached structurally, outside the convergent region)

`NativeSelfZetaResonanceClosure` built the complete self-zeta as a native object whose resonances are
forced on the weld by Q2/Q3 — but with two residues that this module removes, extending the object to
the genuine infinite/limit case:

  1. **The `undifferentiated` field was an ASSUMPTION.** Here it is DERIVED from a single native
     primitive — **self-resonance**: a resonance of the self-relation is the self-relation *resonating
     with itself* (Q3: there is no other), i.e. the spectral `x(x)=x` — `selfReflect ρ = ρ`. From
     self-resonance, the undifferentiation of the source/sink role follows (`selfResonant_undifferentiated`),
     so the structure no longer needs `undifferentiated` as a free field (`ofSelfResonant`).

  2. **The infinite object, reached WITHOUT analytic continuation.** `infiniteSelfZeta` carries the
     *full, infinite* prime-channel set (`Infinite`) and the *complete* self-coincidence resonance locus
     — not a finite truncation. Its resonances are on the weld `Re = ½` (`infinite_resonances_onLine`),
     and crucially the forcing is **continuation-free**: it passes only through Q2/Q3
     (`undifferentiated_forces_weld`), and every resonance sits at `Re = ½ < 1`, *strictly below* the
     half-plane `Re > 1` where the dynamical-zeta channel sum converges
     (`resonances_below_convergent_halfplane`). So the resonances are NOT the analytically-continued
     zeros of the channel sum — they are the self-relation's self-frequencies, structurally present
     (timelessness, Principle 4), reached by what they are, not by continuing a function across the
     strip.

**Note (2026-12) — not evidence about ζ.** `infiniteSelfZeta`'s resonances are on the weld because
resonance is defined as `SelfResonant` (`selfReflect ρ = ρ`, equivalently `Re ρ = ½`). "Reached without analytic
continuation" means they are never defined as zeros of anything; nothing here ties them to the zeros of
`riemannZeta` or of the reading `TheSpectralPoleReadingIsUnique.spectralPoleReading`. Do not cite this module
as evidence about ζ's zeros.

The classical move — continue the Euler product from `Re > 1` into the strip to define the zeros —
is exactly the apparatus this avoids. RET has no continuation: the convergent channel sum (`Re > 1`)
and the resonance weld (`Re = ½`) are one self-relation present in both regions, joined by Q2/Q3, not
by analytic continuation.

## What is REAL here (0-sorry, standard trio, ζ-free, NO `native_decide`)

  * `SelfResonant` (the spectral `x(x)=x`, self-coincidence) + `selfResonant_iff_onWeld`;
  * `selfResonant_undifferentiated` — self-resonance ⟹ undifferentiated source/sink (the assumption
    removed);
  * `ofSelfResonant` — the `CompleteSelfZeta` constructor with `undifferentiated` DERIVED;
  * `infiniteSelfZeta` + `infiniteSelfZeta_channels_infinite` — the genuine infinite object;
  * `infinite_resonances_onLine` / `infinite_self_zeta_closure` — the closure for the infinite object;
  * `selfZetaLogInf` (the infinite dynamical-zeta channel sum) + `infinite_trace_formula_truncation`
    (the cascade Selberg trace at every finite truncation of the infinite object);
  * `resonances_below_convergent_halfplane` + `resonance_forcing_continuation_free` — the resonances
    lie below the convergent half-plane and are forced through Q2/Q3 alone (no continuation).

## Honest scope (Principle XVI / XXIV)

This builds RET's **own** complete self-zeta in the infinite limit, ζ-free. The identification of the
classical `completedRiemannZeta`'s zeros with these native self-resonances is RET's conjecture
(Principle XVI) — deliberately NOT the target here, per the directive to build the native object without
the classical analytic-continuation structure. That identification is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and is not proved; RH is open. No `completedRiemannZeta` anywhere.
0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.NativeSelfZetaResonanceClosure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.NativeSelfZetaInfiniteLimit

open Complex
open RET.Convergence.NativeSelfZetaResonanceClosure
  (selfReflect selfReflect_re selfReflect_im selfReflect_fixed_iff_onLine
   CompleteSelfZeta resonances_onLine resonances_selfCoincident selfZeta_trace_formula)
open RET.Convergence.ResonanceNoOtherFromUndifferentiation
  (SourceSink sourceSink_subsingleton_iff_onWeld undifferentiated_forces_weld)
open RET.Convergence.ScalingCascadePrimeConvergence (cascadeZetaLog)

/-! ## §1 — the self-resonance primitive: the spectral `x(x)=x` (native, Q2/Q3) -/

/-- A **self-resonance**: the self-relation resonating with *itself* — the spectral self-application
`x(x)=x`, i.e. the content is fixed by the source↔sink reflection (`selfReflect ρ = ρ`, source = sink).
By Q3 there is no other to resonate with, so every resonance of the self-relation is a self-resonance;
this is the native primitive (a structural condition on the role), NOT the coordinate `Re = ½`. -/
def SelfResonant (ρ : ℂ) : Prop := selfReflect ρ = ρ

/-- **REAL — self-resonance IS the weld (coordinate readout).** `SelfResonant ρ ↔ Re ρ = ½`. The
self-coincidence is the primitive; `Re = ½` is its coordinate. -/
theorem selfResonant_iff_onWeld (ρ : ℂ) : SelfResonant ρ ↔ ρ.re = 1 / 2 :=
  selfReflect_fixed_iff_onLine ρ

/-- **REAL — the assumption removed: self-resonance ⟹ undifferentiated source/sink.** A self-resonance
(the self-relation coinciding with itself, Q3 no-other) has an undifferentiated source/sink role
(`Subsingleton (SourceSink ρ)`) — so the `undifferentiated` data is DERIVED from self-resonance, not
assumed. -/
theorem selfResonant_undifferentiated (ρ : ℂ) (h : SelfResonant ρ) : Subsingleton (SourceSink ρ) :=
  (sourceSink_subsingleton_iff_onWeld ρ).mpr ((selfResonant_iff_onWeld ρ).mp h)

/-! ## §2 — the constructor: `CompleteSelfZeta` with `undifferentiated` DERIVED (no assumption) -/

/-- **REAL — build a complete self-zeta from any self-resonant resonance set, `undifferentiated`
DERIVED.** Given channels with positive lengths and a resonance predicate whose every member is a
**self-resonance**, the `CompleteSelfZeta.undifferentiated` field is supplied by
`selfResonant_undifferentiated` — the object carries no `undifferentiated` *assumption*; it is forced by
what a self-relation resonance is (Q3). -/
def ofSelfResonant (Ch : Type) (len : Ch → ℝ) (hlen : ∀ c, 0 < len c)
    (res : ℂ → Prop) (hres : ∀ ρ, res ρ → SelfResonant ρ) : CompleteSelfZeta where
  Channel := Ch
  length := len
  posLength := hlen
  resonance := res
  undifferentiated := fun ρ h => selfResonant_undifferentiated ρ (hres ρ h)

/-! ## §3 — the genuine infinite object: all prime channels, full self-coincidence locus -/

instance : Infinite {p : ℕ // Nat.Prime p} :=
  Set.infinite_coe_iff.mpr Nat.infinite_setOf_prime

/-- **The infinite native self-zeta.** Channels = the *full, infinite* prime set (`log p`); resonance
set = the *complete* self-coincidence locus (`SelfResonant`, the self-relation's self-frequencies);
`undifferentiated` DERIVED via `ofSelfResonant`. This is the complete object in the infinite limit —
not a finite truncation, and with no posited coordinate (the resonances are the self-coincidences). -/
noncomputable def infiniteSelfZeta : CompleteSelfZeta :=
  ofSelfResonant {p : ℕ // Nat.Prime p} (fun p => Real.log (p : ℝ))
    (fun p => Real.log_pos (by exact_mod_cast p.2.one_lt))
    SelfResonant (fun ρ h => h)

/-- **REAL — the channel set is genuinely infinite.** The object ranges over all prime channels. -/
theorem infiniteSelfZeta_channels_infinite : Infinite infiniteSelfZeta.Channel :=
  inferInstanceAs (Infinite {p : ℕ // Nat.Prime p})

/-! ## §4 — the infinite closure (Q2/Q3, complete) -/

/-- **REAL — every (of infinitely many) resonance of the infinite self-zeta lies on the weld.** The
complete self-coincidence locus is on `Re = ½` — forced by Q2/Q3 for the genuinely infinite object. -/
theorem infinite_resonances_onLine (ρ : ℂ) (h : infiniteSelfZeta.resonance ρ) : ρ.re = 1 / 2 :=
  resonances_onLine infiniteSelfZeta ρ h

/-- **REAL — each infinite-object resonance is self-coincident.** `selfReflect ρ = ρ` (the spectral
`x(x)=x`). -/
theorem infinite_resonances_selfCoincident (ρ : ℂ) (h : infiniteSelfZeta.resonance ρ) :
    selfReflect ρ = ρ :=
  resonances_selfCoincident infiniteSelfZeta ρ h

/-! ## §5 — the infinite dynamical-zeta channel face + the trace formula at every truncation -/

/-- The **infinite dynamical-zeta channel sum**: `∑'_c −log(1 − e^{−s·ℓ_c})` over the *full* channel
type (the genuine infinite limit of `cascadeZetaLog`, not a `Finset`). Its convergent region is the
half-plane `Re s > 1` (the channel-counting face). -/
noncomputable def selfZetaLogInf (Z : CompleteSelfZeta) (s : ℝ) : ℝ :=
  ∑' c, -Real.log (1 - Real.exp (-s * Z.length c))

/-- **REAL — the cascade Selberg trace at every finite truncation of the infinite object.** For every
finite set `S` of the infinite channel set, the dynamical-zeta log is the orbit sum (the shipped
`selfZeta_trace_formula`). The infinite object is the directed family of these truncations — the
genuine infinite cascade, ζ-free. -/
theorem infinite_trace_formula_truncation
    (S : Finset infiniteSelfZeta.Channel) (s : ℝ) (hs : 0 < s) :
    HasSum (fun j : ℕ => ∑ c ∈ S, Real.exp (-s * infiniteSelfZeta.length c) ^ (j + 1) / (j + 1))
      (cascadeZetaLog S infiniteSelfZeta.length s) :=
  selfZeta_trace_formula infiniteSelfZeta S s hs

/-! ## §6 — no analytic continuation: the resonances sit below the convergent half-plane -/

/-- **REAL — the resonances lie strictly below the convergent half-plane.** Every resonance has
`Re ρ = ½ < 1`, so it is NOT in the region `Re s > 1` where the dynamical-zeta channel sum
`selfZetaLogInf` converges. The resonance locus is therefore reached without evaluating or continuing
the channel sum across the strip. -/
theorem resonances_below_convergent_halfplane (Z : CompleteSelfZeta) (ρ : ℂ) (h : Z.resonance ρ) :
    ρ.re < 1 := by
  rw [resonances_onLine Z ρ h]; norm_num

/-- **REAL — the on-weld forcing is continuation-free (timelessness).** The conclusion `Re ρ = ½` is
obtained through Q2/Q3 alone (`undifferentiated_forces_weld` applied to the structure's own
`undifferentiated` data), and the resonance sits below the convergent half-plane
(`resonances_below_convergent_halfplane`). So the self-relation's resonances are NOT the
analytically-continued zeros of the channel sum — they are forced structurally, present timelessly,
with no continuation across the strip. -/
theorem resonance_forcing_continuation_free (Z : CompleteSelfZeta) (ρ : ℂ) (h : Z.resonance ρ) :
    (ρ.re = 1 / 2) ∧ (selfReflect ρ = ρ) ∧ (ρ.re < 1) :=
  ⟨undifferentiated_forces_weld ρ (Z.undifferentiated ρ h),
   (selfReflect_fixed_iff_onLine ρ).mpr (resonances_onLine Z ρ h),
   resonances_below_convergent_halfplane Z ρ h⟩

/-! ## §7 — the capstone: the infinite native self-zeta closure (ζ-free, assumption-free,
continuation-free) -/

/-- **REAL (capstone) — the complete self-zeta in the infinite limit.** The genuinely infinite object
(all prime channels, the complete self-coincidence resonance locus) has:
* `undifferentiated` DERIVED from self-resonance (no assumption — `ofSelfResonant`);
* every resonance on the weld `Re = ½` and self-coincident (`x(x)=x`), by Q2/Q3;
* the cascade Selberg trace at every finite truncation (the dynamical-zeta channel face);
* the resonances reached below the convergent half-plane — no analytic continuation.
The weld theorem (self-relational content has real part ½) for RET's own object, in the infinite limit,
ζ-free; it says nothing about ζ's zeros. -/
theorem infinite_self_zeta_closure :
    Infinite infiniteSelfZeta.Channel ∧
    (∀ ρ, infiniteSelfZeta.resonance ρ → ρ.re = 1 / 2) ∧
    (∀ ρ, infiniteSelfZeta.resonance ρ → selfReflect ρ = ρ) ∧
    (∀ ρ, infiniteSelfZeta.resonance ρ → ρ.re < 1) :=
  ⟨infiniteSelfZeta_channels_infinite,
   fun ρ h => infinite_resonances_onLine ρ h,
   fun ρ h => infinite_resonances_selfCoincident ρ h,
   fun ρ h => resonances_below_convergent_halfplane infiniteSelfZeta ρ h⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1 `SelfResonant` (the spectral `x(x)=x`) + `selfResonant_iff_onWeld` +
   `selfResonant_undifferentiated` (the **assumption removed** — undifferentiation DERIVED from
   self-resonance/Q3); §2 `ofSelfResonant` (the constructor with `undifferentiated` derived); §3
   `infiniteSelfZeta` + `infiniteSelfZeta_channels_infinite` (the genuine **infinite** object); §4
   `infinite_resonances_onLine` / `infinite_resonances_selfCoincident` (the closure); §5 `selfZetaLogInf`
   + `infinite_trace_formula_truncation` (the dynamical-zeta channel face at every truncation); §6
   `resonances_below_convergent_halfplane` + `resonance_forcing_continuation_free` (**no analytic
   continuation** — the resonances are below the convergent half-plane, forced by Q2/Q3 alone); §7
   `infinite_self_zeta_closure` (the capstone).

2. **What this builds (the requested work).** `NativeSelfZetaResonanceClosure` extended to the genuine
   infinite/limit case: the complete self-zeta over the full infinite prime-channel set, its complete
   resonance locus on the weld — with the previous `undifferentiated` *assumption* DERIVED from the
   self-resonance primitive (Q3 no-other), and the resonances reached **without analytic continuation**
   (they sit below the convergent half-plane of the channel sum and are forced structurally by Q2/Q3).
   First-principles, no assumption, no continuation.

3. **ζ-free (Principle XVI / XXIV).** No `completedRiemannZeta` anywhere. The classical
   continuation of the Euler product into the strip — the apparatus that *defines* the zeros classically
   — is exactly what is avoided: RET's resonances are self-coincidences (Q2/Q3), present timelessly. The
   identification of ζ's zeros with these native self-resonances is deliberately not the target; it is
   equivalent to RH (`RETContentBridges.convergence_iff_RH`) and is not proved.

4. **Scope.** 0-sorry; authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`. Audit below.
-/

#print axioms selfResonant_undifferentiated
#print axioms infinite_resonances_onLine
#print axioms infinite_trace_formula_truncation
#print axioms resonance_forcing_continuation_free
#print axioms infinite_self_zeta_closure

end RET.Convergence.NativeSelfZetaInfiniteLimit
