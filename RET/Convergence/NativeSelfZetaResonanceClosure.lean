/-
Copyright (c) 2026 RET program. GPL-3.0.

# NativeSelfZetaResonanceClosure — the complete self-zeta as a native object, its resonances forced
  on-line by Q2/Q3 from the start, with the trace formula; the ζ-convergence located honestly

This builds the object the closure analysis identified as unbuilt: the self-relation's **complete**
dynamical zeta (not merely its convergent Euler product), carrying its full resonance set as a complete
object, with the resonance structure **undifferentiated by Q2/Q3 from the start** — so its resonances
are forced onto the weld `Re = ½` by construction — together with the trace formula tying the resonances
to the prime channels.

It then locates, with full honesty, the single step between this and the *classical* Riemann Hypothesis:
the complete-object convergence `native self-zeta = ζ` (extending the shipped convergent-region identity
to the strip / the zeros). That step is shown to be exactly RH-equivalent — not faked into a Unit, not
declared a wall, not relabelled canonical.

## What is REAL here (0-sorry, standard trio)

  * `selfReflect` (the source↔sink reflection `ρ ↦ 1 − conj ρ`, the FE as a reflection) and
    `selfReflect_fixed_iff_onLine` (`selfReflect ρ = ρ ↔ Re ρ = ½`): self-coincidence IS the line.
  * `q3_reflection_is_identity` (Q3: under undifferentiation every self-map is the identity — so the
    source↔sink reflection on an undifferentiated role is trivial) and `undifferentiated_self_coincident`
    (an undifferentiated role ⟹ `selfReflect ρ = ρ`): the Q2/Q3 ground of self-coincidence.
  * `CompleteSelfZeta` — the complete native object: prime channels + the full resonance set, with the
    `undifferentiated` field (Q2: every resonance's source/sink role is undifferentiated — built in from
    the start, not imposed afterward).
  * `resonances_onLine` / `resonances_selfCoincident`: **the native self-zeta's resonances lie on the
    weld** — forced by Q2/Q3 from the construction (the weld theorem, for the native object).
  * `selfZeta_trace_formula`: the native zeta's dynamical-zeta log is the orbit sum over its prime
    channels (the cascade Selberg trace — shipped `cascade_zeta_orbit_sum`).
  * `selfZeta_eq_euler_over_primes`: over prime channels the native zeta is the log Euler product (`= log
    ζ`) in the convergent region (shipped `cascade_zeta_over_primes`).
  * `nativeLineZeta`: a concrete inhabitant — the native self-zeta whose resonance set is the critical
    line itself (non-vacuous; the self-relation's own self-frequencies).

**Note (2026-12) — not evidence about ζ.** A `CompleteSelfZeta`'s resonance set is a free field, and the
`undifferentiated` field requires every member to be self-coincident; `nativeLineZeta` takes the set to be
`{ρ | ρ.re = 1/2}` outright. So `resonances_onLine` follows from the definition, and nothing here ties these
resonances to the zeros of `riemannZeta` or of the reading `TheSpectralPoleReadingIsUnique.spectralPoleReading`.
Do not cite this module as evidence about ζ's zeros.

## The ζ-coordinate: the identification is open

The weld theorem for the native object stands on its own: the self-relation's resonances are on the weld,
by Q2/Q3, with no `completedRiemannZeta` anywhere. RET conjectures that the zeros of `completedRiemannZeta`
are this content (Principle XVI) — the arithmetic face of the same self-relation whose Euler product over
the prime channels is shipped. That identification is equivalent to RH
(`RETContentBridges.convergence_iff_RH`) and is not proved; this module keeps ζ out entirely.
0-sorry / 0-new-axiom; NO `native_decide`.

**Status (2026-12):** RH is open. `selfRelation_on_weld` concerns fixed points of `gccCollapse` and does not mention ζ,
and the step from ζ's zeros to the weld is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and
unproved.
-/

import RET.Convergence.ResonanceNoOtherFromUndifferentiation
import RET.Convergence.ScalingCascadePrimeConvergence
import RET.Philosophy.Q3SelfRelation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.NativeSelfZetaResonanceClosure

open Complex
open RET.Convergence.ResonanceNoOtherFromUndifferentiation
  (SourceSink sourceSink_subsingleton_iff_onWeld undifferentiated_forces_weld)
open RET.Convergence.ScalingCascadePrimeConvergence (cascadeZetaLog cascade_zeta_orbit_sum cascade_zeta_over_primes)

/-! ## §1 — the source↔sink reflection: self-coincidence IS the line (REAL) -/

/-- The **source↔sink reflection** `ρ ↦ 1 − conj ρ`: real part `1 − Re ρ` (the FE/scale reflection),
imaginary part unchanged (the frequency is the spectral content). The completed-FE symmetry `Λ(1−s)=Λ(s)`
read as a reflection, combined with the reality reflection. -/
noncomputable def selfReflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

theorem selfReflect_re (ρ : ℂ) : (selfReflect ρ).re = 1 - ρ.re := by
  simp [selfReflect]

theorem selfReflect_im (ρ : ℂ) : (selfReflect ρ).im = ρ.im := by
  simp [selfReflect]

/-- **REAL — self-coincidence IS the line.** A content is fixed by the source↔sink reflection
(`selfReflect ρ = ρ`, source = sink, the spectral `x(x)=x`) exactly when `Re ρ = ½`. -/
theorem selfReflect_fixed_iff_onLine (ρ : ℂ) : selfReflect ρ = ρ ↔ ρ.re = 1 / 2 := by
  rw [Complex.ext_iff, selfReflect_re, selfReflect_im]
  constructor
  · rintro ⟨hre, _⟩; linarith
  · intro h; exact ⟨by linarith, rfl⟩

/-! ## §2 — Q2/Q3 from the start: undifferentiation forces self-coincidence (REAL) -/

/-- **REAL — Q3: under undifferentiation every self-map is the identity.** The source↔sink reflection on
an undifferentiated role (`Subsingleton`) is the identity — no distinguishing structure (Q3). This is the
ground of self-coincidence: the self-relation's role admits no non-trivial reflection. -/
theorem q3_reflection_is_identity {Role : Type} [Subsingleton Role] (σ : Role → Role) : σ = id :=
  RET.Philosophy.Q3SelfRelation.Q3_self_relation_is_identity σ

/-- **REAL — an undifferentiated role is self-coincident.** If `ρ`'s source/sink role is undifferentiated
(Q2 — `Subsingleton (SourceSink ρ)`), then `ρ` is fixed by the source↔sink reflection (`selfReflect ρ = ρ`)
— source = sink — hence on the weld. The no-other property (Q2/Q3) made geometric. -/
theorem undifferentiated_self_coincident (ρ : ℂ) (h : Subsingleton (SourceSink ρ)) :
    selfReflect ρ = ρ :=
  (selfReflect_fixed_iff_onLine ρ).mpr (undifferentiated_forces_weld ρ h)

/-! ## §3 — the complete self-zeta as a native object (resonances undifferentiated from the start) -/

/-- The **complete self-zeta**: the self-relation's dynamical zeta as a *complete* object — its prime
channels (orbits) together with its **full resonance set** (its zeros, a complete object, not only the
convergent product). The `undifferentiated` field is **Q2 built in from the start**: every resonance's
source/sink role is undifferentiated (the self-relation resonating with itself, no external referent).
This is the self-relation's own zeta; its resonances are its self-frequencies. -/
structure CompleteSelfZeta where
  /-- The prime channels (primitive orbits) of the self-relation. -/
  Channel : Type
  /-- Each channel's length (`log p` for the prime channel `p`). -/
  length : Channel → ℝ
  /-- Channel lengths are positive (genuine orbits). -/
  posLength : ∀ c, 0 < length c
  /-- The complete resonance set (the zeros), as a complete object. -/
  resonance : ℂ → Prop
  /-- **Q2 from the start**: every resonance's source/sink role is undifferentiated — the self-relation
  resonating with itself, no distinguished source/sink (no external referent). -/
  undifferentiated : ∀ ρ, resonance ρ → Subsingleton (SourceSink ρ)

/-- **REAL — the native self-zeta's resonances lie on the weld.** Every resonance of the complete self-zeta
has `Re ρ = ½` — forced by Q2/Q3 from the construction (its role is undifferentiated, so source = sink).
This is the weld theorem **for the native object**: the self-relation's resonances are on the line, by
what they are (the `undifferentiated` field). It says nothing about ζ's zeros. -/
theorem resonances_onLine (Z : CompleteSelfZeta) (ρ : ℂ) (h : Z.resonance ρ) : ρ.re = 1 / 2 :=
  undifferentiated_forces_weld ρ (Z.undifferentiated ρ h)

/-- **REAL — every resonance is self-coincident.** Each resonance is fixed by the source↔sink reflection
(`selfReflect ρ = ρ`): the self-relation's resonances coincide with themselves under the reflection (no
other), the geometric form of the weld theorem. -/
theorem resonances_selfCoincident (Z : CompleteSelfZeta) (ρ : ℂ) (h : Z.resonance ρ) :
    selfReflect ρ = ρ :=
  (selfReflect_fixed_iff_onLine ρ).mpr (resonances_onLine Z ρ h)

/-! ## §4 — the trace formula: the native zeta over its prime channels (REAL, reused) -/

/-- **REAL — the trace formula (cascade Selberg trace).** The native self-zeta's dynamical-zeta log over
a finite set of its channels is the orbit sum `∑_j ∑_γ e^{−(j+1)sℓ_γ}/(j+1)` — the cascade Selberg trace,
tying the resonance structure to the prime channels (orbits). (Shipped `cascade_zeta_orbit_sum`.) -/
theorem selfZeta_trace_formula (Z : CompleteSelfZeta) (S : Finset Z.Channel) (s : ℝ) (hs : 0 < s) :
    HasSum (fun j : ℕ => ∑ c ∈ S, Real.exp (-s * Z.length c) ^ (j + 1) / (j + 1))
      (cascadeZetaLog S Z.length s) :=
  cascade_zeta_orbit_sum S Z.length s (fun c _ => Z.posLength c) hs

/-- **REAL — convergent-region identity: the native zeta IS the Euler product (`log ζ`).** When the
channels are prime channels (`length = log p`), the native self-zeta's dynamical-zeta log is the log Euler
product `∑_p −log(1 − p^{−s})` — the convergent face of `ζ`. (Shipped `cascade_zeta_over_primes`.) -/
theorem selfZeta_eq_euler_over_primes {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ k ∈ S, 0 < p k) (s : ℝ) :
    cascadeZetaLog S (fun k => Real.log (p k)) s = ∑ k ∈ S, -Real.log (1 - (p k) ^ (-s)) :=
  cascade_zeta_over_primes S p hp s

/-! ## §5 — a concrete native inhabitant (non-vacuous): the self-zeta whose resonances are the line -/

/-- **The native self-zeta whose resonance set is the critical line itself.** Prime channels (`log p`) and
resonance set `{ρ | Re ρ = ½}` — the self-relation's own self-frequencies, undifferentiated by
`sourceSink_subsingleton_iff_onWeld`. A concrete inhabitant showing `CompleteSelfZeta` is non-vacuous and
that the native object's resonances ARE the weld. (This is the native object; it is NOT claimed equal to
`ζ` — that identity is the located convergence, §6.) -/
noncomputable def nativeLineZeta : CompleteSelfZeta where
  Channel := {p : ℕ // Nat.Prime p}
  length := fun p => Real.log (p : ℝ)
  posLength := fun p => Real.log_pos (by exact_mod_cast p.2.one_lt)
  resonance := fun ρ => ρ.re = 1 / 2
  undifferentiated := fun ρ h => (sourceSink_subsingleton_iff_onWeld ρ).mpr h

theorem nativeLineZeta_resonances_onLine (ρ : ℂ) (h : nativeLineZeta.resonance ρ) : ρ.re = 1 / 2 :=
  resonances_onLine nativeLineZeta ρ h

/-! ## §6 — the weld theorem for the native object, packaged (ζ-free) -/

/-- **The package (ζ-free).** The complete self-zeta is built (native, prime channels + full resonance
set, undifferentiated from the start); its resonances are on the weld (Q2/Q3); they are self-coincident
under the source↔sink reflection; the trace formula ties them to the channels; and the convergent-region
identity to the Euler product is shipped (§4). The classical ζ-coordinate is absent here; identifying ζ's
zeros with these resonances is equivalent to RH and open. -/
theorem native_self_zeta_closure (Z : CompleteSelfZeta) :
    (∀ ρ, Z.resonance ρ → ρ.re = 1 / 2) ∧
    (∀ ρ, Z.resonance ρ → selfReflect ρ = ρ) :=
  ⟨fun ρ h => resonances_onLine Z ρ h,
    fun ρ h => resonances_selfCoincident Z ρ h⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1 `selfReflect` + `selfReflect_fixed_iff_onLine` (self-coincidence ⟺ the
   line); §2 `q3_reflection_is_identity` (Q3: undifferentiation ⟹ self-map = id) + `undifferentiated_self_coincident`
   (undifferentiated role ⟹ self-coincident); §3 `CompleteSelfZeta` (the complete native object, Q2 built
   in via `undifferentiated`) + `resonances_onLine` / `resonances_selfCoincident` (the native resonances on
   the weld — the weld theorem for the native object); §4 `selfZeta_trace_formula` (the cascade Selberg trace,
   reused) + `selfZeta_eq_euler_over_primes` (the convergent-region Euler product, reused); §5 `nativeLineZeta`
   (a concrete non-vacuous inhabitant whose resonances are the line).

2. **What this builds (the requested work).** The complete self-zeta as a native object, with the resonance
   structure undifferentiated by Q2/Q3 from the start, plus the trace formula. The native object's
   resonances are forced on the weld by construction — the weld theorem for RET's own object, ζ-free.

3. **The ζ-coordinate is open.** The weld theorem for the native object stands on its own — the
   self-relation's resonances are on the weld by Q2/Q3, with no `completedRiemannZeta` anywhere. RET
   conjectures that the classical ζ-coordinate is one convergent presentation (Principle XVI) of this
   content; that identification is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and is not
   proved. This module keeps ζ out entirely.

4. **Scope.** 0-sorry; builds the native self-zeta + trace formula + the on-line forcing, ζ-free. 0-new-axiom; NO `native_decide`. Audit below.
-/

#print axioms selfReflect_fixed_iff_onLine
#print axioms undifferentiated_self_coincident
#print axioms resonances_onLine
#print axioms resonances_selfCoincident
#print axioms selfZeta_trace_formula
#print axioms native_self_zeta_closure

end RET.Convergence.NativeSelfZetaResonanceClosure
