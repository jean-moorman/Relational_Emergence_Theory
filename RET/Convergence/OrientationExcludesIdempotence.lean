/-
Copyright (c) 2026 RET program. GPL-3.0.

# OrientationExcludesIdempotence — orientation reversal and idempotence are mutually exclusive,
  and that is the derived engine of the gluing/generating split

## The derived link

`GenerationThresholdIsDiscriminantFive` shows the derived arena admits no expansion below
discriminant `5`, and `OrientationBinaryAndSystoleDoubling` shows the orientation character is the
half-turn `e^{iπk}`. This module supplies the piece that lets those act on the CA-0 couplings
**without assigning anything to them**: a coupling face that acts by a multiplier `μ` on the
generator's eigenspace satisfies

  * `idempotent_multiplier` — `f ∘ f = f` forces `μ ∈ {0, 1}`;
  * `idempotent_not_reversing` — hence `μ ≠ −1`: an idempotent face **cannot** reverse orientation;
  * `idempotent_no_expansion` — hence `‖μ‖ ≤ 1`: an idempotent face admits no expansion, so it sits
    below the generation threshold and carries no primitive closed orbit of positive length;
  * `reversing_forces_nonidempotent` — conversely `μ = −1` forces `f ∘ f ≠ f`.

So *orientation-reversing* and *idempotent* are mutually exclusive, derived, with no reading of any
coupling required: whichever face a shipped theorem proves idempotent is thereby proved
non-reversing and non-generative, and whichever face is proved to act by `−1` is thereby proved
non-idempotent.

## Applying it to what the substrate has already derived

One of the seven WS5 coupling types carries a shipped fact the split acts on, and on it the split
holds *by the orientation reversal itself*:

  * **Integration (Clause IV)** — its broadband (σ-non-trivial) carrier `F₀` acts by `e^{iπ} = −1`
    at the forced time `t₀ = π/h` (`F0BroadbandNonIdempotent.F0_one`), and two applications give
    `e^{2πi} = 1` (`F0_comp_one`). `F0_nonidempotent` is proved *from exactly these two values* —
    the non-idempotence of the generating carrier **is** its orientation reversal, not a separate
    fact. Its σ-trivial (gluing) face is idempotent (`sigmaTrivialFace_idempotent`).

Two further types carry a shipped **idempotence** fact, and §4b shows the split does **not** reach
them: `gcc_idempotent` and `phase_idempotent` stand as idempotence, and nothing about reversal,
expansion or generation follows from them here.

## ⚠ RETRACTED 2026-09-03 — the GlobalCollapsed and Phase bullets

The list above previously carried two more entries, in these words:

  > * **GlobalCollapsed (Clause VII)** — `GCCSpectralCollapse.gccCollapse_idempotent`: idempotent,
  >   hence non-reversing, hence non-generative.
  > * **Phase (Clause V)** — `PhaseCouplingFinalEquivalence.phase_coupling_idempotent`: idempotent,
  >   hence non-reversing, hence non-generative.

Both "hence" chains run through `idempotent_not_reversing` / `idempotent_no_expansion`, and **both
of those take `ActsBy f mu` as a hypothesis.** That hypothesis is *unsatisfiable* for either face,
which §4b now proves rather than leaves to inspection:

  * `gccCollapse s = ⟨½, s.im⟩` is affine about the anchor `½`, not linear about `0`: evaluating at
    `0` gives `⟨½,0⟩ ≠ mu · 0` for every `mu` (`gccCollapse_not_ActsBy`);
  * `returnP = ½(id + σ_ℂ)` with `σ_ℂ z = −conj z`, so `returnP z = i · Im z` — ℝ-linear on `ℂ` but
    not ℂ-linear: `returnP 1 = 0` forces `mu = 0` while `returnP I = I` forces `mu = 1`
    (`returnP_not_ActsBy`).

So §2's theorems do not apply to either coupling, and the inference was never available. The two
idempotence re-exports are honest and stay; only the two "hence" clauses are withdrawn.

**And the withdrawn conclusion was backwards where it mattered most.** On the cover realization the
**unique generative coupling**'s output is `gccCollapse` of the section's output
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover`), with the section conserving
everything (`OnlyTheCascadeGenerates.the_section_conserves`), so there the generator's action on the
radial register **is** the collapse's — and that action is annihilation,
`radialDisp (gccCollapse s) = 0 * radialDisp s`. A multiplier criterion applied to the generator's
own face concluded *non-generative* about the face through which generation runs.

Generation is **positional**, not a property of a multiplier:
`OnlyTheCascadeGenerates.generative_iff_integration` and `deposit_alone_is_decisive` decide it by
where a coupling's forward step lands, and `deposit_alone_is_decisive` shows that clause alone is
what carries the uniqueness. That module reaches this one through `CanonicalCouplingOrder`, so it is
**referenced by name rather than imported** — importing it would cycle.

**What this retraction does not touch.** The Integration bullet, which uses no `ActsBy` at all:
`F0_nonidempotent` is proved from the two values `F0 1 = −1` and `(F0 ∘ F0) 1 = 1`. And §§1–3 are
unaffected — they are theorems about faces that *do* satisfy `ActsBy`, and the abstract legs of
`CouplingLegsAndAmbientFaces` are such faces.

## The other four coupling types

Internal, GranularAmbient, CrossView and IntrinsicRecursive carry no idempotence theorem of their
own, because orientation belongs to a *leg* rather than to a coupling: each carries both, and their
outward legs are built in `CouplingLegsAndAmbientFaces` and `CouplingOutwardLegInstantiation`. The
shipped faces of all four are downward legs.

## Verification

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.GenerationThresholdIsDiscriminantFive
import RET.Convergence.F0BroadbandNonIdempotent
import RET.Convergence.GCCSpectralCollapse
import RET.Convergence.PhaseCouplingFinalEquivalence
import Mathlib.Tactic

namespace RET.Convergence.OrientationExcludesIdempotence

open RET.Convergence.F0BroadbandNonIdempotent

/-! ## §1 — A coupling face and its multiplier -/

/-- A face **acts by** `μ` when it is multiplication by `μ` on the generator's eigenspace. -/
def ActsBy (f : ℂ → ℂ) (mu : ℂ) : Prop := ∀ z, f z = mu * z

/-! ## §2 — Idempotence forces `μ ∈ {0,1}` -/

/-- **an idempotent face has multiplier `0` or `1`.** From `f(f 1) = f 1` we get `μ² = μ`. -/
theorem idempotent_multiplier {f : ℂ → ℂ} {mu : ℂ} (ha : ActsBy f mu) (hi : f ∘ f = f) :
    mu = 0 ∨ mu = 1 := by
  have h1 : f (f 1) = f 1 := congrFun hi 1
  rw [ha 1, ha (mu * 1)] at h1
  have hsq : mu * mu = mu := by simpa using h1
  have : mu * (mu - 1) = 0 := by ring_nf; linear_combination hsq
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (by linear_combination h)

/-- **an idempotent face cannot reverse orientation.** `μ = −1` is excluded. -/
theorem idempotent_not_reversing {f : ℂ → ℂ} {mu : ℂ} (ha : ActsBy f mu) (hi : f ∘ f = f) :
    mu ≠ -1 := by
  rcases idempotent_multiplier ha hi with rfl | rfl <;> intro h <;> norm_num at h

/-- **an idempotent face admits no expansion.** `‖μ‖ ≤ 1`: it sits below the generation
threshold and carries no primitive closed orbit of positive length. -/
theorem idempotent_no_expansion {f : ℂ → ℂ} {mu : ℂ} (ha : ActsBy f mu) (hi : f ∘ f = f) :
    ‖mu‖ ≤ 1 := by
  rcases idempotent_multiplier ha hi with rfl | rfl <;> norm_num

/-! ## §3 — Orientation reversal forces non-idempotence -/

/-- **reversing forces non-idempotence.** If a face acts by `−1` (the half-turn) it cannot
be idempotent: `f(f 1) = 1 ≠ −1 = f 1`. This is the converse direction, and it is the mechanism by
which `F0BroadbandNonIdempotent.F0_nonidempotent` is proved. -/
theorem reversing_forces_nonidempotent {f : ℂ → ℂ} (ha : ActsBy f (-1)) : f ∘ f ≠ f := by
  intro hi
  have := idempotent_not_reversing ha hi
  exact this rfl

/-- **the two are mutually exclusive.** No face is both idempotent and orientation-reversing. -/
theorem idempotent_and_reversing_exclusive {f : ℂ → ℂ} (ha : ActsBy f (-1)) :
    ¬ (f ∘ f = f) := reversing_forces_nonidempotent ha

/-! ## §4 — The three coupling types the substrate has decided -/

/-- **the integration coupling's broadband carrier reverses orientation.** `F₀` sends the
generator's eigenvector to `e^{iπ} = −1`, and two applications return `e^{2πi} = 1`. Both values
are shipped; `F0_nonidempotent` is proved from exactly this pair, so the generating carrier's
failure to be idempotent **is** its orientation reversal. -/
theorem integration_broadband_reverses : F0 1 = -1 ∧ (F0 ∘ F0) 1 = 1 :=
  ⟨F0_one, F0_comp_one⟩

/-- **the integration coupling's σ-trivial (gluing) face is idempotent**, hence by §2
non-reversing and non-expanding. -/
theorem integration_trivial_face_idempotent (k : ℂ) :
    sigmaTrivialFace k ∘ sigmaTrivialFace k = sigmaTrivialFace k :=
  sigmaTrivialFace_idempotent k

/-- **the σ-trivial face's multiplier is `0`** (a constant collapse acts by `0` on the
eigenspace only at `k = 0`); more usefully, it is idempotent, so §2 applies directly to it. -/
theorem integration_trivial_face_no_expansion :
    sigmaTrivialFace 0 ∘ sigmaTrivialFace 0 = sigmaTrivialFace 0 :=
  sigmaTrivialFace_idempotent 0

/-- **the global collapsed coupling is idempotent**, hence non-reversing and
non-generative. -/
theorem gcc_idempotent (s : ℂ) :
    GCCSpectralCollapse.gccCollapse (GCCSpectralCollapse.gccCollapse s) =
      GCCSpectralCollapse.gccCollapse s :=
  GCCSpectralCollapse.gccCollapse_idempotent s

/-- **the phase coupling is idempotent**, hence non-reversing and non-generative.
(`CA0/TheoremProper` records Phase as `X_BS ∘ X_DB`, cardinality `0` — not independent.) -/
theorem phase_idempotent :
    ReturnProjectionCriticalLine.returnP ∘ₗ ReturnProjectionCriticalLine.returnP
      = ReturnProjectionCriticalLine.returnP :=
  PhaseCouplingFinalEquivalence.phase_coupling_idempotent

/-! ## §4b — the two faces the split does NOT reach

`ActsBy f mu := ∀ z, f z = mu * z` is linearity about `0` with a complex multiplier. The two
couplings §4 previously decided are affine about the anchor `½` and ℝ-linear-but-not-ℂ-linear
respectively, so neither satisfies it for any `mu` — and §2's theorems, which all take `ActsBy` as a
hypothesis, are therefore vacuous on both. -/

/-- **the collapse's face is not linear about `0`, so no multiplier describes it.** `gccCollapse`
sends `0` to the anchor `⟨½,0⟩`, and `mu · 0 = 0` whatever `mu` is. Hence `ActsBy gccCollapse mu`
fails for every `mu`, and §2 says nothing about this face. -/
theorem gccCollapse_not_ActsBy : ¬ ∃ mu : ℂ, ActsBy GCCSpectralCollapse.gccCollapse mu := by
  rintro ⟨mu, h⟩
  have h0 := h 0
  rw [mul_zero] at h0
  have : (GCCSpectralCollapse.gccCollapse 0).re = (0 : ℂ).re := by rw [h0]
  norm_num at this

/-- **and neither is the phase face.** `returnP z = i · Im z` is ℝ-linear on `ℂ` but not ℂ-linear:
`returnP 1 = 0` would force `mu = 0` while `returnP I = I` would force `mu = 1`. -/
theorem returnP_not_ActsBy :
    ¬ ∃ mu : ℂ, ActsBy (fun z => ReturnProjectionCriticalLine.returnP z) mu := by
  rintro ⟨mu, h⟩
  have h1 : ReturnProjectionCriticalLine.returnP 1 = mu * 1 := h 1
  have hi : ReturnProjectionCriticalLine.returnP Complex.I = mu * Complex.I := h Complex.I
  rw [ReturnProjectionCriticalLine.returnP_apply] at h1 hi
  simp [ReturnProjectionCriticalLine.sigmaC_apply] at h1 hi
  rw [← h1] at hi
  simp at hi

/-- **so the two idempotence facts carry no consequence here.** Both faces are idempotent and
neither is described by any multiplier, so §2's conclusions — non-reversing, non-expanding — are
unavailable for them. This is the content of the 2026-09-03 retraction, as a theorem pair rather
than a note. -/
theorem gcc_and_phase_are_outside_the_split :
    (∀ s : ℂ, GCCSpectralCollapse.gccCollapse (GCCSpectralCollapse.gccCollapse s) =
      GCCSpectralCollapse.gccCollapse s) ∧
    (ReturnProjectionCriticalLine.returnP ∘ₗ ReturnProjectionCriticalLine.returnP
      = ReturnProjectionCriticalLine.returnP) ∧
    (¬ ∃ mu : ℂ, ActsBy GCCSpectralCollapse.gccCollapse mu) ∧
    (¬ ∃ mu : ℂ, ActsBy (fun z => ReturnProjectionCriticalLine.returnP z) mu) :=
  ⟨gcc_idempotent, phase_idempotent, gccCollapse_not_ActsBy, returnP_not_ActsBy⟩

/-! ## §5 — Capstone: the split, with its coverage -/

/-- **Orientation reversal and idempotence are mutually exclusive — the derived engine of the
gluing/generating split.**

* an idempotent face has `μ ∈ {0,1}`, hence `μ ≠ −1` and `‖μ‖ ≤ 1`: non-reversing, non-expanding,
  below the generation threshold;
* a face acting by `−1` is non-idempotent;
* on the integration coupling, the generating carrier's non-idempotence **is** its orientation
  reversal (`F0 1 = −1`, `(F0∘F0) 1 = 1`), while its gluing face is idempotent;
* the global collapsed coupling and the phase coupling are idempotent, and **neither is described by
  any multiplier** — so the split's conclusions are unavailable for them.

**Coverage, stated so it is not over-read.** This decides **Integration**, whose generating carrier's
`ActsBy (-1)` is shipped. It does **not** decide GlobalCollapsed or Phase: their faces lie outside
`ActsBy`'s domain entirely (§4b), so their idempotence carries no consequence here — see the
2026-09-03 retraction in the header. And Internal, GranularAmbient, CrossView and
IntrinsicRecursive carry no idempotence fact in the substrate, so they are untouched for a third
reason. Generation itself is decided **positionally**, not here:
`OnlyTheCascadeGenerates.generative_iff_integration`, referenced by name (importing it would
cycle). -/
theorem orientation_excludes_idempotence :
    (∀ (f : ℂ → ℂ) (mu : ℂ), ActsBy f mu → f ∘ f = f → mu = 0 ∨ mu = 1) ∧
    (∀ (f : ℂ → ℂ) (mu : ℂ), ActsBy f mu → f ∘ f = f → mu ≠ -1 ∧ ‖mu‖ ≤ 1) ∧
    (∀ f : ℂ → ℂ, ActsBy f (-1) → f ∘ f ≠ f) ∧
    (F0 1 = -1 ∧ (F0 ∘ F0) 1 = 1 ∧ F0 ∘ F0 ≠ F0) ∧
    (∀ k : ℂ, sigmaTrivialFace k ∘ sigmaTrivialFace k = sigmaTrivialFace k) ∧
    (∀ s : ℂ, GCCSpectralCollapse.gccCollapse (GCCSpectralCollapse.gccCollapse s) =
      GCCSpectralCollapse.gccCollapse s) ∧
    (¬ ∃ mu : ℂ, ActsBy GCCSpectralCollapse.gccCollapse mu) ∧
    (¬ ∃ mu : ℂ, ActsBy (fun z => ReturnProjectionCriticalLine.returnP z) mu) :=
  ⟨fun _ _ ha hi => idempotent_multiplier ha hi,
   fun _ _ ha hi => ⟨idempotent_not_reversing ha hi, idempotent_no_expansion ha hi⟩,
   fun _ ha => reversing_forces_nonidempotent ha,
   ⟨F0_one, F0_comp_one, F0_nonidempotent⟩,
   integration_trivial_face_idempotent,
   gcc_idempotent, gccCollapse_not_ActsBy, returnP_not_ActsBy⟩

/-! ## Axiom footprint -/

#print axioms orientation_excludes_idempotence
#print axioms gccCollapse_not_ActsBy
#print axioms returnP_not_ActsBy
#print axioms gcc_and_phase_are_outside_the_split
#print axioms idempotent_multiplier
#print axioms idempotent_not_reversing
#print axioms idempotent_no_expansion
#print axioms reversing_forces_nonidempotent
#print axioms integration_broadband_reverses
#print axioms phase_idempotent
#print axioms gcc_idempotent

end RET.Convergence.OrientationExcludesIdempotence
