/-
Copyright (c) 2026 RET program. GPL-3.0.

# ClosedScaleGroundIsometry — ⚠ RETRACTED 2026-09-12 (maintainer-directed). The record is kept; the
  three theorems are withdrawn, and what each was reaching for now lives where it is actually derived.

This module claimed that the 7→1 return **closes the scale** into a compact, boundary-free ground, and
that invariance there is therefore structural rather than assumed. Neither claim was a theorem here, and
its third theorem was idle. Each defect and its replacement:

**1. The title claim was prose.** The ground was `PhaseL2 = Lp ℂ 2 (haarAddCircle 1)` — the circle
**taken as given** — and `closedScale_isometric` was `ModularFlowSpectralFacts.flowU2_isometry`
re-exported, i.e. Haar measure-preservation. Nothing in the module or its import closure derived a
closure of anything. The sentence was nevertheless cited as a forcing route by three modules
(`MutualForcingNoSelfMediation`, `PhaseCircleUniversalCover`,
`MinimalBinaryIsTheOrientationCharacter`), so the program's over-determination of the phase circle read
as two routes while only one — `MutualForcingNoSelfMediation` §2 — was real.

  > It is now derived, in the register where the return's own arithmetic lives:
  > **`TheReturnClosesTheIsometricRegister`**. A forward step displaces the isometric coordinate by
  > exactly the pitch, the closure `fwd∘ret = id` displaces it by nothing, the reachable displacements
  > are exactly `pitch·ℤ`, and the register is `ℝ ⧸ pitch·ℤ` — compact, with the line as a covering
  > space. The shipped circles are that register in other units, by the proved weld
  > `pitch·systole = 2π`. So `AddCircle` is no longer adopted; it is the return's degree lattice
  > quotient.

**2. `closedScale_whole_invariant` was `Submodule.mem_top`.** It "discharged" the invariance hypothesis
`hInv : ∀ ξ : K, scalingFlow s ξ ∈ K` by taking `K = ⊤` — that is, by not compressing. The theorem the
dissolution needed (that the compression is isometric) was never stated, and the one that was stated is
true of any map into any space.

  > The content it was reaching for is shipped, in stronger form and with no measure theory:
  > `ReturnFaceIsTheSymmetrization.returnFace_maps_into_weld` (an idempotent σ-invariant map lands in
  > its own fixed locus, over **any** type), with `no_returnFace_of_fixedPointFree` as the converse that
  > makes it content rather than tautology, and `TheReturnRetractsToTheWeld` giving the return's image
  > concretely. "Nothing leaks out" is retraction, and it needs no Hilbert space.

**3. `closedScale_zeros_imply_RH` was idle, not merely unfinished.** It took the realization premise
`HomogeneousApproxSpectrum.ResonanceZeroParamSpecHom` at the closed-scale rotation. At that witness the
premise is **equivalent to the conclusion**: an isometry's approximate spectrum lies in the unit circle,
and for irrational `θ` the rotation's approximate spectrum **is** the whole unit circle, so "the
parameter of `ρ` lies in the spectrum" is precisely "`ρ` is on the line". The implication moved nothing.
This is Principle 7's first-named failure mode — *membership relocation*, a target-equivalent premise.

  > That is now a theorem rather than an observation, and it is stated without naming any arithmetic
  > object: **`TheRotationSpectrumSeparatesNothing`** —
  > `spectrum_is_exactly_the_unit_circle`, and `membership_transmits_nothing`, which quantifies over an
  > arbitrary predicate `P` in place of the target and shows the premise and the conclusion are one
  > statement. `the_spectrum_separates_nothing` and `no_irrational_parameter_helps` add that the witness
  > is not merely under-tuned: membership is constant across the circle, at every irrational parameter.

**What is NOT retracted.** `HomogeneousApproxSpectrum.resonanceSpecHom_implies_RH` stands: an
approximate eigenvalue of an isometry is unimodular, and for a general isometry the realization premise
may be strictly stronger than the line condition. What is withdrawn is this module's *instantiation* of
it, where the spectrum is everything and the premise therefore says nothing.

**The one consumer** was `PhaseCircleDualSynthesis.sink_view`, which used `closedScale_isometric`; it
now cites `ModularFlowSpectralFacts.flowU2_isometry` directly, which is what that theorem was.

No declarations remain. The file is kept rather than deleted because the withdrawn route is one a reader
would otherwise re-derive, and because three modules' citations point here.
-/
