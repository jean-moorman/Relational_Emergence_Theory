/-
Copyright (c) 2026 RET program. GPL-3.0.

# GenerativeRateMinimality

Pushing the generative rate `λ₀ = 2 log φ` from ANCHORED (`lambda0 := cExtracted`,
a definition) toward FORCED — the native route being MINIMALITY (Principle XI: no
privileged selection ⇒ the minimal forced value), not a Mathlib block.

## The native forcing route

The generative dynamics is the hyperbolic part of the toggle on the DOUBLED phase
circle `T² = U(1)²` with integer (quantized/discrete) structure — i.e. an
automorphism in `SL₂(ℤ)` (det = +1, the σ-hosting/orientation-preserving level;
`M_φ` itself has det −1, so the genuine generative level is `M_φ²`). [The arena is
**derived downstream**; it is no longer a bare candidate. See §R-alpha item 2 for
the chain and for what actually remains.] GIVEN that arena, the RATE is forced by
minimality:

  · A det = 1 integer automorphism has eigenvalues `λ, 1/λ` with `λ + 1/λ = trace
    ∈ ℤ`; hyperbolic ⟺ `|trace| > 2` ⟺ (integer) `|trace| ≥ 3`
    (`minimal_hyperbolic_int_trace`).
  · `φ²` is exactly the trace-3 eigenvalue: `(φ²)² − 3φ² + 1 = 0`
    (`phiSq_is_trace_three_root`), and `φ² > 2` (`phiSq_gt_two`).
  · MINIMALITY: any hyperbolic det-1 eigenvalue `λ > 1` with trace `≥ 3` satisfies
    `λ ≥ φ²` (`eigenvalue_ge_phiSq`). So the MINIMAL hyperbolic spectral radius is
    `φ²`, hence the minimal entropy is `log φ² = 2 log φ`
    (`minimal_generative_entropy`).

So `2 log φ` is not an arbitrary anchor: it is the UNIQUE minimal entropy of a
det = 1 hyperbolic integer automorphism — the smallest rate the quantized
generative dynamics can carry. Minimality (Principle XI) forces it.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import RET.Convergence.GL2ZMobiusOrbits

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.GenerativeRateMinimality

open RET.Convergence.GL2ZMobiusOrbits

/-! ## §1 — Hyperbolicity forces integer trace ≥ 3 -/

/-- **REAL.** The minimal hyperbolic integer trace is 3: a det = 1 integer
automorphism is hyperbolic iff `|trace| > 2`, and an integer `> 2` is `≥ 3`.

**On `ℤ` this statement is `h` itself** (`2 < t` *is* `3 ≤ t`), so the load-bearing
content is entirely the boundary `2` — why hyperbolicity begins there. That was
carried in this docstring as the classical `SL₂` criterion until 2026-09-01, when
`RadialBinaryCollapseIsTheTraceBoundary` derived it natively: `2` is the trace of
the *collapsed* radial binary `{1,1}`, `λ + λ⁻¹ − 2 = (λ−1)²/λ > 0` strictly off
collapse, and Move 5's non-triviality is what forbids the collapse. So `|trace| > 2`
is not imported here — it is Move 5 holding in the radial register. -/
theorem minimal_hyperbolic_int_trace (t : ℤ) (h : 2 < t) : 3 ≤ t := h

/-! ## §2 — φ² is the trace-3 eigenvalue, and φ² > 2 -/

/-- **REAL.** `φ² > 2` (since `φ² = φ + 1` and `φ > 1`). -/
theorem phiSq_gt_two : 2 < phi ^ 2 := by
  have := phi_sq; have := one_lt_phi; nlinarith [phi_sq, one_lt_phi]

/-- **REAL.** `φ²` is exactly the trace-3, det-1 eigenvalue: it satisfies the
characteristic equation `x² − 3x + 1 = 0` (equivalently `φ² + 1/φ² = 3`). -/
theorem phiSq_is_trace_three_root : (phi ^ 2) ^ 2 - 3 * phi ^ 2 + 1 = 0 := by
  -- φ⁴ = 3φ+2, 3φ² = 3φ+3, so φ⁴ − 3φ² + 1 = 0, all from φ² = φ + 1
  nlinarith [phi_sq]

/-! ## §3 — MINIMALITY: φ² is the minimal hyperbolic spectral radius -/

/-- **REAL — the forcing.** Any hyperbolic det-1 eigenvalue `λ > 1` whose trace
`t = λ + 1/λ` is `≥ 3` satisfies `λ ≥ φ²`. Hence the MINIMAL hyperbolic spectral
radius is `φ²`. (From `λ² − tλ + 1 = 0` and `t ≥ 3`: `λ² − 3λ + 1 ≥ 0`; with `φ²`
a root and `λ, φ² > 1`, this forces `λ ≥ φ²`.) -/
theorem eigenvalue_ge_phiSq (lam t : ℝ) (ht : 3 ≤ t) (hlam : 1 < lam)
    (hchar : lam ^ 2 - t * lam + 1 = 0) : phi ^ 2 ≤ lam := by
  -- λ² + 1 = t·λ ≥ 3λ, so λ² − 3λ + 1 ≥ 0
  have hq : lam ^ 2 - 3 * lam + 1 ≥ 0 := by nlinarith [hchar, ht, hlam]
  -- φ² satisfies the same quadratic; φ² > 2, λ > 1 ⇒ λ + φ² − 3 > 0 ⇒ λ ≥ φ²
  nlinarith [hq, phiSq_is_trace_three_root, hlam, phiSq_gt_two]

/-- **REAL.** The minimal hyperbolic entropy is `2 log φ`: `φ²` is the minimal
spectral radius (§3), so `log φ² = 2 log φ` is the minimal entropy — exactly the
shipped generative rate `geodesicLength`. The rate is FORCED by minimality, not
anchored. -/
theorem minimal_generative_entropy :
    geodesicLength = 2 * Real.log phi ∧
    geodesicLength = Real.log (phi ^ 2) := by
  refine ⟨rfl, ?_⟩
  have hphi : phi ≠ 0 := ne_of_gt (by linarith [one_lt_phi])
  rw [geodesicLength]
  rw [show phi ^ 2 = phi * phi by ring, Real.log_mul hphi hphi]
  ring

/-! ## §4 — The forcing, assembled -/

/-- **REAL (assembled).** `2 log φ` is the minimal hyperbolic entropy of a det-1
integer automorphism: the minimal trace is 3 (`minimal_hyperbolic_int_trace`),
`φ²` is the trace-3 eigenvalue and the minimal spectral radius
(`phiSq_is_trace_three_root` + `eigenvalue_ge_phiSq`), and its entropy is
`log φ² = 2 log φ = geodesicLength` (`minimal_generative_entropy`). GIVEN the
arena (det-1 integer automorphisms of the doubled phase circle), the rate is
forced by minimality — no longer a bare anchor. -/
theorem generative_rate_is_minimal_hyperbolic
    (lam t : ℝ) (ht : 3 ≤ t) (hlam : 1 < lam)
    (hchar : lam ^ 2 - t * lam + 1 = 0) :
    phi ^ 2 ≤ lam ∧ geodesicLength = Real.log (phi ^ 2) :=
  ⟨eigenvalue_ge_phiSq lam t ht hlam hchar, (minimal_generative_entropy).2⟩

/-! ## R-α verification

1. **What is FORCED (0-sorry).** §1–§4: among det-1 integer automorphisms
   (`SL₂(ℤ)`), hyperbolicity forces integer trace `≥ 3`; `φ²` is the trace-3
   eigenvalue (`(φ²)² − 3φ² + 1 = 0`) and the MINIMAL hyperbolic spectral radius
   (`eigenvalue_ge_phiSq`); its entropy is `log φ² = 2 log φ`. So the generative
   rate `2 log φ` is the minimal hyperbolic entropy — FORCED by minimality
   (Principle XI), converting `lambda0 := cExtracted` from anchor to minimum.

2. **The arena, DERIVED downstream (corrected 2026-09-08).** This item read *"a
   candidate route, not yet a theorem"*, and that sentence was quoted forward as a
   standing open by `TraceScalingAsHopfReturn`, `IntegrationCouplingDepthLadder`,
   `PhaseCouplingForcesOperator` and `ArenaIsTheTwoRegisterLattice`. It is a claim about *this module's* reach, and it
   decayed. Two independent chains derive the arena:

   * **forcing** — the doubled level `φ²` is two legs of Nothing's arrow, one rung on
     the depth ruler (`TheLegsForceTheDoubling`); `RankOneCarriesNoRate` computes a
     rank-one automorphism's entropy `0` and the doubled level's `2 log φ`. Then
     `GenerativeLinearityForcing.linearity_forced_by_no_privileged_point`: a
     self-map with position-independent increments (GPN-strong's operative form —
     no privileged point) that fixes the origin is additive, hence linear.
   * **dissolution** — `ArenaIsTheTwoRegisterLattice` runs the reframe-first gate on
     the *name* `SL₂(ℤ) ⟳ T²` and derives its four ingredients: two-dimensional
     (neither register mediates its own binary), rank-2 lattice (the rung and deck
     quanta, `ℝ`-independent — which is why the arena is a torus and not a
     cylinder), **integrality as a consequence** of carrying quanta to quanta, and
     `det = +1` from the *doubling* (`(±1)² = 1`) rather than from an orientation
     premise. `GenerationIsNotRegisterDiagonal` then forces off-diagonality.

   So "given the arena" is no longer a hypothesis this module leaves dangling.

3. **What actually remains**, stated where it lives rather than here. Premise (A) —
   generation ⟺ hyperbolicity — is **withdrawn**: it was never derived, and generation in RET is *contractive*, so the
   generative member of the pair `{φ², φ⁻²}` is `φ⁻²`. The minimality above is
   unaffected, the rate being the pair's separation and therefore the same read from
   either member (`TheGenuinePairHasAContractingMember.the_rate_is_direction_symmetric`).

   (B) — GPN-strong applied to *this* dynamics as "no privileged point" — is likewise
   **closed** (`TheShippedDynamicsHasNoPrivilegedPoint`): every shipped coupling face
   carries a multiplier law on the displacement register, a multiplier map has
   base-point-independent increments, and the origin it fixes is the weld, so both
   inputs to the linearity forcing are theorems rather than premises.
   `GenerationIsNotRegisterDiagonal` §5 names a further question in its own scope.

3. **Scope.** 0-sorry; the rate's minimality given the arena is now a theorem).
-/

#print axioms eigenvalue_ge_phiSq
#print axioms minimal_generative_entropy

end RET.Convergence.GenerativeRateMinimality
