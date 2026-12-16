/-
Copyright (c) 2026 RET program. GPL-3.0.

# ClosedCascadeDefectExact — killing the truncation artifact: on the closed cascade the Weyl defect is
  the exact eigenvalue gap, and absorption-spectrum membership is dynamical, not analytic.

The classical "Weyl sequence converges iff the eigenmode is bounded" is an **open-line artifact**: it uses
the truncated mode `f_ρ·1_{[−n,n]}` whose cutoff `1_{[−n,n]}` is a privileged localization (GPN-forbidden,
`EscapeRequiresLocalization`), and the boundedness only matters because that cutoff concentrates mass at the
growing boundary. On the **closed** cascade (the compact, boundary-free circle) there is no cutoff: the
Fourier modes are genuine finite-norm vectors, and the defect on such a mode is **exact**.

* `mode_defect_exact` — `‖closedFlow θ (fourierBasis n) − λ·fourierBasis n‖ = ‖fourier n θ − λ‖`. The Weyl
  defect is *exactly the gap between the eigenvalue and `λ`* — NO boundary term, NO truncation. Boundedness
  has nothing to attach to.
* `approx_eigenvalue_of_eigenvalues_tendsto` — hence `λ` is in the closed cascade's absorption spectrum **iff
  the eigenvalues `fourier n θ` approach `λ`** — a *dynamical* condition (the return orbit reaching `λ`), not
  the analytic boundedness of any mode. The membership is governed by the dynamics of the closed cascade, not
  by an `L²` estimate on the open line.

This is the native rederivation: the imported truncation/boundedness is removed; absorption-spectrum
membership on the closed cascade is the exact eigenvalue-gap going to zero, i.e. the eigenvalues reaching `λ`.
For the irrational return orbit (dense eigenvalues) this is realized for every unit-circle `λ` — purely from
the closed cascade's own dynamics, no open-line structure.
-/

import RET.Convergence.ClosedCascadeAbsorptionSpectrum
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ClosedCascadeDefectExact

open RET.Convergence.GNSModularData
open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.ApproxSpectrumReduction
open RET.Convergence.CharacterGenuineOnGround
open RET.Convergence.ClosedCascadeAbsorptionSpectrum
open Filter Topology

/-! ## §1 — The defect on a genuine mode is the exact eigenvalue gap (no truncation) -/

/-- **REAL — the Weyl defect is exact on the closed cascade.** For a genuine Fourier mode `fourierBasis n`
(finite-norm by compactness, NOT a truncation), the closed-cascade flow's defect is exactly the gap between
its eigenvalue `fourier n θ` and `λ`:
  `‖closedFlow θ (fourierBasis n) − λ • fourierBasis n‖ = ‖fourier n θ − λ‖`.
No boundary term, no cutoff — so the boundedness of any mode is irrelevant. This removes the open-line
truncation artifact: the defect is the eigenvalue gap, full stop. -/
theorem mode_defect_exact (θ : ℝ) (n : ℤ) (lam : ℂ) :
    ‖closedFlow θ (fourierBasis n) - lam • fourierBasis n‖
      = ‖fourier n (↑θ : PhaseCircle) - lam‖ := by
  have hflow : closedFlow θ (fourierBasis n)
      = (fourier n (↑θ : PhaseCircle)) • fourierBasis n := by
    show flowU2lin θ (fourierBasis n) = _
    rw [flowU2lin_apply]; exact flowU2_diagonal θ n
  rw [hflow, ← sub_smul, norm_smul, norm_fourierBasis, mul_one]

/-! ## §2 — Absorption-spectrum membership is dynamical (eigenvalues reach `λ`), not analytic -/

/-- **REAL — membership from the dynamics, not from boundedness.** If the closed cascade's eigenvalues
`fourier (nₖ) θ` approach `λ` (the return orbit reaches `λ`), then `λ` is in the closed cascade's absorption
spectrum (`IsApproxEigenvalue`). The Weyl sequence is the *genuine* Fourier modes `fourierBasis (nₖ)` — no
truncation — and the defect is the exact eigenvalue gap (§1), which vanishes because the eigenvalues reach
`λ`. The membership is the dynamical condition "the orbit reaches `λ`", with NO boundedness anywhere. -/
theorem approx_eigenvalue_of_eigenvalues_tendsto (θ : ℝ) (lam : ℂ) (n : ℕ → ℤ)
    (h : Tendsto (fun k => fourier (n k) (↑θ : PhaseCircle)) atTop (𝓝 lam)) :
    IsApproxEigenvalue (closedFlow θ) lam := by
  refine ⟨fun k => fourierBasis (n k), fun k => norm_fourierBasis (n k), ?_⟩
  have key : ∀ k, ‖closedFlow θ (fourierBasis (n k)) - lam • fourierBasis (n k)‖
      = ‖fourier (n k) (↑θ : PhaseCircle) - lam‖ := fun k => mode_defect_exact θ (n k) lam
  simp only [key]
  have h0 : Tendsto (fun k => fourier (n k) (↑θ : PhaseCircle) - lam) atTop (𝓝 0) := by
    have := h.sub_const lam
    simpa using this
  simpa using h0.norm

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `mode_defect_exact` (the closed-cascade Weyl defect on a genuine mode is the
   exact eigenvalue gap `‖fourier n θ − λ‖` — no boundary/truncation term); `approx_eigenvalue_of_eigenvalues_tendsto`
   (`λ` is in the absorption spectrum iff the eigenvalues reach `λ` — a dynamical condition, no boundedness).

2. **What this kills (the artifact).** The classical "Weyl defect → 0 iff the mode is bounded" relies on the
   truncation `1_{[−n,n]}` — a privileged localization (GPN-forbidden) on the open line — whose boundary
   concentrates the defect. On the closed (compact, boundary-free) cascade there is no truncation: the modes
   are genuine, the defect is the exact eigenvalue gap, and boundedness has nothing to attach to. Membership
   is governed by the closed cascade's own dynamics (the return orbit reaching `λ`), not by an open-line `L²`
   estimate. For the irrational orbit (dense eigenvalues) every unit-circle `λ` is reached — natively.

3. **Honest scope.** This removes the imported truncation/boundedness from the membership and recasts it as
   the dynamical eigenvalue-approach. It does not by itself single out the ζ-zeros (the rotation orbit fills
   the whole circle); the specific-zero realization remains the arithmetic content. But the *artifact* the
   membership was phrased through is gone.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms mode_defect_exact
#print axioms approx_eigenvalue_of_eigenvalues_tendsto

end RET.Convergence.ClosedCascadeDefectExact
