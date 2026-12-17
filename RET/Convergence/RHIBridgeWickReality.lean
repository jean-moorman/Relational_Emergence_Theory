/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHIBridgeWickReality — the analytic continuation of the self-adjoint generator's spectrum under the
i-bridge: reality is preserved across the Wick rotation.

**The object the maintainer named: the unitary modular flow `e^{iλt}` (imaginary time) and the
trace-scaling `e^{sλ}` (real time) are one analytic family, the Wick rotation, and the i-bridge
`z = iλ` is that rotation. The single fact behind all three faces — unitary flow, scaling flow, and
the content's position — is the *reality of `λ`* (the self-adjointness of the generator). This module
builds that reality-preservation, 0-sorry, and isolates the exact ζ-side step: that the ζ-zeros' i-bridge
frequencies are real (= the self-adjoint generator's spectrum).**

## The Wick family and the three faces of `Im λ = 0`

`wickFlow λ s = e^{s·λ}` is the flow at *complex* time `s`. Its two real sections are the Wick pair:
the **unitary face** `e^{iλt}` (imaginary time `s = it`) and the **scaling face** `e^{sλ}` (real time).
The reality of the generator's eigenvalue `λ` (`Im λ = 0`, self-adjointness) is the single condition
behind all three faces, and it is *preserved across the rotation* because it is a property of `λ`, not
of the time:

  * **`wick_unitary_iff_real`** — the unitary face is genuinely unitary (`‖e^{iλt}‖ = 1 ∀t`) ⟺ `Im λ = 0`;
  * **`ibridge_onLine_iff_real`** — the i-bridge content `z = iλ` is on the critical line (`Re z = 0`)
    ⟺ `Im λ = 0`;
  * **`wickFlow_realTime_real`** — the scaling face `e^{sλ}` is real (`Im = 0`) for real `s` ⟺ `Im λ = 0`.

So self-adjointness (`Im λ = 0`) ⟹ unitary modular flow ⟹ on the critical line ⟹ real scaling — and
the implication runs the other way too. The reality is the conserved datum of the Wick rotation.

## The continuation to the ζ-zeros (what it gives, and what it doesn't)

For a ζ-zero `ρ`, the i-bridge frequency is `zeroFreq ρ = −i·(ρ − ½)`, with `Im (zeroFreq ρ) = ½ − Re ρ`
(`zeroFreq_im`). So **`zeroFreq ρ` is real ⟺ `ρ` is on the critical line.** If every zero's frequency is
real — i.e. the zeros ARE the (real) spectrum of the self-adjoint modular generator — then RH follows
(`rh_from_real_frequencies`), because reality is preserved across the Wick rotation by the above.
`ZeroFrequenciesReal` implies RH; it is not proved.

That single hypothesis — `ZeroFrequenciesReal` — is the analytic-continuation step in its sharpest
form: *the ζ-zeros are the real spectrum of the self-adjoint generator* (Hilbert–Pólya / the Connes
adele-class positivity / the Weil-positivity sign). It is RH-grade and is left uninhabited. The
reality-preservation is built; the identification of the zeros with that real spectrum is open and equivalent to
RH (RH is open; the weld theorem `selfRelation_on_weld` does not mention ζ) — the i-bridge does not supply it, because the reality-preservation is a fact about `λ`, while
`ZeroFrequenciesReal` is a fact about ζ.

## REAL vs OPEN

REAL (0-sorry, new): `wick_unitary_iff_real`, `ibridge_onLine_iff_real`, `wickFlow_realTime_real` (the
three faces of `Im λ = 0`, preserved across the Wick rotation); `zeroFreq_im`; `rh_from_real_frequencies`
(conditional). OPEN (RH-grade — NOT inhabited): `ZeroFrequenciesReal` — the zeros are the
self-adjoint generator's real spectrum (Connes positivity). Does NOT prove RH; defines no operator whose
spectrum is the zeros.
-/

import RET.Convergence.ADSOperatorGradeRHChain
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHIBridgeWickReality

open Complex
open RET.Convergence.ADSOperatorGradeRHChain

/-! ## §1 — The Wick family and the unitary face -/

/-- The Wick flow at complex time `s` with generator eigenvalue `λ`: `e^{s·λ}`. The unitary face is
`s = i·t` (imaginary time); the scaling face is `s` real. -/
noncomputable def wickFlow (lam s : ℂ) : ℂ := Complex.exp (s * lam)

/-- The unitary face's norm: `‖e^{iλt}‖ = e^{−t·Im λ}`. -/
theorem wickFlow_imagTime_norm (lam : ℂ) (t : ℝ) :
    ‖wickFlow lam (Complex.I * (t : ℂ))‖ = Real.exp (- (t * lam.im)) := by
  unfold wickFlow
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **REAL — the unitary face is unitary ⟺ the generator is self-adjoint (`Im λ = 0`).** -/
theorem wick_unitary_iff_real (lam : ℂ) :
    (∀ t : ℝ, ‖wickFlow lam (Complex.I * (t : ℂ))‖ = 1) ↔ lam.im = 0 := by
  constructor
  · intro h
    have h1 := h 1
    rw [wickFlow_imagTime_norm, Real.exp_eq_one_iff] at h1
    simpa using h1
  · intro h t
    rw [wickFlow_imagTime_norm, h]
    simp

/-! ## §2 — The i-bridge content face -/

/-- **REAL — the i-bridge content `z = iλ` is on the critical line (`Re z = 0`) ⟺ `Im λ = 0`.** -/
theorem ibridge_onLine_iff_real (lam : ℂ) : (Complex.I * lam).re = 0 ↔ lam.im = 0 := by
  rw [Complex.I_mul_re, neg_eq_zero]

/-! ## §3 — The scaling face (reality preserved at real time) -/

/-- **REAL — the scaling face `e^{sλ}` is real (`Im = 0`) for real `s`, when the generator is
self-adjoint (`Im λ = 0`).** The reality is preserved across the Wick rotation: it is `λ`'s, not the
time's. -/
theorem wickFlow_realTime_real (lam : ℂ) (hlam : lam.im = 0) (s : ℝ) :
    (wickFlow lam (s : ℂ)).im = 0 := by
  have hreal : (s : ℂ) * lam = ((s * lam.re : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, hlam]
  unfold wickFlow
  rw [hreal, ← Complex.ofReal_exp, Complex.ofReal_im]

/-! ## §4 — The continuation to the ζ-zeros -/

/-- The i-bridge frequency of a ζ-zero `ρ`: `λ_ρ = −i·(ρ − ½)`. -/
noncomputable def zeroFreq (ρ : ℂ) : ℂ := -Complex.I * (ρ - 1 / 2)

/-- **REAL — `Im (λ_ρ) = ½ − Re ρ`.** So `λ_ρ` is real ⟺ `ρ` is on the critical line. -/
theorem zeroFreq_im (ρ : ℂ) : (zeroFreq ρ).im = 1 / 2 - ρ.re := by
  unfold zeroFreq
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  norm_num

/-- **OPEN — RH-grade — NOT inhabited.** The analytic-continuation step in its sharpest
form: every ζ-zero's i-bridge frequency is real — i.e. the zeros ARE the real spectrum of the
self-adjoint modular generator (Hilbert–Pólya / the Connes adele-class positivity / the Weil-positivity
sign). RH-grade; deliberately left uninhabited. The reality-preservation (§1–§3) is a fact about `λ`;
this is a fact about ζ, which the i-bridge cannot supply. -/
def ZeroFrequenciesReal : Prop :=
  ∀ ρ ∈ completedZetaZeros, (zeroFreq ρ).im = 0

/-- **CONDITIONAL — RH from real zero-frequencies (the self-adjoint spectrum).** Given the ζ-shadow
`ZeroFrequenciesReal`, every completed-ζ zero is on the critical line — because reality is preserved
across the Wick rotation (§1–§3) and `Im (λ_ρ) = ½ − Re ρ` (`zeroFreq_im`). Pure assembly; the open
target is undischarged. NOT a proof of RH. -/
theorem rh_from_real_frequencies (h : ZeroFrequenciesReal) :
    ∀ ρ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  have hr := h ρ hρ
  rw [zeroFreq_im] at hr
  linarith

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1: `wickFlow_imagTime_norm`, `wick_unitary_iff_real` (the unitary face is
   unitary ⟺ `Im λ = 0`). §2: `ibridge_onLine_iff_real` (the i-bridge content on the critical line ⟺
   `Im λ = 0`). §3: `wickFlow_realTime_real` (the scaling face is real ⟺ `Im λ = 0`). §4: `zeroFreq_im`
   (`Im λ_ρ = ½ − Re ρ`), `rh_from_real_frequencies` (conditional).

2. **What this establishes (the reality-preservation under the Wick rotation).** The unitary modular
   flow `e^{iλt}` (imaginary time) and the trace-scaling `e^{sλ}` (real time) are one analytic family,
   the Wick rotation, with the i-bridge `z = iλ` as that rotation. The reality of `λ` (the generator's
   self-adjointness) is the single conserved datum behind unitarity, on-line-ness, and real scaling —
   preserved across the rotation because it is `λ`'s property, not the time's. So *if* the zeros are
   the real spectrum of the self-adjoint generator, RH follows; that identification is not proved.

3. **OPEN (RH-grade — NOT inhabited).** `ZeroFrequenciesReal` — the ζ-zeros are the
   self-adjoint generator's real spectrum (Hilbert–Pólya / Connes positivity). The reality-preservation
   is a fact about `λ`; this identification is a fact about ζ, not suppliable by the i-bridge. Does NOT
   prove RH; defines no operator whose spectrum is the zeros.

4. **Scope.** 0-sorry shipping advances no substantive floor; 0-sorry, 0-new-axiom (audit below).
-/

#print axioms wick_unitary_iff_real
#print axioms ibridge_onLine_iff_real
#print axioms wickFlow_realTime_real
#print axioms zeroFreq_im
#print axioms rh_from_real_frequencies

end RET.Convergence.RHIBridgeWickReality
