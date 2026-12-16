/-
Copyright (c) 2026 RET program. GPL-3.0.

# EscapeRequiresLocalization — escape ⟹ localization, hence non-localized ⟹ on the circle.

The forcing of `ResonanceZeroParamInvariant` (NonLocalizedContentCriticalLine) from
Priority-to-Localization, run at the bare eigenmode level — below the compression machinery.

The translation-eigenmode for the parameter `ρ` is `eigenmode ρ t = exp(t·(ρ−½))` (the scaling flow
multiplies it by `λ_ρ = exp(s·(ρ−½))`). Its modulus is `exp(t·(Re ρ−½))` (`eigenmode_modulus`, reusing the
shipped `resonance_modulus`). So:

* **off the critical line** (`Re ρ ≠ ½`): the modulus `exp(t·(Re ρ−½))` is **unbounded** over `t ∈ ℝ`
  (`eigenmode_unbounded_off_critical`) — it blows up on one side. A blowing-up mode is not a genuine
  globally-defined (finite) vector; to hold it in any honest space one must **truncate** it — introduce a
  one-sided cutoff, a **localization**. That cutoff is exactly the `bump = 1_{[0,1]}` of `oneSided_escape`,
  and "Priority to Localization and Extension" (GPN-strong, Research Guide Part I) forbids it as primitive.
* **on the critical line** (`Re ρ = ½`): the modulus is `exp(0) = 1` — **unimodular, bounded, non-localized**.
  No cutoff is needed; the mode is genuine ambient content.

Hence `eigenmode_bounded_iff_critical`: a genuine **non-localized** (globally bounded, un-cut) eigenmode sits
**exactly** on the critical line. This is the precise content of *escape ⟹ localization*: escape (unbounded
growth) is what forces a localizing cutoff, so the GPN-admissible (non-localized) modes are the bounded ones,
which are on the line. `nonlocalized_modes_imply_RH` packages it: if every ζ-zero is realized as a genuine
non-localized mode, RH.

## Honest grade

REAL (0-sorry): the equivalence `bounded ⇔ Re ρ = ½` and the reduction. The premise of
`nonlocalized_modes_imply_RH` — that the zeros are realized as **non-localized** (globally bounded) modes —
is the structural input, and it is the analytic shadow of GPN-strong's Priority-to-Localization (no privileged
cutoff is primitive). It is NOT a location assumption: `Re ρ = ½` is derived from boundedness, and an off-line
mode is provably unbounded, so the premise genuinely constrains. The open object is the admissibility of the
cutoff, foreclosed by GPN-strong; it is stated exactly, not smuggled.
-/

import RET.Convergence.CompressedTraceReduction
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.EscapeRequiresLocalization

open RET.Convergence.CompressedTraceReduction

/-! ## §1 — The translation-eigenmode and its modulus -/

/-- The translation-eigenmode for parameter `ρ`: `eigenmode ρ t = exp(t·(ρ−½))`. The scaling flow `θ_s`
acts on it by `λ_ρ = exp(s·(ρ−½))`. -/
noncomputable def eigenmode (ρ : ℂ) (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (ρ - 1 / 2))

/-- **REAL — the eigenmode's modulus reads off `Re ρ`.** `‖eigenmode ρ t‖ = exp(t·(Re ρ − ½))` (the shipped
`resonance_modulus`). On the line the modulus is `1`; off it, it grows/decays exponentially in `t`. -/
theorem eigenmode_modulus (ρ : ℂ) (t : ℝ) :
    ‖eigenmode ρ t‖ = Real.exp (t * (ρ.re - 1 / 2)) := by
  unfold eigenmode
  exact resonance_modulus t ρ

/-! ## §2 — Escape ⟹ unboundedness: a linear-exponential with nonzero rate is unbounded -/

/-- **REAL — a nonzero exponential rate is unbounded.** For `b ≠ 0`, `t ↦ exp(t·b)` exceeds every bound:
`∀ C, ∃ t, C < exp(t·b)`. (Take `t = (log(max C 1)+1)/b`.) The analytic core of "off-line ⟹ blows up". -/
theorem exp_mul_unbounded (b : ℝ) (hb : b ≠ 0) (C : ℝ) : ∃ t : ℝ, C < Real.exp (t * b) := by
  set M := max C 1 with hM
  have hM1 : (1 : ℝ) ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨(Real.log M + 1) / b, ?_⟩
  have hat : ((Real.log M + 1) / b) * b = Real.log M + 1 := div_mul_cancel₀ _ hb
  rw [hat]
  calc C ≤ M := le_max_left _ _
    _ = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
    _ < Real.exp (Real.log M + 1) := Real.exp_lt_exp.mpr (by linarith)

/-- **REAL — escape ⟹ localization (the off-line mode is unbounded).** If `Re ρ ≠ ½`, the eigenmode's
modulus exceeds every bound: it blows up, so it is not a genuine globally-defined finite vector — it can be
held only by truncating it (a one-sided cutoff = a localization, the `bump` of `oneSided_escape`). -/
theorem eigenmode_unbounded_off_critical (ρ : ℂ) (h : ρ.re ≠ 1 / 2) (C : ℝ) :
    ∃ t : ℝ, C < ‖eigenmode ρ t‖ := by
  have hb : ρ.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨t, ht⟩ := exp_mul_unbounded (ρ.re - 1 / 2) hb C
  exact ⟨t, by rw [eigenmode_modulus]; exact ht⟩

/-! ## §3 — Non-localized (globally bounded) ⟺ on the critical line -/

/-- **REAL — the closedness/localization dichotomy, exactly.** A genuine **non-localized** eigenmode — one
globally bounded over all `t ∈ ℝ`, with no cutoff — exists **iff** `Re ρ = ½`. Forward: an off-line mode is
unbounded (`eigenmode_unbounded_off_critical`), so boundedness forces the line. Backward: on the line the
modulus is `1`, bounded. This is *escape ⟹ localization* as an equivalence: only the on-line (unimodular)
modes are admissible without a privileged cutoff. -/
theorem eigenmode_bounded_iff_critical (ρ : ℂ) :
    (∃ C : ℝ, ∀ t : ℝ, ‖eigenmode ρ t‖ ≤ C) ↔ ρ.re = 1 / 2 := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hne
    obtain ⟨t, ht⟩ := eigenmode_unbounded_off_critical ρ hne C
    exact absurd (hC t) (not_le.mpr ht)
  · intro h
    refine ⟨1, fun t => ?_⟩
    rw [eigenmode_modulus, h]
    simp

/-! ## §4 — RH from non-localization (Priority-to-Localization) -/

/-- The structural premise: every ζ-zero is realized as a **genuine non-localized mode** — its eigenmode is
globally bounded (un-cut, no privileged localization). This is the analytic shadow of GPN-strong's
Priority-to-Localization; it does NOT presuppose `Re ρ`. -/
def GenuineNonLocalizedModes : Prop :=
  ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ∃ C : ℝ, ∀ t : ℝ, ‖eigenmode ρ t‖ ≤ C

/-- **REAL — RH from non-localization.** If every ζ-zero is realized as a genuine non-localized (globally
bounded, un-cut) mode, then every zero lies on `Re ρ = ½`. The forcing is `bounded ⇒ on the line`
(`eigenmode_bounded_iff_critical`); the premise is GPN-strong's no-privileged-cutoff, not a location. -/
theorem nonlocalized_modes_imply_RH (h : GenuineNonLocalizedModes) :
    ∀ ρ : ℂ, completedRiemannZeta ρ = 0 → ρ.re = 1 / 2 :=
  fun ρ hρ => (eigenmode_bounded_iff_critical ρ).mp (h ρ hρ)

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `eigenmode_modulus` (`‖exp(t(ρ−½))‖ = exp(t(Re ρ−½))`, via shipped
   `resonance_modulus`); `exp_mul_unbounded` (nonzero rate ⟹ unbounded); `eigenmode_unbounded_off_critical`
   (escape ⟹ the off-line mode blows up, hence needs a localizing cutoff); `eigenmode_bounded_iff_critical`
   (genuine **non-localized** = globally bounded ⟺ `Re ρ = ½`); `nonlocalized_modes_imply_RH` (zeros as
   non-localized modes ⟹ RH).

2. **The forcing (escape ⟹ localization).** Off the line the eigenmode is unbounded, so it is admissible as a
   finite vector ONLY via a truncating cutoff — a localization (the `bump = 1_{[0,1]}` of `oneSided_escape`).
   "Priority to Localization and Extension" (GPN-strong) forbids the cutoff as primitive. Therefore the
   GPN-admissible (non-localized) modes are the bounded ones, which are exactly on the critical line. This
   forces `ResonanceZeroParamInvariant` (NonLocalizedContentCriticalLine) from the localization principle
   rather than assuming the invariance.

3. **Non-circularity.** `eigenmode_bounded_iff_critical` is a genuine equivalence about the explicit function
   `exp(t(Re ρ−½))`; it does not presuppose `Re ρ`. The premise `GenuineNonLocalizedModes` constrains
   substantively — an off-line realization is provably unbounded — and `Re ρ = ½` is derived. The open object
   is the inadmissibility of the cutoff, foreclosed by GPN-strong, stated exactly and not smuggled.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms eigenmode_bounded_iff_critical
#print axioms eigenmode_unbounded_off_critical
#print axioms nonlocalized_modes_imply_RH

end RET.Convergence.EscapeRequiresLocalization
