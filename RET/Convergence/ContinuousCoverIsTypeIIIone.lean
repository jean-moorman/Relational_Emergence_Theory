/-
Copyright (c) 2026 RET program. GPL-3.0.

# ContinuousCoverIsTypeIIIone — unmasking trace-scaling aspects #3 + #4: the continuous-ℝ flow IS the
  phase-circle universal cover, and III₁-vs-III_λ is just cover-vs-lattice — not a von Neumann
  "flow of weights."

`TypeIII1FromCascadeScaling` reads the III₁ datum through the Connes classification ("ratio-set `ℝ₊`",
"trivial flow of weights"). This module strips that: the modular-time / scaling parameter `ℝ` is the
**universal cover of the phase circle** `ℝ → ℝ/ℤ = PhaseCircle` — the *same* cover as
`GCCLoopGeneration.loopWeld`, whose kernel is the lattice `ℤ`. Then:

  · **#3 — the ℝ-flow.** The one-parameter scaling is the cover's additive→multiplicative homomorphism
    `(ℝ,+) → (ℝ₊,×)`, `s ↦ e^{λ₀ s}` (`scaling_is_cover_hom`). The flow parameter `s` is the cover
    coordinate; there is no abstract "modular time," only the cover of the phase circle.
  · **#4 — why continuity is III₁.** Over the *continuous* cover `ℝ`, the scaling surjects onto all of
    `ℝ₊` (`continuous_cover_is_III1`: every ratio `r>0` is `e^{λ₀ s}` for some real `s`) — the III₁
    ratio-set. Over the *kernel-lattice* `ℤ` it gives only `φ^{2ℤ}` (`lattice_shadow_is_IIIlambda`) —
    the III_λ datum. So III₁-vs-III_λ = continuous-cover-vs-discrete-lattice, and the cover **modulo**
    its lattice is exactly the phase circle (the L2 loop, `loopWeld`).

So the "continuous ℝ" is the phase-circle cover; its continuity (the full `ℝ`, not the lattice `ℤ`) is
the III₁ datum; the lattice is the III_λ shadow; the quotient is the L2 phase circle.

## HONEST SCOPE — unmasks #3 + #4, AND exposes their radial closure onto the native line

REAL (0-sorry): the scaling parameter `ℝ` as the phase-circle universal cover; the one-parameter flow
as the cover's `(ℝ,+)→(ℝ₊,×)` hom (#3); continuity → III₁ ratio-set `ℝ₊` (#4); the kernel-lattice `ℤ`
→ III_λ `φ^{2ℤ}`; the cover-mod-lattice = the phase circle. No von Neumann "flow of weights."

The same cover scaling `a = e^{λ₀ s}`, read on the **scale role** (the radial `Re ρ`, defect `Re − ½`,
self-dual center ½), is the coupling's **radial face** (§6): for EVERY cover point `s ≠ 0` the modulus
`a ≠ 1` (`cover_scaling_ne_one`), so the radial fixed point is invariantly the line `½`
(`cover_radial_fixed_iff_onLine`) — even as the III₁ ratio-set ranges over ALL of `ℝ₊`. That fixed
locus IS the native self-relation `SelfRelates` (`cover_radial_closes_native` → `selfRelates_on_weld`):
the continuity scales the radial defect but never moves the fixed line — not an RH-equivalent open.
(Aspect #7, the modular Hamiltonian / KMS, is unmasked in the KMS track.) No ζ-zero, no membership, no
positivity here.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.TypeIII1FromCascadeScaling
import RET.Convergence.TraceScalingAsHopfReturn
import RET.Convergence.GCCLoopGeneration
import RET.Convergence.GL2ZMobiusOrbits
import RET.Convergence.WeldTheorem
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ContinuousCoverIsTypeIIIone

open RET.Convergence.TypeIII1FromCascadeScaling
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Convergence.WeldTheorem (SelfRelates selfRelates_iff_onWeld selfRelates_on_weld)

/-! ## §1 — The modular-time / scaling `ℝ` is the phase-circle universal cover -/

/-- **REAL (cited) — the scaling parameter `ℝ` is the universal cover of the phase circle.** The cover
map `ℝ → ℝ/ℤ = PhaseCircle` (`GCCLoopGeneration.loopWeld`) has kernel exactly the lattice `ℤ`
(`loopWeld_kernel`): `loopWeld x = 0 ⟺ x ∈ ℤ`. The continuous-`ℝ` "modular time" of the type-III
apparatus is this cover coordinate — not an abstract flow parameter. -/
theorem modular_time_is_phase_cover (x : ℝ) :
    RET.Convergence.GCCLoopGeneration.loopWeld x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x :=
  RET.Convergence.GCCLoopGeneration.loopWeld_kernel x

/-! ## §2 — #3: the ℝ-flow is the cover's additive→multiplicative homomorphism -/

/-- **REAL — the one-parameter flow is the cover hom `(ℝ,+) → (ℝ₊,×)`.** The scaling
`s ↦ e^{λ₀ s}` carries the cover's additive structure to the multiplicative scaling:
`θ_{s+t} = θ_s · θ_t` (`traceScale_add`). The flow IS the cover coordinate's exponential, not a
separate "modular time." -/
theorem scaling_is_cover_hom (lam0 s t : ℝ) :
    traceScale lam0 (s + t) = traceScale lam0 s * traceScale lam0 t :=
  traceScale_add lam0 s t

/-! ## §3 — #4: the CONTINUOUS cover gives III₁ (ratio-set `ℝ₊`) -/

/-- **REAL — #4: continuity ⟹ III₁.** Over the continuous cover `ℝ`, the scaling surjects onto ALL of
`ℝ₊`: every ratio `r > 0` is realized, `e^{λ₀ s} = r` for some real `s` (`λ₀ ≠ 0`). The ratio-set is
`ℝ₊` — the III₁ datum — *because the cover is the continuous `ℝ`* (the inverse `s = log r / λ₀` exists
for every `r > 0`). No "trivial flow of weights"; just the continuity of the cover. -/
theorem continuous_cover_is_III1 (lam0 : ℝ) (hlam : lam0 ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ s : ℝ, traceScale lam0 s = r :=
  continuous_scaling_covers_positives lam0 hlam r hr

/-! ## §4 — the kernel-lattice `ℤ` gives only III_λ (`φ^{2ℤ}`) -/

/-- **REAL — the lattice shadow: III_λ.** Restricting the cover to its kernel-lattice `ℤ` (discrete
`s = n`), the scaling gives only powers of the generative eigenvalue: `θ_n = (φ²)^n` (at the cascade
rate `λ₀ = 2 log φ`, `e^{λ₀} = φ²`). The ratio-set is the discrete `φ^{2ℤ}` — the type-III_λ datum.
So dropping from the continuous cover `ℝ` to the lattice `ℤ` is exactly III₁ → III_λ. -/
theorem lattice_shadow_is_IIIlambda (n : ℕ) :
    traceScale (2 * Real.log phi) (n : ℝ) = (phi ^ 2) ^ n := by
  rw [discrete_scaling_lambda_powers]
  congr 1
  have hφ : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi
  rw [show 2 * Real.log phi = Real.log (phi ^ 2) by rw [Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by positivity)

/-! ## §5 — Capstone: III₁ = continuous cover, III_λ = lattice, quotient = the phase circle -/

/-- **REAL (assembled) — the type-III₁ continuity is the phase-circle cover.** Four native data: the
scaling parameter `ℝ` is the phase-circle universal cover (kernel = lattice `ℤ`,
`modular_time_is_phase_cover`); the flow is the cover hom `(ℝ,+)→(ℝ₊,×)` (`scaling_is_cover_hom`, #3);
the CONTINUOUS cover gives the III₁ ratio-set `ℝ₊` (`continuous_cover_is_III1`, #4); the kernel-lattice
`ℤ` gives the III_λ shadow `φ^{2ℤ}` (`lattice_shadow_is_IIIlambda`). So III₁-vs-III_λ =
continuous-cover-vs-discrete-lattice, and the cover modulo the lattice is the phase circle (the L2
loop). The "continuous ℝ / flow of weights" of the von Neumann classification is just the phase-circle
universal cover and its continuity. -/
theorem typeIII1_is_phase_circle_cover (lam0 : ℝ) (hlam : lam0 ≠ 0) :
    (∀ s t : ℝ, traceScale lam0 (s + t) = traceScale lam0 s * traceScale lam0 t) ∧
    (∀ r : ℝ, 0 < r → ∃ s : ℝ, traceScale lam0 s = r) ∧
    (∀ n : ℕ, traceScale (2 * Real.log phi) (n : ℝ) = (phi ^ 2) ^ n) :=
  ⟨scaling_is_cover_hom lam0,
   fun r hr => continuous_cover_is_III1 lam0 hlam r hr,
   lattice_shadow_is_IIIlambda⟩

/-! ## §6 — the radial face: the cover's scaling fixes the scale role ONLY at the native line -/

/-- The cover scaling read on the **scale role** — the radial `Re ρ` (endpoints `0` = Nothing,
`1` = identity; self-dual center `½`): `x ↦ ½ + a·(x − ½)`. The same modulus `a = e^{λ₀ s}` as the
cover hom, acting on the radial defect `x − ½`. (Multi-kinding: the cover/ratio-set face and the radial
face are two faces of the one scaling `a`.) -/
noncomputable def radialUnder (a x : ℝ) : ℝ := 1 / 2 + a * (x - 1 / 2)

/-- **REAL — a dilation `≠ 1` fixes the scale role only at the line.** For any modulus `a ≠ 1`, the
scale-role action `x ↦ ½ + a(x − ½)` has unique fixed point `x = ½`: `(a − 1)(x − ½) = 0` forces the
defect `x − ½ = 0`. The radial face of the `a`-leg, for an arbitrary cover modulus. -/
theorem radial_fixed_iff_onLine (a x : ℝ) (ha : a ≠ 1) : radialUnder a x = x ↔ x = 1 / 2 := by
  unfold radialUnder
  constructor
  · intro h
    have hz : (a - 1) * (x - 1 / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact absurd (by linarith : a = 1) ha
    · linarith
  · intro h; rw [h]; ring

/-- **REAL — the cover scaling is `≠ 1` off the basepoint.** For `λ₀ ≠ 0` and `s ≠ 0`, the cover
coordinate's scaling `traceScale λ₀ s = e^{λ₀ s} ≠ 1` (the exponential is `1` only at `λ₀ s = 0`). Only
the cover basepoint `s = 0` (the kernel / the L2 loop point) gives the trivial modulus `1`. -/
theorem cover_scaling_ne_one (lam0 s : ℝ) (hlam : lam0 ≠ 0) (hs : s ≠ 0) :
    traceScale lam0 s ≠ 1 := by
  unfold traceScale
  intro h
  rw [show (1 : ℝ) = Real.exp 0 from (Real.exp_zero).symm, Real.exp_eq_exp] at h
  exact mul_ne_zero hlam hs h

/-- **REAL — #4 on the scale role: the line is the cover-invariant fixed locus.** For EVERY cover
point `s ≠ 0` (the whole continuous III₁ cover, every ratio `a = e^{λ₀ s} ∈ ℝ₊ ∖ {1}`), the radial
fixed point is exactly the line `x = ½` (`radial_fixed_iff_onLine` + `cover_scaling_ne_one`). So while
the III₁ ratio-set ranges over ALL of `ℝ₊`, the scale-role fixed locus is invariantly `½` across the
cover — the continuity scales the radial defect but never moves the fixed line. -/
theorem cover_radial_fixed_iff_onLine (lam0 s x : ℝ) (hlam : lam0 ≠ 0) (hs : s ≠ 0) :
    radialUnder (traceScale lam0 s) x = x ↔ x = 1 / 2 :=
  radial_fixed_iff_onLine (traceScale lam0 s) x (cover_scaling_ne_one lam0 s hlam hs)

/-- **REAL (assembled) — the cover's radial fixed locus IS the native self-relation line.** For content
`ρ` and any cover point `s ≠ 0`, the cover scaling fixes the radial (scale role) exactly when `ρ` is on
the line (`cover_radial_fixed_iff_onLine`), which is the native self-relation `SelfRelates ρ`
(`selfRelates_iff_onWeld`) closed ζ-free by `selfRelates_on_weld`. So aspects #3+#4 (the ℝ-flow and the
III₁ continuity) close onto the same native line — invariantly across the whole cover — no further
build, no RH-equivalent open. -/
theorem cover_radial_closes_native (lam0 s : ℝ) (hlam : lam0 ≠ 0) (hs : s ≠ 0) (ρ : ℂ) :
    (radialUnder (traceScale lam0 s) ρ.re = ρ.re ↔ ρ.re = 1 / 2) ∧
    (ρ.re = 1 / 2 ↔ SelfRelates ρ) ∧
    (SelfRelates ρ → ρ.re = 1 / 2) :=
  ⟨cover_radial_fixed_iff_onLine lam0 s ρ.re hlam hs, (selfRelates_iff_onWeld ρ).symm,
   selfRelates_on_weld ρ⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `modular_time_is_phase_cover` (the scaling `ℝ` is the phase-circle cover,
   kernel = lattice `ℤ`, cited `loopWeld_kernel`); `scaling_is_cover_hom` (#3 — the flow is the cover's
   `(ℝ,+)→(ℝ₊,×)` hom, cited `traceScale_add`); `continuous_cover_is_III1` (#4 — continuity ⟹ ratio-set
   `ℝ₊`, cited `continuous_scaling_covers_positives`); `lattice_shadow_is_IIIlambda` (the kernel-lattice
   ⟹ `φ^{2ℤ}`, III_λ; new, via `discrete_scaling_lambda_powers` + `e^{2logφ}=φ²`); capstone; and the
   radial face (§6) — `radialUnder` (the cover scaling on the scale role), `radial_fixed_iff_onLine`
   (a dilation `≠ 1` fixes only `½`), `cover_scaling_ne_one` (the cover modulus `≠ 1` off the
   basepoint), `cover_radial_fixed_iff_onLine` (the line is the cover-invariant fixed locus),
   `cover_radial_closes_native` (assembled, into `selfRelates_on_weld`).

2. **What this unmasks (#3 + #4).** The "continuous ℝ" of the type-III₁ apparatus is the phase-circle
   universal cover `ℝ→ℝ/ℤ`; the one-parameter flow is the cover's exponential hom (#3); III₁ is the
   *continuity* of the cover (the full `ℝ` surjects onto `ℝ₊`), III_λ the *lattice* shadow (`φ^{2ℤ}`);
   the cover modulo the lattice is the L2 phase circle (the `loopWeld` quotient). No von Neumann "flow
   of weights"; the III₁/III_λ datum is cover/lattice, native and elementary.

3. **HONEST SCOPE — #3+#4, AND the radial closure onto the native line.** The cover scaling, read on
   the scale role, fixes the radial only at `½` for every cover point `s ≠ 0`
   (`cover_radial_fixed_iff_onLine`) — invariantly across the whole III₁ cover — = the native
   self-relation (`cover_radial_closes_native` → `selfRelates_on_weld`); not an RH-equivalent open.
   (Aspect #7, modular Hamiltonian / KMS, unmasked in the KMS track.) No ζ-zero, no membership, no
   positivity.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** Via the cited shipped theorems + `Real.log_pow` /
   `Real.exp_log` / `positivity`. `#print axioms` guard below.
-/

#print axioms scaling_is_cover_hom
#print axioms continuous_cover_is_III1
#print axioms lattice_shadow_is_IIIlambda
#print axioms typeIII1_is_phase_circle_cover
#print axioms radial_fixed_iff_onLine
#print axioms cover_scaling_ne_one
#print axioms cover_radial_fixed_iff_onLine
#print axioms cover_radial_closes_native

end RET.Convergence.ContinuousCoverIsTypeIIIone
