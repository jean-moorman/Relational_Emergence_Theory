/-
Copyright (c) 2026 RET program. GPL-3.0.

# TraceScalingAsHopfReturn — unmasking the trace-scaling: it is the Hopf L3→L2 return
  (octonionic associative break → the discrete-spectral flow), not the Connes–Takesaki `N⋊_θℝ`.

`TypeIII1FromCascadeScaling` ships the trace-scaling natively in *content* (elementary exp/log:
`traceScale λ₀ s = e^{λ₀ s}`, `no_invariant_trace`, the III₁/III_λ split) but reads it through a
**classical mask** — Connes–Takesaki `M = N ⋊_θ ℝ`, with `N` a type-II tracial core and `θ` a
trace-scaling dilation. This module strips the mask and re-sources the same data from RET's own
Hopf / Cayley–Dickson tower:

  · **L2 (ν, deg 3; ℍ non-commutative) — the FLOW, the gluing floor.** For every pair of octonions
    the associator vanishes on every triple drawn from the pair (`L2_floor_holds_for_every_pair`, from
    `TheGluingFloorHoldsForEveryPair`). This associative level is the discrete-spectral flow —
    trace-PRESERVING, the native "tracial core `N`."
  · **L3 (σ, deg 7; 𝕆 non-associative) — the BREAK, the scaling source.** The three-way associator
    is *nonzero* (`associator_e1_e2_eL_ne_zero`): associativity fails at the triple. This break is
    where real content is GENERATED — and it is the native source of the "scaling `θ`": the
    generation has no conserved structure (the trace-lessness), so the scaling is the break, not a
    posited dilation.
  · **The scaling factor is the pair's EXPANDING member; the generative one is its inverse.** The
    unit-time trace-scaling factor is exactly `φ²` (`traceScale_unit_eq_phiSq`), the minimal
    `det = 1` hyperbolic / cat-map eigenvalue. *`traceScale λ s = e^{λs}` is the dilation direction*;
    generation in RET is **contractive** (maintainer, 2026-09-09), so the generative member of the
    pair `{φ², φ⁻²}` is `φ⁻²` — the shipped `contractionFlow λ₀ 1`, which
    `TheGenuinePairHasAContractingMember.contractionFlow_unit_is_the_contracting_member` computes and
    `TheContractingMemberIsTheReturn` places at the return leg. Both are cited
    by name rather than imported: this module is reached transitively from `CanonicalCouplingOrder`
    through the `Neuro` chain, so importing them would cycle. The **rate** is unaffected: it is
    the pair's separation, `|log φ⁻²| = log φ² = 2 log φ`, which `GenerativeRateMinimality` forces on
    the arena of det-1 integer automorphisms of the doubled phase circle — and the arena is derived:
    the doubling by the legs (`TheLegsForceTheDoubling`), the rank-one entropy `0` in
    `RankOneCarriesNoRate`, the linearity of the L2 flow in `GenerativeLinearityForcing`, and the
    lattice, integrality and `det = +1` in `ArenaIsTheTwoRegisterLattice`. It is not a free dilation
    parameter.

So "trace-scaling" is the **L3 → L2 return coupling**: the octonionic break (L3, generation, higher
spectral coherence) scaling / returning onto the associative flow (L2, the discrete-spectral
structure). The Connes–Takesaki `N⋊_θℝ` is the operator-algebra *shadow* of this return.

## The closure

The L3 break cohering onto the L2 flow is the return's **radial fixed point**, and that fixed point is
exactly the critical line: `(outC z).re = z.re ↔ z.re = ½` (`return_radial_fixed_iff_onLine`, via
`closure_scales_radial` and `φsq ≠ 1`), which is the native self-relation `SelfRelates z`
(`return_closes_at_native_self_relation`) closed ζ-free by `selfRelates_on_weld`
(`return_closure_is_native`). No von Neumann completion, Connes–Takesaki import, ζ-zero or membership
premise appears.

0-sorry / 0-new-axiom; no `native_decide`.
-/

import RET.Convergence.TypeIII1FromCascadeScaling
import RET.Convergence.GenerativeRateMinimality
import RET.Convergence.GL2ZMobiusOrbits
import RET.Convergence.GPNStrongSpectralReturnRealization
import RET.Convergence.YangMillsGapAsSpacing
import RET.Convergence.WeldTheorem
import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import RET.Convergence.TheGluingFloorHoldsForEveryPair
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.TraceScalingAsHopfReturn

open RET.Convergence.TypeIII1FromCascadeScaling
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq outC φsq_ne_one)
open RET.Convergence.YangMillsGapAsSpacing (closure_scales_radial)
open RET.Convergence.WeldTheorem (SelfRelates selfRelates_iff_onWeld selfRelates_on_weld)

/-! ## §1 — L2 (ℍ, ν): the flow associates — the gluing floor, the trace-preserving core -/

/-- **F (re-exported) — the gluing floor, for every pair.** For all octonions `x, y`, the
associator vanishes on every triple drawn from `{x, y}`. -/
theorem L2_floor_holds_for_every_pair :
    ∀ x y : OO, ∀ a ∈ ({x, y} : Set OO), ∀ b ∈ ({x, y} : Set OO), ∀ c ∈ ({x, y} : Set OO),
      associator a b c = 0 :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.associator_vanishes_on_any_two

/-- **F — the floor at `e₁, e₂`**: `(e₁e₂)e₁ = e₁(e₂e₁)`, the flexible law at that pair. -/
theorem L2_flow_associates : (e1 * e2) * e1 = e1 * (e2 * e1) :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.flexible e1 e2

/-! ## §2 — L3 (𝕆, σ): the break generates — the scaling source, the trace-lessness -/

/-- **F (cited) — the L3 level breaks: generation.** The three-way octonionic associator is
nonzero (`(e₁e₂)e_L ≠ e₁(e₂e_L)`): associativity fails at the triple. This break is where real
content is GENERATED. Natively this is the source of the "scaling `θ`" — the generation has no
conserved structure, which is the trace-lessness the mask attributes to a dilation. -/
theorem L3_break_generates : associator e1 e2 eL ≠ 0 :=
  associator_e1_e2_eL_ne_zero

/-! ## §3 — the scaling factor IS the forced generative eigenvalue `φ²` (not a posited dilation) -/

/-- **F — the unit-time trace-scaling factor is `φ²`.** `traceScale (2 log φ) 1 = φ²`: the
trace-scaling at modular time `1` is exactly the cat-map / minimal-`det=1`-hyperbolic eigenvalue
`φ²` — the generative rate `λ₀ = 2 log φ`, forced by `GenerativeRateMinimality` *given its arena*
(`φ²` is the minimal hyperbolic spectral radius of a `det=1` integer automorphism, a root of
`x² − 3x + 1`), and the arena is derived downstream of that module — see the header. So the
scaling is the generative eigenvalue, NOT a free dilation parameter `θ`. -/
theorem traceScale_unit_eq_phiSq : traceScale (2 * Real.log phi) 1 = phi ^ 2 := by
  have hφ : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi
  unfold traceScale
  rw [mul_one, show 2 * Real.log phi = Real.log (phi ^ 2) by rw [Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by positivity)

/-- **F — the generative rate is nonzero (the scaling is genuine).** `2 log φ ≠ 0` (`φ > 1`),
so the scaling factor is `≠ 1`: a real generation, no conserved measure (next). -/
theorem generative_rate_ne_zero : 2 * Real.log phi ≠ 0 := by
  have hlog : 0 < Real.log phi := Real.log_pos one_lt_phi
  positivity

/-! ## §4 — the trace-lessness IS the break's generation (no conserved measure) -/

/-- **F — the generative scaling has no conserved measure.** At the forced rate `λ₀ = 2 log φ`,
a non-trivially scaled invariant trace must vanish (`no_invariant_trace`). This trace-lessness is
the L3 break's generation — content is generated, not counted — NOT a property of an imported
type-III dilation. -/
theorem generative_scaling_no_conserved (s tau : ℝ) (hs : s ≠ 0)
    (hinv : traceScale (2 * Real.log phi) s * tau = tau) : tau = 0 :=
  no_invariant_trace (2 * Real.log phi) s tau generative_rate_ne_zero hs hinv

/-! ## §5 — Capstone: the trace-scaling is the Hopf L3→L2 return, not `N⋊_θℝ` -/

/-- **F (assembled) — the trace-scaling, unmasked as the Hopf L3→L2 return.** Four native data,
replacing the Connes–Takesaki `M = N ⋊_θ ℝ` reading: (i) **L2 associates**
(`L2_floor_holds_for_every_pair`) — for every pair of octonions the associator vanishes on every
triple drawn from the pair (gluing floor); (ii) **L3 breaks** (`L3_break_generates`) — the scaling source is the octonionic associative
break (generation), not a dilation; (iii) **the scaling factor is `φ²`** (`traceScale_unit_eq_phiSq`)
— the forced minimal generative eigenvalue, not a free `θ`; (iv) **no conserved measure**
(`generative_scaling_no_conserved`) — the trace-lessness is the break's generation. So "trace-scaling"
= the L3 (σ, octonionic break, generation) returning onto / scaling the L2 (ν, discrete-spectral
flow); the `N⋊_θℝ` form is its operator-algebra shadow. The return's closure is the radial fixed point
= the native self-relation line (§6, `return_closes_at_native_self_relation` / `selfRelates_on_weld`). -/
theorem trace_scaling_is_L3_to_L2_return :
    (∀ x y : OO, ∀ a ∈ ({x, y} : Set OO), ∀ b ∈ ({x, y} : Set OO), ∀ c ∈ ({x, y} : Set OO),
      associator a b c = 0) ∧
    (associator e1 e2 eL ≠ 0) ∧
    (traceScale (2 * Real.log phi) 1 = phi ^ 2) ∧
    (∀ s tau : ℝ, s ≠ 0 → traceScale (2 * Real.log phi) s * tau = tau → tau = 0) :=
  ⟨L2_floor_holds_for_every_pair, L3_break_generates, traceScale_unit_eq_phiSq,
   generative_scaling_no_conserved⟩

/-! ## §6 — the closure: the L3→L2 return coheres onto the flow EXACTLY at the native line -/

/-- **F — the return's radial fixed point IS the critical line.** The L3 break returning onto the L2
flow scales the radial coordinate by `φ²` (`closure_scales_radial`); since `φ² ≠ 1` (`φsq_ne_one`), the
only fixed point of that scaling is the weld: `(outC z).re = z.re ↔ z.re = ½`. This is the *closure* of
the return — the break cohering onto the discrete-spectral flow — and it is exactly the line, no further
build required. -/
theorem return_radial_fixed_iff_onLine (z : ℂ) : (outC z).re = z.re ↔ z.re = 1 / 2 := by
  have hscale := closure_scales_radial z
  constructor
  · intro h
    have hx : (φsq - 1) * (z.re - 1 / 2) = 0 := by
      have hfix : φsq * (z.re - 1 / 2) = z.re - 1 / 2 := by rw [← hscale, h]
      linear_combination hfix
    rcases mul_eq_zero.mp hx with h1 | h2
    · exact absurd (by linarith : φsq = 1) φsq_ne_one
    · linarith
  · intro h
    have : (outC z).re - 1 / 2 = 0 := by rw [hscale, h]; ring
    linarith

/-- **F — the return's closure IS the native self-relation.** Composing with
`selfRelates_iff_onWeld`: the radial fixed point of the L3→L2 return is exactly the native self-relation
`SelfRelates z` (`feScale z.re = z.re`, source = sink). So "the closure of the return" needs nothing
further on RET's side — it is the same `x(x)=x` self-relation that the weld theorem (`selfRelation_on_weld` /
`selfRelates_on_weld`) puts on the weld, ζ-free, recovered here through the trace-scaling radial map. This says
nothing about ζ's zeros; RH stays open. -/
theorem return_closes_at_native_self_relation (z : ℂ) : (outC z).re = z.re ↔ SelfRelates z := by
  rw [return_radial_fixed_iff_onLine, selfRelates_iff_onWeld]

/-- **F (assembled) — the L3→L2 return's closure is the native closure.** (i) the return's radial
fixed point is the line (`return_radial_fixed_iff_onLine`); (ii) that fixed point IS the native
self-relation (`return_closes_at_native_self_relation`); (iii) the native closure forces the line
(`selfRelates_on_weld`). The trace-scaling = Hopf L3→L2 return both re-sources the type-III data (§1–§5)
AND closes onto the native critical line — no `N⋊_θℝ`, no ζ-zero, no membership premise, no positivity. -/
theorem return_closure_is_native (z : ℂ) :
    ((outC z).re = z.re ↔ z.re = 1 / 2) ∧
    ((outC z).re = z.re ↔ SelfRelates z) ∧
    (SelfRelates z → z.re = 1 / 2) :=
  ⟨return_radial_fixed_iff_onLine z, return_closes_at_native_self_relation z, selfRelates_on_weld z⟩

#print axioms traceScale_unit_eq_phiSq
#print axioms generative_scaling_no_conserved
#print axioms trace_scaling_is_L3_to_L2_return
#print axioms return_radial_fixed_iff_onLine
#print axioms return_closes_at_native_self_relation
#print axioms return_closure_is_native

end RET.Convergence.TraceScalingAsHopfReturn
