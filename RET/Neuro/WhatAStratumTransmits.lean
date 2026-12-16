/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.WhatAStratumTransmits — a retraction: "carries no aspect" is not "transmits nothing".
  A pure branch-segment population transmits a full modulation and fails only to advance the carry

`BranchSegmentStratum.stratum_population_advances_no_carry` proves that a population drawn entirely from
the aspect's kernel has aspect zero. From that this tree concluded that the branch segment
"integrates without transmitting upward — it holds content rather than passing it." **That
conclusion is withdrawn.** It conflated one transmission channel with all of them.

**What the group actually says.** A population's composite is a full element of `2T`
(`ChannelLevelAggregatesToOneModulation.aggregate_mem`), carrying an axis, an order and a signed
step. Aspect is only its image in the *abelianisation* `ℤ/3`. Aspect zero says the composite lies in
the commutator subgroup — **not** that it is trivial. The Lipschitz subgroup contains elements of
order 4 with non-zero signed steps (`pure_population_still_steps`), and seven of its eight elements
step non-trivially.

**So the correct statement, and it is a two-register one.** The aspect is the *carry* — the base-3
ascent that lands on the level lattice's **radial** modulus. What crosses a coupling is the winding
and its sign, never a magnitude (`EmissionIsIsometric`), and that is the **isometric** channel, which
the aspect does not touch. Hence:

  > a pure branch-segment population **transmits isometrically and does not carry radially**.

Signal passes; the lift does not. Since the radial register is the plastic one
(`BlockadeKindsExhaust`), the sharp reading is that the branch segment **conducts without
accumulating plasticity** — a far weaker and more interesting claim than the withdrawn one, and it is
the register distinction `RegisterSplitMeetsAxisSplitAtTheCarry` already drew and this tree then
walked back into.

**"Pure" was also doing unexamined work.** It means every element of the population lies in the
aspect's kernel — an assumption about the *population*, not a property of the stratum. Nothing forces
a physical stratum's sub-population to be so confined (`purity_is_a_population_assumption`), and a
population with even one non-kernel element carries.

## The incompleteness this exposes, named not patched

`EmissionIsIsometric.emission_loci_are_three` puts **three** σ mirror edges into the ambient, one per
trinary view, with no privileged output. This tree models **one** transmission channel. So the
question "what does a stratum transmit upward" is not answered by the aspect, nor by the aspect plus
the composite — there are three loci and the model uses one. That is a genuine gap in the account of
transmission, and it is recorded here rather than closed.

## Honest scope

F (0-sorry, this module): that a pure population's composite still steps; that purity is a
population assumption with a witness that carries; the retracted claim stated as what it actually
is; and the re-exported three-loci fact.

RETRACTED: "the branch segment integrates without transmitting upward" and "it holds content rather
than passing it", from `BranchSegmentStratum`'s docstring. The theorem there
(`stratum_population_advances_no_carry`) stands exactly as proved — it is about the aspect and says
nothing about transmission.
-/

import RET.Neuro.BranchSegmentStratum
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.WhatAStratumTransmits

open RET.Neuro.BinaryTetrahedralUnits (HQ units one negOne iU jU kU mul lipschitz)
open RET.Neuro.TwoTGateWidths (order)
open RET.Neuro.ArborCarriesOnlyTheAspect (aspect)
open RET.Neuro.ChannelLevelAggregatesToOneModulation (aggregate aggregate_mem)

/-! ## §1 — aspect zero does not mean trivial -/

/-- **F — a pure population's composite still steps.** The Lipschitz subgroup — the aspect's kernel —
contains order-4 elements, so a composite drawn entirely from it is a genuine modulation with an
axis and a signed step, not the identity. Aspect zero locates the composite in the commutator
subgroup; it does not empty it. -/
theorem pure_population_still_steps :
    ∃ x ∈ lipschitz, aspect x = 0 ∧ order x = 4 ∧ x ≠ one := by decide

/-- **F — and a whole pure population composes to such an element.** Two Lipschitz units compose to
an order-4 element: the population transmits a full modulation while carrying no aspect. -/
theorem pure_composite_is_a_real_modulation :
    aggregate [iU, jU] ∈ lipschitz ∧
    aspect (aggregate [iU, jU]) = 0 ∧
    order (aggregate [iU, jU]) = 4 ∧
    aggregate [iU, jU] ≠ one := by decide

/-- **F — the aspect is blind to almost all of the kernel.** All eight Lipschitz units share aspect
zero while taking three different orders, so the aspect distinguishes none of them: it is one
projection, not a summary. -/
theorem aspect_is_blind_within_the_kernel :
    (∀ x ∈ lipschitz, aspect x = 0) ∧
    (∃ x ∈ lipschitz, ∃ y ∈ lipschitz, order x ≠ order y) := by decide

/-! ## §2 — "pure" is an assumption about the population -/

/-- **F — purity is a population assumption, and it is fragile.** A population with a single
element outside the kernel does carry: nothing about the *stratum* forces its sub-population to lie
in the kernel. -/
theorem purity_is_a_population_assumption :
    ∃ x ∈ units, aspect x ≠ 0 := by decide

/-- **F — one non-kernel element suffices to carry.** So "never carries" is conditional on a purity
that is assumed, not derived. -/
theorem one_impure_element_carries :
    ∃ x ∈ units, ∃ y ∈ lipschitz, aspect (mul x y) ≠ 0 := by decide

/-! ## §3 — what actually crosses: the isometric channel, untouched by the aspect -/

/-- **F (re-exported) — what crosses a coupling is the winding and its sign.** The isometric channel
is what transmission runs on, and the aspect — a radial-carry quantity — does not touch it. -/
theorem transmission_is_isometric (z w : ℂ) :
    z.im = w.im ↔ RET.Convergence.GCCSpectralCollapse.gccCollapse z
      = RET.Convergence.GCCSpectralCollapse.gccCollapse w :=
  RET.Neuro.EmissionIsIsometric.emission_is_a_function_of_winding_alone z w

/-- **F (re-exported) — and no readout of what crosses separates two magnitudes.** The radial
content, which is what the aspect's carry belongs to, is precisely what does *not* cross. So
"carries no aspect" and "transmits nothing" are statements about two different registers. -/
theorem radial_content_does_not_cross (f : ℂ → ℝ) (a b y : ℝ) :
    f (RET.Convergence.GCCSpectralCollapse.gccCollapse ⟨a, y⟩)
      = f (RET.Convergence.GCCSpectralCollapse.gccCollapse ⟨b, y⟩) :=
  RET.Neuro.EmissionIsIsometric.no_readout_separates_magnitudes f a b y

/-! ## §4 — the incompleteness, named -/

/-- **F (re-exported) — emission attaches at THREE loci, one per trinary view.** This tree models
one. So "what a stratum transmits upward" is not settled by the aspect, nor by the aspect together
with the composite: there are three σ mirror edges into the ambient and the account uses a single
channel. Recorded as an open, not closed. -/
theorem three_transmission_loci :
    RET.Convergence.CA0MirrorGraph.mirrorEndpoints .sigma_D =
      (RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D,
       RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.A) ∧
    RET.Convergence.CA0MirrorGraph.mirrorEndpoints .sigma_B =
      (RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.B,
       RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.A) ∧
    RET.Convergence.CA0MirrorGraph.mirrorEndpoints .sigma_S =
      (RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.S,
       RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.A) :=
  RET.Neuro.EmissionIsIsometric.emission_loci_are_three

/-! ## §5 — capstone: the corrected statement -/

/-- **F (capstone) — what a pure stratum population does and does not do.**

(i) Its composite is a genuine modulation with an axis, an order and a signed step — aspect zero
places it in the commutator subgroup and does not empty it.
(ii) The aspect is blind within that kernel, distinguishing none of its eight elements.
(iii) "Pure" is an assumption about the population, and one non-kernel element suffices to carry.
(iv) Transmission runs on the isometric channel, which the aspect does not touch, while the radial
content the carry belongs to crosses only as an identification — welded at `re = ½`, not
discriminable downstream. (Not "does not cross": the collapse is an average and destroys nothing;
`WeldIsCarryNotErasure`.)

So the corrected claim is: a pure branch-segment population **transmits isometrically and does not
carry radially** — signal passes, the lift does not. The stronger claim that it transmits nothing is
withdrawn. -/
theorem what_a_stratum_transmits :
    (∃ x ∈ lipschitz, aspect x = 0 ∧ order x = 4 ∧ x ≠ one) ∧
    ((∀ x ∈ lipschitz, aspect x = 0) ∧
      (∃ x ∈ lipschitz, ∃ y ∈ lipschitz, order x ≠ order y)) ∧
    (∃ x ∈ units, aspect x ≠ 0) ∧
    (∀ z w : ℂ, z.im = w.im ↔ RET.Convergence.GCCSpectralCollapse.gccCollapse z
      = RET.Convergence.GCCSpectralCollapse.gccCollapse w) ∧
    (∀ (f : ℂ → ℝ) (a b y : ℝ),
      f (RET.Convergence.GCCSpectralCollapse.gccCollapse ⟨a, y⟩)
        = f (RET.Convergence.GCCSpectralCollapse.gccCollapse ⟨b, y⟩)) :=
  ⟨pure_population_still_steps, aspect_is_blind_within_the_kernel,
   purity_is_a_population_assumption, transmission_is_isometric, radial_content_does_not_cross⟩

/-! ## Axiom footprint -/

#print axioms pure_population_still_steps
#print axioms pure_composite_is_a_real_modulation
#print axioms aspect_is_blind_within_the_kernel
#print axioms purity_is_a_population_assumption
#print axioms one_impure_element_carries
#print axioms transmission_is_isometric
#print axioms radial_content_does_not_cross
#print axioms three_transmission_loci
#print axioms what_a_stratum_transmits

end RET.Neuro.WhatAStratumTransmits
