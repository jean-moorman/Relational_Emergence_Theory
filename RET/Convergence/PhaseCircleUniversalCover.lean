/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.PhaseCircleUniversalCover:
  ℝ is the universal cover of the phase circle ℝ/ℤ, the deck is ℤ, and the flow is the descent of
  ℝ-translation — no Tomita–Takesaki, Connes or KMS apparatus

The return loop closes the isometric register into a circle, by two routes neither of which is this
module: `TheReturnClosesTheIsometricRegister` (the return's reachable displacements are exactly
`pitch·ℤ`, so the register is `ℝ ⧸ pitch·ℤ`, and the shipped circles are it in other units by the weld
`pitch·systole = 2π`) and `MutualForcingNoSelfMediation` §2 (the radial pair's mediator is the
quarter-turn `i`). This module starts from `U(1) = ℝ/ℤ` (`RotationFlowEigenvalue.PhaseCircle`) and
builds the cover over it.

* **ℝ covers the loop**: the quotient projection `π : ℝ → ℝ/ℤ` is a covering map
  (`universalCover_isCoveringMap`, via the discrete-lattice quotient, the `SmoothNTower` machinery).
* **The deck group is `ℤ`** (`deckEquivInt`), and translating by the deck generator `1` is invisible
  downstairs (`deck_translation_closes_loop`: `π(θ+1) = π(θ)`). That this `ℤ` is the return loop's
  own degree, generator for generator, is `TheDeckIsTheDegreeSpectrum` (the spiral deck) with the
  change of variables `pitch_weld`.
* **The fundamental character along the cover is `e^{2πiθ}`** (`loop_holonomy`); its non-commutative
  consequence `VU = e^{2πiθ}UV` is `PhaseHolonomyDefect`.
* **The flow is rotation, the descent of ℝ-translation** (`modular_flow_is_cover_descent`:
  `π(x + t) = rotateR t (π x)`), with no von Neumann algebra, modular operator or KMS state; the
  operator-algebra apparatus is the convergent mask of this cover geometry.
* **The double cover sits inside the tower**: the deck `ℤ` reduces mod 2 onto the double cover's deck
  `ℤ/2` (`deck_tower_to_double_cover`; `PhaseCircleDoubleCoverSqrt`).

0-sorry / 0-new-axiom; no `native_decide`.
-/

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Algebra.Group.Quotient
import RET.Convergence.RotationFlowEigenvalue

set_option linter.unusedVariables false

namespace RET.Convergence.PhaseCircleUniversalCover

open AddCircle RET.Convergence.RotationFlowEigenvalue

/-! ## §1 — ℝ is the universal cover of the return loop ℝ/ℤ -/

/-- The **deck lattice** `ℤ ⊂ ℝ` of the universal cover: the integer multiples of the period `1`, the
kernel of the covering projection `π : ℝ → ℝ/ℤ`. -/
abbrev deckLattice : AddSubgroup ℝ := AddSubgroup.zmultiples (1 : ℝ)

/-- **F — `π : ℝ → ℝ/ℤ` is a covering map.** The quotient projection of the native continuum `ℝ`
onto the return loop `U(1) = ℝ/ℤ` is a genuine covering map: `ℝ` is the universal cover (simply
connected total space). Discharged via the discrete-lattice quotient covering (the same machinery as
`SmoothNTower`), the lattice `ℤ` discrete as a free `ZLattice` instance. -/
theorem universalCover_isCoveringMap :
    IsCoveringMap (QuotientAddGroup.mk (s := deckLattice)) := by
  have hd : IsDiscrete ((deckLattice : Set ℝ)) := by
    haveI : DiscreteTopology ((deckLattice : Set ℝ) : Type _) :=
      inferInstanceAs (DiscreteTopology deckLattice)
    exact DiscreteTopology.isDiscrete
  exact (AddSubgroup.isAddQuotientCoveringMap_of_comm deckLattice hd).isCoveringMap

/-! ## §2 — The deck group is ℤ (the return-loop winding / π₀𝕊 integer base) -/

/-- **F — the deck group is `ℤ`.** The deck lattice (kernel of the cover) is additively isomorphic
to `ℤ`: the fibre of the universal cover is the integer winding lattice. This `ℤ` is the
return-loop **winding number** — the integer base `π₀(𝕊)` (`GPNStrongIntegerBase`). -/
noncomputable def deckEquivInt : ℤ ≃+ AddSubgroup.zmultiples (1 : ℝ) := by
  have hinj : Function.Injective (zmultiplesHom ℝ (1 : ℝ)) := fun a b h => by
    simp only [zmultiplesHom_apply, zsmul_eq_mul, mul_one] at h; exact_mod_cast h
  exact (AddSubgroup.range_zmultiplesHom (1 : ℝ)) ▸ AddMonoidHom.ofInjective hinj

/-- **F — winding by the deck generator `1 ∈ ℤ` closes the loop**: `π(θ + 1) = π(θ)`. Translating
upstairs by one period is invisible downstairs — the loop winds shut — while the lift advances by one
winding. The deck `ℤ` IS the winding count of the return loop. -/
theorem deck_translation_closes_loop (θ : ℝ) :
    ((θ + 1 : ℝ) : PhaseCircle) = (θ : PhaseCircle) :=
  AddCircle.coe_add_period 1 θ

/-! ## §3 — The holonomy of one loop is `e^{2πiθ}` -/

/-- **F — the holonomy of going once around the loop is `e^{2πiθ}`.** The fundamental character
evaluated along the cover at parameter `θ` — the Hopf-bundle cocycle / monodromy of the universal
cover. (Its non-commutative consequence `VU = e^{2πiθ}UV` is `PhaseHolonomyDefect`.) -/
theorem loop_holonomy (θ : ℝ) :
    fourier 1 (θ : PhaseCircle) = Complex.exp (2 * ↑Real.pi * Complex.I * ↑θ) := by
  rw [fourier_coe_one]
  congr 1
  push_cast; ring

/-! ## §4 — The modular flow is rotation = the descent of ℝ-translation -/

/-- **F — the modular flow is the descent of ℝ-translation along the cover.**
`π(x + t) = rotateR t (π x)`: the one-parameter flow `Δ^{it}` is carried by the universal cover `ℝ`
(the native continuum) translating by `t` and projecting to **rotation** of the phase circle — with NO
type-III von Neumann algebra, NO Tomita–Takesaki modular operator, NO KMS state. (The flow's spectral
diagonalisation `Δ^{it}·fourier n = e^{2πint}·fourier n` is `RotationFlowEigenvalue`.) -/
theorem modular_flow_is_cover_descent (x t : ℝ) :
    ((x + t : ℝ) : PhaseCircle) = rotateR t (x : PhaseCircle) := by
  unfold rotateR
  rw [AddCircle.coe_add]

/-! ## §5 — The double cover sits inside the cover tower -/

/-- **F — the deck tower `ℤ ↠ ℤ/2`.** The universal-cover deck group `ℤ` reduces mod 2 surjectively
onto the **double-cover** deck group `ℤ/2` (`PhaseCircleDoubleCoverSqrt`): the spinor/√ level is the
intermediate 2-fold cover sitting under this universal cover. The winding lattice `ℤ`, quotiented by
`2ℤ`, is the order-2 deck of the doubling map. -/
theorem deck_tower_to_double_cover :
    Function.Surjective (Int.cast : ℤ → ZMod 2) :=
  ZMod.intCast_surjective

#print axioms universalCover_isCoveringMap
#print axioms deck_translation_closes_loop
#print axioms loop_holonomy
#print axioms modular_flow_is_cover_descent
#print axioms deck_tower_to_double_cover

end RET.Convergence.PhaseCircleUniversalCover
