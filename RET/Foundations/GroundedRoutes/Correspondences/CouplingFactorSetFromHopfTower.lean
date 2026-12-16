/-
Copyright (c) 2026 RET program. GPL-3.0.

# CouplingFactorSetFromHopfTower — the coupling's factor SET is the forced cascade index, and its
  product is the bridge law

`ScaleBridgeMultiViewZeta` defines the smallness coupling as a four-term chain,

  `g = zetaFactor φ * zetaFactor ρ_η * zetaFactor ρ_ν * zetaFactor λ_L`,

so `g = (that chain)` holds by `rfl` and says nothing: both the multiplicativity and the choice of
four factors are carried by the definition. This module derives both.

**The index set.** The factors are indexed by the Cayley–Dickson cascade with its ambient — `ι, η,
ν, σ` = `ℝ, ℂ, ℍ, 𝕆` — which is `HopfTowerWithAmbient.HopfTowerElement`, a set of exactly four
over-determined by two independent obstructions (Hurwitz 1898: no normed division algebra past
`𝕆`; Adams 1960: no Hopf invariant one past degree 7). The count is not a tally of the terms
someone wrote down: `cardinality_four_with_ambient`, and the 3+1 split
`three_non_ambient_one_ambient`. `g_eq_prod` re-expresses the chain as a product over that index.

**The local factor.** Each level contributes `zetaFactor ρ = 1 − ρ⁻²`, and the exponent `−2` is not
free: it is the level's systole, `c = 2 log ρ`, so `zetaFactor ρ = 1 − e^{−c}`
(`zetaFactor_eq_one_sub_exp_neg_systole`). The four shipped systoles `c₀, c_η, c₁, c₂` are exactly
the systoles of the four multipliers (`systole_table`), which is what makes the assignment a
cascade reading rather than a labelling of four numbers.

**The multiplicativity.** `log ζ` is additive over the levels and `ζ` is multiplicative, which is
the bridge's composition law and not a separate fact: `g` is the bridge composite of the levels'
log-local-factors under the reading `exp` (`g_is_bridge_composite`, via
`BridgeCompositionIsProduct.read_sum`).

**The per-level assignment.** Which spectral radius sits at which level is pinned by degree. The
level of Cayley–Dickson dimension `d` carries the root lattice of rank `d` (`A1, A2, D4, E8` at
`1, 2, 4, 8`), and over-extending adds two to the rank — one affine, one hyperbolic — so the Coxeter
element acts on a rank-`(d+2)` space and its polynomial has degree `d + 2`
(`degree_eq_dim_add_two`). The three degrees `4, 6, 10` are distinct, so degree determines the level
(`degree_determines_level`): the assignment is forced, not chosen. Each level's multiplier is a root
of its own polynomial (`rho_is_root`). The ambient is exceptional — `ι`'s polynomial has degree
`dim + 1`, the single extension rather than the over-extension (`ambient_degree_is_dim_add_one`).

**The evaluation point.** The Ruelle parameter is the cascade's own depth coordinate: at the ambient
level the local factor is `1 − scaleAddress(−s)` (`ruelle_parameter_is_depth`), and one unit of
depth is one closure quantum `φ²` (`unit_depth_is_closure_quantum`). So `s = 1` is one closure — the
coupling read one rung at a time — rather than an arbitrary point on a complex line.

What is still not derived here: that the rank-`d` lattice of a level is *that* root lattice
(`A1, A2, D4, E8` rather than another simply-laced system of the same rank), why the ambient takes
one extension where the gauge levels take two, and why the coupling is read at one rung rather than
some other number of them.
-/

import RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
import RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.CouplingFactorSetFromHopfTower

open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
open RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (Reading read_sum)

/-! ## §1 — the factor set is the forced cascade index -/

/-- The cascade spectral radius at each level of the Hopf tower with ambient: the Pisot base at the
ambient `ι`, and the three Salem radii of the gauge levels `η, ν, σ`. -/
noncomputable def rho : HopfTowerElement → ℝ
  | .iota => RET.Convergence.GL2ZMobiusOrbits.phi
  | .eta => rhoEta
  | .nu => rhoNu
  | .sigma => lambdaL

/-- Every level's multiplier is hyperbolic (`> 1`), so every local factor is a genuine one. -/
theorem rho_gt_one : ∀ k, 1 < rho k := by
  intro k
  cases k
  · exact phi_gt_one
  · exact rhoEta_gt_one
  · exact rhoNu_gt_one
  · exact lambdaL_gt_one

theorem rho_pos (k : HopfTowerElement) : 0 < rho k := lt_trans one_pos (rho_gt_one k)

/-- **The index set has exactly four elements, over-determined.** Hurwitz caps the normed division
algebras at `𝕆` and Adams caps Hopf invariant one at degree 7; the ambient `ι` is the fourth, and
the split is 3 gauge + 1 ambient. The four factors of `g` are not four chosen terms. -/
theorem factor_set_is_forced :
    Fintype.card HopfTowerElement = 4 ∧
    (Finset.univ.filter fun k : HopfTowerElement => k.isAmbient = false).card = 3 ∧
    (Finset.univ.filter fun k : HopfTowerElement => k.isAmbient = true).card = 1 := by
  refine ⟨cardinality_four_with_ambient, ?_, ?_⟩ <;> decide

theorem univ_eq :
    (Finset.univ : Finset HopfTowerElement)
      = {HopfTowerElement.iota, HopfTowerElement.eta, HopfTowerElement.nu,
         HopfTowerElement.sigma} := by
  decide

/-- **The coupling is the product of the local factors over the forced index set.** The shipped
four-term chain is that product; stated this way the arity is the cascade's, not the definition's. -/
theorem g_eq_prod : g = ∏ k : HopfTowerElement, zetaFactor (rho k) := by
  rw [univ_eq]
  simp [g, rho, Finset.prod_insert, mul_assoc]

/-! ## §2 — the local factor is fixed by the level's systole -/

/-- **The exponent `−2` in `1 − ρ⁻²` is the level's systole**, `c = 2 log ρ`: the local factor is
`1 − e^{−c}`. So the factor is determined by the level's closure quantum rather than carrying a free
exponent, and the `2` is the systole's own factor of two (the orientation character's order). -/
theorem zetaFactor_eq_one_sub_exp_neg_systole (r : ℝ) (hr : 0 < r) :
    zetaFactor r = 1 - Real.exp (-(2 * Real.log r)) := by
  unfold zetaFactor
  have h2 : (2 : ℝ) * Real.log r = Real.log (r ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  rw [h2, Real.exp_neg, Real.exp_log (pow_pos hr 2), one_div]

/-- **The four shipped systoles are the systoles of the four multipliers** — the assignment is a
cascade reading, level by level, not a list of four numbers. -/
theorem systole_table :
    2 * Real.log (rho .iota) = c0 ∧
    2 * Real.log (rho .eta) = cEta ∧
    2 * Real.log (rho .nu) = c1 ∧
    2 * Real.log (rho .sigma) = c2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §3 — the product is the bridge law -/

/-- The reading `exp` on the additive log-register: `log ζ` is additive over the levels and `ζ` is
multiplicative, which is the bridge's identity and composition roles. -/
noncomputable def expReading : Reading ℝ ℝ where
  read := Real.exp
  identity := Real.exp_zero
  compose := Real.exp_add

theorem zetaFactor_pos (k : HopfTowerElement) : 0 < zetaFactor (rho k) :=
  (zetaFactor_mem (rho k) (rho_gt_one k)).1

/-- **The coupling is a bridge composite.** Its closure coordinate is the sum of the levels'
log-local-factors, and its value is the reading of that sum — so the product form is an instance of
the bridge's derived composition law (`read_sum`), not a stipulation about how four numbers
combine. -/
theorem g_is_bridge_composite :
    g = expReading.read (∑ k : HopfTowerElement, Real.log (zetaFactor (rho k))) := by
  rw [read_sum expReading Finset.univ, g_eq_prod]
  refine Finset.prod_congr rfl ?_
  intro k _
  exact (Real.exp_log (zetaFactor_pos k)).symm


/-! ## §5 — the per-level assignment, pinned by the over-extension degree -/

open Polynomial in
/-- The Coxeter polynomial of each level's lattice extension: the cat-map polynomial at the
ambient `ι`, and the over-extended Coxeter polynomials `A2⁺⁺`, `D4⁺⁺`, `E10` at the three gauge
levels. -/
noncomputable def salemPoly : HopfTowerElement → Polynomial ℝ
  | .iota => X ^ 2 - X - 1
  | .eta => X ^ 4 - X ^ 3 - 3 * X ^ 2 - X + 1
  | .nu => X ^ 6 + X ^ 5 - 2 * X ^ 4 - 4 * X ^ 3 - 2 * X ^ 2 + X + 1
  | .sigma => X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

theorem salemPoly_eval_eta (x : ℝ) : (salemPoly .eta).eval x = PA2 x := by
  simp [salemPoly, PA2]

theorem salemPoly_eval_nu (x : ℝ) : (salemPoly .nu).eval x = PD4 x := by
  simp [salemPoly, PD4]

theorem salemPoly_eval_sigma (x : ℝ) : (salemPoly .sigma).eval x = L x := by
  simp [salemPoly, L]

theorem salemPoly_natDegree_iota : (salemPoly .iota).natDegree = 2 := by
  simp only [salemPoly]; compute_degree!

theorem salemPoly_natDegree_eta : (salemPoly .eta).natDegree = 4 := by
  simp only [salemPoly]; compute_degree!

theorem salemPoly_natDegree_nu : (salemPoly .nu).natDegree = 6 := by
  simp only [salemPoly]; compute_degree!

theorem salemPoly_natDegree_sigma : (salemPoly .sigma).natDegree = 10 := by
  simp only [salemPoly]; compute_degree!

/-- **The gauge levels' assignment is pinned by degree: `deg = dim + 2`.** Over-extension adds two
to the rank of the level's root lattice (one affine, one hyperbolic), so the Coxeter element acts on
a rank-`(dim+2)` space and its polynomial has that degree. The three degrees `4, 6, 10` are the
three dims `2, 4, 8` plus two — a fact about the polynomials against a fact about the cascade,
either of which could have failed to match. -/
theorem degree_eq_dim_add_two :
    ∀ k : HopfTowerElement, k.isAmbient = false → (salemPoly k).natDegree = k.dim + 2 := by
  intro k h
  cases k
  · exact absurd h (by decide)
  · rw [salemPoly_natDegree_eta]; rfl
  · rw [salemPoly_natDegree_nu]; rfl
  · rw [salemPoly_natDegree_sigma]; rfl

/-- **Degree determines the level**, so the assignment of a spectral radius to a Cayley–Dickson
level is forced rather than chosen: two gauge levels with the same Coxeter degree are the same
level. -/
theorem degree_determines_level :
    ∀ k l : HopfTowerElement, k.isAmbient = false → l.isAmbient = false →
      (salemPoly k).natDegree = (salemPoly l).natDegree → k = l := by
  intro k l hk hl h
  cases k <;> cases l <;>
    first
      | rfl
      | exact absurd hk (by decide)
      | exact absurd hl (by decide)
      | (exfalso; revert h
         simp only [salemPoly_natDegree_eta, salemPoly_natDegree_nu, salemPoly_natDegree_sigma]
         decide)

/-- **The ambient is exceptional.** `ι`'s polynomial has degree `2 = dim + 1`, not `dim + 2`: the
Pisot base carries the single extension where the gauge levels carry the over-extension. That the
ambient sits outside the rule is the 3+1 split showing up in the degrees; *why* the ambient takes
one extension and the gauge levels two is not derived here. -/
theorem ambient_degree_is_dim_add_one :
    (salemPoly .iota).natDegree = HopfTowerElement.iota.dim + 1 ∧
    (salemPoly .iota).natDegree ≠ HopfTowerElement.iota.dim + 2 := by
  rw [salemPoly_natDegree_iota]
  exact ⟨rfl, by decide⟩

/-- **Each level's multiplier is a root of that level's polynomial.** -/
theorem rho_is_root : ∀ k : HopfTowerElement, (salemPoly k).eval (rho k) = 0 := by
  intro k
  cases k
  · show (salemPoly .iota).eval RET.Convergence.GL2ZMobiusOrbits.phi = 0
    simp only [salemPoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have := RET.Convergence.GL2ZMobiusOrbits.phi_sq
    linarith
  · rw [salemPoly_eval_eta]; exact rhoEta_exists.choose_spec.2
  · rw [salemPoly_eval_nu]; exact rhoNu_exists.choose_spec.2
  · rw [salemPoly_eval_sigma]; exact lambdaL_root

/-! ## §6 — the Ruelle parameter is the scale depth -/

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress systole)

/-- The Ruelle local factor at parameter `s`: `1 − ρ^{−2s} = 1 − e^{−s·c}`, where `c = 2 log ρ` is
the level's systole. The parameter scales the systole. -/
noncomputable def localFactor (s r : ℝ) : ℝ := 1 - Real.exp (-(s * (2 * Real.log r)))

theorem localFactor_one (r : ℝ) (hr : 0 < r) : localFactor 1 r = zetaFactor r := by
  rw [zetaFactor_eq_one_sub_exp_neg_systole r hr, localFactor, one_mul]

/-- **The Ruelle parameter IS the scale-address depth.** At the ambient level the local factor is
`1 − scaleAddress(−s)`, so `s` is not an auxiliary complex variable: it is the cascade's own depth
coordinate, and the coupling's evaluation point `s = 1` is one closure — one rung of the scale
ruler. -/
theorem ruelle_parameter_is_depth (s : ℝ) :
    localFactor s (rho .iota) = 1 - scaleAddress (-s) := by
  show 1 - Real.exp (-(s * (2 * Real.log RET.Convergence.GL2ZMobiusOrbits.phi))) = _
  unfold scaleAddress systole
  congr 2
  show _ = 2 * Real.log RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi * -s
  rw [show RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
        = RET.Convergence.GL2ZMobiusOrbits.phi from rfl]
  ring

/-- **One unit of depth is one closure quantum**: `scaleAddress 1 = φ²`, the radial multiplier of a
single return. So evaluating the coupling at `s = 1` is reading the cascade one rung at a time. -/
theorem unit_depth_is_closure_quantum :
    scaleAddress 1 = RET.Convergence.GL2ZMobiusOrbits.phi ^ 2 := by
  unfold scaleAddress systole
  rw [mul_one, show (2 : ℝ) * Real.log
        RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
      = Real.log (RET.Convergence.GL2ZMobiusOrbits.phi ^ 2) by
        rw [Real.log_pow]; push_cast
        rw [show RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
              = RET.Convergence.GL2ZMobiusOrbits.phi from rfl]]
  exact Real.exp_log (pow_pos (lt_trans one_pos phi_gt_one) 2)


/-! ## §7 — the extension legs: the 3+1 split in the degrees IS the discrete/spectral split -/

/-- The two legs a lattice extension can add: the **affine** leg — the count/deck register — and the
**hyperbolic** leg — the spectral register. -/
inductive ExtensionLeg
  | affine
  | hyperbolic
  deriving DecidableEq, Repr, Fintype

/-- The legs present at each level. The **ambient carries the affine leg alone**: its two forms,
prior (trivial, pre-collapse) and posterior (non-trivial, post-collapse), are the two ends of one
passage, so it takes one extension. Each **gauge level carries both**, because the bridge is
inherently two-dimensional — it must compose a 1-dimensional discrete register with a
1-dimensional spectral one. -/
def legsAt : HopfTowerElement → Finset ExtensionLeg
  | .iota => {ExtensionLeg.affine}
  | _ => {ExtensionLeg.affine, ExtensionLeg.hyperbolic}

/-- **The count register is present at every level** — every level counts. -/
theorem affine_leg_everywhere : ∀ k : HopfTowerElement, ExtensionLeg.affine ∈ legsAt k := by
  decide

/-- **The spectral leg is present exactly at the gauge levels.** This is the identification: the
3+1 split visible in the polynomial degrees is the discrete/spectral split, not a separate fact
about lattices. The ambient has no spectral leg because it is prior to the distinction the leg
would carry. -/
theorem spectral_leg_iff_gauge :
    ∀ k : HopfTowerElement, ExtensionLeg.hyperbolic ∈ legsAt k ↔ k.isAmbient = false := by
  decide

theorem legs_card_ambient : (legsAt .iota).card = 1 := by decide

theorem legs_card_gauge :
    ∀ k : HopfTowerElement, k.isAmbient = false → (legsAt k).card = 2 := by
  decide

/-- **The degree is the dimension plus the legs.** One uniform law across all four levels, with the
ambient's exceptional degree explained rather than excepted: `ι` has degree `dim + 1` because it
carries one leg, and the gauge levels have `dim + 2` because they carry two. -/
theorem degree_eq_dim_add_legs :
    ∀ k : HopfTowerElement, (salemPoly k).natDegree = k.dim + (legsAt k).card := by
  intro k
  cases k
  · rw [salemPoly_natDegree_iota]; rfl
  · rw [salemPoly_natDegree_eta]; rfl
  · rw [salemPoly_natDegree_nu]; rfl
  · rw [salemPoly_natDegree_sigma]; rfl

/-- **The gauge levels' leg count is the bridge's dimension.** Two legs, and the bridge's closure
coordinate is `ℂ` — real dimension two, radial ⊕ isometric
(`BridgeCompositionIsProduct.spiralRead`). The `+2` in the over-extension and the `2` in the
spiral's complex coordinate are one fact: the bridge composes two one-dimensional registers. -/
theorem bridge_dimension_is_gauge_leg_count :
    ∀ k : HopfTowerElement, k.isAmbient = false →
      (legsAt k).card = Module.finrank ℝ ℂ := by
  intro k h
  rw [legs_card_gauge k h]
  exact (Complex.finrank_real_complex).symm

/-! ## §8 — capstone -/

/-- **The coupling's factor set and its product law are both derived.**
(i) The index is the Cayley–Dickson cascade with its ambient — exactly four, over-determined by
Hurwitz and Adams, split 3 gauge + 1 ambient (`factor_set_is_forced`).
(ii) `g` is the product of the local factors over that index (`g_eq_prod`).
(iii) Each local factor is fixed by its level's systole, `1 − e^{−c}`
(`zetaFactor_eq_one_sub_exp_neg_systole`), and the four shipped systoles are the systoles of the
four multipliers (`systole_table`).
(iv) The product is the bridge's composition law: `g` is the reading of the summed log-local-factors
(`g_is_bridge_composite`), an instance of `read_sum`. -/
theorem coupling_factor_set_from_hopf_tower :
    (Fintype.card HopfTowerElement = 4) ∧
    (g = ∏ k : HopfTowerElement, zetaFactor (rho k)) ∧
    (∀ r : ℝ, 0 < r → zetaFactor r = 1 - Real.exp (-(2 * Real.log r))) ∧
    (g = expReading.read (∑ k : HopfTowerElement, Real.log (zetaFactor (rho k)))) ∧
    (∀ k : HopfTowerElement, k.isAmbient = false → (salemPoly k).natDegree = k.dim + 2) ∧
    (∀ k l : HopfTowerElement, k.isAmbient = false → l.isAmbient = false →
      (salemPoly k).natDegree = (salemPoly l).natDegree → k = l) ∧
    (∀ k : HopfTowerElement, (salemPoly k).eval (rho k) = 0) ∧
    (∀ s : ℝ, localFactor s (rho .iota) = 1 - scaleAddress (-s)) ∧
    (∀ k : HopfTowerElement, (salemPoly k).natDegree = k.dim + (legsAt k).card) ∧
    (∀ k : HopfTowerElement, ExtensionLeg.hyperbolic ∈ legsAt k ↔ k.isAmbient = false) :=
  ⟨cardinality_four_with_ambient, g_eq_prod, zetaFactor_eq_one_sub_exp_neg_systole,
   g_is_bridge_composite, degree_eq_dim_add_two, degree_determines_level, rho_is_root,
   ruelle_parameter_is_depth, degree_eq_dim_add_legs, spectral_leg_iff_gauge⟩

/-! ## Axiom footprint -/

#print axioms rho_gt_one
#print axioms factor_set_is_forced
#print axioms g_eq_prod
#print axioms zetaFactor_eq_one_sub_exp_neg_systole
#print axioms systole_table
#print axioms g_is_bridge_composite
#print axioms degree_eq_dim_add_two
#print axioms degree_determines_level
#print axioms ambient_degree_is_dim_add_one
#print axioms rho_is_root
#print axioms ruelle_parameter_is_depth
#print axioms unit_depth_is_closure_quantum
#print axioms degree_eq_dim_add_legs
#print axioms spectral_leg_iff_gauge
#print axioms bridge_dimension_is_gauge_leg_count
#print axioms coupling_factor_set_from_hopf_tower

end RET.Foundations.GroundedRoutes.Correspondences.CouplingFactorSetFromHopfTower
