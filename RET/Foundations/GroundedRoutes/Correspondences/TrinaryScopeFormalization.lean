/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization:
  the precision scopes of the three self-relational aspects — why full precision lives in the bridge

A **precision scope** is a statement about determination: what a reading fixes and what it leaves
open. The three aspects answer in that one vocabulary:

- **BRIDGE = finite-exact.** The reading of a finite composite of closure advances is the finite
  product of the readings (`bridge_finite_exact`, from `BridgeCompositionIsProduct.read_sum`): an
  `n`-step composite is reached by `n` applications of the composition law, with no limit. The closure
  coordinate carries both registers, so it is complex; its radial leg is the scale ruler
  (`bridge_radial_leg`). The coupling `g` is a bridge composite (`g_is_bridge_finite`) over the
  four-element Cayley–Dickson cascade index (`g_factor_set_forced`).
- **SPECTRAL = limit-only.** No finite rung determines the content (`spectral_no_finite_exact`) and
  the whole family of rung readings does (`spectral_determined_by_the_whole`), on the tower whose
  modulus is the trinary's own cardinality (`TowerLimitOnlyScope`, `spectral_modulus_is_the_trinary`).
  Every finite accumulation is pinned at some rung (`spectral_finite_content_is_pinned`), and the tower
  carries content that is no finite accumulation (`spectral_scope_is_inhabited`).
- **DISCRETE = lossy quotient.** The discrete invariant `ℝ → ℝ/ℤ`, modelled by `Int.fract`, is
  non-injective (`discrete_lossy`), so it does not determine the continuous value
  (`discrete_undetermines`).

Only the bridge is finite **and** exact (`trinary_scope_asymmetry`).
-/

import RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Foundations.GroundedRoutes.Correspondences.CouplingFactorSetFromHopfTower
import RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization

open Filter Topology
open RET.Foundations.GroundedRoutes.Correspondences.ScaleBridgeMultiViewZeta
open RET.Foundations.GroundedRoutes.Correspondences.DivisionAlgebraSalemCascade
open RET.Foundations.GroundedRoutes.Correspondences.LehmerSystoleC2
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)
open RET.Convergence

/-! ## §1 — BRIDGE: finite-exact (full precision from finite, local data) -/

/-- A **bridge value** is the reading of a FINITE COMPOSITE of closure advances. The closure
coordinate carries both registers — radial (magnitude) and isometric (phase) — so it is complex;
the bridge's composition is additive translation along it, and the multiplicative form is the image
of that law under the reading, derived rather than posited (`BridgeCompositionIsProduct`). -/
noncomputable def bridgeValue {n : ℕ} (d : Fin n → ℂ) : ℂ :=
  BridgeCompositionIsProduct.spiralRead (∑ k, d k)

/-- **F — the bridge reaches its value EXACTLY from FINITE data.** The reading of the finite
composite *is* the finite product of the readings: an `n`-step composite is an `n`-factor product,
attained by `n` applications of the composition law — zero error, a local finite computation, no
limit. Derived from the identity and composition roles alone
(`BridgeCompositionIsProduct.read_sum`); it fails for any reading that is not a homomorphism. -/
theorem bridge_finite_exact {n : ℕ} (d : Fin n → ℂ) :
    bridgeValue d = ∏ k, BridgeCompositionIsProduct.spiralRead (d k) :=
  BridgeCompositionIsProduct.spiral_composite_is_product d

/-- The radial leg of the bridge value is the one-parameter scale ruler — the previous
presentation, recovered as the real-axis restriction. -/
theorem bridge_radial_leg {n : ℕ} (d : Fin n → ℝ) :
    scaleAddress (∑ k, d k) = ∏ k, scaleAddress (d k) :=
  BridgeCompositionIsProduct.scale_composite_is_product d

/-- **F — the RET coupling `g` is a bridge value.** Its value is the reading of the summed
log-local-factors over the cascade index — an instance of the bridge's derived composition law, not
a stipulation about how four numbers combine. The index is the Cayley–Dickson cascade with its
ambient, exactly four and over-determined by Hurwitz and Adams, so the arity is the cascade's rather
than the definition's (`CouplingFactorSetFromHopfTower.factor_set_is_forced`, `g_eq_prod`). -/
theorem g_is_bridge_finite :
    g = CouplingFactorSetFromHopfTower.expReading.read
          (∑ k : HopfTowerWithAmbient.HopfTowerElement,
            Real.log (zetaFactor (CouplingFactorSetFromHopfTower.rho k))) :=
  CouplingFactorSetFromHopfTower.g_is_bridge_composite

/-- The coupling's factor set is the forced four-element cascade index, not four chosen terms. -/
theorem g_factor_set_forced :
    Fintype.card HopfTowerWithAmbient.HopfTowerElement = 4 ∧
    g = ∏ k : HopfTowerWithAmbient.HopfTowerElement,
          zetaFactor (CouplingFactorSetFromHopfTower.rho k) :=
  ⟨HopfTowerWithAmbient.cardinality_four_with_ambient,
   CouplingFactorSetFromHopfTower.g_eq_prod⟩

/-! ## §2 — SPECTRAL: no finite rung determines, the whole tower does -/

/-- The **spectral carrier**: a reading at every rung of the tower, each refining the one below,
with the modulus the trinary's own cardinality. -/
abbrev SpectralCarrier := TowerLimitOnlyScope.TowerElement

/-- **The modulus is the trinary's cardinality**, not a base chosen for the model. -/
theorem spectral_modulus_is_the_trinary : TowerLimitOnlyScope.base = 3 :=
  TowerLimitOnlyScope.base_eq_three

/-- **F — NO finite rung determines the content.** At every rung there are two distinct carriers
that read alike there, so no finite amount of spectral data fixes the value: this is the spectral
scope, at every rung and by the same shape at each. -/
theorem spectral_no_finite_exact (k : ℕ) :
    ∃ x y : SpectralCarrier, x ≠ y ∧ x.view k = y.view k :=
  TowerLimitOnlyScope.no_rung_determines k

/-- **F — the whole family of rung readings does determine it.** Two carriers agreeing at every
rung are equal: the value is carried by the family and by no member of it, which is what "reached only
in the limit" says once it is said about determination. -/
theorem spectral_determined_by_the_whole (x y : SpectralCarrier)
    (h : ∀ k, x.view k = y.view k) : x = y :=
  TowerLimitOnlyScope.all_rungs_determine x y h

/-- **F — finite content is pinned at a finite rung.** The contrast that makes the spectral scope
a distinction rather than a description: a finite accumulation *is* returned exactly by some rung,
which is the bridge's scope. -/
theorem spectral_finite_content_is_pinned (n : ℤ) (hn : 0 ≤ n) :
    ∃ k : ℕ, (TowerLimitOnlyScope.ofInt n).view k = n :=
  TowerLimitOnlyScope.finite_content_is_pinned n hn

/-- **F — and the scope is inhabited.** The carrier whose every rung reads maximally is no finite
accumulation, so there is content the spectral scope holds and the bridge's does not. -/
theorem spectral_scope_is_inhabited (n : ℤ) (hn : 0 ≤ n) :
    TowerLimitOnlyScope.ofInt n ≠ TowerLimitOnlyScope.maximal :=
  TowerLimitOnlyScope.maximal_is_not_finite n hn

/-! ## §3 — DISCRETE: a lossy (non-injective) quotient — does not determine the value -/

/-- **F — the discrete invariant is NON-injective.** The e-invariant residue `ℝ → ℝ/ℤ` (modeled by
`Int.fract`) collapses distinct reals to one image (`fract 0 = fract 1 = 0`, yet `0 ≠ 1`): the discrete
aspect is a *lossy quotient* — exact for the residue/count, but it cannot determine the continuous value. -/
theorem discrete_lossy : ¬ Function.Injective (Int.fract : ℝ → ℝ) := by
  intro h
  have : (0 : ℝ) = 1 := h (by rw [Int.fract_zero, Int.fract_one])
  norm_num at this

/-- **F — distinct continuous values share the discrete invariant.** `Int.fract (x+1) = Int.fract x`
with `x + 1 ≠ x`: the discrete aspect *undetermines* the value (the precision the bridge supplies is
exactly what the quotient discards). -/
theorem discrete_undetermines (x : ℝ) : Int.fract (x + 1) = Int.fract x ∧ x + 1 ≠ x := by
  refine ⟨?_, by linarith⟩
  have h1 : Int.fract (x + 1) = (x + 1) - (⌊x + 1⌋ : ℝ) := rfl
  have h2 : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  rw [h1, h2, Int.floor_add_one]
  push_cast
  ring

/-! ## §4 — Capstone: the three aspects have strictly different precision scopes -/

/-- **F (capstone) — the trinary scope asymmetry.** The three aspects differ in scope, in one
vocabulary — what a reading determines:
(1) **bridge** — the RET coupling `g` is a finite composite over the forced four-element cascade
index, reaching its value EXACTLY from finite data;
(2) **spectral** — no finite rung determines the content, while the whole family of rung readings
does, on a tower whose modulus is the trinary's own cardinality;
(3) **discrete** — the invariant is non-injective, undetermining the continuous value.
Only the bridge is **finite AND exact**. -/
theorem trinary_scope_asymmetry :
    (Fintype.card HopfTowerWithAmbient.HopfTowerElement = 4 ∧
      g = ∏ k : HopfTowerWithAmbient.HopfTowerElement,
            zetaFactor (CouplingFactorSetFromHopfTower.rho k)) ∧
    ((∀ k : ℕ, ∃ x y : SpectralCarrier, x ≠ y ∧ x.view k = y.view k) ∧
      (∀ x y : SpectralCarrier, (∀ k, x.view k = y.view k) → x = y)) ∧
    (¬ Function.Injective (Int.fract : ℝ → ℝ)) :=
  ⟨g_factor_set_forced, ⟨spectral_no_finite_exact, spectral_determined_by_the_whole⟩,
   discrete_lossy⟩

#print axioms bridge_finite_exact
#print axioms g_is_bridge_finite
#print axioms g_factor_set_forced
#print axioms bridge_radial_leg
#print axioms spectral_no_finite_exact
#print axioms spectral_determined_by_the_whole
#print axioms spectral_finite_content_is_pinned
#print axioms spectral_scope_is_inhabited
#print axioms discrete_lossy
#print axioms trinary_scope_asymmetry

end RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization
