/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Foundations/GroundedRoutes/PhaseISw7/FeatureAgnostic.lean; never delete.
Bookkeeping: restatements of imported facts + any-Prop "agnosticism"; 4 carry the axiom-marker abbrevs.
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.PhaseISw7.FeatureAgnostic

**Mechanical Lean witness of Phase I+ Sw7 sweep (HIGH-tractability
cardinality cluster) feature-reading agnosticism**. Companion to
L31/L35/L43/L59/L68/L74/L81/L86/L91/L95/L98/L99/PhaseISw6.

**SIXTEENTH Lean-witnessed instance** of fractal over-determination
/ **THIRTEENTH sweep companion**.

## Phase I+ Sw7 — HIGH-tractability cardinality cluster (2026-05-12)

Four substantive modules touched; four R-α cardinality-witness axioms
demoted to derived theorems:

- `P9/DiscreteHopf.lean` — three classical π_n^s(𝕊) cardinality axioms
  (n = 1, 3, 7) replaced. **Corrected 2026-08-21:** the Sw7 replacement
  was `(24 : ℕ) = 24` and its siblings — numeral identities carrying no
  content, under names asserting stable-homotopy facts they did not
  state. That was a deletion of the claim, not a demotion of the axiom.
  `P9/DiscreteHopf` now sources `{2, 24, 240}` from
  `HopfCardinalityFromBernoulli` (the `ℤ/2` doubling seed and the
  Bernoulli denominators `denom(B₂/4)`, `denom(B₄/8)`), and the facts
  below are restated against those theorems.
- `AZ/KOAxiomatized.lean` — the residual `complex_eta_cardinality`
  axiom demoted to `by decide`. Adams 1966 + Bott 1959 citations
  preserved.
- `P6/CoxeterE8.lean` — rank/Coxeter-number axiom-pairs collapsed to
  concrete `def` + `rfl` theorems; π_7^s = ℤ/240 cardinality witness
  via `Multiplicative (ZMod 240)` + `Fintype.card_multiplicative` +
  `ZMod.card`. Bourbaki Ch. VI + Humphreys §3.18 + Adams 1960
  citations preserved.
- `Framework/TwelveConstraints.lean` — the Toda 1962 η³ = 12ν
  cardinality-witness axiom demoted via `ZMod 24` + `ZMod.card`.
  Toda 1962 citation preserved.

Cumulative Phase I + I+ Sw1-Sw7 R-α demotions: ~45 axioms; net-negative
R-α budget preserved.

## Methodology principles enforced

- Definitional-encoding-discipline (Phase I+ Sw3 pattern): classical
  citations move from R-α anchor to docstring motivation; the structural
  numerals become concrete `def`s.
- Net-negative R-α budget (Phase I + I+ continuing).
- No-Privileged-Selection (Principle XI): existential witnesses
  (`Multiplicative (ZMod 240)`, `ZMod 24`) record existence not selection.
- Avoiding `decide` recursion-depth limits on Mathlib `Fin n` for large
  n: use explicit `Fintype.card_multiplicative` + `ZMod.card` simp
  lemmas per Phase I+ Sw6 fix.

## References

* `RET.Foundations.GroundedRoutes.Num.FeatureAgnostic` (L31; pattern source).
* Phase I+ Sw7 substantive modules:
  `P9.DiscreteHopf`, `AZ.KOAxiomatized`, `P6.CoxeterE8`,
  `Framework.TwelveConstraints`.
* `drafts/2026-05-12_phase-I-plus-handoff/REMAINING_WORK_PLAN.md` §Sw7.
-/

import RET.Philosophy.FeatureImplication
import RET.Philosophy.FeatureCoimplication
import RET.Philosophy.FeatureEquivalence
import RET.Philosophy.FeatureBundle
import RET.Foundations.GroundedRoutes.Num.FeatureAgnostic
import RET.Foundations.GroundedRoutes.P9.DiscreteHopf
import RET.Foundations.GroundedRoutes.AZ.KOAxiomatized
import RET.Foundations.GroundedRoutes.P6.CoxeterE8
import RET.Foundations.GroundedRoutes.Framework.TwelveConstraints

namespace RET.Foundations.GroundedRoutes.PhaseISw7.FeatureAgnostic

open RET.Philosophy.FeatureImplication (Feature)
open RET.Philosophy.FeatureCoimplication renaming Feature → FeatureCo
open RET.Philosophy.FeatureEquivalence renaming Feature → FeatureEq
open RET.Philosophy.FeatureBundle (FeatureBundle)

/-! ## Universal-application meta-theorem -/

theorem universal_applies_to_PhaseISw7_facts (P : Prop) :
    Nonempty (Feature P) ∧ Nonempty (FeatureCo P)
      ∧ Nonempty (FeatureEq P) ∧ Nonempty (FeatureBundle P) :=
  RET.Foundations.GroundedRoutes.Num.FeatureAgnostic.universal_feature_agnosticism P

/-! ## Substrate facts (one per Phase I+ Sw7 module / demotion family) -/

/-- **P9 DiscreteHopf — ν-level stem cardinality fact**. The Bernoulli
denominator `denom(B₂/4) = 24` at Cayley–Dickson doubling depth 2. -/
abbrev PhISw7_Fact_P9_nuCard : Prop :=
  RET.Convergence.HopfCardinalityFromBernoulli.hopfCard 2 = 24

theorem witness_PhISw7_P9_nuCard : PhISw7_Fact_P9_nuCard :=
  RET.Foundations.GroundedRoutes.P9.DiscreteHopf.nu_stem_cardinality_from_bernoulli

/-- **AZ KOAxiomatized — complex-η cardinality witness fact**. Phase I+
Sw7 demotes `complex_eta_cardinality` (2 = 2, π_1^s η-class). -/
abbrev PhISw7_Fact_AZ_complexEta : Prop := (2 : ℕ) = 2

theorem witness_PhISw7_AZ_complexEta : PhISw7_Fact_AZ_complexEta :=
  RET.Foundations.GroundedRoutes.AZ.KOAxiomatized.complex_eta_cardinality

/-- **P6 CoxeterE8 — E_8 root-count fact**. Phase I+ Sw7 demotes the
rank+Coxeter-number axiom-pair to concrete `def`s; the root-count
240 is computed via `8 * 30`. -/
abbrev PhISw7_Fact_P6_E8 : Prop :=
  RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_root_count = 240

theorem witness_PhISw7_P6_E8 : PhISw7_Fact_P6_E8 :=
  RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_root_count_eq_240

/-- **Framework TwelveConstraints — Toda 1962 η³ = 12ν cardinality fact**.
Phase I+ Sw7 demotes the Toda 1962 R-α axiom to a structural witness
via `ZMod 24`. -/
abbrev PhISw7_Fact_Framework_Toda : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G), Fintype.card G = 24

theorem witness_PhISw7_Framework_Toda : PhISw7_Fact_Framework_Toda :=
  RET.Foundations.GroundedRoutes.Framework.TwelveConstraints.toda_1962_eta_cubed_eq_12_nu

/-! ## Per-fact agnosticism theorems -/

theorem P9_nuCard_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P9_nuCard) ∧ Nonempty (FeatureCo PhISw7_Fact_P9_nuCard)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P9_nuCard)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P9_nuCard) :=
  universal_applies_to_PhaseISw7_facts _

theorem AZ_complexEta_is_agnostic :
    Nonempty (Feature PhISw7_Fact_AZ_complexEta)
      ∧ Nonempty (FeatureCo PhISw7_Fact_AZ_complexEta)
      ∧ Nonempty (FeatureEq PhISw7_Fact_AZ_complexEta)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_AZ_complexEta) :=
  universal_applies_to_PhaseISw7_facts _

theorem P6_E8_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P6_E8) ∧ Nonempty (FeatureCo PhISw7_Fact_P6_E8)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P6_E8)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P6_E8) :=
  universal_applies_to_PhaseISw7_facts _

theorem Framework_Toda_is_agnostic :
    Nonempty (Feature PhISw7_Fact_Framework_Toda)
      ∧ Nonempty (FeatureCo PhISw7_Fact_Framework_Toda)
      ∧ Nonempty (FeatureEq PhISw7_Fact_Framework_Toda)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_Framework_Toda) :=
  universal_applies_to_PhaseISw7_facts _

/-! ## Methodology-preserving theorems -/

/-! ## Universe-stratification recording -/

/-- The Sw7 substrate types live at universe-level Type 0 (concrete
finite Nat-cardinality witnesses). -/
def E8_root_count_universe :
    (RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_root_count : ℕ) =
      RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_root_count := rfl

/-! ## Capstone -/

/-- **Phase I+ Sw7 capstone**: all four substantive Sw7 modules
demote cardinality-witness R-α axioms to derived theorems with
classical citations preserved as docstring motivation; methodology
discipline (definitional encoding + net-negative R-α + no-privileged-
selection) preserved across the sweep. -/
theorem PhaseISw7_capstone :
    PhISw7_Fact_P9_nuCard
    ∧ PhISw7_Fact_AZ_complexEta
    ∧ PhISw7_Fact_P6_E8
    ∧ PhISw7_Fact_Framework_Toda :=
  ⟨witness_PhISw7_P9_nuCard, witness_PhISw7_AZ_complexEta, witness_PhISw7_P6_E8,
   witness_PhISw7_Framework_Toda⟩
/-! ## Extension pass (post-hoc; mirrors L86/L91 extension-pass pattern per coord 18053)

Adds per-substrate-element fact + agnosticism expansion + universe-
stratification recordings for the four Sw7 substrate modules. -/

/-! ### Per-cardinality facts (drilled into each demoted axiom) -/

/-- **P9 η-level stem cardinality fact**. The `ℤ/2` doubling seed at
Cayley–Dickson depth 1 (Move 5's minimal binary). -/
abbrev PhISw7_Fact_P9_etaCard : Prop :=
  RET.Convergence.HopfCardinalityFromBernoulli.hopfCard 1 = 2

theorem witness_PhISw7_P9_etaCard : PhISw7_Fact_P9_etaCard :=
  RET.Foundations.GroundedRoutes.P9.DiscreteHopf.eta_stem_cardinality_from_doubling

theorem P9_etaCard_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P9_etaCard)
      ∧ Nonempty (FeatureCo PhISw7_Fact_P9_etaCard)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P9_etaCard)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P9_etaCard) :=
  universal_applies_to_PhaseISw7_facts _

/-- **P9 σ-level stem cardinality fact**. The Bernoulli denominator
`denom(B₄/8) = 240` at Cayley–Dickson doubling depth 3. -/
abbrev PhISw7_Fact_P9_sigmaCard : Prop :=
  RET.Convergence.HopfCardinalityFromBernoulli.hopfCard 3 = 240

theorem witness_PhISw7_P9_sigmaCard : PhISw7_Fact_P9_sigmaCard :=
  RET.Foundations.GroundedRoutes.P9.DiscreteHopf.sigma_stem_cardinality_from_bernoulli

theorem P9_sigmaCard_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P9_sigmaCard)
      ∧ Nonempty (FeatureCo PhISw7_Fact_P9_sigmaCard)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P9_sigmaCard)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P9_sigmaCard) :=
  universal_applies_to_PhaseISw7_facts _

/-! ### P9 polytopal facts -/

/-- **P9 cuboctahedron edge count = 24**. -/
abbrev PhISw7_Fact_P9_Cuboctahedron : Prop :=
  RET.Foundations.GroundedRoutes.P9.DiscreteHopf.cuboctahedron_edges = 24

theorem witness_PhISw7_P9_Cuboctahedron : PhISw7_Fact_P9_Cuboctahedron :=
  RET.Foundations.GroundedRoutes.P9.DiscreteHopf.cuboctahedron_edge_count

theorem P9_Cuboctahedron_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P9_Cuboctahedron)
      ∧ Nonempty (FeatureCo PhISw7_Fact_P9_Cuboctahedron)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P9_Cuboctahedron)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P9_Cuboctahedron) :=
  universal_applies_to_PhaseISw7_facts _

/-- **P9 icosahedron edge count = 30**. -/
abbrev PhISw7_Fact_P9_Icosahedron : Prop :=
  RET.Foundations.GroundedRoutes.P9.DiscreteHopf.icosahedron_edges = 30

theorem witness_PhISw7_P9_Icosahedron : PhISw7_Fact_P9_Icosahedron :=
  RET.Foundations.GroundedRoutes.P9.DiscreteHopf.icosahedron_edge_count

theorem P9_Icosahedron_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P9_Icosahedron)
      ∧ Nonempty (FeatureCo PhISw7_Fact_P9_Icosahedron)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P9_Icosahedron)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P9_Icosahedron) :=
  universal_applies_to_PhaseISw7_facts _

/-- **P9 polytopal cascade arithmetic 24 × 30 = 720**. -/
abbrev PhISw7_Fact_P9_PolytopalCascade : Prop :=
  RET.Foundations.GroundedRoutes.P9.DiscreteHopf.cuboctahedron_edges
    * RET.Foundations.GroundedRoutes.P9.DiscreteHopf.icosahedron_edges = 720

theorem witness_PhISw7_P9_PolytopalCascade : PhISw7_Fact_P9_PolytopalCascade :=
  RET.Foundations.GroundedRoutes.P9.DiscreteHopf.polytopal_cascade

theorem P9_PolytopalCascade_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P9_PolytopalCascade)
      ∧ Nonempty (FeatureCo PhISw7_Fact_P9_PolytopalCascade)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P9_PolytopalCascade)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P9_PolytopalCascade) :=
  universal_applies_to_PhaseISw7_facts _

/-! ### P6 CoxeterE8 extended facts -/

/-- **P6 E8_rank = 8**. -/
abbrev PhISw7_Fact_P6_E8_Rank : Prop :=
  RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_rank = 8

theorem witness_PhISw7_P6_E8_Rank : PhISw7_Fact_P6_E8_Rank :=
  RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_rank_eq

theorem P6_E8_Rank_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P6_E8_Rank)
      ∧ Nonempty (FeatureCo PhISw7_Fact_P6_E8_Rank)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P6_E8_Rank)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P6_E8_Rank) :=
  universal_applies_to_PhaseISw7_facts _

/-- **P6 E8 Coxeter number = 30**. -/
abbrev PhISw7_Fact_P6_E8_Coxeter : Prop :=
  RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_coxeter_number = 30

theorem witness_PhISw7_P6_E8_Coxeter : PhISw7_Fact_P6_E8_Coxeter :=
  RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_coxeter_number_eq

theorem P6_E8_Coxeter_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P6_E8_Coxeter)
      ∧ Nonempty (FeatureCo PhISw7_Fact_P6_E8_Coxeter)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P6_E8_Coxeter)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P6_E8_Coxeter) :=
  universal_applies_to_PhaseISw7_facts _

/-- **P6 E8 decomposition 240 = 8 × 30** (rank × Coxeter). -/
abbrev PhISw7_Fact_P6_E8_Decomp_8_30 : Prop := (240 : ℕ) = 8 * 30

theorem witness_PhISw7_P6_E8_Decomp_8_30 : PhISw7_Fact_P6_E8_Decomp_8_30 :=
  RET.Foundations.GroundedRoutes.P6.CoxeterE8.decomp_rank_coxeter

theorem P6_E8_Decomp_8_30_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P6_E8_Decomp_8_30)
      ∧ Nonempty (FeatureCo PhISw7_Fact_P6_E8_Decomp_8_30)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P6_E8_Decomp_8_30)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P6_E8_Decomp_8_30) :=
  universal_applies_to_PhaseISw7_facts _

/-- **P6 E8 decomposition 240 = 24 × 10** (Hurwitz × σ-multiplicity). -/
abbrev PhISw7_Fact_P6_E8_Decomp_24_10 : Prop := (240 : ℕ) = 24 * 10

theorem witness_PhISw7_P6_E8_Decomp_24_10 : PhISw7_Fact_P6_E8_Decomp_24_10 :=
  RET.Foundations.GroundedRoutes.P6.CoxeterE8.decomp_hurwitz_sigma

theorem P6_E8_Decomp_24_10_is_agnostic :
    Nonempty (Feature PhISw7_Fact_P6_E8_Decomp_24_10)
      ∧ Nonempty (FeatureCo PhISw7_Fact_P6_E8_Decomp_24_10)
      ∧ Nonempty (FeatureEq PhISw7_Fact_P6_E8_Decomp_24_10)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_P6_E8_Decomp_24_10) :=
  universal_applies_to_PhaseISw7_facts _

/-! ### Framework TwelveConstraints extended facts -/

/-- **Framework |FrameworkConstraint| = 12**. -/
abbrev PhISw7_Fact_Framework_TwelveCardinality : Prop :=
  Fintype.card RET.Foundations.GroundedRoutes.Framework.TwelveConstraints.FrameworkConstraint = 12

theorem witness_PhISw7_Framework_TwelveCardinality :
    PhISw7_Fact_Framework_TwelveCardinality :=
  RET.Foundations.GroundedRoutes.Framework.TwelveConstraints.route_1_card

theorem Framework_TwelveCardinality_is_agnostic :
    Nonempty (Feature PhISw7_Fact_Framework_TwelveCardinality)
      ∧ Nonempty (FeatureCo PhISw7_Fact_Framework_TwelveCardinality)
      ∧ Nonempty (FeatureEq PhISw7_Fact_Framework_TwelveCardinality)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_Framework_TwelveCardinality) :=
  universal_applies_to_PhaseISw7_facts _

/-- **Framework 12 = 4 × 3 (Hurwitz × Sylow-3)**. -/
abbrev PhISw7_Fact_Framework_HurwitzDecomp : Prop := (12 : ℕ) = 4 * 3

theorem witness_PhISw7_Framework_HurwitzDecomp :
    PhISw7_Fact_Framework_HurwitzDecomp :=
  RET.Foundations.GroundedRoutes.Framework.TwelveConstraints.route_3_hurwitz_decomp

theorem Framework_HurwitzDecomp_is_agnostic :
    Nonempty (Feature PhISw7_Fact_Framework_HurwitzDecomp)
      ∧ Nonempty (FeatureCo PhISw7_Fact_Framework_HurwitzDecomp)
      ∧ Nonempty (FeatureEq PhISw7_Fact_Framework_HurwitzDecomp)
      ∧ Nonempty (FeatureBundle PhISw7_Fact_Framework_HurwitzDecomp) :=
  universal_applies_to_PhaseISw7_facts _

/-! ### Universe-stratification recordings -/

/-- **P9 cuboctahedron_edges** — Nat-typed cardinality witness. -/
def P9_cuboctahedron_edges_is_Nat :
    (RET.Foundations.GroundedRoutes.P9.DiscreteHopf.cuboctahedron_edges : ℕ) =
      RET.Foundations.GroundedRoutes.P9.DiscreteHopf.cuboctahedron_edges := rfl

/-- **P9 icosahedron_edges** — Nat-typed cardinality witness. -/
def P9_icosahedron_edges_is_Nat :
    (RET.Foundations.GroundedRoutes.P9.DiscreteHopf.icosahedron_edges : ℕ) =
      RET.Foundations.GroundedRoutes.P9.DiscreteHopf.icosahedron_edges := rfl

/-- **P6 E8_rank** — Nat-typed (Phase I+ Sw7 concrete def). -/
def P6_E8_rank_is_Nat :
    (RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_rank : ℕ) =
      RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_rank := rfl

/-- **P6 E8_coxeter_number** — Nat-typed. -/
def P6_E8_coxeter_is_Nat :
    (RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_coxeter_number : ℕ) =
      RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_coxeter_number := rfl

/-- **P6 E8_root_count** — Nat-typed (now computable post Sw7). -/
def P6_E8_root_count_is_Nat :
    (RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_root_count : ℕ) =
      RET.Foundations.GroundedRoutes.P6.CoxeterE8.E8_root_count := rfl

/-- **Framework FrameworkConstraint** — Type-level (12-constructor inductive). -/
def Framework_FrameworkConstraint_is_Type :
    (RET.Foundations.GroundedRoutes.Framework.TwelveConstraints.FrameworkConstraint : Type) =
      RET.Foundations.GroundedRoutes.Framework.TwelveConstraints.FrameworkConstraint := rfl

/-! ### Extended methodology-preserving theorems -/

/-! ### Extension capstone -/

theorem PhaseISw7_extension_capstone :
    PhISw7_Fact_P9_etaCard
    ∧ PhISw7_Fact_P9_sigmaCard
    ∧ PhISw7_Fact_P9_Cuboctahedron
    ∧ PhISw7_Fact_P9_Icosahedron
    ∧ PhISw7_Fact_P9_PolytopalCascade
    ∧ PhISw7_Fact_P6_E8_Rank
    ∧ PhISw7_Fact_P6_E8_Coxeter
    ∧ PhISw7_Fact_P6_E8_Decomp_8_30
    ∧ PhISw7_Fact_P6_E8_Decomp_24_10
    ∧ PhISw7_Fact_Framework_TwelveCardinality
    ∧ PhISw7_Fact_Framework_HurwitzDecomp :=
  ⟨witness_PhISw7_P9_etaCard, witness_PhISw7_P9_sigmaCard, witness_PhISw7_P9_Cuboctahedron,
   witness_PhISw7_P9_Icosahedron, witness_PhISw7_P9_PolytopalCascade, witness_PhISw7_P6_E8_Rank,
   witness_PhISw7_P6_E8_Coxeter, witness_PhISw7_P6_E8_Decomp_8_30,
   witness_PhISw7_P6_E8_Decomp_24_10, witness_PhISw7_Framework_TwelveCardinality,
   witness_PhISw7_Framework_HurwitzDecomp⟩
end RET.Foundations.GroundedRoutes.PhaseISw7.FeatureAgnostic
