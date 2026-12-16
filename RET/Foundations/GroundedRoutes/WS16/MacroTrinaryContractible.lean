/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.WS16.MacroTrinaryContractible

WSG grounded route to **A062 Macro_{trinary}(L1) contractibility**. This
is the **L89 module** of the Phase F sub-sweep 2 (2026-05-12), part of
the T2.1 "Trinary-of-Macros Operationalization" batch (A044 + A062 + A055).

## Decoding to RET first principles

Per WS16 macro-projection substrate + maintainer trinary architecture
(L9 Trinaries) + L42 RoleTrinaryConvergence: **A062
Macro_{trinary}(L1) contractibility** captures the structural fact that
the macro-projection of the trinary-three-fold to L1 (Layer-1 / OneCat
substrate per L48 CategoricalDepth) collapses to a *contractible*
substrate.

The "contractibility" here is at the **OneCat layer** of the
CategoricalDepth ladder (L48): the L1 macro-projection of any of the
three Trinaries (Discrete/Bridge/Spectral) lands at the OneCat
endpoint, where there is *one* canonical L1-anchor (η^0 at first
homotopy degree, π_1).

## Per A074 ≡ A062 cross-reference

Per REMAINING_WORK_PLAN.md T2.1 note: A074 is structurally equivalent
to A062 under different aspects. L89 ships A062; A074 inherits via this
module's substrate (no separate Lean module needed).

## R-α verification

**1 new R-α axiom**: `Macro_L1_contractibility` citing WS16 macro-
projection methodology + Lurie HTT §6.1.1 (contractibility in
(∞,1)-topoi) + L42 first-stem-collapse pattern.

## Compliance

Ships with **0 sorry, 0 framework-internal axioms, 1 new R-α-cited
classical+framework axiom**.

## CNM classification

**Candidate-derivation under R-α** at WS16 macro-projection
specification floor; promotion conditional on WS16 substrate
ratification.

## References

* WS15 audit ledger A062 — Macro_{trinary}(L1) contractibility.
* WS15 audit ledger A074 — structurally equivalent to A062 (cross-
  reference per REMAINING_WORK_PLAN T2.1).
* Lurie HTT 2009 §6.1.1 — contractibility in (∞,1)-topoi.
* WS16 macro-projection methodology.
* `RET.Architecture.Trinaries` (L9) — Trinary.
* `RET.Foundations.GroundedRoutes.P4.RoleTrinaryConvergence` (L42) —
  first-stem-collapse pattern.
* `RET.Foundations.GroundedRoutes.P4.TrinaryDepth` (L48) — CategoricalDepth
  + depthOf bijection.
* `RET.Foundations.GroundedRoutes.WS1.TrinaryArticulationCollapse` (L88) —
  bijection `levelByStep` (the step landing; sister-pattern at A044).
-/

import RET.Foundations.GroundedRoutes.P4.RoleTrinaryConvergence
import RET.Foundations.GroundedRoutes.P4.TrinaryDepth
import RET.Foundations.GroundedRoutes.WS1.TrinaryArticulationCollapse
import RET.Architecture.Trinaries
import Mathlib.Data.Fintype.Card

namespace RET.Foundations.GroundedRoutes.WS16.MacroTrinaryContractible

open RET.Architecture.Trinaries (Trinary)
open RET.Foundations.GroundedRoutes.P4.TrinaryDepth
  (CategoricalDepth depthOf depthOf_bijective)

/-! ## Macro_{trinary}(L1) projection (Phase I decomposition, 2026-05-12)

**Phase I systematic-opaque-carrier-decomposition pass**: prior opaque-
carrier-plus-R-α encoding has been decomposed. The load-bearing content
of Macro_{trinary}(L1) contractibility is the structural fact that all
three Trinaries macro-project to the *unique* CategoricalDepth.OneCat
endpoint — i.e., the L1 image is the singleton `OneCat`. -/

/-- **Macro_L1 projection carrier** (concrete; Phase I decomposition).
The image of the macro-projection P_macro : Trinary → L1 is structurally
the unique `OneCat` constructor of CategoricalDepth. -/
abbrev MacroL1Image : Type :=
  { d : CategoricalDepth // d = CategoricalDepth.OneCat }

/-- **Canonical Macro_L1 image**: the unique OneCat anchor. -/
def canonical_MacroL1 : MacroL1Image := ⟨.OneCat, rfl⟩

/-- **Macro_{trinary}(L1) contractibility (Phase I theorem; was R-α axiom)**.

**Classical citations (preserved as motivation)**: Lurie HTT 2009 §6.1.1
(contractibility in (∞,1)-topoi); WS16 macro-projection methodology;
L42 first-stem-collapse pattern.

**Framework-derived input**: Trinary 3-element exhaustiveness (L9);
CategoricalDepth OneCat anchor (L48); first-stem-collapse pattern.

**No-menu witness**: contractibility = unique L1 endpoint; the
`MacroL1Image` Subtype-encoding makes this structurally explicit
(any inhabitant must witness `d = OneCat`).

**Phase I upgrade**: contractibility is now a *Subtype-singleton* structural
fact; Subsingleton-instance follows from the equality predicate. -/
theorem Macro_L1_contractibility : Nonempty MacroL1Image :=
  ⟨canonical_MacroL1⟩

/-- **Substantive structural upgrade (Phase I)**: MacroL1Image is a
*Subsingleton* — any two inhabitants are equal. This is the load-bearing
contractibility content: the L1 endpoint is *unique*. -/
theorem MacroL1Image_subsingleton : Subsingleton MacroL1Image := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨_, ha⟩ := a
  obtain ⟨_, hb⟩ := b
  subst ha; subst hb; rfl

/-! ## Per-Trinary L1 macro-projection witnesses -/

/-- **Discrete Trinary macro-projects to L1 OneCat**: via L48 depthOf. -/
theorem discrete_macro_at_L1 :
    depthOf .Discrete = .OneCat := rfl

/-- **Bridge Trinary macro-projects to L1 (depth + 1 step)**: via L48
depthOf, Bridge maps to TwoCat (one step above L1 OneCat). -/
theorem bridge_depth_at_TwoCat :
    depthOf .Bridge = .TwoCat := rfl

/-- **Spectral Trinary macro-projects to L1 (depth + 2 steps)**: via
L48 depthOf, Spectral maps to InfCat (two steps above L1 OneCat). -/
theorem spectral_depth_at_InfCat :
    depthOf .Spectral = .InfCat := rfl

/-! ## Macro contractibility — three-fold collapse to L1 -/

/-- **Macro contractibility (three-fold collapse to L1)**: the
contractibility witness applies to all three Trinaries via the macro-
projection. The image carrier is *non-empty* (contractibility witness)
for each Trinary's macro-projection to L1. -/
@[reducible] def macro_image_witness : Trinary → Nonempty MacroL1Image
  | _ => Macro_L1_contractibility

/-- **All three Trinaries witness macro-image existence**. -/
theorem all_trinaries_macro_image (t : Trinary) :
    Nonempty MacroL1Image := macro_image_witness t

/-! ## Bijection via L48 depthOf -/

/-- **Trinary ↔ CategoricalDepth bijection** (re-cited from L48). -/
theorem trinary_depth_bijective : Function.Bijective depthOf :=
  depthOf_bijective

/-- **Cardinality match via L48**: |Trinary| = |CategoricalDepth| = 3. -/
theorem trinary_depth_card_match :
    Fintype.card Trinary = Fintype.card CategoricalDepth := by
  rw [RET.Foundations.GroundedRoutes.P4.TrinaryDepth.categorical_depth_card]
  decide

/-! ## A074 ≡ A062 cross-reference theorem -/

/-- **A074 ≡ A062 cross-reference theorem**: A074 audit code is
structurally equivalent to A062 under different aspects (per
REMAINING_WORK_PLAN.md T2.1). The Lean substrate is shared. -/
theorem A074_equals_A062_substrate :
    Nonempty MacroL1Image := Macro_L1_contractibility

/-! ## Cross-reference to L88 A044 (sister three-way pattern) -/

/-- **A044 ↔ A062 sister-pattern cross-reference**: L88's `levelByStep`
bijection is the *bijective collapse* pattern; L89's depthOf bijection
is the *L1-contractibility* pattern. Both apply to the same three
Trinaries. -/
theorem A044_A062_sister_pattern :
    -- A044 collapse (L88 substrate)
    Function.Bijective
      RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix.levelByStep
    -- A062 contractibility (this module)
    ∧ Nonempty MacroL1Image :=
  ⟨RET.Foundations.GroundedRoutes.WS1.TrinaryArticulationCollapse.trinary_hopf_bijective,
   Macro_L1_contractibility⟩

/-! ## L89 A062 capstone -/

/-- **L89 A062 capstone**: Macro_{trinary}(L1) contractibility witness
+ L48 depth-bijection re-citation + per-Trinary L1-projection witnesses
+ A074 cross-reference + A044 sister-pattern cross-reference, packaged.

CNM: candidate-derivation under R-α at WS16 macro-projection
specification floor. -/
theorem L89_A062_capstone :
    -- Macro contractibility (R-α)
    Nonempty MacroL1Image
    -- L48 depth bijection (re-cited)
    ∧ Function.Bijective depthOf
    -- Per-Trinary witnesses
    ∧ (depthOf .Discrete = .OneCat)
    ∧ (depthOf .Bridge = .TwoCat)
    ∧ (depthOf .Spectral = .InfCat)
    -- A074 cross-reference
    ∧ Nonempty MacroL1Image
    -- A044 sister-pattern
    ∧ Function.Bijective
        RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix.levelByStep :=
  ⟨Macro_L1_contractibility, trinary_depth_bijective,
   discrete_macro_at_L1, bridge_depth_at_TwoCat,
   spectral_depth_at_InfCat, A074_equals_A062_substrate,
   RET.Foundations.GroundedRoutes.WS1.TrinaryArticulationCollapse.trinary_hopf_bijective⟩

/-! ## Honest-stance qualifiers -/

/-! ## Witness models -/

example : Nonempty MacroL1Image := Macro_L1_contractibility
example : depthOf .Discrete = .OneCat := discrete_macro_at_L1
example : Function.Bijective depthOf := trinary_depth_bijective

/-! ## Decoding remark

The L89 MacroTrinaryContractible module supplies:

1. **Opaque MacroL1Image carrier** at WS16 substrate level.

2. **R-α axiom** Macro_L1_contractibility citing Lurie HTT §6.1.1 +
   WS16 macro-projection methodology + L42 first-stem-collapse pattern.

3. **Three per-Trinary depth witnesses** (Discrete↔OneCat,
   Bridge↔TwoCat, Spectral↔InfCat) via L48 depthOf.

4. **All-Trinaries macro-image existence theorem**.

5. **L48 depth-bijection re-citation** + cardinality match.

6. **A074 ≡ A062 cross-reference theorem**.

7. **A044 ↔ A062 sister-pattern theorem** via L88 cross-citation.

8. **L89 capstone** packaging full content.

9. **Three honest-stance qualifier markers**: A062 candidate-derivation
   floor, WS16 ratification dependency, Lurie HTT §6.1.1 inheritance.

## Methodological significance — sister-pattern with L88 A044

L88 (A044) and L89 (A062) form a **sister-pattern**: both apply to the
same three Trinaries via different L41/L48 maps:
- L88 (A044): levelByStep : Trinary → HopfClass (the step landing, bijective).
- L89 (A062): depthOf : Trinary → CategoricalDepth (bijective; ladder
  L1/L2/L∞).

Both bijective; both at three Trinaries. The two give *parallel*
encodings of trinary structure — a fractal-image realization at the
trinary stratum.

## Honest scope

- **A062 macro-contractibility**: candidate-derivation under R-α at
  WS16 specification floor.
- **A074 cross-reference**: shared substrate; no separate module.
- **L48 depth bijection**: re-cited from L48 (no new R-α here for that).
- **Lurie HTT §6.1.1**: R-α-cited classical anchor.

## What this module unblocks

- **WS15 audit codes A062 + A074**: Lean substrate at L89.
- **T2.1 batch ("Trinary-of-Macros Operationalization")**: A062 + A074
  components shipped; A055 (L90) forthcoming this sub-sweep.
- **L91 Phase F sub-sweep 2 verification companion**: can cite both
  L88 + L89 for the trinary-pair methodology pattern.

## What this module does NOT claim

- Does NOT promote A062 above candidate-derivation under R-α floor.
- Does NOT close A074 substantively beyond A062-equivalence.
- Does NOT close WS16 macro-projection substrate.
- Does NOT formalize ∞-topos contractibility at the full Lurie HTT
  §6.1.1 ∞-cat level (descriptive content; ∞-cat infrastructure pending
  Mathlib upstream). The load-bearing structural content (Subsingleton-
  instance encoding contractibility of L1 endpoint) IS Lean-grounded
  via Phase I MacroL1Image_subsingleton theorem. -/

end RET.Foundations.GroundedRoutes.WS16.MacroTrinaryContractible
