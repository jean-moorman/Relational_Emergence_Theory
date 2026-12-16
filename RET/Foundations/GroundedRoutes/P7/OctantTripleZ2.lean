/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.P7.OctantTripleZ2

WSG-geom-P7 grounded route to **(ℤ/2)³ octant ↔ A136 (≡ A097-TRIPLE-Z2-AT-ETA
candidate)** structural correspondence. This is the **L40 module** of the
Phase A formalization sweep (2026-05-12), implementing row 18 of the
maintainer's correspondences table.

## Audit-code reality check

The label "A097-TRIPLE-Z2-AT-ETA" is the candidate-name form; WS15's
registered audit-code for this content is **A136** (per
`WS15_findings.md:6241`, Specification status). Promotion of A136 to
A136-CONFIRMED-TRIPLE-Z2 requires:
  (i) All 5 (L17.3) ratifications (3-of-5; maintainer + WS5 pending).
  (ii) WS6 P7-orientation supply.
  (iii) WS15 composition with kernel Part X cascade
       (A001 + A002 + Q8 + A032 + A037 + A052).

L40 ships at **A136 closure-candidate Lean-anchor** floor, with the three
gates above orthogonal to this module's shipping.

## Decoding to RET first principles

Per WS16 §GGGG.2 + WS3 Session 10 + WSG-geom P7 indexed routes, three
structurally distinct Z/2's act at the η 2-morphism pole:

1. **Orientation-Z/2** — cubical-boundary-orientation on ∂I² ≅ Δ[2];
   π_0(gl_1(𝕊)) = {±1}.
2. **Spin/Parity-Z/2** — π_1^s(𝕊) via η_H (the η Hopf-map carrier);
   the framework's minimal binary modality at the parity stratum.
3. **Conjugation-Z/2** — SW-duality torsor sign on (ev, coev); Sp^{C_2}
   = KR_− at Level 2.

The 8 octant vertices of the cube `[−1, +1]³` carry these three Z/2-actions
independently, producing the 8-fold octant decomposition `(ℤ/2)³` with
cardinality 2³ = 8.

This module Lean-ships the structural correspondence:
- **Octant inductive ≃ (ℤ/2)³ ≃ ThreeZ2_Carriers** (L34 bridge)
- **Three-axis decomposition** matching the three Z/2's at the η-pole

## Naming convention

Following L34's naming for cross-module consistency:
- `orientationZ2` — corresponds to L34's `orientationZ2_squared` bit
- `spinZ2` (or `parityZ2`) — corresponds to L34's `parityZ2_squared` bit
- `conjugationZ2` — corresponds to L34's `conjugationZ2_squared` bit

## R-α verification

This module uses Mathlib's `ZMod`, `Fintype.card`, `decide` and the
existing L26 (`P5.CharacterDuality.card_ZMod_two_cubed`) + L34
(`AZ.ThreeZ2_AZ_Bridge.ThreeZ2_Carriers`) grounded-route infrastructure.
**0 framework-internal axioms**. The framework-side "three Z/2's at the
η-pole" content is recorded as Lean structures.

## Compliance

Ships with **0 sorry, 0 framework-internal axioms**. All facts are
`decide`-provable.

## CNM classification

**CNM-O candidate** at the (ℤ/2)³ ↔ three-Z/2 correspondence level. Five
parallel grounded routes (Mathlib cardinality / inductive octant / bridge
to L34 / 2³ arithmetic / three-axis fiber count) all converge on the
same 8 = 2 × 2 × 2 = three-axis decomposition.

Audit-tag: `[A136 / A097-TRIPLE-Z2-AT-ETA candidate;
closure-candidate Lean-anchor; full A136-CONFIRMED requires WS6
P7-orientation supply + maintainer/WS5 (L17.3) ratifications]`.

**Scope note**: the maintainer's "three trinary roles candidate" (Q-HHX.WS4
territory) is NOT encoded here. That's Phase B (L47-L49) WeightKind /
WeightedTrinary territory. L40 ships the 8-octant ↔ three-Z/2 structural
correspondence only.

## References

* WS3 Sessions 10/13/22-23 — three-Z/2 architecture.
* WS6 Part N + Part OO — spin-priority + AZ baseline AI.
* WS15 findings — A136 audit-code specification (line 6241).
* WS16 §GGGG.2 — η-pole three-Z/2 identification.
* WSH_findings.md Corr 18 — Hopf-structure cross-pole inventory.
* WSG-geom indexed routes — P7 octant infrastructure.
* `RET.Foundations.GroundedRoutes.P5.CharacterDuality` (L26) —
  card_ZMod_two_cubed = 8.
* `RET.Foundations.GroundedRoutes.AZ.ThreeZ2_AZ_Bridge` (L34) —
  ThreeZ2_Carriers structure.
-/

import RET.Foundations.GroundedRoutes.P5.CharacterDuality
import RET.Foundations.GroundedRoutes.AZ.ThreeZ2_AZ_Bridge
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Defs

namespace RET.Foundations.GroundedRoutes.P7.OctantTripleZ2

open RET.Foundations.GroundedRoutes.AZ.ThreeZ2_AZ_Bridge (ThreeZ2_Carriers)

/-! ## The 8-octant inductive structure -/

/-- **Octant inductive type** — the 8 vertices of the cube `[−1, +1]³`,
each labeled by a triple of signs (Positive / Negative on three axes).

Naming convention: `P` = Positive (+1), `N` = Negative (−1).
Triple positions: (Orientation, Spin/Parity, Conjugation) per L34
naming convention. -/
inductive Octant
  | PPP  -- (+1, +1, +1) — baseline / framework-default
  | PPN
  | PNP
  | PNN
  | NPP
  | NPN
  | NNP
  | NNN
deriving DecidableEq, Fintype

/-- **Octant cardinality**: |Octant| = 8 via `decide`. -/
theorem octant_card : Fintype.card Octant = 8 := by decide

/-! ## Three-axis projections (the three Z/2's at the η-pole)

Each octant has three projections to ZMod 2, corresponding to the three
structurally-distinct Z/2's: Orientation, Spin/Parity, Conjugation. -/

/-- **Orientation-Z/2 projection** — first axis (cubical-boundary
orientation; π_0(gl_1(𝕊)) = {±1}). -/
def orientationZ2 : Octant → ZMod 2
  | .PPP => 0 | .PPN => 0 | .PNP => 0 | .PNN => 0
  | .NPP => 1 | .NPN => 1 | .NNP => 1 | .NNN => 1

/-- **Spin/Parity-Z/2 projection** — second axis (π_1^s(𝕊) via η_H). -/
def spinZ2 : Octant → ZMod 2
  | .PPP => 0 | .PPN => 0 | .PNP => 1 | .PNN => 1
  | .NPP => 0 | .NPN => 0 | .NNP => 1 | .NNN => 1

/-- **Conjugation-Z/2 projection** — third axis (SW-duality torsor sign;
Sp^{C_2} at Level 2). -/
def conjugationZ2 : Octant → ZMod 2
  | .PPP => 0 | .PPN => 1 | .PNP => 0 | .PNN => 1
  | .NPP => 0 | .NPN => 1 | .NNP => 0 | .NNN => 1

/-! ## Equivalences (parallel encodings of the 8-fold) -/

/-- **Octant ≃ (ZMod 2)³** — the canonical equivalence via three-axis
projection. Both sides have cardinality 8 (octant_card; L26 card_ZMod_two_cubed).
The equivalence is constructed by hand via 8 explicit cases. -/
def octantEquivZMod2Cubed : Octant ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun o := (orientationZ2 o, spinZ2 o, conjugationZ2 o)
  invFun := fun ⟨a, b, c⟩ =>
    match a, b, c with
    | 0, 0, 0 => .PPP
    | 0, 0, 1 => .PPN
    | 0, 1, 0 => .PNP
    | 0, 1, 1 => .PNN
    | 1, 0, 0 => .NPP
    | 1, 0, 1 => .NPN
    | 1, 1, 0 => .NNP
    | 1, 1, 1 => .NNN
  left_inv := fun o => by cases o <;> rfl
  right_inv := fun ⟨a, b, c⟩ => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- **Octant ≃ ThreeZ2_Carriers (Bool³)** — bridge to L34. Both sides
have cardinality 8 = 2 × 2 × 2 (Bool × Bool × Bool). The framework-default
ThreeZ2_Carriers.default (all-true) corresponds to Octant.PPP. -/
def octantEquivThreeZ2Carriers : Octant ≃ ThreeZ2_Carriers where
  toFun o :=
    { orientationZ2_squared := decide (orientationZ2 o = 0)
      parityZ2_squared := decide (spinZ2 o = 0)
      conjugationZ2_squared := decide (conjugationZ2 o = 0) }
  invFun c :=
    match c.orientationZ2_squared, c.parityZ2_squared,
          c.conjugationZ2_squared with
    | true,  true,  true  => .PPP
    | true,  true,  false => .PPN
    | true,  false, true  => .PNP
    | true,  false, false => .PNN
    | false, true,  true  => .NPP
    | false, true,  false => .NPN
    | false, false, true  => .NNP
    | false, false, false => .NNN
  left_inv := fun o => by cases o <;> rfl
  right_inv := fun c => by
    obtain ⟨a, b, d⟩ := c
    cases a <;> cases b <;> cases d <;> rfl

/-! ## Fintype instance for ThreeZ2_Carriers (via octant equivalence)

L34 derives `DecidableEq` only; we add a local `Fintype` instance for
ThreeZ2_Carriers via the octant equivalence. This keeps L40 self-contained
and doesn't touch L34. -/

/-- **Fintype instance for ThreeZ2_Carriers** via the octant equivalence. -/
instance : Fintype ThreeZ2_Carriers :=
  Fintype.ofEquiv Octant octantEquivThreeZ2Carriers

/-- **Cardinality of ThreeZ2_Carriers**: 8 via the octant equivalence. -/
theorem three_z2_carriers_card : Fintype.card ThreeZ2_Carriers = 8 := by
  rw [Fintype.card_congr octantEquivThreeZ2Carriers.symm]
  exact octant_card

/-! ## Parallel encodings — five routes to 8 = 2 × 2 × 2 -/

/-- **Route 1 (Mathlib cardinality)**: |ZMod 2 × ZMod 2 × ZMod 2| = 8.
Re-exported from L26. -/
theorem route_1_mathlib_card :
    Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) = 8 :=
  RET.Foundations.GroundedRoutes.P5.CharacterDuality.card_ZMod_two_cubed

/-- **Route 2 (inductive octant)**: |Octant| = 8. -/
theorem route_2_inductive_octant : Fintype.card Octant = 8 := octant_card

/-- **Route 3 (bridge to L34)**: |ThreeZ2_Carriers| = 8. -/
theorem route_3_bridge_L34 : Fintype.card ThreeZ2_Carriers = 8 :=
  three_z2_carriers_card

/-- **Route 4 (2³ arithmetic)**: 8 = 2 × 2 × 2 = 2³. -/
theorem route_4_arithmetic : (8 : ℕ) = 2 * 2 * 2 := by decide

/-- **Route 5 (three-axis fiber count)**: each axis projection
(orientation/spin/conjugation) is 2-valued; product of fiber cardinalities
8 = 2 × 2 × 2. Witnessed via the explicit equivalence. -/
theorem route_5_three_axis_fiber :
    Nonempty (Octant ≃ ZMod 2 × ZMod 2 × ZMod 2) :=
  ⟨octantEquivZMod2Cubed⟩

/-! ## Convergence theorem (L40 capstone) -/

/-- **L40 octant-triple-Z/2 convergence**: five parallel routes to the
8-fold octant decomposition all agree. -/
theorem octant_triple_Z2_convergence :
    Fintype.card Octant = 8
      ∧ Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) = 8
      ∧ Fintype.card ThreeZ2_Carriers = 8
      ∧ Nonempty (Octant ≃ ZMod 2 × ZMod 2 × ZMod 2)
      ∧ Nonempty (Octant ≃ ThreeZ2_Carriers) :=
  ⟨octant_card,
   route_1_mathlib_card,
   three_z2_carriers_card,
   ⟨octantEquivZMod2Cubed⟩,
   ⟨octantEquivThreeZ2Carriers⟩⟩

/-! ## Three-fold convergence at the η-pole

The capstone three-fold structural correspondence: three Z/2's at the
η-pole match the three octant axes match the bridge to L34's
ThreeZ2_Carriers. -/

/-- **Octant default ↔ ThreeZ2_Carriers.default**: the framework-baseline
PPP octant maps to the framework-default ThreeZ2 carrier. -/
theorem default_octant_eq_default_threeZ2 :
    octantEquivThreeZ2Carriers Octant.PPP = ThreeZ2_Carriers.default := by
  rfl

/-- **Three-fold capstone**: three Z/2's at η-pole = three octant axes
= three projection coordinates to ThreeZ2_Carriers. Each axis is
2-valued; product is 8. -/
theorem three_fold_at_eta_pole :
    Fintype.card Octant = 8
      ∧ (∀ o : Octant, orientationZ2 o = 0 ∨ orientationZ2 o = 1)
      ∧ (∀ o : Octant, spinZ2 o = 0 ∨ spinZ2 o = 1)
      ∧ (∀ o : Octant, conjugationZ2 o = 0 ∨ conjugationZ2 o = 1) := by
  refine ⟨octant_card, ?_, ?_, ?_⟩
  all_goals
    intro o
    cases o <;> (first | (left; rfl) | (right; rfl))

/-! ## Witness models -/

example : Fintype.card Octant = 8 := octant_card
example : Fintype.card ThreeZ2_Carriers = 8 := three_z2_carriers_card
example : octantEquivThreeZ2Carriers Octant.PPP = ThreeZ2_Carriers.default := rfl

/-! ## Decoding remark

The L40 OctantTripleZ2 module supplies:

1. **8-octant inductive type** with explicit sign-pattern naming
   (PPP through NNN).

2. **Three-axis projections** (`orientationZ2`, `spinZ2`,
   `conjugationZ2`) matching L34's three-Z/2 architecture.

3. **Two canonical equivalences**:
   - `octantEquivZMod2Cubed : Octant ≃ (ZMod 2)³` (Mathlib bridge).
   - `octantEquivThreeZ2Carriers : Octant ≃ ThreeZ2_Carriers` (L34 bridge).

4. **Local Fintype instance for ThreeZ2_Carriers** via the octant
   equivalence (L34 had DecidableEq only; this module adds the
   Fintype instance without modifying L34).

5. **Five parallel routes to 8 = 2 × 2 × 2** with capstone convergence
   theorem `octant_triple_Z2_convergence`.

6. **Three-fold structural capstone** at the η-pole:
   `three_fold_at_eta_pole` recording that each octant axis is
   independently 2-valued, yielding the 8-fold decomposition.

## Honest scope

- This module ships the **structural correspondence** between the
  8-octant decomposition and the three-Z/2 architecture at the
  cardinality + equivalence level.
- The **three trinary roles candidate** (η/ν/σ weighting alignment with
  the three Z/2's) is NOT encoded here; that's Phase B (L47-L49)
  WeightKind / WeightedTrinary territory.
- The **physical interpretation** of which Z/2 corresponds to which
  framework target (Orientation ↔ π_0(gl_1(𝕊)), Spin ↔ π_1^s, Conjugation
  ↔ Sp^{C_2}) follows L34's naming convention; structural identifications
  are WS16 / WSG-geom P7 territory.
- **A136 promotion to A136-CONFIRMED** requires the three gates noted
  in the module header; L40 ships at closure-candidate Lean-anchor floor.

## What this module unblocks

- **L34 cross-references**: future modules invoking ThreeZ2_Carriers can
  now use the Fintype instance from L40.
- **WSG-geom P7 closure**: the (ℤ/2)³ + 8-octant half of the indexed
  P7 routes is now Lean-witnessed at L40 stratum.
- **A136 audit-code**: gets a Lean-anchor at closure-candidate floor;
  ready for WS15 audit-ledger registration.
- **Phase B L47-L49 (three trinaries weighting)**: can cross-reference
  L40's three-axis decomposition as the substrate for WeightKind.

## What this module does NOT claim

- Does NOT derive the three-Z/2 structural identification from RET
  first principles; that lives at WS3 + WS16.
- Does NOT close A136 to A136-CONFIRMED (three gates pending).
- Does NOT identify any specific framework target with any specific Z/2
  beyond the L34 naming convention; structural identifications are
  WS16 / WSG-geom territory.
- Does NOT encode the trinary-role mapping (Phase B territory).
- Does NOT establish the Merkaba polar-tetrahedron pair side of WSG-geom
  P7 (separate geometric content; out of scope for L40). -/

end RET.Foundations.GroundedRoutes.P7.OctantTripleZ2
