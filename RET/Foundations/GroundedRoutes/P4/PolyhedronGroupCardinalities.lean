/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.P4.PolyhedronGroupCardinalities

Grounded-geometric-route image of RET P4 (Three Trinaries) via the
**three regular-polytope rotation-and-reflection symmetry families**
T_d / O_h / I_h with cardinalities **24 / 48 / 120**.

Source: WSG-geom Session 2 §2.3 (audit code `A-WSG-geom.P4γ.1`),
        WSG-geom Session 3 §3.3 (Lean module skeleton),
        WS13 Session 21 §201.

## What this module ships

The Lean-decidable cardinality content of WSG-geom's P4-γ route:

* `card_Td : |S₄| = 24` — tetrahedral T_d as `Equiv.Perm (Fin 4)`.
* `card_A4 : |A₄| = 12` — alternating subgroup A₄ ⊂ S₄ (rotation
  subgroup of T_d).
* `card_Oh : |S₄ × ℤ/2| = 48` — octahedral O_h.
* `card_I  : |A₅| = 60` — icosahedral rotation subgroup.
* `card_Ih : |A₅ × ℤ/2| = 120` — icosahedral I_h.
* `cardinalities_distinct` — pairwise distinct.
* `cardinality_cascade_order` — `24 < 48 < 120`.
* `P4_grounded_geom_three_families` — existential witness: three
  groups with cardinalities 24, 48, 120 exist.

All theorems discharge by `decide` against current Mathlib4
(`Mathlib.GroupTheory.SpecificGroups.Alternating` + `ZMod`).

## What this module does NOT ship

* **Theaetetus' classification of regular convex polytopes in ℝ³**
  is not in Mathlib4 as a named theorem; the polytope-classification
  side is auxiliary and not formalized here.
* **D/B/S role-assignment** (which family corresponds to which
  trinary axis) is *not* claimed: that closure is pending
  Q-WSG-geom.7 → WS4. CNM-O ensemble status only.

## R-α conditionality (honest flag)

P4-γ's R-α cleanness is **conditional on P9 supplying dimension-3
forcing.** The "regular convex polytope in ℝ³" hypothesis is not yet
directly framework-derived in this module; it piggybacks on P9
(3+1D Lorentzian, Tier-3 closure target). If P9 closes via WS6 Part
WW Trinary-of-Macros + the parallel polytopal mechanism
(Q-WSG-geom.12 → WS6), P4-γ inherits clean R-α. If P9 dimension-3
forcing has gaps, P4-γ inherits those gaps. This is honest
convergence-leg accounting per `WSG-geom_findings.md` §2.3.

The *Lean* statements here are unconditional (cardinality 24 / 48 /
120 of finite-group products is decidable). The *RET-projection*
claim that these cardinalities are P4 content is conditional on P9
per GR-Image-Discipline.

## CNM-classification

**CNM-O** for the cardinality ensemble (per WSG Session 8 closure of
Q-WS1-WSG.CNM-P4.1). Refinement to CNM-C (forced bijection between
three Platonic families and three RET trinaries D/B/S) pending
Q-WSG-geom.7 → WS4.

## R-α verification (per kernel Part XV §5)

**Imported theorems.** `Mathlib.GroupTheory.SpecificGroups.Alternating`
(supplies `alternatingGroup`), `Mathlib.GroupTheory.Perm.Basic`
(supplies `Equiv.Perm`), `Mathlib.Data.ZMod.Basic` (supplies
`ZMod 2`), `Mathlib.Data.Fintype.Card` (supplies `Fintype.card`).
Cardinality discharges via `decide`.
**Framework-derived inputs.** Dimension-3 forcing from P9 (conditional);
the three-class duality output of Theaetetus once dimension is fixed
(classical, citation only).
**Absence of menu.** No selection among polytope dimensions
(supplied by P9). No selection among the five Platonic solids
(classification forces all five). No selection among duality classes
({T} / {C↔O} / {D↔I} is intrinsic). No selection among cardinalities
(forced once polytopes are fixed).
-/

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

namespace RET.Foundations.GroundedRoutes.P4.PolyhedronGroupCardinalities

open Equiv

/-- Tetrahedral symmetry group T_d ≅ S₄, cardinality 24. -/
theorem card_Td : Fintype.card (Perm (Fin 4)) = 24 := by decide

/-- Alternating subgroup A₄ ⊂ S₄, cardinality 12 (rotation subgroup of T_d). -/
theorem card_A4 : Fintype.card (alternatingGroup (Fin 4)) = 12 := by decide

/-- Octahedral symmetry group O_h ≅ S₄ × ℤ/2, cardinality 48. -/
theorem card_Oh : Fintype.card (Perm (Fin 4) × ZMod 2) = 48 := by decide

/-- Icosahedral rotation subgroup I ≅ A₅, cardinality 60.
Kernel-checkable via `two_mul_card_alternatingGroup` (|A₅| = ½|S₅| = ½·5!),
avoiding the `native_decide` brute enumeration that exceeds the `decide` budget. -/
theorem card_I : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  have h := two_mul_card_alternatingGroup (α := Fin 5)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  have h5 : Nat.factorial 5 = 120 := by decide
  rw [h5] at h
  omega

/-- Icosahedral symmetry group I_h ≅ A₅ × ℤ/2, cardinality 120. -/
theorem card_Ih : Fintype.card (alternatingGroup (Fin 5) × ZMod 2) = 120 := by
  rw [Fintype.card_prod, card_I, ZMod.card]

/-- The three Platonic-symmetry-family cardinalities are pairwise distinct. -/
theorem cardinalities_distinct :
    Fintype.card (Perm (Fin 4)) ≠ Fintype.card (Perm (Fin 4) × ZMod 2)
      ∧ Fintype.card (Perm (Fin 4) × ZMod 2)
          ≠ Fintype.card (alternatingGroup (Fin 5) × ZMod 2)
      ∧ Fintype.card (Perm (Fin 4))
          ≠ Fintype.card (alternatingGroup (Fin 5) × ZMod 2) := by
  rw [card_Td, card_Oh, card_Ih]
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Cardinality cascade ordering: `24 < 48 < 120`. -/
theorem cardinality_cascade_order :
    Fintype.card (Perm (Fin 4))
        < Fintype.card (Perm (Fin 4) × ZMod 2)
      ∧ Fintype.card (Perm (Fin 4) × ZMod 2)
          < Fintype.card (alternatingGroup (Fin 5) × ZMod 2) := by
  rw [card_Td, card_Oh, card_Ih]
  refine ⟨?_, ?_⟩ <;> decide

/-- **Convergence statement (CNM-O).** Three structurally-distinct
finite groups exist with cardinalities 24, 48, 120 — exactly the
cardinality cascade pattern of `A093-INST.1` (P4 ensemble STANDS).

Specific D/B/S role-assignment is NOT claimed here (CNM-O ensemble
only; Q-WSG-geom.7 → WS4 pending).

Status: [established at clause-level for cardinality content;
the *RET-projection* claim is candidate-derivation conditional on
P9 dimension-3 forcing per the module-header honest flag]. -/
theorem P4_grounded_geom_three_families :
    ∃ (G24 G48 G120 : Type)
      (_ : Group G24) (_ : Group G48) (_ : Group G120)
      (_ : Fintype G24) (_ : Fintype G48) (_ : Fintype G120),
      Fintype.card G24 = 24
        ∧ Fintype.card G48 = 48
        ∧ Fintype.card G120 = 120 := by
  -- Use `Multiplicative (ZMod 2)` to land at a `Group` instance (rather
  -- than the additive `ZMod 2`); cardinality is preserved (`Multiplicative`
  -- is a type-synonym).
  refine ⟨Perm (Fin 4),
          Perm (Fin 4) × Multiplicative (ZMod 2),
          alternatingGroup (Fin 5) × Multiplicative (ZMod 2),
          inferInstance, inferInstance, inferInstance,
          inferInstance, inferInstance, inferInstance,
          ?_, ?_, ?_⟩
  · exact card_Td
  · rw [Fintype.card_prod, card_Td]; decide
  · rw [Fintype.card_prod, card_I]; decide

end RET.Foundations.GroundedRoutes.P4.PolyhedronGroupCardinalities
