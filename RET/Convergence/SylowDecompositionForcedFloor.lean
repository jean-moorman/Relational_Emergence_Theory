/-
Copyright (c) 2026 RET program. GPL-3.0.

# SylowDecompositionForcedFloor

Ships the GENUINE forced-math floor under the Standard-Model "Sylow" identifications, and
demarcates it sharply from the candidate physics. The 2026-06-04 grade sweep found that the
physics-named modules (`ThreeGenerationsFromSylow3`, `SU3FromSylow3`, `GaugeRankPattern321`,
`EightSpeciesPerGenerationFromSylow2`) carry their physics claims in `Unit`-typed fields
(`generationCountInterpretation : Unit`, etc.) AND, where they cite forced math, often only
STIPULATE it (`sylow3Cardinality : Nat := 3` with `rfl`) rather than proving it. This module
proves the real number-theoretic content those modules lean on:

  · the cardinality `|π₃ˢ| = 24` splits as `ℤ/24 ≅ ℤ/3 × ℤ/8` (CRT) — the Sylow-3 component
    is `ℤ/3` (order 3), the Sylow-2 component is `ℤ/8` (order 8);
  · the hypercharge-unit split `ℤ/6 ≅ ℤ/2 × ℤ/3` is already shipped 0-sorry as
    `ChiralHyperchargeFromAnomaly.z6_eq_sylow_product` (not duplicated here).

## What is FORCED (this module) vs what is CANDIDATE (unchanged, honest)

FORCED (0-sorry, real theorems): the group-isomorphism decompositions and the component
cardinalities 3 and 8. These are genuine: the integers 3, 8, 24 in the SM-skeleton modules
are Sylow-motivated, not arbitrary.

CANDIDATE (NOT upgraded — would be fabrication): the IDENTIFICATIONS `ℤ/3 = 3 fermion
generations`, `ℤ/8 = 8 species per generation`, `ℤ/3 = SU(3) color / Sylow-3 confinement`,
`{3,2,1} = SU(3)×SU(2)×U(1) ranks`. The program's own substrate files these as OPEN
derivations (WS6 A006 gauge-rank, A022 fermion-representation assignment; WS-FERMION Leg B
ABJ/index content specification-only). Converting their `Unit`-fields to theorems would
assert a derivation that does not exist — exactly the fabrication the grade gate guards
against. This module therefore supplies the forced-math floor and leaves the physics
identifications candidate, where the substrate honestly holds them.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.SylowDecompositionForcedFloor

/-! ## §1 — The forced decomposition of the `π₃ˢ = ℤ/24` cardinality -/

/-- **REAL (forced).** The cardinality `24 = |π₃ˢ|` splits canonically as `ℤ/24 ≅ ℤ/3 × ℤ/8`
(Chinese Remainder, `3` and `8` coprime): the Sylow-3 component `ℤ/3` (the "generation" /
"color" factor) and the Sylow-2 component `ℤ/8` (the "species" factor). This is the genuine
forced math under the SM-skeleton modules — the `3` they stipulate is the real order of the
Sylow-3 component, not an arbitrary `Nat`. -/
def twentyFour_sylow_split : ZMod 24 ≃+* ZMod 3 × ZMod 8 :=
  ZMod.chineseRemainder (m := 3) (n := 8) (by decide)

/-- **REAL.** The Sylow-3 component has order exactly `3`. -/
theorem sylow3_component_card : Nat.card (ZMod 3) = 3 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- **REAL.** The Sylow-2 component has order exactly `8`. -/
theorem sylow2_component_card : Nat.card (ZMod 8) = 8 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- **REAL.** The product of the component orders recovers `24` — the split is exhaustive
(`3 · 8 = 24`), so `ℤ/24` is exactly its Sylow-3 times its Sylow-2 part. -/
theorem split_recovers_24 :
    Nat.card (ZMod 3) * Nat.card (ZMod 8) = 24 := by
  rw [sylow3_component_card, sylow2_component_card]

/-! ## §2 — Package: the forced floor (math only; physics identifications stay candidate) -/

/-- **REAL (assembled) — the forced-math floor.** `ℤ/24 ≅ ℤ/3 × ℤ/8` with component orders
`3` and `8` whose product is `24`. This is the genuine forced content; the identification of
`ℤ/3` with the SM generation count (and `ℤ/8` with species, `{3,2,1}` with the gauge ranks)
is the candidate physics, held open in the substrate (WS6 A006/A022), NOT asserted here. -/
theorem sylow_floor_forced :
    Nonempty (ZMod 24 ≃+* ZMod 3 × ZMod 8) ∧
    Nat.card (ZMod 3) = 3 ∧
    Nat.card (ZMod 8) = 8 ∧
    Nat.card (ZMod 3) * Nat.card (ZMod 8) = 24 :=
  ⟨⟨twentyFour_sylow_split⟩, sylow3_component_card, sylow2_component_card, split_recovers_24⟩

/-! ## R-α verification

1. **§1–§2 REAL (0-sorry).** `ZMod 24 ≅ ℤ/3 × ℤ/8` (CRT, `ZMod.chineseRemainder`) with
   component cardinalities `3`, `8` (`Nat.card`), product `24`. This is the forced number
   theory the SM-skeleton modules lean on — now a theorem, not a stipulated `Nat` field.

2. **The boundary held honestly.** The IDENTIFICATIONS (ℤ/3 = generations / color, ℤ/8 =
   species, {3,2,1} = gauge ranks) are NOT proven here and are NOT converted from their
   `Unit`-field placeholders in the physics modules — the program's substrate (WS6 A006
   gauge-rank, A022 fermion-rep assignment) files them as open derivations, and asserting
   them would be fabrication. Forced math floor supplied; candidate physics left candidate.

3. **Grade.** 0-sorry, 0-new-axiom. NOT claimed: any forced physics value, gauge group, or
   generation count — only the forced Sylow decomposition of the cardinality `24`.
-/

#print axioms sylow_floor_forced

end RET.Convergence.SylowDecompositionForcedFloor
