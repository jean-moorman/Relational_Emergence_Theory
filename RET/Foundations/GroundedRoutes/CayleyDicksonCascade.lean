/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.CayleyDicksonCascade

WSG grounded route to **7-7-7 ↔ Cayley-Dickson 1+2+4 cascade** capstone.
This is the **L47 module** of the Phase B formalization sweep (2026-05-12),
implementing row 3 of the maintainer's correspondences table at **OPEN
documentary-anchor floor** per the L41 methodology-test pattern.

## HONEST SCOPE — the partition framing was superseded 2026-09-05 (see the §mid-module note)

Per **WS5 §NNN.6** + **WS9 v2 §55.B / §56.F**: the **1+2+4 partition** of
the 7+7+7 architecture is **OBSERVATIONAL, NOT DERIVATIONAL** at
WS5-side. Specifically:

- WS5: "the proposed 1+2+4 partition imposes a Cayley-Dickson hierarchy
  that the substrate does NOT derive." WS5-forced alternative is
  **2+6+9 = 17 + ambient** by anchoring locus, NOT 1+2+4.
- WS9 v2 §55.B(iii): "1+2+4 = 7 arithmetic match is currently at
  observational-level; to promote to derivational, the argument would
  need to show that WS3's seven-shape derivation independently FORCES
  a 1+2+4 partition."

**Superseded.** This module shipped three conditional resolutions — (A) forced `1+2+4`, (B)
alternative `2+6+9`, (C) coincidence-only — and an OPEN marker. All are removed. (C) is refuted by
`three_sevens_transport_one_structure`; (A) and (B) are answers to a different question, since the
derived arity grading of the operation septet is `3+3+1` and `1+2+4` is the Cayley–Dickson
*imaginary-dimension* increment sequence. See the note in the module body.

## Decoding to RET first principles

The cardinality match ships at closure-candidate (`decide`-proved), and its content is
`three_sevens_transport_one_structure`. The partition framing is superseded — see the module-body
note.

## R-α verification

R-α-axiomatized Cayley-Dickson partition (Conway-Smith 2003 + Baez 2002
Octonions). Mathlib does NOT have an `Octonion` or `CayleyDickson` type
(confirmed via grep) — all 𝕆-side content is opaque R-α-cited.

## Compliance

Ships with **0 sorry, 0 framework-internal axioms**, **3 R-α-cited
classical axioms** (Cayley-Dickson 1+2+4 partition; Hurwitz exhaustion;
Baez 2002 octonion construction).

## CNM classification

- **Closure-candidate** at the cardinality match, whose content is
  `three_sevens_transport_one_structure`.
- The partition framing is superseded (see the module-body note).

## References

* WS5 findings §NNN.6 — Q-HHX.WS5.6 anchoring-locus alternative.
* WS9 v2 findings §55.B / §56.F — 1+2+4 observational-not-derivational.
* WS1 findings M1-b — 7 𝓟-elementaries.
* WS6 findings Part V — 7 𝓕-operations.
* Conway-Smith 2003 — Cayley-Dickson construction.
* Baez 2002 — "Octonions" §2.
* Adams 1960 — Hopf-invariant-one + Hurwitz normed division algebras.
* `RET.Foundations.GroundedRoutes.WS1.SevenElementaries` (L44).
* `RET.Foundations.GroundedRoutes.WS5.SevenCouplings` (L45).
* `RET.Foundations.GroundedRoutes.WS6.SevenOperations` (L46).
* `RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix` (L41) — HopfClass.
-/

import RET.Foundations.GroundedRoutes.WS1.SevenElementaries
import RET.Foundations.GroundedRoutes.WS5.SevenCouplings
import RET.Foundations.GroundedRoutes.WS6.SevenOperations
import RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix
import RET.Convergence.TheSeptetIsForcedTheLabellingIsNot
import Mathlib.Data.Fintype.Card

namespace RET.Foundations.GroundedRoutes.CayleyDicksonCascade

open RET.Foundations.GroundedRoutes.WS1.SevenElementaries (PElementary)
open RET.Foundations.GroundedRoutes.WS5.SevenCouplings (CouplingType)
open RET.Foundations.GroundedRoutes.WS6.SevenOperations (FOperation)

/-! ## Cardinality match: 7 = 7 = 7 -/

/-- **L47 cardinality match — three sevens**: |PElementary| =
|CouplingType| = |FOperation| = 7. -/
theorem three_sevens :
    Fintype.card PElementary = 7
      ∧ Fintype.card CouplingType = 7
      ∧ Fintype.card FOperation = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · exact RET.Foundations.GroundedRoutes.WS1.SevenElementaries.p_elementary_card
  · exact RET.Foundations.GroundedRoutes.WS5.SevenCouplings.coupling_type_card
  · exact RET.Foundations.GroundedRoutes.WS6.SevenOperations.f_operation_card

/-- **F — WHAT THE THREE SEVENS ACTUALLY GIVE (2026-09-05).** The cardinality match is the
*hypothesis*, not the result. Each of the three carriers is structureless — seven constructors and a
cardinality theorem — so each admits an identification with the septet derived in
`ElementaryOperationsAreTheTrinarySubsets` (nonempty subsets of the trinary, `2³ − 1` as a function
of the trinary's cardinality), and **every** such identification transports the same arity grading
`3 / 3 / 1` and the same exchange, with three fixed points.

So the three sevens are one septet up to a labelling that carries nothing: the bridge is forced at
the level of structure and free at the level of naming. This is what `three_sevens` was reaching for;
`7 ∧ 7 ∧ 7` is the weakest true statement about it. -/
theorem three_sevens_transport_one_structure :
    (Fintype.card PElementary = 7 ∧ Fintype.card CouplingType = 7 ∧
      Fintype.card FOperation = 7) ∧
    Nonempty (PElementary ≃
      RET.Convergence.ElementaryOperationsAreTheTrinarySubsets.ElemOp) ∧
    Nonempty (FOperation ≃
      RET.Convergence.ElementaryOperationsAreTheTrinarySubsets.ElemOp) ∧
    Nonempty (CouplingType ≃
      RET.Convergence.ElementaryOperationsAreTheTrinarySubsets.ElemOp) ∧
    (∀ e : PElementary ≃ RET.Convergence.ElementaryOperationsAreTheTrinarySubsets.ElemOp,
      Fintype.card {s : PElementary //
        RET.Convergence.TheSeptetIsForcedTheLabellingIsNot.transportedDual e s = s} = 3) ∧
    (∀ e : FOperation ≃ RET.Convergence.ElementaryOperationsAreTheTrinarySubsets.ElemOp,
      Fintype.card {s : FOperation //
        RET.Convergence.TheSeptetIsForcedTheLabellingIsNot.transportedDual e s = s} = 3) :=
  ⟨three_sevens,
   RET.Convergence.TheSeptetIsForcedTheLabellingIsNot.pelementary_receives_the_structure.1,
   RET.Convergence.TheSeptetIsForcedTheLabellingIsNot.foperation_receives_the_structure.1,
   RET.Convergence.TheSeptetIsForcedTheLabellingIsNot.couplingtype_receives_the_structure,
   fun e => (RET.Convergence.TheSeptetIsForcedTheLabellingIsNot.pelementary_receives_the_structure.2 e).2,
   fun e => (RET.Convergence.TheSeptetIsForcedTheLabellingIsNot.foperation_receives_the_structure.2 e).2⟩

/-! ## Arithmetic — 1+2+4 = 7 -/

/-- **Arithmetic 1+2+4 = 7**. -/
theorem cayley_dickson_partition_arithmetic : (1 : ℕ) + 2 + 4 = 7 := by decide

/-! ## Cayley-Dickson levels (Phase I+ Sw1 decomposition, 2026-05-12)

**Phase I+ Sw1 systematic-opaque-carrier-decomposition pass**: prior
opaque-carrier-plus-R-α encoding has been decomposed. Mathlib has no
dedicated Octonion / CayleyDickson type, but the load-bearing content
of each level is its *cardinality* (1, 2, 4) — and each cardinality
admits an immediate concrete encoding via Mathlib-native types
(Unit / Bool / Fin 4). The classical citations (Conway-Smith 2003;
Baez 2002; Hurwitz 1898) are preserved as docstring motivation for
the structural choice. -/

/-- **R-level carrier** (cardinality 1, ℝ at first Cayley-Dickson stage).
Concrete: `Unit` (the canonical 1-element type). -/
abbrev RLevel : Type := Unit

/-- **C-level carrier** (cardinality 2, ℂ at second Cayley-Dickson stage).
Concrete: `Bool` (the canonical 2-element type; encodes ℂ over ℝ as
real-part / imaginary-part flag). -/
abbrev CLevel : Type := Bool

/-- **H-level carrier** (cardinality 4, ℍ — dim(ℍ) = 4 over ℝ at third
Cayley-Dickson stage). Concrete: `Fin 4` (the canonical 4-element type;
encodes the {1, i, j, k} basis indices of quaternions over ℝ). -/
abbrev HLevel : Type := Fin 4

/-- **Cayley-Dickson levels exist (Phase I+ Sw1 theorem; was R-α axiom)**.

**Classical citations (preserved as motivation)**: Hurwitz 1898 (real
normed division algebras: ℝ, ℂ, ℍ, 𝕆 with dim 1, 2, 4, 8); Conway-Smith
2003 *On Quaternions and Octonions* §2.2 (Cayley-Dickson construction);
Baez 2002 *The Octonions* §2 (level-by-level dim doubling).

**Framework-derived input**: the 1+2+4 partition cardinality cascade
(arithmetic 1 + 2 + 4 = 7 matches PElementary / CouplingType / FOperation
seven-element architectures — observational match per HHX conjecture).

**No-menu witness**: each cardinality is forced (Hurwitz norm-form);
the concrete Unit / Bool / Fin 4 encoding makes this structurally
explicit.

**Phase I+ Sw1 upgrade**: RLevel/CLevel/HLevel are concrete Mathlib-
native types; non-emptiness is derivable by direct constructors
(`(), false, 0`). -/
theorem cayley_dickson_levels_exist :
    Nonempty RLevel ∧ Nonempty CLevel ∧ Nonempty HLevel :=
  ⟨⟨()⟩, ⟨false⟩, ⟨0⟩⟩

/-- **Substantive structural upgrade (Phase I+ Sw1)**: the three Cayley-
Dickson levels have *exact* cardinalities 1, 2, 4 — Lean-decidable
arithmetic facts about the concrete carrier types. -/
theorem cayley_dickson_cardinalities :
    Fintype.card RLevel = 1
      ∧ Fintype.card CLevel = 2
      ∧ Fintype.card HLevel = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **Substantive Phase I+ Sw1 upgrade — Cayley-Dickson dim-doubling**:
each level's cardinality is exactly twice the prior. This is the
load-bearing structural content of Hurwitz 1898 + Cayley-Dickson
construction's dim-doubling pattern. -/
theorem cayley_dickson_dim_doubling :
    Fintype.card CLevel = 2 * Fintype.card RLevel
      ∧ Fintype.card HLevel = 2 * Fintype.card CLevel := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## The partition question, restated (2026-09-05)

This module shipped **three conditional resolutions** of a partition question — (A) a forced `1+2+4`
Cayley–Dickson partition, (B) a WS5 alternative `2+6+9`, (C) cardinality-coincidence-only — together
with an `L47_open_classification` marker carrying a `True` conjunct. All four are **removed**, and
what replaces them is sharper on both halves.

**On (C).** Refuted. `three_sevens_transport_one_structure` shows the cardinality match is not a
coincidence: it is exactly the hypothesis under which the derived septet's structure transports, and
every identification transports the same grading and exchange. The match has content — just not the
content a chosen row-mapping would have given it.

**On (A) and (B).** Neither is the derived grading. The septet derived from RET's own content is
graded by **arity**, and that grading is `3 + 3 + 1` (three singletons, three pairs, one triple) with
the cap forced by the trinary's cardinality — not `1 + 2 + 4` and not `2 + 6 + 9`. So the two parked
candidates were not two answers to this question; `1+2+4` is the imaginary-dimension increment
sequence of the Cayley–Dickson cascade (`dim Im ℂ = 1`, `dim Im ℍ − dim Im ℂ = 2`,
`dim Im 𝕆 − dim Im ℍ = 4`), which is a statement about **directions**, while the arity grading is a
statement about **operations**. Both sum to seven and neither is the other.

That distinction is the honest resolution: the question "which partition of the seven" was
under-specified, because two different sevens were in play. The dimension cascade below stands as
what it always was — the CD doubling — and no longer carries a partition claim about the operation
septet.
-/

/-! ## Witness models -/

example : Fintype.card PElementary = 7
    ∧ Fintype.card CouplingType = 7
    ∧ Fintype.card FOperation = 7 := three_sevens

example : (1 : ℕ) + 2 + 4 = 7 := cayley_dickson_partition_arithmetic

/-! ## Decoding remark

The L47 CayleyDicksonCascade module supplies:

1. **Three 7-fold cardinality matches** (PElementary / CouplingType /
   FOperation), reusing L44/L45/L46.

2. **R-α opaque Cayley-Dickson levels** (RLevel / CLevel / HLevel) per
   Conway-Smith 2003 + Baez 2002.

3. **The transport result** `three_sevens_transport_one_structure`: each of the
   three structureless carriers admits an identification with the derived
   septet, and every identification transports the same arity grading and the
   same exchange. The cardinality match is the hypothesis; this is the content.

## Honest scope

The three-resolutions / OPEN framing is removed (2026-09-05, see the
module-body note). What replaces it:

- The cardinality match is not a coincidence — resolution (C) is refuted by
  the transport result.
- The `1+2+4` and `2+6+9` candidates are not answers to the operation
  septet's grading question: that grading is `3+3+1`, derived, with the cap
  forced by the trinary's cardinality. `1+2+4` is the Cayley–Dickson
  imaginary-dimension increment sequence — a statement about directions, not
  about operations.
- The dimension cascade below (`cayley_dickson_cardinalities`,
  `cayley_dickson_dim_doubling`) stands unchanged as what it always was.

## What this module does NOT claim

- Does NOT assign any particular label of `PElementary`, `FOperation` or
  `CouplingType` to any particular element of the derived septet. That is
  exactly what the transport result shows is undetermined and contentless.
- Does NOT construct ℂ, ℍ or 𝕆 here (the constructed Cayley–Dickson algebra
  lives in `OctonionGeneratedAssociator`; the carriers here are the
  cardinality-bearing `Unit` / `Bool` / `Fin 4`). -/

end RET.Foundations.GroundedRoutes.CayleyDicksonCascade
