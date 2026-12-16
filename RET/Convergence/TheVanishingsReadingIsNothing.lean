/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheVanishingsReadingIsNothing — at a vanishing, the total's own reading of the binary orbit is positive
  Nothing; the total's reading is the return leg into it; and a passage through Nothing built from the
  total exists exactly when a forward leg out of that reading returns each end as itself

## §1 — the total's reading of the binary orbit

For a position `z`, the **reading carrier** is the set of values the total takes on its binary orbit
`{z, z̄}` (`readingCarrier`), and the **return leg** sends each end to its reading (`ret`). At a vanishing
the total reads Nothing at `z`, and since it commutes with the arena's symmetry
(`TheNodesFormTheKleinOrbits.Ξ_conj`) it reads Nothing at `z̄` too (`the_vanishing_reads_nothing_at_both_ends`).
So the reading carrier is inhabited and undifferentiated: it is positive Nothing
(`the_vanishings_reading_is_positive_nothing`). Nothing is stipulated: the vanishing makes the carrier
Nothing.

## §2 — the forward leg

A passage through Nothing on the binary orbit built from the total needs a forward leg `fwd` out of the
reading carrier with `fwd (ret w) = w` (`passageOfForwardLeg`). At a vanishing such a forward leg exists
exactly when the arena's symmetry fixes `z` (`a_forward_leg_exists_iff`), and `RiemannHypothesis` holds
exactly when every vanishing has one (`riemannHypothesis_iff_every_vanishing_has_a_forward_leg`). Neither
side is proved here.

## §3 — what the one-sidedness of the carrier does and does not give

At a vanishing every self-relation of the reading carrier is the identity
(`every_self_relation_of_the_reading_is_the_identity`): the carrier hosts no identification. A map *into*
a one-sided carrier is not a self-relation of it: for any carrier with two distinct elements and any
positive Nothing, every self-relation of the latter is the identity and yet some map from the former into
it is not injective (`one_sidedness_does_not_make_the_return_injective`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheArenasSymmetryIsTheEndsExchange
import RET.Convergence.TheNodesFormTheKleinOrbits

namespace RET.Convergence.TheVanishingsReadingIsNothing

open Complex
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal (quarterTurn Ξ)
open RET.Convergence.TheNodesFormTheKleinOrbits (Ξ_conj)
open RET.Convergence.TheArenasSymmetryIsTheEndsExchange
  (binaryOrbit Vanishing binaryOrbit_subsingleton_iff
   riemannHypothesis_iff_every_vanishing_orbit_passes_through_nothing
   binaryOrbit_passes_through_nothing_iff)
open RET.Philosophy.PassageThroughNothing (Passage)
open RET.Philosophy.Q1ImpossibilityOfAbsencePositive (PositiveNothing positiveNothing_iff)

/-! ## §1 — the total's reading of the binary orbit -/

/-- The **reading carrier** of `z`: the values the total takes on the binary orbit of `z`. -/
def readingCarrier (z : ℂ) : Type := {c : ℂ // ∃ w : binaryOrbit z, Ξ w.1 = c}

/-- The **return leg**: each end of the orbit sent to the total's reading there. -/
noncomputable def ret (z : ℂ) (w : binaryOrbit z) : readingCarrier z := ⟨Ξ w.1, w, rfl⟩

/-- **F — at a vanishing the total reads Nothing at both ends of the binary orbit.** -/
theorem the_vanishing_reads_nothing_at_both_ends {z : ℂ} (hz : Vanishing z) (w : binaryOrbit z) :
    Ξ w.1 = 0 := by
  obtain ⟨h0, h1, hs⟩ := hz
  have hΞ : Ξ z = 0 := hs
  rcases w.2 with h | h
  · rw [h]; exact hΞ
  · rw [h, Ξ_conj z h0 h1, hΞ, map_zero]

/-- **F — AT A VANISHING THE TOTAL'S READING OF THE BINARY ORBIT IS POSITIVE NOTHING.** -/
theorem the_vanishings_reading_is_positive_nothing {z : ℂ} (hz : Vanishing z) :
    PositiveNothing (readingCarrier z) := by
  rw [positiveNothing_iff]
  refine ⟨⟨ret z ⟨z, Or.inl rfl⟩⟩, ⟨fun a b => Subtype.ext ?_⟩⟩
  obtain ⟨wa, ha⟩ := a.2
  obtain ⟨wb, hb⟩ := b.2
  rw [← ha, ← hb, the_vanishing_reads_nothing_at_both_ends hz wa,
    the_vanishing_reads_nothing_at_both_ends hz wb]

/-! ## §2 — the forward leg -/

/-- **The passage built from the total**, given a forward leg out of its reading that returns each end
as itself. -/
noncomputable def passageOfForwardLeg {z : ℂ} (hz : Vanishing z) (fwd : readingCarrier z → binaryOrbit z)
    (hfwd : ∀ w, fwd (ret z w) = w) : Passage (binaryOrbit z) where
  N := readingCarrier z
  nothing := the_vanishings_reading_is_positive_nothing hz
  ret := ret z
  fwd := fwd
  bridge_is_the_unit := hfwd

/-- **F — at a vanishing, a forward leg returning each end as itself exists exactly when the arena's
symmetry fixes `z`.** -/
theorem a_forward_leg_exists_iff {z : ℂ} (hz : Vanishing z) :
    (∃ fwd : readingCarrier z → binaryOrbit z, ∀ w, fwd (ret z w) = w) ↔
      (starRingEnd ℂ) z = z := by
  constructor
  · rintro ⟨fwd, hfwd⟩
    rw [← binaryOrbit_passes_through_nothing_iff]
    exact ⟨passageOfForwardLeg hz fwd hfwd⟩
  · intro hfix
    haveI := (binaryOrbit_subsingleton_iff z).mpr hfix
    exact ⟨fun _ => ⟨z, Or.inl rfl⟩, fun w => Subsingleton.elim _ _⟩

/-- **F — `RiemannHypothesis` holds exactly when every vanishing has such a forward leg.** -/
theorem riemannHypothesis_iff_every_vanishing_has_a_forward_leg :
    RiemannHypothesis ↔ ∀ z : ℂ, Vanishing z →
      ∃ fwd : readingCarrier z → binaryOrbit z, ∀ w, fwd (ret z w) = w := by
  rw [riemannHypothesis_iff_every_vanishing_orbit_passes_through_nothing]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  rw [binaryOrbit_passes_through_nothing_iff, a_forward_leg_exists_iff hz]

/-! ## §3 — what the one-sidedness of the carrier does and does not give -/

/-- **F — at a vanishing every self-relation of the reading carrier is the identity.** -/
theorem every_self_relation_of_the_reading_is_the_identity {z : ℂ} (hz : Vanishing z)
    (f : readingCarrier z → readingCarrier z) : f = id := by
  haveI := ((positiveNothing_iff _).mp (the_vanishings_reading_is_positive_nothing hz)).2
  exact RET.Philosophy.Q3SelfRelation.Q3_self_relation_is_identity f

/-- **F — one-sidedness constrains self-relations, not the return into it.** For a carrier `X` with two
distinct elements and any positive Nothing `N`, every self-relation of `N` is the identity, and some map
`X → N` is not injective. -/
theorem one_sidedness_does_not_make_the_return_injective {X N : Type} {x y : X} (hxy : x ≠ y)
    (hN : PositiveNothing N) :
    (∀ f : N → N, f = id) ∧ ∃ r : X → N, ¬ Function.Injective r := by
  obtain ⟨⟨n⟩, hs⟩ := (positiveNothing_iff N).mp hN
  refine ⟨fun f => RET.Philosophy.Q3SelfRelation.Q3_self_relation_is_identity f,
    ⟨fun _ => n, fun h => hxy (h rfl)⟩⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — THE VANISHING'S READING IS NOTHING.**

(i) At a vanishing the total reads Nothing at both ends of the binary orbit, so its reading of the orbit
is positive Nothing, and every self-relation of that reading is the identity.
(ii) A forward leg out of the reading returning each end as itself exists exactly when the arena's
symmetry fixes the position; `RiemannHypothesis` holds exactly when every vanishing has one.
(iii) One-sidedness constrains the self-relations of a carrier and not the maps into it. -/
theorem the_vanishings_reading_is_nothing :
    (∀ z : ℂ, Vanishing z → PositiveNothing (readingCarrier z)) ∧
    (∀ z : ℂ, Vanishing z → ∀ f : readingCarrier z → readingCarrier z, f = id) ∧
    (∀ z : ℂ, Vanishing z →
      ((∃ fwd : readingCarrier z → binaryOrbit z, ∀ w, fwd (ret z w) = w) ↔
        (starRingEnd ℂ) z = z)) ∧
    (RiemannHypothesis ↔ ∀ z : ℂ, Vanishing z →
      ∃ fwd : readingCarrier z → binaryOrbit z, ∀ w, fwd (ret z w) = w) ∧
    (∀ (X N : Type) (x y : X), x ≠ y → PositiveNothing N →
      (∀ f : N → N, f = id) ∧ ∃ r : X → N, ¬ Function.Injective r) :=
  ⟨fun _ hz => the_vanishings_reading_is_positive_nothing hz,
    fun _ hz => every_self_relation_of_the_reading_is_the_identity hz,
    fun _ hz => a_forward_leg_exists_iff hz,
    riemannHypothesis_iff_every_vanishing_has_a_forward_leg,
    fun _ _ _ _ hxy hN => one_sidedness_does_not_make_the_return_injective hxy hN⟩

#print axioms the_vanishings_reading_is_positive_nothing
#print axioms a_forward_leg_exists_iff
#print axioms riemannHypothesis_iff_every_vanishing_has_a_forward_leg
#print axioms one_sidedness_does_not_make_the_return_injective
#print axioms the_vanishings_reading_is_nothing

end RET.Convergence.TheVanishingsReadingIsNothing
