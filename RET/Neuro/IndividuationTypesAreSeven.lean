/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.IndividuationTypesAreSeven — the seven is the count of individuation types a BINARY
  relation can realise over the trinary: `1 + 3 + 3`, the full triple barred by arity and the
  ambient barred as an index; and all seven are realised by the shipped edge set

Every seven in the tree has been an enumeration closed by `decide` — `TheSevenLevelsAreForced.
level_card`, `CA0.TheoremProper.coupling_class_card`, `WS5.SevenCouplings.coupling_type_card`. This
module counts instead, off the shipped `endpoints`.

**What a coupling individuates.** A coupling is a relation, and what it must tell apart to be
readable is which of the trinary's views it involves. `viewsOf` computes that from the edge's own
endpoints and names no edge: the trinary vertices among its two ends.

**Two exclusions, and only these two.**

  * **the full triple is barred by ARITY.** A relation has two ends, so it involves at most two
    views (`no_edge_spans_three`, `viewsOf_card_le_two`) — the within-one / between-two binary of
    `ArityIsThePresentation`. No coupling individuates all three at once, and this is computed over
    the whole edge set rather than assumed.
  * **the ambient is barred as an INDEX.** An individuation bit at `A` would assert of some
    relation that the ambient is *absent* from it — predicating absence of Nothing, Q1's thesis
    exactly, so GPN-strong bars it. The skeleton records the same asymmetry combinatorially
    (`ambient_is_in_every_relation`: `A` steps into every view and nothing steps into `A`). With the
    ambient indexed the count would be `1 + 4 + 6 = 11` (`ambient_as_index_gives_eleven`,
    `eleven_ne_seven`).

Hence the types are the subsets of the trinary of size at most two: `1 + 3 + 3 = 7`
(`types_card`, `size_split`). And they are not merely available — **every one of the seven is
realised** by the 22 shipped edges (`realised_types_card`), which is a computation over `endpoints`,
not a reading.

**The empty type is realised, and it is not privative.** `viewsOf IRC_A = ∅` — the ambient relating
to itself individuates no view. That is not a relation characterised by what it lacks; it is Q3's
self-relation, characterised positively, which is why it is a type and not the excluded case.

## Correction (this module, same session)

The first version of this file derived `7` as `2³ − 1` by removing the **empty** assignment as
privative. That was the wrong mechanism and it reached the right number by luck: the edge set
realises the empty type (`IRC_A`) and never realises the full one, so the exclusion is **arity at
the top**, not privation at the bottom. `2³ − 1` and `1 + 3 + 3` agree numerically and differ in
what they bar — precisely the coincidence the retraction discipline warns about. The removed
theorems were `privative_type_is_unique`, `assignments_is_two_pow_three` and
`seven_is_two_pow_three_minus_one`.

## Honest scope

F (0-sorry, no `native_decide`, this module): `viewsOf` and its computation from `endpoints`; that
no edge spans three views; the size split `1 + 3 + 3 = 7`; that all seven types are realised by the
shipped edge set; the eleven-type variant and its distinctness from seven; and the three crossing
witnesses of §5.

**NOT claimed, and refuted here:** that `viewsOf` separates the coupling classes. §5 exhibits the
crossing in both directions — two edges of one kind with different types, two edges of different
kinds with one type — so the seven individuation types are **not** the seven coupling classes under
this map, and no bijection between them is constructed.

IDENTIFIED: that an individuation type is what a level's quotient destroys one of. No domain term
occurs in any statement.
-/

import RET.Neuro.TheRungPhaseIsTheTrinary
import RET.Neuro.TwoTAxisCount
import RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.IndividuationTypesAreSeven

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex EdgeLabel endpoints)
open RET.Neuro.DirectedSkeletonAndTheBridgeCut (GenStep trinary_forward_steps)

/-! ## §1 — the individuation type of a coupling, computed from its endpoints -/

/-- The trinary vertices. The ambient is not among them — it is not a thing a relation may or may
not involve. -/
def views : Finset Vertex := {Vertex.D, Vertex.B, Vertex.S}

theorem views_card : views.card = 3 := by decide

/-- **The individuation type of an edge**: the trinary views among its two ends. Computed from
`endpoints`; no edge is named. -/
def viewsOf (e : EdgeLabel) : Finset Vertex :=
  ({(endpoints e).1, (endpoints e).2} : Finset Vertex).filter (fun v => v ≠ Vertex.A)

/-- **F — the type of an edge is a set of views.** -/
theorem viewsOf_subset : ∀ e : EdgeLabel, viewsOf e ⊆ views := by decide

/-! ## §2 — arity bars the full triple -/

/-- **F — ARITY: no edge spans three views.** A relation has two ends, so it involves at most two
views — the within-one / between-two binary, computed over the whole edge set. -/
theorem viewsOf_card_le_two : ∀ e : EdgeLabel, (viewsOf e).card ≤ 2 := by decide

/-- **F — so the full trinary is realised by no coupling.** The excluded type is the top, not the
bottom. -/
theorem no_edge_spans_three : ∀ e : EdgeLabel, viewsOf e ≠ views := by decide

/-- **F — and the empty type IS realised**, by the ambient's own self-relation. It is not the
privative case: `IRC_A` is Q3's self-relation, characterised positively. -/
theorem empty_type_is_realised : viewsOf EdgeLabel.IRC_A = ∅ := by decide

/-! ## §3 — the count: `1 + 3 + 3 = 7` -/

/-- The **individuation types**: subsets of the trinary of size at most two — what arity leaves. -/
def types : Finset (Finset Vertex) := views.powerset.filter (fun s => s.card ≤ 2)

/-- **F — THE SEVEN.** The subsets of the trinary a binary relation can realise number seven. -/
theorem types_card : types.card = 7 := by decide

/-- **F — split by arity: `1 + 3 + 3`.** One type involving no view, three involving one, three
involving two. -/
theorem size_split :
    (types.filter (fun s => s.card = 0)).card = 1 ∧
    (types.filter (fun s => s.card = 1)).card = 3 ∧
    (types.filter (fun s => s.card = 2)).card = 3 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **F — and the split exhausts.** -/
theorem size_split_exhausts : (1 : ℕ) + 3 + 3 = types.card := by decide

/-- **F — EVERY type is realised by the shipped edge set.** The image of `viewsOf` over the 22
edges is the whole of `types`: the seven are not merely available, the architecture instantiates
each. This is a computation over `endpoints`. -/
theorem realised_types : Finset.image viewsOf Finset.univ = types := by decide

/-- **F — hence the realised count is seven.** -/
theorem realised_types_card : (Finset.image viewsOf Finset.univ).card = 7 := by
  rw [realised_types, types_card]

/-! ## §4 — the ambient is not a fourth index -/

/-- The variant that indexes the ambient too. -/
def viewsWithAmbient : Finset (Finset Vertex) :=
  (Finset.univ : Finset Vertex).powerset.filter (fun s => s.card ≤ 2)

/-- **F — indexing the ambient gives `1 + 4 + 6 = 11`.** This is what GPN-strong bars: a bit at the
ambient would predicate absence of Nothing. -/
theorem ambient_as_index_gives_eleven : viewsWithAmbient.card = 11 := by decide

/-- **F — and eleven is not seven**, so the exclusion is load-bearing rather than decorative. -/
theorem eleven_ne_seven : viewsWithAmbient.card ≠ types.card := by decide

/-- **F (re-exported) — the skeleton records the same asymmetry.** The ambient steps into every
view and nothing steps into the ambient: it is not one of the things a relation may or may not
involve. -/
theorem ambient_is_in_every_relation :
    (GenStep Vertex.A Vertex.D ∧ GenStep Vertex.A Vertex.B ∧ GenStep Vertex.A Vertex.S) ∧
    (∀ e : EdgeLabel, (endpoints e).2 = Vertex.A → (endpoints e).1 = Vertex.A) :=
  ⟨RET.Neuro.DirectedSkeletonAndTheBridgeCut.ambient_drives_every_view,
   RET.Neuro.DirectedSkeletonAndTheBridgeCut.ambient_has_no_forward_in_edge⟩

/-! ## §5 — the types do NOT separate the coupling kinds: the crossing, both ways -/

/-- **F — one kind, two types.** Two internal couplings at different views have different
individuation types, so a coupling kind does not determine a type. -/
theorem one_kind_two_types : viewsOf EdgeLabel.C1_D ≠ viewsOf EdgeLabel.C1_B := by decide

/-- **F — two kinds, one type (self-loop).** An internal coupling and an intrinsic-recursive one at
the same view have the same type, so a type does not determine a kind. -/
theorem two_kinds_one_type_loop : viewsOf EdgeLabel.C1_D = viewsOf EdgeLabel.IRC_D := by decide

/-- **F — two kinds, one type (ambient-to-view).** The faithful section and the integration
cascade share endpoints, hence share their type. -/
theorem two_kinds_one_type_drive : viewsOf EdgeLabel.sigma_D = viewsOf EdgeLabel.I_D := by decide

/-- **F — THE OBSTRUCTION, assembled.** The individuation partition and the coupling-kind partition
**cross**: neither refines the other. So the seven types are not the seven kinds under `viewsOf`,
and this map supplies no bijection between them. -/
theorem partitions_cross :
    viewsOf EdgeLabel.C1_D ≠ viewsOf EdgeLabel.C1_B ∧
    viewsOf EdgeLabel.C1_D = viewsOf EdgeLabel.IRC_D ∧
    viewsOf EdgeLabel.sigma_D = viewsOf EdgeLabel.I_D :=
  ⟨one_kind_two_types, two_kinds_one_type_loop, two_kinds_one_type_drive⟩

/-! ## §6 — cardinality agreements (agreements, not bijections) -/

/-- **F — the count agrees with the Fano line count.** Equinumerous; no map is constructed. -/
theorem agrees_with_fano_lines :
    types.card =
      RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.lineSets.length := by
  rw [types_card,
    RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence.fano_line_count]

/-- **F — and with the modulation group's axis count.** Same caveat. -/
theorem agrees_with_axis_count : types.card = RET.Neuro.TwoTAxisCount.axes.length := by
  rw [types_card, RET.Neuro.TwoTAxisCount.axis_count]

/-! ## §7 — capstone -/

/-- **F (capstone) — the seven individuation types.**

(i) A coupling's individuation type is the set of trinary views among its ends, computed from
`endpoints`.
(ii) Arity bars the full triple: a relation has two ends, so no edge spans three views — computed
over the whole edge set, not assumed.
(iii) The ambient is not an index: indexing it would give `11 ≠ 7`, and a bit at the ambient would
predicate absence of Nothing. The skeleton records the same asymmetry.
(iv) The types are therefore the subsets of size at most two, `1 + 3 + 3 = 7`, and **every one is
realised** by the 22 shipped edges.
(v) The empty type is realised, by the ambient's own self-relation — Q3, not privation.
(vi) The individuation partition and the coupling-kind partition **cross** in both directions, so
this map is not the bijection.
(vii) The count agrees with the Fano line count and the axis count, as counts. -/
theorem individuation_types_are_seven :
    (∀ e : EdgeLabel, (viewsOf e).card ≤ 2) ∧
    (∀ e : EdgeLabel, viewsOf e ≠ views) ∧
    viewsOf EdgeLabel.IRC_A = ∅ ∧
    types.card = 7 ∧
    ((types.filter (fun s => s.card = 0)).card = 1 ∧
      (types.filter (fun s => s.card = 1)).card = 3 ∧
      (types.filter (fun s => s.card = 2)).card = 3) ∧
    Finset.image viewsOf Finset.univ = types ∧
    viewsWithAmbient.card ≠ types.card ∧
    (viewsOf EdgeLabel.C1_D ≠ viewsOf EdgeLabel.C1_B ∧
      viewsOf EdgeLabel.C1_D = viewsOf EdgeLabel.IRC_D ∧
      viewsOf EdgeLabel.sigma_D = viewsOf EdgeLabel.I_D) :=
  ⟨viewsOf_card_le_two, no_edge_spans_three, empty_type_is_realised, types_card,
   size_split, realised_types, eleven_ne_seven, partitions_cross⟩

/-! ## Axiom footprint -/

#print axioms views_card
#print axioms viewsOf_subset
#print axioms viewsOf_card_le_two
#print axioms no_edge_spans_three
#print axioms empty_type_is_realised
#print axioms types_card
#print axioms size_split
#print axioms size_split_exhausts
#print axioms realised_types
#print axioms realised_types_card
#print axioms ambient_as_index_gives_eleven
#print axioms eleven_ne_seven
#print axioms ambient_is_in_every_relation
#print axioms partitions_cross
#print axioms agrees_with_fano_lines
#print axioms agrees_with_axis_count
#print axioms individuation_types_are_seven

end RET.Neuro.IndividuationTypesAreSeven
