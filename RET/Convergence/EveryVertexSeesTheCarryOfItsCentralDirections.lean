/-
Copyright (c) 2026 RET program. GPL-3.0.

# EveryVertexSeesTheCarryOfItsCentralDirections — the steps of the carry at one vertex, the steps along its
  central directions from its cells, are the carry of those directions moved onto the vertex's outer bits;
  so at every vertex each step joins two unconnected cells or completes a square of earlier steps there

## §1 — the cells and steps at a vertex

A vertex is given by its central directions `C` and its outer bits `B`, disjoint: its cells are those whose
bits off `C` are `B`, and its steps are those along a direction of `C` from such a cell (`AtVertex`). The
cells of the doubling at the vertex are the cells of `C`'s own doubling moved onto `B` (`cells_filter`),
and the carry's steps at the vertex are the carry of `C`'s directions moved onto `B`, in order
(`carry_filter`). Three cases carry the induction: the newest direction is central, an outer bit, or
neither.

## §2 — moving onto the outer bits keeps the claim

Moving every step onto bits that no step crosses and no step's cell holds keeps adjacency
(`adj_union`), joining (`joins_union`) and completing a square (`completes_union`), so it keeps the claim
(`good_union`).

## §3 — at every vertex

  > **`each_carry_step_joins_or_completes_a_square_at_its_vertex`** — for distinct directions, every step of
  > the carry at a vertex, against the earlier steps at that vertex, joins two unconnected cells or completes
  > a square along a second central direction.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.EachCarryStepJoinsOrCompletesASquare
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.EveryVertexSeesTheCarryOfItsCentralDirections

open RET.Convergence.EachCarryStepJoinsOrCompletesASquare

variable {α : Type} [DecidableEq α]

/-! ## §1 — the cells and steps at a vertex -/

/-- A step is **at the vertex** with central directions `C` and outer bits `B`: along a central direction,
from a cell whose bits off `C` are `B`. -/
def AtVertex (C B : Finset α) (e : Finset α × α) : Bool := decide (e.2 ∈ C ∧ e.1 \ C = B)

/-- A cell is at the vertex. -/
def CellAt (C B : Finset α) (T : Finset α) : Bool := decide (T \ C = B)

/-- Moving onto the outer bits. -/
def onto (B : Finset α) (e : Finset α × α) : Finset α × α := (e.1 ∪ B, e.2)

theorem sdiff_insert_central {d : α} {C : Finset α} (h : d ∈ C) (T : Finset α) :
    insert d T \ C = T \ C := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hc⟩; exact absurd h hc; exact ⟨hx, hc⟩
  · rintro ⟨hx, hc⟩; exact ⟨Or.inr hx, hc⟩

theorem sdiff_insert_outer {d : α} {C : Finset α} (h : d ∉ C) (T : Finset α) :
    insert d T \ C = insert d (T \ C) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hc⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hc⟩
  · rintro (rfl | ⟨hx, hc⟩); exact ⟨Or.inl rfl, h⟩; exact ⟨Or.inr hx, hc⟩

theorem insert_union_erase {d : α} {B : Finset α} (h : d ∈ B) (X : Finset α) :
    insert d (X ∪ B.erase d) = X ∪ B := by
  rw [← Finset.union_insert, Finset.insert_erase h]

theorem not_mem_of_cells {ds : List α} {d : α} (hd : d ∉ ds) {T : Finset α} (hT : T ∈ cells ds) :
    d ∉ T := fun h => hd (by simpa using (mem_cells ds T).mp hT h)

/-- **F — THE CELLS AT A VERTEX ARE ITS CENTRAL DIRECTIONS' CELLS, MOVED ONTO ITS OUTER BITS.** -/
theorem cells_filter : ∀ (ds : List α), ds.Nodup → ∀ (C B : Finset α), B ⊆ ds.toFinset → Disjoint B C →
    (cells ds).filter (CellAt C B) = (cells (ds.filter (· ∈ C))).map (· ∪ B)
  | [], _, C, B, hB, _ => by
      have : B = ∅ := Finset.subset_empty.mp (by simpa using hB)
      subst this
      simp [cells, CellAt]
  | d :: ds, hnd, C, B, hB, hdis => by
      have hd : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hds : ds.Nodup := (List.nodup_cons.mp hnd).2
      rw [cells, List.filter_append, List.filter_map]
      by_cases hdC : d ∈ C
      · have hdB : d ∉ B := fun h => Finset.disjoint_left.mp hdis h hdC
        have hB' : B ⊆ ds.toFinset := sub_of_not_mem hB hdB
        have e1 : (cells ds).filter (CellAt C B ∘ insert d) = (cells ds).filter (CellAt C B) :=
          List.filter_congr fun T _ => by simp [CellAt, Function.comp, sdiff_insert_central hdC]
        rw [e1, cells_filter ds hds C B hB' hdis, List.filter_cons_of_pos (by simpa using hdC), cells,
          List.map_append, List.map_map, List.map_map]
        congr 1
        exact List.map_congr_left fun X _ => by simp [Function.comp, Finset.insert_union]
      · rw [List.filter_cons_of_neg (by simpa using hdC)]
        by_cases hdB : d ∈ B
        · have hB' : B.erase d ⊆ ds.toFinset :=
            sub_of_not_mem (fun x hx => hB (Finset.mem_of_mem_erase hx)) (by simp)
          have hdis' : Disjoint (B.erase d) C :=
            Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdis
          have e0 : (cells ds).filter (CellAt C B) = [] := by
            rw [List.filter_eq_nil_iff]
            intro T hT h
            have := not_mem_of_cells hd hT
            simp only [CellAt, decide_eq_true_eq] at h
            exact this (Finset.mem_sdiff.mp (h ▸ hdB)).1
          have e1 : (cells ds).filter (CellAt C B ∘ insert d) = (cells ds).filter (CellAt C (B.erase d)) :=
            List.filter_congr fun T hT => by
              have hdT := not_mem_of_cells hd hT
              simp only [CellAt, Function.comp, sdiff_insert_outer hdC, decide_eq_decide]
              constructor
              · intro h; rw [← h, Finset.erase_insert (fun h' => hdT (Finset.mem_sdiff.mp h').1)]
              · intro h; rw [h, Finset.insert_erase hdB]
          rw [e0, e1, cells_filter ds hds C _ hB' hdis', List.nil_append, List.map_map]
          exact List.map_congr_left fun X _ => insert_union_erase hdB X
        · have hB' : B ⊆ ds.toFinset := sub_of_not_mem hB hdB
          have e1 : (cells ds).filter (CellAt C B ∘ insert d) = [] := by
            rw [List.filter_eq_nil_iff]
            intro T _ h
            simp only [CellAt, Function.comp, decide_eq_true_eq, sdiff_insert_outer hdC] at h
            exact hdB (h ▸ Finset.mem_insert_self _ _)
          rw [e1, List.map_nil, List.append_nil, cells_filter ds hds C B hB' hdis]

/-- **F — THE CARRY'S STEPS AT A VERTEX ARE ITS CENTRAL DIRECTIONS' CARRY, MOVED ONTO ITS OUTER BITS, IN
ORDER.** -/
theorem carry_filter : ∀ (ds : List α), ds.Nodup → ∀ (C B : Finset α), B ⊆ ds.toFinset → Disjoint B C →
    (carry ds).filter (AtVertex C B) = (carry (ds.filter (· ∈ C))).map (onto B)
  | [], _, C, B, hB, _ => by simp [carry]
  | d :: ds, hnd, C, B, hB, hdis => by
      have hd : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hds : ds.Nodup := (List.nodup_cons.mp hnd).2
      have hedge := carry_edge ds hds
      rw [carry, List.filter_append, List.filter_append, shift, List.filter_map, List.filter_map]
      by_cases hdC : d ∈ C
      · have hdB : d ∉ B := fun h => Finset.disjoint_left.mp hdis h hdC
        have hB' : B ⊆ ds.toFinset := sub_of_not_mem hB hdB
        have e1 : (carry ds).filter (AtVertex C B ∘ fun e => (insert d e.1, e.2)) =
            (carry ds).filter (AtVertex C B) :=
          List.filter_congr fun e _ => by simp [AtVertex, Function.comp, sdiff_insert_central hdC]
        have e2 : (cells ds).filter (AtVertex C B ∘ fun T => (T, d)) = (cells ds).filter (CellAt C B) :=
          List.filter_congr fun T _ => by simp [AtVertex, CellAt, Function.comp, hdC]
        rw [e1, e2, carry_filter ds hds C B hB' hdis, cells_filter ds hds C B hB' hdis,
          List.filter_cons_of_pos (by simpa using hdC), carry, shift, List.map_append, List.map_append,
          List.map_map, List.map_map, List.map_map, List.map_map]
        congr 2
        exact List.map_congr_left fun e _ => by simp [onto, Function.comp, Finset.insert_union]
      · rw [List.filter_cons_of_neg (by simpa using hdC)]
        have e2 : (cells ds).filter (AtVertex C B ∘ fun T => (T, d)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro T _ h
          simp only [AtVertex, Function.comp, decide_eq_true_eq] at h
          exact hdC h.1
        rw [e2, List.map_nil, List.append_nil]
        by_cases hdB : d ∈ B
        · have hB' : B.erase d ⊆ ds.toFinset :=
            sub_of_not_mem (fun x hx => hB (Finset.mem_of_mem_erase hx)) (by simp)
          have hdis' : Disjoint (B.erase d) C :=
            Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdis
          have e0 : (carry ds).filter (AtVertex C B) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he h
            have hde : d ∉ e.1 := fun h' => hd (by simpa using (hedge e he).1 h')
            simp only [AtVertex, decide_eq_true_eq] at h
            exact hde (Finset.mem_sdiff.mp (h.2 ▸ hdB)).1
          have e1 : (carry ds).filter (AtVertex C B ∘ fun e => (insert d e.1, e.2)) =
              (carry ds).filter (AtVertex C (B.erase d)) :=
            List.filter_congr fun e he => by
              have hde : d ∉ e.1 := fun h' => hd (by simpa using (hedge e he).1 h')
              simp only [AtVertex, Function.comp, sdiff_insert_outer hdC, decide_eq_decide]
              refine and_congr_right fun _ => ?_
              constructor
              · intro h; rw [← h, Finset.erase_insert (fun h' => hde (Finset.mem_sdiff.mp h').1)]
              · intro h; rw [h, Finset.insert_erase hdB]
          rw [e0, e1, carry_filter ds hds C _ hB' hdis', List.nil_append, List.map_map]
          exact List.map_congr_left fun e _ => by
            simp only [onto, Function.comp, insert_union_erase hdB]
        · have hB' : B ⊆ ds.toFinset := sub_of_not_mem hB hdB
          have e1 : (carry ds).filter (AtVertex C B ∘ fun e => (insert d e.1, e.2)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e _ h
            simp only [AtVertex, Function.comp, decide_eq_true_eq, sdiff_insert_outer hdC] at h
            exact hdB (h.2 ▸ Finset.mem_insert_self _ _)
          rw [e1, List.map_nil, List.append_nil, carry_filter ds hds C B hB' hdis]

/-! ## §2 — moving onto the outer bits keeps the claim -/

theorem cross_union {v : α} {B : Finset α} (hv : v ∉ B) (A : Finset α) :
    cross v (A ∪ B) = cross v A ∪ B := by
  unfold cross; ext x; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro (⟨hx, hxv⟩ | ⟨rfl, hx⟩) <;> tauto
  · rintro ((⟨hx, hxv⟩ | ⟨rfl, hx⟩) | hx)
    · exact Or.inl ⟨Or.inl hx, hxv⟩
    · exact Or.inr ⟨rfl, by rintro (h | h); exact hx h; exact hv h⟩
    · exact Or.inl ⟨Or.inr hx, fun e => hv (e ▸ hx)⟩

/-- Steps that cross no outer bit, from cells holding none. -/
def Off (B : Finset α) (E : List (Finset α × α)) : Prop := ∀ e ∈ E, Disjoint e.1 B ∧ e.2 ∉ B

/-- **F — moving onto the outer bits keeps adjacency.** -/
theorem adj_union {B : Finset α} {E : List (Finset α × α)} (hE : Off B E) {A A' : Finset α}
    (h : Adj E A A') : Adj (E.map (onto B)) (A ∪ B) (A' ∪ B) := by
  obtain ⟨e, he, hr⟩ := h
  refine ⟨onto B e, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
  unfold onto; dsimp only
  rw [cross_union (hE e he).2]
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem union_sdiff_of_disjoint {A B : Finset α} (h : Disjoint A B) : (A ∪ B) \ B = A := by
  rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint h]

theorem cross_disjoint {v : α} {A B : Finset α} (h : Disjoint A B) (hv : v ∉ B) :
    Disjoint (cross v A) B := by
  rw [Finset.disjoint_left]
  intro x hx hxB
  unfold cross at hx
  rw [Finset.mem_symmDiff, Finset.mem_singleton] at hx
  rcases hx with ⟨hx, -⟩ | ⟨rfl, -⟩
  · exact Finset.disjoint_left.mp h hx hxB
  · exact hv hxB

/-- **F — moving onto the outer bits keeps joining.** -/
theorem joins_union {B : Finset α} {E : List (Finset α × α)} (hE : Off B E) {e : Finset α × α}
    (he1 : Disjoint e.1 B) (he2 : e.2 ∉ B) (h : Joins E e) : Joins (E.map (onto B)) (onto B e) := by
  intro hc
  apply h
  have key := connected_invariant (fun Z => Connected E e.1 (Z \ B)) ?_ hc
  · have hs : Connected E e.1 ((e.1 ∪ B) \ B) := by
      rw [union_sdiff_of_disjoint he1]; exact Relation.EqvGen.refl _
    have := key.mp hs
    unfold onto at this; dsimp only at this
    rwa [cross_union he2, union_sdiff_of_disjoint (cross_disjoint he1 he2)] at this
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨h1, h2⟩ := hE z hz
    unfold onto; dsimp only
    rw [cross_union h2, union_sdiff_of_disjoint h1, union_sdiff_of_disjoint (cross_disjoint h1 h2)]
    have hadj : Connected E z.1 (cross z.2 z.1) := Relation.EqvGen.rel _ _ ⟨z, hz, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨fun hc' => Relation.EqvGen.trans _ _ _ hc' hadj,
      fun hc' => Relation.EqvGen.trans _ _ _ hc' (Relation.EqvGen.symm _ _ hadj)⟩

/-- **F — and completing a square, along a direction that is no outer bit.** -/
theorem completes_union {ds' : List α} {B : Finset α} {E : List (Finset α × α)} (hE : Off B E)
    (hds : ∀ u ∈ ds', u ∉ B) {e : Finset α × α} (he2 : e.2 ∉ B) (h : Completes ds' E e) :
    Completes ds' (E.map (onto B)) (onto B e) := by
  obtain ⟨u, hu, hue, h1, h2, h3⟩ := h
  have huB := hds u hu
  refine ⟨u, hu, hue, ?_, ?_, ?_⟩ <;> unfold onto <;> dsimp only
  · rw [cross_union huB]; exact adj_union hE h1
  · rw [cross_union huB, cross_union he2]; exact adj_union hE h2
  · rw [cross_union he2, cross_union huB]; exact adj_union hE h3

/-- **F — MOVING ONTO THE OUTER BITS KEEPS THE CLAIM.** -/
theorem good_union {ds' : List α} {B : Finset α} {L : List (Finset α × α)} (hL : Off B L)
    (hds : ∀ u ∈ ds', u ∉ B) (h : Good ds' L) : Good ds' (L.map (onto B)) := by
  intro X e Y hXY
  refine split_map (fun X e => Joins X e ∨ Completes ds' X e) (onto B) L ?_ X e Y hXY
  intro M1 x M2 hM
  have hx : x ∈ L := by rw [hM]; simp
  have hM1 : Off B M1 := fun y hy => hL y (by rw [hM]; simp [hy])
  rcases h M1 x M2 hM with hj | hc
  · exact Or.inl (joins_union hM1 (hL x hx).1 (hL x hx).2 hj)
  · exact Or.inr (completes_union hM1 hds (hL x hx).2 hc)

/-! ## §3 — at every vertex -/

/-- **F — THE CARRY'S STEPS AT A VERTEX SATISFY THE CLAIM.** -/
theorem good_at_vertex (ds : List α) (hnd : ds.Nodup) (C B : Finset α) (hB : B ⊆ ds.toFinset)
    (hdis : Disjoint B C) : Good (ds.filter (· ∈ C)) ((carry ds).filter (AtVertex C B)) := by
  rw [carry_filter ds hnd C B hB hdis]
  have hnd' : (ds.filter (· ∈ C)).Nodup := hnd.filter _
  refine good_union ?_ ?_ (each_carry_step_joins_or_completes_a_square _ hnd')
  · intro e he
    obtain ⟨h1, h2, -⟩ := carry_edge _ hnd' e he
    have hC : ∀ x ∈ (ds.filter (· ∈ C)).toFinset, x ∈ C := by
      intro x hx; simpa using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    refine ⟨Finset.disjoint_left.mpr fun x hx hxB => ?_, fun h => ?_⟩
    · exact Finset.disjoint_left.mp hdis hxB (hC x (h1 hx))
    · exact Finset.disjoint_left.mp hdis h (by simpa using (List.mem_filter.mp h2).2)
  · intro u hu huB
    exact Finset.disjoint_left.mp hdis huB (by simpa using (List.mem_filter.mp hu).2)

/-- **F — EACH CARRY STEP AT A VERTEX, AGAINST THE EARLIER STEPS AT THAT VERTEX, JOINS TWO UNCONNECTED
CELLS OR COMPLETES A SQUARE ALONG A SECOND CENTRAL DIRECTION.** -/
theorem each_carry_step_joins_or_completes_a_square_at_its_vertex (ds : List α) (hnd : ds.Nodup)
    (C B : Finset α) (hB : B ⊆ ds.toFinset) (hdis : Disjoint B C) (L1 : List (Finset α × α))
    (e : Finset α × α) (L2 : List (Finset α × α)) (h : carry ds = L1 ++ e :: L2)
    (he : AtVertex C B e = true) :
    Joins (L1.filter (AtVertex C B)) e ∨ Completes (ds.filter (· ∈ C)) (L1.filter (AtVertex C B)) e := by
  have hg := good_at_vertex ds hnd C B hB hdis
  apply hg (L1.filter (AtVertex C B)) e (L2.filter (AtVertex C B))
  rw [h, List.filter_append, List.filter_cons_of_pos he]

/-! ## Axiom footprint -/

#print axioms cells_filter
#print axioms carry_filter
#print axioms good_union
#print axioms good_at_vertex
#print axioms each_carry_step_joins_or_completes_a_square_at_its_vertex

end RET.Convergence.EveryVertexSeesTheCarryOfItsCentralDirections
