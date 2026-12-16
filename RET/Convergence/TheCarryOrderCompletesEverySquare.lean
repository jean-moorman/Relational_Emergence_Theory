/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCarryOrderCompletesEverySquare — the cube on a list of directions is built by its doubling: the
  cells in the order of their addresses, the edges in the carry order — the cube on the earlier directions,
  its image under the crossing by the new direction, then the edges across the new direction in the order of
  their addresses; and every edge, when it comes, either joins two cells not yet connected or completes a
  commuting square, within every set of directions holding its own

## §1 — cells, edges, and what they connect

A cell is a set of directions; an edge `(T, v)` joins `T` and `T ∆ {v}` (`HasEdge`). Within a set of
directions `C`, edges connect cells by steps along directions of `C` (`ConnIn`). A function of the cells
unchanged along every such step separates what it takes different values on (`not_connIn_of_invariant`).

## §2 — the doubling

`cellsOf (d :: ds)` is the cells of `ds` and then their crossings by `d`; `carry (d :: ds)` is the carry
order of `ds`, its image under crossing by `d` (`shift`), and the edges `(T, d)` for the cells of `ds` in
their order. The cells are exactly the subsets of the directions (`mem_cellsOf`), each once
(`cellsOf_nodup`); every edge of the cube is in the carry order (`hasEdge_carry`) and every edge there lies
in the cube (`carry_edges`).

## §3 — the address order

**Every later cell has an earlier neighbour along any set of directions holding a direction to an earlier
cell of its coset** (`earlier_neighbor`): if an earlier cell differs from `T` only along `C`, then
`T ∆ {u}` is earlier for some `u ∈ C`.

## §4 — every edge joins or completes a square

`GoodAt E (T, v)`: the edge is new, `v ∉ T`, and within every set of directions `C` holding `v`, either `T`
and `T ∆ {v}` are not connected by `E`, or some `u ∈ C` other than `v` has the other three edges of the
square on `T`, `v`, `u` in `E`. **Every edge of the carry order is good at its turn**
(`carry_good`), by induction on the directions: the earlier cube's edges are good by induction; their
images under the crossing are good because nothing yet joins the two copies (`goodAt_shift`); the first
edge across joins them, and every later edge across has an earlier neighbour along its directions and so
completes a square, or has no earlier cell in its coset and so joins (`goodAt_across`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheCarryOrderCompletesEverySquare

variable {α : Type} [DecidableEq α]

/-! ## §1 — cells, edges, and what they connect -/

/-- An edge: a cell and a direction, joining the cell and its crossing. -/
abbrev Edge (α : Type) := Finset α × α

/-- An edge of the list joins `X` and `X ∆ {u}`. -/
def HasEdge (E : List (Edge α)) (X : Finset α) (u : α) : Prop :=
  (X, u) ∈ E ∨ (symmDiff X {u}, u) ∈ E

/-- What the edges connect, stepping only along directions of `C`. -/
def ConnIn (C : Finset α) (E : List (Edge α)) : Finset α → Finset α → Prop :=
  Relation.EqvGen (fun X Y => ∃ u ∈ C, Y = symmDiff X {u} ∧ HasEdge E X u)

theorem sd_sd (X : Finset α) (u : α) : symmDiff (symmDiff X {u}) {u} = X := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto

theorem hasEdge_symm {E : List (Edge α)} {X : Finset α} {u : α} (h : HasEdge E X u) :
    HasEdge E (symmDiff X {u}) u := by
  unfold HasEdge at *; rw [sd_sd]; tauto

/-- **F — a function of the cells unchanged along every step separates what it differs on.** -/
theorem not_connIn_of_invariant {C : Finset α} {E : List (Edge α)} (f : Finset α → Prop)
    (hf : ∀ X u, u ∈ C → HasEdge E X u → (f X ↔ f (symmDiff X {u}))) {A B : Finset α}
    (hA : f A) (hB : ¬ f B) : ¬ ConnIn C E A B := by
  have key : ∀ X Y, ConnIn C E X Y → (f X ↔ f Y) := by
    intro X Y h
    induction h with
    | rel X Y h => obtain ⟨u, hu, rfl, he⟩ := h; exact hf X u hu he
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact fun h => hB ((key A B h).mp hA)

/-! ## §2 — the doubling -/

/-- The cells of the cube on a list of directions, in the order of their addresses. -/
def cellsOf : List α → List (Finset α)
  | [] => [∅]
  | d :: ds => cellsOf ds ++ (cellsOf ds).map (insert d)

/-- An edge crossed by a direction. -/
def shift (d : α) (e : Edge α) : Edge α := (insert d e.1, e.2)

/-- **The carry order**: the earlier cube's edges, their crossings by the new direction, then the edges
across the new direction in the order of their cells. -/
def carry : List α → List (Edge α)
  | [] => []
  | d :: ds => carry ds ++ (carry ds).map (shift d) ++ (cellsOf ds).map (fun T => (T, d))

/-- **F — the cells are exactly the subsets of the directions.** -/
theorem mem_cellsOf : ∀ (ds : List α) (T : Finset α), T ∈ cellsOf ds ↔ T ⊆ ds.toFinset
  | [], T => by simp [cellsOf, Finset.subset_empty]
  | d :: ds, T => by
      simp only [cellsOf, List.mem_append, List.mem_map, mem_cellsOf ds, List.toFinset_cons]
      constructor
      · rintro (h | ⟨T0, h0, rfl⟩)
        · exact h.trans (Finset.subset_insert _ _)
        · exact Finset.insert_subset_insert _ h0
      · intro h
        by_cases hd : d ∈ T
        · refine Or.inr ⟨T.erase d, ?_, Finset.insert_erase hd⟩
          intro x hx
          have hxd := Finset.ne_of_mem_erase hx
          have := h (Finset.mem_of_mem_erase hx)
          rw [Finset.mem_insert] at this
          tauto
        · left
          intro x hx
          have := h hx
          rw [Finset.mem_insert] at this
          rcases this with rfl | this
          · exact absurd hx hd
          · exact this

theorem not_mem_of_cellsOf {ds : List α} {d : α} (hd : d ∉ ds) {T : Finset α} (hT : T ∈ cellsOf ds) :
    d ∉ T := fun h => hd (List.mem_toFinset.mp ((mem_cellsOf ds T).mp hT h))

/-- **F — each cell once.** -/
theorem cellsOf_nodup : ∀ (ds : List α), ds.Nodup → (cellsOf ds).Nodup
  | [], _ => List.nodup_singleton _
  | d :: ds, hnd => by
      rw [List.nodup_cons] at hnd
      have ih := cellsOf_nodup ds hnd.2
      unfold cellsOf
      rw [List.nodup_append]
      refine ⟨ih, (List.nodup_map_iff_inj_on ih).mpr ?_, ?_⟩
      · intro x hx y hy hxy
        rw [← Finset.erase_insert (not_mem_of_cellsOf hnd.1 hx),
          ← Finset.erase_insert (not_mem_of_cellsOf hnd.1 hy), hxy]
      · intro a ha b hb hab
        obtain ⟨b0, -, rfl⟩ := List.mem_map.mp hb
        exact not_mem_of_cellsOf hnd.1 ha (hab ▸ Finset.mem_insert_self d b0)

/-- **F — every edge of the carry order lies in the cube**: its cell within the directions, its direction
among them and not in its cell. -/
theorem carry_edges : ∀ (ds : List α), ds.Nodup → ∀ e ∈ carry ds,
    e.1 ⊆ ds.toFinset ∧ e.2 ∈ ds ∧ e.2 ∉ e.1
  | [], _, e, he => by simp [carry] at he
  | d :: ds, hnd, e, he => by
      rw [List.nodup_cons] at hnd
      have ih := carry_edges ds hnd.2
      simp only [carry, List.mem_append, List.mem_map] at he
      rcases he with (he | ⟨f, hf, rfl⟩) | ⟨T, hT, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := ih e he
        exact ⟨h1.trans (by simp [Finset.subset_insert]), List.mem_cons_of_mem _ h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := ih f hf
        refine ⟨by simpa using Finset.insert_subset_insert d h1, List.mem_cons_of_mem _ h2, ?_⟩
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hnd.1 (h ▸ h2)
        · exact h3 h
      · exact ⟨((mem_cellsOf ds T).mp hT).trans (by simp [Finset.subset_insert]), List.mem_cons_self,
          not_mem_of_cellsOf hnd.1 hT⟩

/-- **F — every edge of the cube is in the carry order.** -/
theorem mem_carry : ∀ (ds : List α), ds.Nodup → ∀ (T : Finset α) (u : α),
    T ⊆ ds.toFinset → u ∈ ds → u ∉ T → (T, u) ∈ carry ds
  | [], _, T, u, _, hu, _ => absurd hu (List.not_mem_nil)
  | d :: ds, hnd, T, u, hT, hu, huT => by
      rw [List.nodup_cons] at hnd
      simp only [carry, List.mem_append, List.mem_map]
      by_cases hud : u = d
      · subst hud
        right
        refine ⟨T, (mem_cellsOf ds T).mpr ?_, rfl⟩
        intro x hx
        have := hT hx
        simp only [List.toFinset_cons, Finset.mem_insert] at this
        rcases this with rfl | this
        · exact absurd hx huT
        · exact this
      · have hu' : u ∈ ds := by
          rcases List.mem_cons.mp hu with h | h
          · exact absurd h hud
          · exact h
        by_cases hdT : d ∈ T
        · left; right
          refine ⟨(T.erase d, u), mem_carry ds hnd.2 _ u ?_ hu' (fun h => huT (Finset.mem_of_mem_erase h)),
            ?_⟩
          · intro x hx
            have hxd := Finset.ne_of_mem_erase hx
            have := hT (Finset.mem_of_mem_erase hx)
            simp only [List.toFinset_cons, Finset.mem_insert] at this
            tauto
          · simp [shift, Finset.insert_erase hdT]
        · left; left
          refine mem_carry ds hnd.2 T u ?_ hu' huT
          intro x hx
          have := hT hx
          simp only [List.toFinset_cons, Finset.mem_insert] at this
          rcases this with rfl | this
          · exact absurd hx hdT
          · exact this

theorem sd_subset {X : Finset α} {u : α} {D : Finset α} (hX : X ⊆ D) (hu : u ∈ D) :
    symmDiff X {u} ⊆ D := by
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hx
  rcases hx with ⟨h, -⟩ | ⟨rfl, -⟩
  · exact hX h
  · exact hu

/-- **F — every edge of the cube is joined by the carry order.** -/
theorem hasEdge_carry (ds : List α) (hnd : ds.Nodup) (X : Finset α) (u : α) (hX : X ⊆ ds.toFinset)
    (hu : u ∈ ds) : HasEdge (carry ds) X u := by
  by_cases huX : u ∈ X
  · right
    refine mem_carry ds hnd _ u (sd_subset hX (List.mem_toFinset.mpr hu)) hu ?_
    simp [Finset.mem_symmDiff, huX]
  · left; exact mem_carry ds hnd X u hX hu huX

theorem insert_sd {d u : α} (h : u ≠ d) (X : Finset α) :
    insert d (symmDiff X {u}) = symmDiff (insert d X) {u} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨h1, h2⟩ | ⟨rfl, h2⟩) <;> tauto
  · rintro (⟨h1 | h1, h2⟩ | ⟨rfl, h2⟩) <;> tauto

theorem insert_eq_sd {d : α} {X : Finset α} (h : d ∉ X) : insert d X = symmDiff X {d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro (rfl | h1)
    · right; exact ⟨rfl, h⟩
    · left; exact ⟨h1, fun e => h (e ▸ h1)⟩
  · rintro (⟨h1, -⟩ | ⟨rfl, -⟩)
    · right; exact h1
    · left; rfl

/-- **F — the crossing of the cube's edges by a new direction joins every edge of the crossed cube.** -/
theorem hasEdge_shift (ds : List α) (hnd : ds.Nodup) {d : α} (hd : d ∉ ds) (X : Finset α) (u : α)
    (hX : X ⊆ ds.toFinset) (hu : u ∈ ds) : HasEdge ((carry ds).map (shift d)) (insert d X) u := by
  have hud : u ≠ d := fun h => hd (h ▸ hu)
  rcases hasEdge_carry ds hnd X u hX hu with h | h
  · left; exact List.mem_map.mpr ⟨(X, u), h, rfl⟩
  · right; refine List.mem_map.mpr ⟨(symmDiff X {u}, u), h, ?_⟩
    simp [shift, insert_sd hud]

/-! ## §3 — the address order -/

/-- **F — EVERY LATER CELL HAS AN EARLIER NEIGHBOUR along a set of directions holding its difference from an
earlier cell.** -/
theorem earlier_neighbor : ∀ (ds : List α), ds.Nodup → ∀ (C : Finset α) (P Q : List (Finset α))
    (T : Finset α), cellsOf ds = P ++ T :: Q → (∃ T' ∈ P, symmDiff T' T ⊆ C) →
    ∃ u ∈ C, symmDiff T {u} ∈ P
  | [], _, C, P, Q, T, h, ⟨T', hT', _⟩ => by
      unfold cellsOf at h
      rcases P with _ | ⟨p, P⟩
      · simp at hT'
      · simp at h
  | d :: ds, hnd, C, P, Q, T, h, ⟨T', hT', hsub⟩ => by
      rw [List.nodup_cons] at hnd
      have hL := cellsOf_nodup ds hnd.2
      unfold cellsOf at h
      rcases List.append_eq_append_iff.mp h.symm with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · -- `T` in the first half, or the first of the second
        rcases a' with _ | ⟨t, a''⟩
        · -- `T` is the first of the second half
          simp only [List.append_nil, List.nil_append] at h1 h2
          obtain ⟨T0, Q0, hL0, rfl, -⟩ : ∃ T0 Q0, cellsOf ds = T0 :: Q0 ∧ T = insert d T0 ∧ True := by
            rcases hc : cellsOf ds with _ | ⟨T0, Q0⟩
            · rw [hc] at h2; simp at h2
            · rw [hc] at h2; simp only [List.map_cons, List.cons.injEq] at h2
              exact ⟨T0, Q0, rfl, h2.1, trivial⟩
          have hT'L : T' ∈ cellsOf ds := h1 ▸ hT'
          have hdT' : d ∉ T' := not_mem_of_cellsOf hnd.1 hT'L
          have hdC : d ∈ C := hsub (by simp [Finset.mem_symmDiff, hdT'])
          refine ⟨d, hdC, ?_⟩
          have hd0 : d ∉ T0 := not_mem_of_cellsOf hnd.1 (hL0 ▸ List.mem_cons_self)
          rw [show symmDiff (insert d T0) {d} = T0 by
            ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (⟨rfl | h, h2⟩ | ⟨rfl, h2⟩) <;> tauto
            · intro hx; left; exact ⟨Or.inr hx, fun e => hd0 (e ▸ hx)⟩]
          rw [← h1, hL0]; exact List.mem_cons_self
        · -- `T` in the first half
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, -⟩ := h2
          exact earlier_neighbor ds hnd.2 C P a'' T h1 ⟨T', hT', hsub⟩
      · -- `T` in the second half, after `c'`
        obtain ⟨c0, r0, hsplit, hc', hr⟩ := List.map_eq_append_iff.mp h2
        obtain ⟨T0, Q0, hr0, hT, -⟩ := List.map_eq_cons_iff.mp hr
        subst hT
        rw [hr0] at hsplit
        have hT0 : T0 ∈ cellsOf ds := by rw [hsplit]; simp
        have hd0 : d ∉ T0 := not_mem_of_cellsOf hnd.1 hT0
        rw [h1] at hT'
        rcases List.mem_append.mp hT' with hT'L | hT'c
        · have hdT' : d ∉ T' := not_mem_of_cellsOf hnd.1 hT'L
          have hdC : d ∈ C := hsub (by simp [Finset.mem_symmDiff, hdT'])
          refine ⟨d, hdC, ?_⟩
          rw [h1]
          apply List.mem_append_left
          rw [show symmDiff (insert d T0) {d} = T0 by
            ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (⟨rfl | h, h2⟩ | ⟨rfl, h2⟩) <;> tauto
            · intro hx; left; exact ⟨Or.inr hx, fun e => hd0 (e ▸ hx)⟩]
          exact hT0
        · rw [← hc'] at hT'c
          obtain ⟨T'0, hT'0, rfl⟩ := List.mem_map.mp hT'c
          have hT'0L : T'0 ∈ cellsOf ds := by rw [hsplit]; exact List.mem_append_left _ hT'0
          have hd'0 : d ∉ T'0 := not_mem_of_cellsOf hnd.1 hT'0L
          have hsub' : symmDiff T'0 T0 ⊆ C := by
            intro x hx
            apply hsub
            simp only [Finset.mem_symmDiff, Finset.mem_insert] at hx ⊢
            rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨Or.inr h1, fun h => h2 (h.elim (fun e => absurd (e ▸ h1) hd'0) id)⟩
            · right; exact ⟨Or.inr h1, fun h => h2 (h.elim (fun e => absurd (e ▸ h1) hd0) id)⟩
          obtain ⟨u, huC, hu⟩ := earlier_neighbor ds hnd.2 C c0 Q0 T0 hsplit ⟨T'0, hT'0, hsub'⟩
          have huds : u ∈ ds := by
            have hu' : symmDiff T0 {u} ∈ cellsOf ds := by
              rw [hsplit]; exact List.mem_append_left _ hu
            have h1' : symmDiff T0 {u} ⊆ ds.toFinset := (mem_cellsOf ds _).mp hu'
            have h0' : T0 ⊆ ds.toFinset := (mem_cellsOf ds _).mp hT0
            by_cases hu0 : u ∈ T0
            · exact List.mem_toFinset.mp (h0' hu0)
            · exact List.mem_toFinset.mp (h1' (by simp [Finset.mem_symmDiff, hu0]))
          have hud : u ≠ d := fun e => hnd.1 (e ▸ huds)
          refine ⟨u, huC, ?_⟩
          rw [h1, ← insert_sd hud]
          apply List.mem_append_right
          rw [← hc']
          exact List.mem_map_of_mem hu

/-! ## §4 — every edge joins or completes a square -/

/-- An edge **good** at its turn: new, its direction not in its cell, and within every set of directions
holding its direction, either its two cells are not connected, or a square through it in that set has its
other three edges. -/
def GoodAt (E : List (Edge α)) (e : Edge α) : Prop :=
  ¬ HasEdge E e.1 e.2 ∧ e.2 ∉ e.1 ∧
  ∀ C : Finset α, e.2 ∈ C →
    ¬ ConnIn C E e.1 (symmDiff e.1 {e.2}) ∨
    ∃ u ∈ C, u ≠ e.2 ∧ HasEdge E e.1 u ∧ HasEdge E (symmDiff e.1 {e.2}) u ∧
      HasEdge E (symmDiff e.1 {u}) e.2

/-- A list of edges each good at its turn. -/
def GoodFrom : List (Edge α) → List (Edge α) → Prop
  | _, [] => True
  | E, e :: L => GoodAt E e ∧ GoodFrom (E ++ [e]) L

theorem goodFrom_append : ∀ (L₁ L₂ E : List (Edge α)),
    GoodFrom E (L₁ ++ L₂) ↔ GoodFrom E L₁ ∧ GoodFrom (E ++ L₁) L₂
  | [], L₂, E => by simp [GoodFrom]
  | e :: L₁, L₂, E => by
      simp only [List.cons_append, GoodFrom, goodFrom_append L₁ L₂ (E ++ [e]), List.append_assoc,
        List.nil_append, and_assoc]

theorem goodFrom_of_forall : ∀ (L E : List (Edge α)),
    (∀ pre e post, L = pre ++ e :: post → GoodAt (E ++ pre) e) → GoodFrom E L
  | [], _, _ => trivial
  | e :: L, E, h => by
      refine ⟨by simpa using h [] e L rfl, goodFrom_of_forall L (E ++ [e]) ?_⟩
      intro pre f post hL
      have := h (e :: pre) f post (by rw [hL]; rfl)
      simpa [List.append_assoc] using this

theorem hasEdge_append {E F : List (Edge α)} {X : Finset α} {u : α} :
    HasEdge (E ++ F) X u ↔ HasEdge E X u ∨ HasEdge F X u := by
  unfold HasEdge; simp only [List.mem_append]; tauto

theorem sd_comm (X : Finset α) (u v : α) :
    symmDiff (symmDiff X {u}) {v} = symmDiff (symmDiff X {v}) {u} := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto

theorem erase_insert_sd {d u : α} (hud : u ≠ d) {X : Finset α} :
    (symmDiff X {u}).erase d = symmDiff (X.erase d) {u} := by
  ext x; simp only [Finset.mem_erase, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro ⟨hxd, ⟨h1, h2⟩ | ⟨rfl, h2⟩⟩
    · left; exact ⟨⟨hxd, h1⟩, h2⟩
    · right; exact ⟨rfl, fun h => h2 h.2⟩
  · rintro (⟨⟨hxd, h1⟩, h2⟩ | ⟨rfl, h2⟩)
    · exact ⟨hxd, Or.inl ⟨h1, h2⟩⟩
    · refine ⟨hud, Or.inr ⟨rfl, fun h => h2 ⟨hud, h⟩⟩⟩

section shiftSection

variable (A E : List (Edge α)) (d : α)
  (hA : ∀ f ∈ A, d ∉ f.1 ∧ f.2 ≠ d ∧ f.2 ∉ f.1)
  (hE : ∀ f ∈ E, d ∉ f.1 ∧ f.2 ≠ d ∧ f.2 ∉ f.1)

include hA hE in
/-- What the crossed list joins at a cell holding the new direction is what the list joins at the cell
without it. -/
theorem hasEdge_shift_iff {X : Finset α} {u : α} (hdX : d ∈ X) (hud : u ≠ d) :
    HasEdge (A ++ E.map (shift d)) X u ↔ HasEdge E (X.erase d) u := by
  unfold HasEdge
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro ((hA' | ⟨f, hf, hfe⟩) | (hA' | ⟨f, hf, hfe⟩))
    · exact absurd hdX (hA _ hA').1
    · simp only [shift, Prod.mk.injEq] at hfe
      obtain ⟨h1, rfl⟩ := hfe
      left; rw [← h1, Finset.erase_insert (hE f hf).1]; exact hf
    · exact absurd (by simp [Finset.mem_symmDiff, hdX, Ne.symm hud]) (hA _ hA').1
    · simp only [shift, Prod.mk.injEq] at hfe
      obtain ⟨h1, rfl⟩ := hfe
      right
      rw [← erase_insert_sd hud, ← h1, Finset.erase_insert (hE f hf).1]; exact hf
  · rintro (h | h)
    · left; right; refine ⟨(X.erase d, u), h, ?_⟩; simp [shift, Finset.insert_erase hdX]
    · right; right; refine ⟨(symmDiff (X.erase d) {u}, u), h, ?_⟩
      simp only [shift, Prod.mk.injEq, and_true]
      rw [insert_sd hud, Finset.insert_erase hdX]

include hA hE in
/-- No direction-`d` edge in either list. -/
theorem no_d_edge {X : Finset α} : ¬ HasEdge (A ++ E.map (shift d)) X d := by
  unfold HasEdge
  simp only [List.mem_append, List.mem_map]
  rintro ((h | ⟨f, hf, hfe⟩) | (h | ⟨f, hf, hfe⟩))
  · exact (hA _ h).2.1 rfl
  · exact (hE f hf).2.1 (congrArg Prod.snd hfe)
  · exact (hA _ h).2.1 rfl
  · exact (hE f hf).2.1 (congrArg Prod.snd hfe)

include hA hE in
/-- **F — an edge good at its turn stays good when crossed by a new direction**, after the list the
crossed cube is built on. -/
theorem goodAt_shift (e : Edge α) (he : d ∉ e.1 ∧ e.2 ≠ d ∧ e.2 ∉ e.1) (hg : GoodAt E e) :
    GoodAt (A ++ E.map (shift d)) (shift d e) := by
  obtain ⟨T, v⟩ := e
  simp only at he
  obtain ⟨hdT, hvd, hvT⟩ := he
  obtain ⟨hnew, -, hsq⟩ := hg
  simp only [shift]
  have hdins : d ∈ insert d T := Finset.mem_insert_self d T
  have herase : (insert d T).erase d = T := Finset.erase_insert hdT
  refine ⟨?_, ?_, ?_⟩
  · rw [hasEdge_shift_iff A E d hA hE hdins hvd, herase]; exact hnew
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hvd h
    · exact hvT h
  · intro C hvC
    have hvC' : v ∈ C.erase d := Finset.mem_erase.mpr ⟨hvd, hvC⟩
    rcases hsq (C.erase d) hvC' with hnc | ⟨u, huC, huv, h1, h2, h3⟩
    · left
      refine not_connIn_of_invariant (fun X => d ∈ X ∧ ConnIn (C.erase d) E (X.erase d) T)
        ?_ ⟨hdins, by rw [herase]; exact Relation.EqvGen.refl _⟩ ?_
      · intro X u hu he
        by_cases hud : u = d
        · subst hud; exact absurd he (no_d_edge A E u hA hE)
        · have hmem : d ∈ symmDiff X {u} ↔ d ∈ X := by
            simp [Finset.mem_symmDiff, Ne.symm hud]
          beta_reduce
          rw [hmem]
          constructor
          · rintro ⟨hdX, hc⟩
            refine ⟨hdX, Relation.EqvGen.trans _ _ _ ?_ hc⟩
            rw [erase_insert_sd hud]
            refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨u, Finset.mem_erase.mpr ⟨hud, hu⟩,
              rfl, (hasEdge_shift_iff A E d hA hE hdX hud).mp he⟩)
          · rintro ⟨hdX, hc⟩
            refine ⟨hdX, Relation.EqvGen.trans _ _ _ ?_ hc⟩
            rw [erase_insert_sd hud]
            exact Relation.EqvGen.rel _ _ ⟨u, Finset.mem_erase.mpr ⟨hud, hu⟩, rfl,
              (hasEdge_shift_iff A E d hA hE hdX hud).mp he⟩
      · rintro ⟨-, hc⟩
        rw [erase_insert_sd hvd, herase] at hc
        exact hnc (Relation.EqvGen.symm _ _ hc)
    · right
      have hud : u ≠ d := (Finset.mem_erase.mp huC).1
      refine ⟨u, (Finset.mem_erase.mp huC).2, huv, ?_, ?_, ?_⟩
      · rw [hasEdge_shift_iff A E d hA hE hdins hud, herase]; exact h1
      · have hm : d ∈ symmDiff (insert d T) {v} := by simp [Finset.mem_symmDiff, Ne.symm hvd]
        rw [hasEdge_shift_iff A E d hA hE hm hud, erase_insert_sd hvd, herase]; exact h2
      · have hm : d ∈ symmDiff (insert d T) {u} := by simp [Finset.mem_symmDiff, Ne.symm hud]
        rw [hasEdge_shift_iff A E d hA hE hm hvd, erase_insert_sd hud, herase]; exact h3

end shiftSection

/-- **F — a good list stays good when crossed by a new direction.** -/
theorem goodFrom_shift (A : List (Edge α)) (d : α) (hA : ∀ f ∈ A, d ∉ f.1 ∧ f.2 ≠ d ∧ f.2 ∉ f.1) :
    ∀ (L E : List (Edge α)), (∀ f ∈ E ++ L, d ∉ f.1 ∧ f.2 ≠ d ∧ f.2 ∉ f.1) → GoodFrom E L →
      GoodFrom (A ++ E.map (shift d)) (L.map (shift d))
  | [], _, _, _ => trivial
  | e :: L, E, hEL, ⟨hg, hL⟩ => by
      refine ⟨goodAt_shift A E d hA (fun f hf => hEL f (List.mem_append_left _ hf)) e
        (hEL e (by simp)) hg, ?_⟩
      have := goodFrom_shift A d hA L (E ++ [e]) (by simpa [List.append_assoc] using hEL) hL
      simpa [List.map_append, List.append_assoc] using this

/-- **F — THE EDGES ACROSS ARE GOOD**: each either completes a square with an earlier neighbour, or has no
earlier cell in its coset and joins. -/
theorem goodAt_across (ds : List α) (hnd : ds.Nodup) {d : α} (hd : d ∉ ds) (P Q : List (Finset α))
    (T : Finset α) (hsplit : cellsOf ds = P ++ T :: Q) :
    GoodAt (carry ds ++ (carry ds).map (shift d) ++ P.map (fun T => (T, d))) (T, d) := by
  have hT : T ∈ cellsOf ds := by rw [hsplit]; simp
  have hTds : T ⊆ ds.toFinset := (mem_cellsOf ds T).mp hT
  have hdT : d ∉ T := not_mem_of_cellsOf hd hT
  have hP : ∀ T' ∈ P, T' ∈ cellsOf ds := fun T' h => by rw [hsplit]; exact List.mem_append_left _ h
  have hnodup := cellsOf_nodup ds hnd
  have hTP : T ∉ P := by
    rw [hsplit] at hnodup
    exact fun h => (List.nodup_append.mp hnodup).2.2 T h T List.mem_cons_self rfl
  have hAB : ∀ X, ¬ HasEdge (carry ds ++ (carry ds).map (shift d)) X d := by
    intro X h
    have hc := carry_edges ds hnd
    unfold HasEdge at h
    simp only [List.mem_append, List.mem_map] at h
    rcases h with (h | ⟨f, hf, hfe⟩) | (h | ⟨f, hf, hfe⟩)
    · exact hd (hc _ h).2.1
    · have h2 : f.2 = d := by simpa [shift] using congrArg Prod.snd hfe
      exact hd (h2 ▸ (hc f hf).2.1)
    · exact hd (hc _ h).2.1
    · have h2 : f.2 = d := by simpa [shift] using congrArg Prod.snd hfe
      exact hd (h2 ▸ (hc f hf).2.1)
  have hdedge : ∀ X, HasEdge (carry ds ++ (carry ds).map (shift d) ++ P.map (fun T => (T, d))) X d →
      (X ∈ P ∨ symmDiff X {d} ∈ P) := by
    intro X h
    rcases hasEdge_append.mp h with h | h
    · exact absurd h (hAB X)
    · unfold HasEdge at h
      simp only [List.mem_map, Prod.mk.injEq, and_true] at h
      rcases h with ⟨T', hT', rfl⟩ | ⟨T', hT', h⟩
      · exact Or.inl hT'
      · exact Or.inr (h ▸ hT')
  refine ⟨?_, hdT, ?_⟩
  · intro h
    rcases hdedge T h with h | h
    · exact hTP h
    · exact not_mem_of_cellsOf hd (hP _ h) (by simp [Finset.mem_symmDiff, hdT])
  · intro C hdC
    by_cases hex : ∃ T' ∈ P, symmDiff T' T ⊆ C.erase d
    · right
      obtain ⟨u, huC, hu⟩ := earlier_neighbor ds hnd (C.erase d) P Q T hsplit hex
      have hud : u ≠ d := (Finset.mem_erase.mp huC).1
      have huds : u ∈ ds := by
        have h1' : symmDiff T {u} ⊆ ds.toFinset := (mem_cellsOf ds _).mp (hP _ hu)
        by_cases hu0 : u ∈ T
        · exact List.mem_toFinset.mp (hTds hu0)
        · exact List.mem_toFinset.mp (h1' (by simp [Finset.mem_symmDiff, hu0]))
      refine ⟨u, (Finset.mem_erase.mp huC).2, hud, ?_, ?_, ?_⟩
      · exact hasEdge_append.mpr (Or.inl (hasEdge_append.mpr (Or.inl (hasEdge_carry ds hnd T u hTds huds))))
      · rw [← insert_eq_sd hdT]
        exact hasEdge_append.mpr (Or.inl (hasEdge_append.mpr (Or.inr (hasEdge_shift ds hnd hd T u hTds huds))))
      · exact hasEdge_append.mpr (Or.inr (Or.inl (List.mem_map.mpr ⟨_, hu, rfl⟩)))
    · left
      apply Relation.EqvGen.symm _ _ |> mt
      refine not_connIn_of_invariant (fun X => symmDiff X T ⊆ C ∧ d ∈ X) ?_ ?_ ?_
      · intro X u hu he
        have hcos : symmDiff (symmDiff X {u}) T ⊆ C ↔ symmDiff X T ⊆ C := by
          constructor <;> intro h x hx <;> by_cases hxu : x = u
          · exact hxu ▸ hu
          · apply h; simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hx ⊢; tauto
          · exact hxu ▸ hu
          · apply h; simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hx ⊢; tauto
        by_cases hud : u = d
        · subst hud
          have hno : ¬ symmDiff X T ⊆ C := by
            intro hc
            rcases hdedge X he with h | h
            · apply hex
              refine ⟨X, h, ?_⟩
              have hdX : u ∉ X := not_mem_of_cellsOf hd (hP _ h)
              intro x hx
              exact Finset.mem_erase.mpr ⟨fun e => by
                subst e; simp [Finset.mem_symmDiff, hdX, hdT] at hx, hc hx⟩
            · apply hex
              refine ⟨symmDiff X {u}, h, ?_⟩
              have hdX : u ∉ symmDiff X {u} := not_mem_of_cellsOf hd (hP _ h)
              intro x hx
              refine Finset.mem_erase.mpr ⟨fun e => by
                subst e; simp [Finset.mem_symmDiff, hdT] at hx; exact hdX (by simpa [Finset.mem_symmDiff] using hx), ?_⟩
              exact (hcos.mpr hc) hx
          constructor
          · rintro ⟨h, -⟩; exact absurd h hno
          · rintro ⟨h, -⟩; exact absurd (hcos.mp h) hno
        · have hmem : d ∈ symmDiff X {u} ↔ d ∈ X := by simp [Finset.mem_symmDiff, Ne.symm hud]
          beta_reduce
          rw [hcos, hmem]
      · refine ⟨?_, by simp [Finset.mem_symmDiff, hdT]⟩
        intro x hx
        simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hx
        rcases hx with ⟨⟨h1, h2⟩ | ⟨rfl, h2⟩, h3⟩ | ⟨h1, h2⟩
        · exact absurd h1 h3
        · exact hdC
        · exact absurd (Or.inl ⟨h1, fun e => hdT (e ▸ h1)⟩) h2
      · rintro ⟨-, h⟩; exact hdT h

/-- **F — EVERY EDGE OF THE CARRY ORDER IS GOOD AT ITS TURN**, by induction on the directions. -/
theorem carry_good : ∀ (ds : List α), ds.Nodup → GoodFrom [] (carry ds)
  | [], _ => trivial
  | d :: ds, hnd => by
      rw [List.nodup_cons] at hnd
      have hc := carry_edges ds hnd.2
      have hfree : ∀ f ∈ carry ds, d ∉ f.1 ∧ f.2 ≠ d ∧ f.2 ∉ f.1 := by
        intro f hf
        obtain ⟨h1, h2, h3⟩ := hc f hf
        exact ⟨fun h => hnd.1 (List.mem_toFinset.mp (h1 h)), fun e => hnd.1 (e ▸ h2), h3⟩
      unfold carry
      rw [goodFrom_append, goodFrom_append]
      refine ⟨⟨carry_good ds hnd.2, ?_⟩, ?_⟩
      · simpa using goodFrom_shift (carry ds) d hfree (carry ds) [] (by simpa using hfree)
          (carry_good ds hnd.2)
      · apply goodFrom_of_forall
        intro pre e post hsplit
        obtain ⟨P, r, hPr, hpre, hr⟩ := List.map_eq_append_iff.mp hsplit
        obtain ⟨T, Q, rfl, he, -⟩ := List.map_eq_cons_iff.mp hr
        subst hpre he
        exact goodAt_across ds hnd.2 hnd.1 P Q T hPr

/-! ## Axiom footprint -/

#print axioms not_connIn_of_invariant
#print axioms mem_cellsOf
#print axioms cellsOf_nodup
#print axioms carry_edges
#print axioms mem_carry
#print axioms hasEdge_carry
#print axioms earlier_neighbor
#print axioms goodAt_shift
#print axioms goodAt_across
#print axioms carry_good

end RET.Convergence.TheCarryOrderCompletesEverySquare
