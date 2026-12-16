/-
Copyright (c) 2026 RET program. GPL-3.0.

# EachCarryStepJoinsOrCompletesASquare — the doubling's carry over any list of distinct directions: each
  step either joins two cells its earlier steps leave unconnected, or completes a square whose other three
  edges are earlier steps

## §1 — crossings, cells and the carry

A **crossing** `cross v T = T ∆ {v}`. The **cells** of a list of directions are its doubling: the cells of
the rest, then their copies across the newest direction (`cells`). The **carry** is the doubling's order of
steps: the rest's steps, then their copies across the newest direction (`shift`), then the steps across
the newest direction from each cell of the rest in its order (`carry`). A step `(T, v)` joins `T` and
`cross v T`.

## §2 — the facts the induction uses

The cells are exactly the subsets of the directions (`mem_cells`), the first is the empty cell
(`cells_head`), and every later cell has an earlier one a single crossing away (`cells_neighbor`). Every
step's cell lies in the directions, its direction is one of them, and not in its cell (`carry_edge`). Every
pair of cells a single crossing apart is a step (`carry_has_every_edge`).

## §3 — the claim

  > **`each_carry_step_joins_or_completes_a_square`** — for distinct directions, every step of the carry,
  > against the steps before it, either joins two unconnected cells (`Joins`) or completes a square: a
  > second direction `u` with the square's three other edges earlier (`Completes`).

The rest's steps keep their status. The copies keep theirs, because a copy's cells lie on the far side of
the newest direction, which no earlier step crosses. The first step across joins the two halves. Every
later step across has an earlier cell one crossing `u` away, and the square on `u` and the newest direction
has its other edges earlier: one in the rest, its copy, and the earlier step across.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.EachCarryStepJoinsOrCompletesASquare

variable {α : Type} [DecidableEq α]

/-! ## §1 — crossings, cells and the carry -/

/-- The **crossing** of a cell at a direction. -/
def cross (v : α) (T : Finset α) : Finset α := symmDiff T {v}

/-- The **cells** of a list of directions: the rest's, then their copies across the newest. -/
def cells : List α → List (Finset α)
  | [] => [∅]
  | d :: ds => cells ds ++ (cells ds).map (insert d)

/-- A list of steps copied across a direction. -/
def shift (d : α) (L : List (Finset α × α)) : List (Finset α × α) :=
  L.map fun e => (insert d e.1, e.2)

/-- The **carry**: the rest's steps, their copies across the newest direction, then the steps across it. -/
def carry : List α → List (Finset α × α)
  | [] => []
  | d :: ds => carry ds ++ shift d (carry ds) ++ (cells ds).map fun T => (T, d)

/-- Two cells are **adjacent** through a list of steps: some step joins them. -/
def Adj (E : List (Finset α × α)) (A B : Finset α) : Prop :=
  ∃ e ∈ E, (e.1 = A ∧ cross e.2 e.1 = B) ∨ (e.1 = B ∧ cross e.2 e.1 = A)

/-- Two cells are **connected** through a list of steps. -/
def Connected (E : List (Finset α × α)) : Finset α → Finset α → Prop := Relation.EqvGen (Adj E)

/-- A step **joins** against earlier steps: its two cells are not yet connected. -/
def Joins (E : List (Finset α × α)) (e : Finset α × α) : Prop := ¬ Connected E e.1 (cross e.2 e.1)

/-- A step **completes a square** against earlier steps: a second direction `u` with the square's three
other edges earlier. -/
def Completes (ds : List α) (E : List (Finset α × α)) (e : Finset α × α) : Prop :=
  ∃ u ∈ ds, u ≠ e.2 ∧ Adj E e.1 (cross u e.1) ∧ Adj E (cross u e.1) (cross e.2 (cross u e.1)) ∧
    Adj E (cross e.2 e.1) (cross u (cross e.2 e.1))

/-! ## §2 — crossing algebra -/

theorem cross_cross (v : α) (T : Finset α) : cross v (cross v T) = T := by
  unfold cross; ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto

theorem cross_comm (u v : α) (T : Finset α) : cross u (cross v T) = cross v (cross u T) := by
  unfold cross; ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto

theorem cross_of_not_mem {d : α} {T : Finset α} (h : d ∉ T) : cross d T = insert d T := by
  unfold cross; ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨hx, -⟩ | ⟨rfl, -⟩) <;> tauto
  · rintro (rfl | hx)
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨hx, fun e => h (e ▸ hx)⟩

theorem cross_insert {v d : α} (h : v ≠ d) (A : Finset α) :
    cross v (insert d A) = insert d (cross v A) := by
  unfold cross; ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨hx, hxv⟩ | ⟨rfl, hx⟩) <;> tauto
  · rintro (rfl | ⟨hx, hxv⟩ | ⟨rfl, hx⟩)
    · exact Or.inl ⟨Or.inl rfl, fun e => h e.symm⟩
    · exact Or.inl ⟨Or.inr hx, hxv⟩
    · exact Or.inr ⟨rfl, by rintro (e | hx'); exact h e; exact hx hx'⟩

theorem mem_cross {d v : α} {A : Finset α} : d ∈ cross v A ↔ (d ∈ A ↔ d ≠ v) := by
  unfold cross; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto

/-! ## §2 — the facts the induction uses -/

theorem toFinset_sub_cons (d : α) (ds : List α) : ds.toFinset ⊆ (d :: ds).toFinset := fun x hx => by
  simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx ⊢; exact Or.inr hx

theorem sub_of_not_mem {d : α} {ds : List α} {S : Finset α} (hS : S ⊆ (d :: ds).toFinset) (hd : d ∉ S) :
    S ⊆ ds.toFinset := fun x hx => by
  have := hS hx
  simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this ⊢
  rcases this with rfl | h
  · exact absurd hx hd
  · exact h

/-- **F — the cells are exactly the subsets of the directions.** -/
theorem mem_cells : ∀ (ds : List α) (T : Finset α), T ∈ cells ds ↔ T ⊆ ds.toFinset
  | [], T => by simp [cells, Finset.subset_empty]
  | d :: ds, T => by
      rw [cells, List.mem_append, List.mem_map]
      constructor
      · rintro (h | ⟨T0, h0, rfl⟩)
        · exact ((mem_cells ds T).mp h).trans (toFinset_sub_cons d ds)
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp
          · exact toFinset_sub_cons d ds ((mem_cells ds T0).mp h0 hx)
      · intro h
        by_cases hd : d ∈ T
        · right
          refine ⟨T.erase d, (mem_cells ds _).mpr ?_, Finset.insert_erase hd⟩
          exact sub_of_not_mem (fun x hx => h (Finset.mem_of_mem_erase hx)) (by simp)
        · left
          exact (mem_cells ds T).mpr (sub_of_not_mem h hd)

/-- **F — the first cell is the empty one.** -/
theorem cells_head : ∀ ds : List α, ∃ r, cells ds = ∅ :: r
  | [] => ⟨[], rfl⟩
  | d :: ds => by
      obtain ⟨r, hr⟩ := cells_head ds
      exact ⟨r ++ (cells ds).map (insert d), by rw [cells, hr]; rfl⟩

/-- Splitting a position of an appended list: in the first part, or in the second after all of the first. -/
theorem split_append {β : Type} (P : List β → β → Prop) (L R : List β)
    (hL : ∀ L1 e L2, L = L1 ++ e :: L2 → P L1 e)
    (hR : ∀ R1 e R2, R = R1 ++ e :: R2 → P (L ++ R1) e) :
    ∀ X e Y, L ++ R = X ++ e :: Y → P X e := by
  intro X e Y h
  rcases List.append_eq_append_iff.mp h.symm with ⟨a', hL', hb⟩ | ⟨c', hX, hd⟩
  · cases a' with
    | nil =>
        simp only [List.append_nil] at hL'
        simp only [List.nil_append] at hb
        have := hR [] e Y hb.symm
        rw [List.append_nil, hL'] at this
        exact this
    | cons a0 a'' =>
        simp only [List.cons_append, List.cons.injEq] at hb
        have := hL X a0 a'' hL'
        rwa [← hb.1] at this
  · rw [hX]; exact hR c' e Y hd

/-- Splitting a position of a mapped list. -/
theorem split_map {β γ : Type} (P : List γ → γ → Prop) (f : β → γ) (M : List β)
    (h : ∀ M1 x M2, M = M1 ++ x :: M2 → P (M1.map f) (f x)) :
    ∀ X e Y, M.map f = X ++ e :: Y → P X e := by
  intro X e Y hm
  obtain ⟨M1, M', hM, hX, hY⟩ := List.map_eq_append_iff.mp hm
  obtain ⟨x, M2, hM', hx, -⟩ := List.map_eq_cons_iff.mp hY
  rw [← hX, ← hx]
  exact h M1 x M2 (by rw [hM, hM'])

/-- **F — every later cell has an earlier one a single crossing away.** -/
theorem cells_neighbor : ∀ (ds : List α), ds.Nodup →
    ∀ C1 T C2, cells ds = C1 ++ T :: C2 → C1 ≠ [] → ∃ u ∈ ds, cross u T ∈ C1
  | [], _, C1, T, C2, h, hne => by
      cases C1 with
      | nil => exact absurd rfl hne
      | cons c C1' =>
          simp only [cells, List.cons_append, List.cons.injEq] at h
          obtain ⟨-, h⟩ := h
          exact absurd h.symm (by simp)
  | d :: ds, hnd, C1, T, C2, h, hne => by
      have hd : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hds : ds.Nodup := (List.nodup_cons.mp hnd).2
      refine split_append (fun X T => X ≠ [] → ∃ u ∈ d :: ds, cross u T ∈ X) (cells ds)
        ((cells ds).map (insert d)) ?_ ?_ C1 T C2 h hne
      · intro L1 e L2 hL hL1
        obtain ⟨u, hu, hmem⟩ := cells_neighbor ds hds L1 e L2 hL hL1
        exact ⟨u, List.mem_cons_of_mem _ hu, hmem⟩
      · intro R1 e R2 hR _
        refine split_map (fun X e => ∃ u ∈ d :: ds, cross u e ∈ cells ds ++ X)
          (insert d) (cells ds) ?_ R1 e R2 hR
        intro M1 T0 M2 hM
        have hT0 : T0 ∈ cells ds := by rw [hM]; simp
        have hdT0 : d ∉ T0 := fun h' => hd (by
          have := (mem_cells ds T0).mp hT0 h'; simpa using this)
        refine ⟨d, List.mem_cons_self, ?_⟩
        rw [cross_insert_self hdT0]
        exact List.mem_append_left _ hT0
where
  cross_insert_self {d : α} {T0 : Finset α} (h : d ∉ T0) : cross d (insert d T0) = T0 := by
    rw [← cross_of_not_mem h, cross_cross]

/-- **F — every step's cell lies in the directions, its direction is one of them, and not in its cell.** -/
theorem carry_edge : ∀ (ds : List α), ds.Nodup → ∀ e ∈ carry ds,
    e.1 ⊆ ds.toFinset ∧ e.2 ∈ ds ∧ e.2 ∉ e.1
  | [], _, e, he => by simp [carry] at he
  | d :: ds, hnd, e, he => by
      have hd : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hds : ds.Nodup := (List.nodup_cons.mp hnd).2
      have sub := toFinset_sub_cons d ds
      rw [carry, List.mem_append, List.mem_append] at he
      rcases he with (he | he) | he
      · obtain ⟨h1, h2, h3⟩ := carry_edge ds hds e he
        exact ⟨h1.trans sub, List.mem_cons_of_mem _ h2, h3⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
        obtain ⟨h1, h2, h3⟩ := carry_edge ds hds x hx
        have hxd : x.2 ≠ d := fun h => hd (h ▸ h2)
        refine ⟨?_, List.mem_cons_of_mem _ h2, ?_⟩
        · intro y hy
          rw [Finset.mem_insert] at hy
          rcases hy with rfl | hy
          · simp
          · exact sub (h1 hy)
        · rw [Finset.mem_insert]; rintro (h | h); exact hxd h; exact h3 h
      · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp he
        have hTs := (mem_cells ds T).mp hT
        exact ⟨hTs.trans sub, List.mem_cons_self, fun h => hd (by simpa using hTs h)⟩

theorem adj_mono {E E' : List (Finset α × α)} (h : ∀ x ∈ E, x ∈ E') {A B : Finset α}
    (ha : Adj E A B) : Adj E' A B := by
  obtain ⟨e, he, hr⟩ := ha
  exact ⟨e, h e he, hr⟩

theorem adj_symm {E : List (Finset α × α)} {A B : Finset α} (h : Adj E A B) : Adj E B A := by
  obtain ⟨e, he, hr⟩ := h
  exact ⟨e, he, hr.symm⟩

/-- A step adjacency copied across a direction no step crosses. -/
theorem adj_shift {E : List (Finset α × α)} {d : α} (hE : ∀ e ∈ E, e.2 ≠ d) {A B : Finset α}
    (h : Adj E A B) : Adj (shift d E) (insert d A) (insert d B) := by
  obtain ⟨e, he, hr⟩ := h
  refine ⟨(insert d e.1, e.2), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
  dsimp only
  rw [cross_insert (hE e he)]
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- **F — every pair of cells a single crossing apart is a step of the carry.** -/
theorem carry_has_every_edge : ∀ (ds : List α), ds.Nodup → ∀ T, T ⊆ ds.toFinset → ∀ u ∈ ds,
    Adj (carry ds) T (cross u T)
  | [], _, T, _, u, hu => by simp at hu
  | d :: ds, hnd, T, hT, u, hu => by
      have hd : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hds : ds.Nodup := (List.nodup_cons.mp hnd).2
      have hEd : ∀ e ∈ carry ds, e.2 ≠ d := fun e he h => hd (h ▸ (carry_edge ds hds e he).2.1)
      have sub_of : ∀ S : Finset α, S ⊆ (d :: ds).toFinset → d ∉ S → S ⊆ ds.toFinset := by
        intro S hS hdS x hx
        have := hS hx
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this ⊢
        rcases this with rfl | h; exact absurd hx hdS; exact h
      have hmem : ∀ x, x ∈ carry ds ∨ x ∈ shift d (carry ds) ∨
          x ∈ (cells ds).map (fun T => (T, d)) → x ∈ carry (d :: ds) := by
        intro x hx
        rw [carry, List.mem_append, List.mem_append]
        rcases hx with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      by_cases hud : u = d
      · subst hud
        by_cases hdT : u ∈ T
        · have hT0 : T.erase u ⊆ ds.toFinset :=
            sub_of _ (fun x hx => hT (Finset.mem_of_mem_erase hx)) (by simp)
          have hc : cross u (T.erase u) = T := by
            rw [cross_of_not_mem (by simp), Finset.insert_erase hdT]
          refine ⟨(T.erase u, u), hmem _ (Or.inr (Or.inr (List.mem_map.mpr
            ⟨T.erase u, (mem_cells ds _).mpr hT0, rfl⟩))), Or.inr ⟨?_, hc⟩⟩
          have := congrArg (cross u) hc
          rw [cross_cross] at this
          exact this
        · refine ⟨(T, u), hmem _ (Or.inr (Or.inr (List.mem_map.mpr
            ⟨T, (mem_cells ds _).mpr (sub_of T hT hdT), rfl⟩))), Or.inl ⟨rfl, rfl⟩⟩
      · have hu' : u ∈ ds := by
          rcases List.mem_cons.mp hu with h | h; exact absurd h hud; exact h
        by_cases hdT : d ∈ T
        · have hT0 : T.erase d ⊆ ds.toFinset :=
            sub_of _ (fun x hx => hT (Finset.mem_of_mem_erase hx)) (by simp)
          have h := adj_shift hEd (carry_has_every_edge ds hds _ hT0 u hu')
          rw [← cross_insert hud, Finset.insert_erase hdT] at h
          exact adj_mono (fun x hx => hmem x (Or.inr (Or.inl hx))) h
        · exact adj_mono (fun x hx => hmem x (Or.inl hx))
            (carry_has_every_edge ds hds T (sub_of T hT hdT) u hu')

/-- **F — the cells of distinct directions are distinct.** -/
theorem cells_nodup : ∀ ds : List α, ds.Nodup → (cells ds).Nodup
  | [], _ => by simp [cells]
  | d :: ds, hnd => by
      have hd : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hds : ds.Nodup := (List.nodup_cons.mp hnd).2
      have hnot : ∀ T ∈ cells ds, d ∉ T := fun T hT h => hd (by simpa using (mem_cells ds T).mp hT h)
      rw [cells, List.nodup_append]
      refine ⟨cells_nodup ds hds, ?_, ?_⟩
      · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (cells_nodup ds hds)
        rw [← Finset.erase_insert (hnot x hx), hxy, Finset.erase_insert (hnot y hy)]
      · intro a ha b hb hab
        obtain ⟨T, -, rfl⟩ := List.mem_map.mp hb
        exact hnot a ha (hab ▸ Finset.mem_insert_self _ _)

/-- **F — the carry of distinct directions takes no step twice.** -/
theorem carry_nodup : ∀ ds : List α, ds.Nodup → (carry ds).Nodup
  | [], _ => by simp [carry]
  | d :: ds, hnd => by
      have hd : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hds : ds.Nodup := (List.nodup_cons.mp hnd).2
      have hedge := carry_edge ds hds
      have hdE : ∀ e ∈ carry ds, d ∉ e.1 := fun e he h => hd (by simpa using (hedge e he).1 h)
      have hEd : ∀ e ∈ carry ds, e.2 ≠ d := fun e he h => hd (h ▸ (hedge e he).2.1)
      rw [carry, List.nodup_append, List.nodup_append]
      refine ⟨⟨carry_nodup ds hds, ?_, ?_⟩, ?_, ?_⟩
      · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (carry_nodup ds hds)
        simp only [Prod.mk.injEq] at hxy
        refine Prod.ext ?_ hxy.2
        rw [← Finset.erase_insert (hdE x hx), hxy.1, Finset.erase_insert (hdE y hy)]
      · intro a ha b hb hab
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
        exact hdE a ha (hab ▸ Finset.mem_insert_self _ _)
      · exact List.Nodup.map_on (fun x _ y _ hxy => (Prod.mk.injEq _ _ _ _ ▸ hxy).1)
          (cells_nodup ds hds)
      · intro a ha b hb hab
        obtain ⟨T, -, rfl⟩ := List.mem_map.mp hb
        rcases List.mem_append.mp ha with ha | ha
        · exact hEd a ha (by rw [hab])
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
          exact hEd y hy (by have := congrArg Prod.snd hab; simpa using this)

/-! ## §3 — the claim -/

/-- **F — a property of the cells kept by every step is kept by connection.** -/
theorem connected_invariant {E : List (Finset α × α)} (P : Finset α → Prop)
    (h : ∀ e ∈ E, (P e.1 ↔ P (cross e.2 e.1))) {A B : Finset α} (hc : Connected E A B) :
    P A ↔ P B := by
  induction hc with
  | rel x y hxy =>
      obtain ⟨e, he, hr⟩ := hxy
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h e he
      · exact (h e he).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every step of a list against the steps before it joins or completes a square. -/
def Good (ds : List α) (L : List (Finset α × α)) : Prop :=
  ∀ L1 e L2, L = L1 ++ e :: L2 → Joins L1 e ∨ Completes ds L1 e

/-- **F — EACH CARRY STEP JOINS OR COMPLETES A SQUARE.** -/
theorem each_carry_step_joins_or_completes_a_square : ∀ (ds : List α), ds.Nodup → Good ds (carry ds)
  | [], _ => by intro L1 e L2 h; simp [carry] at h
  | d :: ds, hnd => by
      have hd : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hds : ds.Nodup := (List.nodup_cons.mp hnd).2
      have IH := each_carry_step_joins_or_completes_a_square ds hds
      set L := carry ds with hLdef
      have hedge := carry_edge ds hds
      have hEd : ∀ e ∈ L, e.2 ≠ d := fun e he h => hd (h ▸ (hedge e he).2.1)
      have hdE : ∀ e ∈ L, d ∉ e.1 := fun e he h => hd (by simpa using (hedge e he).1 h)
      have mono : ∀ L1 e, Completes ds L1 e → Completes (d :: ds) L1 e := by
        rintro L1 e ⟨u, hu, rest⟩; exact ⟨u, List.mem_cons_of_mem _ hu, rest⟩
      intro X e Y hXY
      refine split_append (fun X e => Joins X e ∨ Completes (d :: ds) X e) (L ++ shift d L)
        ((cells ds).map fun T => (T, d)) ?_ ?_ X e Y hXY
      · -- the rest's steps and their copies
        refine split_append _ L (shift d L) ?_ ?_
        · intro L1 e L2 hL
          rcases IH L1 e L2 hL with h | h
          · exact Or.inl h
          · exact Or.inr (mono _ _ h)
        · intro R1 e R2 hR
          refine split_map (fun X e => Joins (L ++ X) e ∨ Completes (d :: ds) (L ++ X) e)
            (fun e : Finset α × α => (insert d e.1, e.2)) L ?_ R1 e R2 hR
          intro M1 x M2 hM
          have hx : x ∈ L := by rw [hM]; simp
          have hM1 : ∀ y ∈ M1, y ∈ L := fun y hy => by rw [hM]; simp [hy]
          have hxd := hEd x hx
          have hdx := hdE x hx
          rcases IH M1 x M2 hM with hj | ⟨u, hu, hux, h1, h2, h3⟩
          · left
            intro hc
            apply hj
            -- on the far side of `d`, connection is the copies' connection
            have key := connected_invariant
              (fun Z => d ∈ Z ∧ Connected M1 x.1 (Z.erase d)) ?_ hc
            · have hstart : d ∈ insert d x.1 ∧ Connected M1 x.1 ((insert d x.1).erase d) := by
                refine ⟨Finset.mem_insert_self _ _, ?_⟩
                rw [Finset.erase_insert hdx]; exact Relation.EqvGen.refl _
              obtain ⟨-, hfin⟩ := key.mp hstart
              dsimp only at hfin
              rwa [cross_insert hxd, Finset.erase_insert (fun h => by
                rw [mem_cross] at h; exact (h.mpr (fun e => hxd e.symm)) |> hdx)] at hfin
            · intro y hy
              rcases List.mem_append.mp hy with hy | hy
              · have h1 : d ∉ y.1 := hdE y hy
                have h2 : d ∉ cross y.2 y.1 := by
                  rw [mem_cross]; intro h; exact h1 (h.mpr (fun e => hEd y hy e.symm))
                exact ⟨fun h => absurd h.1 h1, fun h => absurd h.1 h2⟩
              · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
                have hzL := hM1 z hz
                have hzd := hEd z hzL
                have hdz := hdE z hzL
                have hdc : d ∉ cross z.2 z.1 := by
                  rw [mem_cross]; intro h; exact hdz (h.mpr (fun e => hzd e.symm))
                dsimp only
                rw [cross_insert hzd, Finset.erase_insert hdz, Finset.erase_insert hdc]
                have hadj : Connected M1 z.1 (cross z.2 z.1) :=
                  Relation.EqvGen.rel _ _ ⟨z, hz, Or.inl ⟨rfl, rfl⟩⟩
                constructor
                · rintro ⟨-, hcz⟩; exact ⟨Finset.mem_insert_self _ _, Relation.EqvGen.trans _ _ _ hcz hadj⟩
                · rintro ⟨-, hcz⟩
                  exact ⟨Finset.mem_insert_self _ _,
                    Relation.EqvGen.trans _ _ _ hcz (Relation.EqvGen.symm _ _ hadj)⟩
          · right
            have hud : u ≠ d := fun h => hd (h ▸ hu)
            have hM1d : ∀ y ∈ M1, y.2 ≠ d := fun y hy => hEd y (hM1 y hy)
            have into : ∀ y ∈ shift d M1, y ∈ L ++ shift d M1 := fun y hy => List.mem_append_right _ hy
            refine ⟨u, List.mem_cons_of_mem _ hu, hux, ?_, ?_, ?_⟩
            · have := adj_mono into (adj_shift hM1d h1)
              dsimp only
              rwa [← cross_insert hud] at this
            · have := adj_mono into (adj_shift hM1d h2)
              dsimp only
              rwa [← cross_insert hud, ← cross_insert hxd, ← cross_insert hud] at this
            · have := adj_mono into (adj_shift hM1d h3)
              dsimp only
              rwa [← cross_insert hxd, ← cross_insert hud, ← cross_insert hxd] at this
      · -- the steps across the newest direction
        intro R1 e R2 hR
        refine split_map (fun X e => Joins ((L ++ shift d L) ++ X) e ∨
            Completes (d :: ds) ((L ++ shift d L) ++ X) e) (fun T => (T, d)) (cells ds) ?_ R1 e R2 hR
        intro C1 T C2 hC
        have hTc : T ∈ cells ds := by rw [hC]; simp
        have hTs := (mem_cells ds T).mp hTc
        have hdT : d ∉ T := fun h => hd (by simpa using hTs h)
        cases C1 with
        | nil =>
            -- the first step across joins the two halves
            left
            obtain ⟨r, hr⟩ := cells_head ds
            have hT0 : T = ∅ := by
              rw [hr] at hC; simp only [List.nil_append, List.cons.injEq] at hC; exact hC.1.symm
            subst hT0
            intro hc
            have key := connected_invariant (fun Z => d ∈ Z) ?_ hc
            · dsimp only at key
              rw [cross_of_not_mem (by simp)] at key
              exact absurd (key.mpr (Finset.mem_insert_self _ _)) (by simp)
            · intro y hy
              simp only [List.map_nil, List.append_nil, List.mem_append] at hy
              rcases hy with hy | hy
              · have h1 := hdE y hy
                have hyd := hEd y hy
                show d ∈ y.1 ↔ d ∈ cross y.2 y.1
                rw [mem_cross]
                exact ⟨fun h => absurd h h1, fun h => absurd (h.mpr (fun e => hyd e.symm)) h1⟩
              · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
                have hzd := hEd z hz
                dsimp only
                rw [cross_insert hzd]
                simp
        | cons c C1' =>
            -- every later step across completes the square on an earlier neighbour
            right
            obtain ⟨u, hu, hmem⟩ := cells_neighbor ds hds (c :: C1') T C2 hC (List.cons_ne_nil _ _)
            have hud : u ≠ d := fun h => hd (h ▸ hu)
            have inL : ∀ y ∈ L, y ∈ (L ++ shift d L) ++ (c :: C1').map (fun T => (T, d)) :=
              fun y hy => by simp [hy]
            have inS : ∀ y ∈ shift d L, y ∈ (L ++ shift d L) ++ (c :: C1').map (fun T => (T, d)) :=
              fun y hy => by simp [hy]
            refine ⟨u, List.mem_cons_of_mem _ hu, hud, ?_, ?_, ?_⟩
            · exact adj_mono inL (carry_has_every_edge ds hds T hTs u hu)
            · exact ⟨(cross u T, d), List.mem_append_right _ (List.mem_map.mpr ⟨cross u T, hmem, rfl⟩),
                Or.inl ⟨rfl, rfl⟩⟩
            · have h := adj_shift hEd (carry_has_every_edge ds hds T hTs u hu)
              dsimp only
              rw [cross_of_not_mem hdT, cross_insert hud]
              exact adj_mono inS h

/-! ## §4 — capstone -/

/-- **F (capstone) — each carry step joins or completes a square.**

(i) The cells of distinct directions are their subsets, the first is empty, and every later cell has an
earlier one a single crossing away.
(ii) Every pair of cells a single crossing apart is a step of the carry.
(iii) Every step of the carry, against the steps before it, either joins two unconnected cells or
completes a square whose three other edges are earlier. -/
theorem each_carry_step_joins_or_completes_a_square_capstone :
    (∀ (ds : List α) (T : Finset α), T ∈ cells ds ↔ T ⊆ ds.toFinset) ∧
    (∀ ds : List α, ∃ r, cells ds = ∅ :: r) ∧
    (∀ ds : List α, ds.Nodup → ∀ C1 T C2, cells ds = C1 ++ T :: C2 → C1 ≠ [] →
      ∃ u ∈ ds, cross u T ∈ C1) ∧
    (∀ ds : List α, ds.Nodup → ∀ T, T ⊆ ds.toFinset → ∀ u ∈ ds, Adj (carry ds) T (cross u T)) ∧
    (∀ ds : List α, ds.Nodup → Good ds (carry ds)) :=
  ⟨mem_cells, cells_head, cells_neighbor, carry_has_every_edge,
   each_carry_step_joins_or_completes_a_square⟩

/-! ## Axiom footprint -/

#print axioms mem_cells
#print axioms cells_head
#print axioms cells_neighbor
#print axioms carry_edge
#print axioms carry_has_every_edge
#print axioms cells_nodup
#print axioms carry_nodup
#print axioms connected_invariant
#print axioms each_carry_step_joins_or_completes_a_square
#print axioms each_carry_step_joins_or_completes_a_square_capstone

end RET.Convergence.EachCarryStepJoinsOrCompletesASquare
