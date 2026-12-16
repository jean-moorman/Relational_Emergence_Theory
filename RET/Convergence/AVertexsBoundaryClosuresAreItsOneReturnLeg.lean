/-
Copyright (c) 2026 RET program. GPL-3.0.

# AVertexsBoundaryClosuresAreItsOneReturnLeg — a passage orbit's in-end is within; its out-end is within
  when every crossing on it is answered across, and at Nothing when one is not; so every boundary closure
  is the one cell with in-end within and out-end at Nothing, the return leg; composing closures by their
  ends composes the boundary closures into one, their readings into the sink agreeing; the composed
  closures number the interior closures and at most one more; and a built vertex's composed content counts
  two exactly when it has at most one boundary closure

## §1 — the ends of a closure

For a turn back `ρ` and a crossing back `σ` fixing some points, the passage is `ρ * σ`. A point lies on a
**boundary closure** when its passage orbit holds a point the crossing back fixes (`OnBoundary`); this is
the same for every point of an orbit (`onBoundary_congr`). A closure's **ends** (`cellOf`): its in-end is
within, and its out-end is within for an interior closure and at Nothing for a boundary closure. Every
boundary closure is the cell `sinkCell` (`boundary_cell`, by `one_cell_per_pair_of_ends`), which is the
return leg's cell (`sinkCell_is_the_return_leg`); every interior closure is the within closure
(`interior_cell`). So the ends map is constant on boundary closures (`cellOf_const_on_boundary`).

## §2 — composing by ends

Two points are **composed** when they lie on one passage orbit, or when both lie on boundary closures and
their readings into the sink agree (`Composed`). Those readings always agree (`readings_agree`, by
`readings_into_the_sink`), and composing is an equivalence (`composed_equivalence`).

## §3 — the composed count

With `Eint` the interior closures and `k` the boundary closures: the closures are `Eint + k`
(`cyc_split`), and the composed closures are `Eint + min k 1` (`composed_count`).

## §4 — the boundary law

At every vertex of a built mesh, with the passage the turn back after the crossing back:
`2·(corners) − (glued flags) + 2·(composed closures) = 4` exactly when the vertex has at most one
boundary closure (`boundary_law`).

## §5 — the two-closure example

The two-closure example of `EveryVertexOfABuiltMeshCountsTwo` has two boundary closures and no interior
closure, and one composed closure (`two_closure_example_composed`): its composed content counts one.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.EveryVertexOfABuiltMeshCountsTwo
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.AVertexsBoundaryClosuresAreItsOneReturnLeg

open Equiv Equiv.Perm
open RET.Philosophy.PriorityFromInitiality (Sink terminalMap)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds
  (Cell sinkCell bridgeCell legCell one_cell_per_pair_of_ends readings_into_the_sink)
open RET.Convergence.TheExchangesThatConnectMustReturn (cyc parts part mem_part part_eq_iff
  sameCycle_equivalence)
open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles (letters cyc_inv')

/-! ## §1 — the ends of a closure -/

section generic

variable {X : Type} [Fintype X] [DecidableEq X] (ρ σ : Perm X)

/-- A point lies on a **boundary closure**: its passage orbit holds a point the crossing back fixes. -/
def OnBoundary (x : X) : Prop := ∃ y, SameCycle (ρ * σ) x y ∧ σ y = y

instance (x : X) : Decidable (OnBoundary ρ σ x) := by unfold OnBoundary; infer_instance

variable {ρ σ}

/-- **F — lying on a boundary closure is the same along a passage orbit.** -/
theorem onBoundary_congr {x y : X} (h : SameCycle (ρ * σ) x y) :
    OnBoundary ρ σ x ↔ OnBoundary ρ σ y :=
  ⟨fun ⟨z, hz, hf⟩ => ⟨z, h.symm.trans hz, hf⟩, fun ⟨z, hz, hf⟩ => ⟨z, h.trans hz, hf⟩⟩

variable (ρ σ)

/-- A closure's **ends**: in-end within; out-end within for an interior closure, at Nothing for a
boundary closure. -/
def cellOf (x : X) : Cell := (true, decide ¬ OnBoundary ρ σ x)

variable {ρ σ}

/-- **F — EVERY BOUNDARY CLOSURE IS THE CELL WITH IN-END WITHIN AND OUT-END AT NOTHING.** -/
theorem boundary_cell {x : X} (h : OnBoundary ρ σ x) : cellOf ρ σ x = sinkCell :=
  (one_cell_per_pair_of_ends true false).unique ⟨rfl, by simp [cellOf, h]⟩ ⟨rfl, rfl⟩

/-- **F — and that cell is the return leg's.** -/
theorem sinkCell_is_the_return_leg : sinkCell = legCell Leg.back := rfl

/-- **F — every interior closure is the within closure.** -/
theorem interior_cell {x : X} (h : ¬ OnBoundary ρ σ x) : cellOf ρ σ x = bridgeCell :=
  (one_cell_per_pair_of_ends true true).unique ⟨rfl, by simp [cellOf, h]⟩ ⟨rfl, rfl⟩

/-- **F — THE ENDS MAP IS CONSTANT ON BOUNDARY CLOSURES.** -/
theorem cellOf_const_on_boundary {x y : X} (hx : OnBoundary ρ σ x) (hy : OnBoundary ρ σ y) :
    cellOf ρ σ x = cellOf ρ σ y := by
  rw [boundary_cell hx, boundary_cell hy]

/-! ## §2 — composing by ends -/

/-- A point's **reading into the sink**: its return. -/
def ret (x : X) : Sink.{0} := terminalMap X x

/-- **F — any two readings into the sink agree.** -/
theorem readings_agree (x y : X) : ret x = ret y := by
  have h := (readings_into_the_sink Unit).2 (fun _ => ret x) (fun _ => ret y)
  exact congrFun h ()

variable (ρ σ)

/-- Two points are **composed** when they lie on one passage orbit, or when both lie on boundary closures
and their readings into the sink agree. -/
def Composed (x y : X) : Prop :=
  SameCycle (ρ * σ) x y ∨ (OnBoundary ρ σ x ∧ OnBoundary ρ σ y ∧ ret x = ret y)

instance : DecidableRel (Composed ρ σ) := by unfold Composed; infer_instance

variable {ρ σ}

theorem composed_iff (x y : X) :
    Composed ρ σ x y ↔ SameCycle (ρ * σ) x y ∨ (OnBoundary ρ σ x ∧ OnBoundary ρ σ y) := by
  unfold Composed
  simp only [readings_agree x y, and_true]

/-- **F — composing is an equivalence.** -/
theorem composed_equivalence : Equivalence (Composed ρ σ) := by
  refine ⟨fun x => Or.inl (SameCycle.refl _ _), fun {x y} h => ?_, fun {x y z} h1 h2 => ?_⟩
  · rw [composed_iff] at h ⊢
    rcases h with h | ⟨hx, hy⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hy, hx⟩
  · rw [composed_iff] at h1 h2 ⊢
    rcases h1 with h1 | ⟨hx, hy⟩ <;> rcases h2 with h2 | ⟨hy', hz⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inr ⟨(onBoundary_congr h1).mpr hy', hz⟩
    · exact Or.inr ⟨hx, (onBoundary_congr h2).mp hy⟩
    · exact Or.inr ⟨hx, hz⟩

/-! ## §3 — the composed count -/

variable (ρ σ)

/-- The boundary points. -/
def bdSet : Finset X := Finset.univ.filter (OnBoundary ρ σ)

/-- The boundary closures, counted. -/
def kOf : ℕ := ((bdSet ρ σ).image (part (SameCycle (ρ * σ)))).card

/-- The interior closures, counted. -/
def eInt : ℕ := ((Finset.univ.filter fun x => ¬ OnBoundary ρ σ x).image (part (SameCycle (ρ * σ)))).card

variable {ρ σ}

theorem mem_part_onBoundary {x y : X} (hy : y ∈ part (SameCycle (ρ * σ)) x) :
    OnBoundary ρ σ x ↔ OnBoundary ρ σ y :=
  onBoundary_congr (mem_part.mp hy)

/-- **F — the closures are the interior ones and the boundary ones.** -/
theorem cyc_split : cyc (ρ * σ) = eInt ρ σ + kOf ρ σ := by
  unfold cyc parts eInt kOf bdSet
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Finset.image_union, Finset.union_comm, Finset.filter_union_filter_not_eq]
  · rw [Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hP'
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have : SameCycle (ρ * σ) y x :=
      (part_eq_iff (sameCycle_equivalence _) y x).mp hxy
    exact hx' ((onBoundary_congr this).mp hy')

/-- A composed part. -/
theorem part_composed (x : X) :
    part (Composed ρ σ) x =
      if OnBoundary ρ σ x then bdSet ρ σ else part (SameCycle (ρ * σ)) x := by
  ext y
  rw [mem_part, composed_iff]
  split_ifs with hx
  · simp only [bdSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact (onBoundary_congr h).mp hx
      · exact h
    · intro h; exact Or.inr ⟨hx, h⟩
  · rw [mem_part]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h hx
    · exact Or.inl

theorem kOf_pos_iff : 0 < kOf ρ σ ↔ (bdSet ρ σ).Nonempty := by
  unfold kOf
  rw [Finset.card_pos, Finset.image_nonempty]

/-- **F — THE COMPOSED CLOSURES ARE THE INTERIOR ONES AND AT MOST ONE MORE.** -/
theorem composed_count : parts (Composed ρ σ) = eInt ρ σ + min (kOf ρ σ) 1 := by
  unfold parts
  have himg : (Finset.univ : Finset X).image (part (Composed ρ σ)) =
      (Finset.univ.filter fun x => ¬ OnBoundary ρ σ x).image (part (SameCycle (ρ * σ))) ∪
        (if (bdSet ρ σ).Nonempty then {bdSet ρ σ} else ∅) := by
    ext P
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      rw [part_composed]
      split_ifs with hx hne
      · right; exact Finset.mem_singleton_self _
      · exact absurd ⟨x, by simp [bdSet, hx]⟩ hne
      all_goals (left; exact ⟨x, hx, rfl⟩)
    · rintro (⟨x, hx, rfl⟩ | h)
      · exact ⟨x, by rw [part_composed, if_neg hx]⟩
      · split_ifs at h with hne
        · obtain ⟨x, hx⟩ := hne
          rw [Finset.mem_singleton] at h
          subst h
          refine ⟨x, ?_⟩
          rw [part_composed, if_pos (by simpa [bdSet] using hx)]
        · simp at h
  rw [himg, Finset.card_union_of_disjoint]
  · split_ifs with hne
    · rw [Finset.card_singleton, min_eq_right ((kOf_pos_iff).mpr hne)]; rfl
    · have : kOf ρ σ = 0 := by
        by_contra h; exact hne ((kOf_pos_iff).mp (Nat.pos_of_ne_zero h))
      rw [Finset.card_empty, this]; rfl
  · rw [Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
    split_ifs at hP' with hne
    · rw [Finset.mem_singleton] at hP'
      have hxx : x ∈ part (SameCycle (ρ * σ)) x := mem_part.mpr (SameCycle.refl _ _)
      rw [hP'] at hxx
      exact (Finset.mem_filter.mp hx).2 (by simpa [bdSet] using hxx)
    · simp at hP'

end generic

/-! ## §4 — the boundary law -/

section mesh

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo (StarFlag rho)
open RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow (Built lettersOf)
open RET.Convergence.EveryVertexOfABuiltMeshCountsTwo (crossBackV every_vertex_counts_two)

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M}

/-- **F — THE BOUNDARY LAW.** At every vertex of a built mesh, the composed content counts two —
`2·(corners) − (glued flags) + 2·(composed closures) = 4` — exactly when the vertex has at most one
boundary closure. -/
theorem boundary_law (hB : Built G) (v : M × Sub) :
    ((2 * cyc (rho (G := G) v) : ℤ) - letters (fun x : StarFlag G v => lettersOf G x.1) +
        2 * parts (Composed (rho (G := G) v)⁻¹ (crossBackV v)) = 4) ↔
      kOf (rho (G := G) v)⁻¹ (crossBackV v) ≤ 1 := by
  have h := every_vertex_counts_two hB v
  have hs := cyc_split (ρ := (rho (G := G) v)⁻¹) (σ := crossBackV v)
  have hc := composed_count (ρ := (rho (G := G) v)⁻¹) (σ := crossBackV v)
  rw [hc]
  constructor
  · intro he
    by_contra hk
    push Not at hk
    rw [min_eq_right (by omega)] at he
    omega
  · intro hk
    rcases Nat.lt_or_ge (kOf (rho (G := G) v)⁻¹ (crossBackV v)) 1 with h0 | h1
    · rw [min_eq_left (by omega)]; omega
    · rw [min_eq_right (by omega)]; omega

end mesh

/-! ## §5 — the two-closure example -/

open RET.Convergence.EveryVertexOfABuiltMeshCountsTwo (ρ₂ σ₂ act₂ two_closure_example_counts_two)

/-- **F — THE TWO-CLOSURE EXAMPLE HAS TWO BOUNDARY CLOSURES, NO INTERIOR ONE, AND ONE COMPOSED CLOSURE**:
its composed content counts `2·2 − 4 + 2·1 = 2`, not `4`. -/
theorem two_closure_example_composed :
    kOf ρ₂ σ₂ = 2 ∧ eInt ρ₂ σ₂ = 0 ∧ parts (Composed ρ₂ σ₂) = 1 ∧
    2 * cyc ρ₂ - letters act₂ + 2 * parts (Composed ρ₂ σ₂) = 2 := by
  have hk : kOf ρ₂ σ₂ = 2 := by decide
  have he : eInt ρ₂ σ₂ = 0 := by decide
  have hp : parts (Composed ρ₂ σ₂) = 1 := by rw [composed_count, hk, he]; rfl
  have hρ : cyc ρ₂ = 2 := by decide
  have hl : letters act₂ = 4 := by decide
  exact ⟨hk, he, hp, by rw [hρ, hl, hp]⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — a vertex's boundary closures are its one return leg.**

(i) Every boundary closure is the cell with in-end within and out-end at Nothing, the return leg's cell;
every interior closure is the within closure; the ends map is constant on boundary closures.
(ii) Composing closures by their ends — on one orbit, or both on boundary closures with their readings
into the sink agreeing, which they always do — is an equivalence whose parts are the interior closures
and at most one more.
(iii) At every vertex of a built mesh the composed content counts two exactly when the vertex has at
most one boundary closure.
(iv) The two-closure example has two boundary closures and one composed closure. -/
theorem a_vertexs_boundary_closures_are_its_one_return_leg :
    (∀ {X : Type} [Fintype X] [DecidableEq X] (ρ σ : Perm X) (x : X),
      OnBoundary ρ σ x → cellOf ρ σ x = sinkCell ∧ sinkCell = legCell Leg.back) ∧
    (∀ {X : Type} [Fintype X] [DecidableEq X] (ρ σ : Perm X),
      parts (Composed ρ σ) = eInt ρ σ + min (kOf ρ σ) 1 ∧ cyc (ρ * σ) = eInt ρ σ + kOf ρ σ) ∧
    (∀ {M : Type} [Fintype M] [DecidableEq M]
      (G : RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary.MeshGluing M),
      RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow.Built G →
      ∀ v : M × RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.Sub,
      ((2 * cyc (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.rho
            (G := G) v) : ℤ) -
          letters (fun x : RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.StarFlag
            G v => RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow.lettersOf G x.1) +
          2 * parts (Composed
            (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.rho (G := G) v)⁻¹
            (RET.Convergence.EveryVertexOfABuiltMeshCountsTwo.crossBackV v)) = 4) ↔
        kOf (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.rho (G := G) v)⁻¹
          (RET.Convergence.EveryVertexOfABuiltMeshCountsTwo.crossBackV v) ≤ 1) ∧
    (kOf ρ₂ σ₂ = 2 ∧ parts (Composed ρ₂ σ₂) = 1) :=
  ⟨fun ρ σ x h => ⟨boundary_cell h, sinkCell_is_the_return_leg⟩,
   fun ρ σ => ⟨composed_count, cyc_split⟩,
   fun G hB v => boundary_law hB v,
   ⟨two_closure_example_composed.1, two_closure_example_composed.2.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms boundary_cell
#print axioms interior_cell
#print axioms cellOf_const_on_boundary
#print axioms readings_agree
#print axioms composed_equivalence
#print axioms cyc_split
#print axioms composed_count
#print axioms boundary_law
#print axioms two_closure_example_composed
#print axioms a_vertexs_boundary_closures_are_its_one_return_leg

end RET.Convergence.AVertexsBoundaryClosuresAreItsOneReturnLeg
