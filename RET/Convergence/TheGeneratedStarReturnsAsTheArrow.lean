/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGeneratedStarReturnsAsTheArrow — a star is generated from its turn by taking each crossing with its
  crossing back, either where the pair joins two points not yet joined or where both lie on one closure;
  a generated star has every step of every return keeping closures apart and returns as the arrow; and a
  star returning as the arrow is generated

## §1 — the turn's own pairs

Each point with its image under the turn (`turnPairs`). What they join is exactly what the turn's orbits
hold (`conn_turnPairs_iff`), so they join as many parts as the turn has orbits (`comps_turnPairs`).

## §2 — generation

`Generated ρ σ P act L`: from the turn with no letters (`start`), each step takes a non-letter `a` with its
crossing back `σ a` as letters, records the pair in `L`, and exchanges them in `P`, in one of two ways:

  * `forward` — `a` and `σ a` are not joined by the recorded pairs and the turn's pairs;
  * `back` — `a` and `σ a` lie on one orbit of `P`.

## §3 — what a generated state carries (`generated_inv`)

The permutation turns after crossing each letter's face; the letters are closed under the crossing back;
each letter is joined to its crossing back; and

  > `2 · cyc P + 2 · cyc ρ = 4 · (joined parts) + letters`.

The orbits of `P` lie within the joined parts (`orbit_joined`). A `forward` step lowers the orbits and the
joined parts by one (`merge_count`, `comps_cons`); a `back` step raises the orbits by one and keeps the
parts (`split_count`).

## §4 — a generated star returns as the arrow

With every point a letter the permutation is the turn after the crossing back, and, the turn and the
crossing back connecting the carrier, the joined parts are one: `2·cyc(ρσ) + 2·cyc ρ = |X| + 4`
(`generated_count`). So every step of every return keeps closures apart (`generated_keeps_apart`).

## §5 — a star whose count is that is generated

`exists_generation`: while a non-letter is not joined to its crossing back a `forward` step is available;
otherwise the joined parts are already one, the state's count is the final count's, and a pair on two
orbits would leave too few orbits (`final_bound`), so the pair lies on one orbit and a `back` step is
available.

## §6 — at an interior vertex

`StarGenerated hI`: the inverse turn and the crossing back are generated up to the passage. An interior
vertex returns as the arrow exactly when its star is generated (`returns_as_the_arrow_iff_generated`); a
generated star keeps closures apart in its return (`generated_star_keeps_apart`); and a mesh gluing is a
returning gluing exactly when every interior star is generated (`returning_iff_generated`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheGeneratedStarReturnsAsTheArrow

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc parts Conn comps conn_equivalence conn_mono comps_cons parts_of_total pow_succ_apply)
open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles
  (withPair withPair_off letters spec_step symm_step letters_step merge_count all_letters final_bound
   sameCycle_of_iterate sameCycle_iff_iterate cyc_inv')
open RET.Convergence.EachExchangeMovesTheClosuresByOne (split_count)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (parts_congr card_eq_mul_parts part_of_two)

/-! ## §1 — the turn's own pairs -/

section generic

variable {X : Type*} [Fintype X] [DecidableEq X] (ρ σ : Perm X)

/-- The **turn's pairs**: each point with its image under the turn. -/
noncomputable def turnPairs : List (X × X) := Finset.univ.toList.map fun x => (x, ρ x)

theorem mem_turnPairs (x : X) : (x, ρ x) ∈ turnPairs ρ := by
  simp [turnPairs]

theorem mem_turnPairs_iff (x y : X) : (x, y) ∈ turnPairs ρ ↔ y = ρ x := by
  simp only [turnPairs, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨z, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨x, rfl, rfl⟩

/-- **F — the turn's pairs join exactly what the turn's orbits hold.** -/
theorem conn_turnPairs_iff (x y : X) : Conn (turnPairs ρ) x y ↔ SameCycle ρ x y := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
        rw [mem_turnPairs_iff] at huv
        subst huv
        exact sameCycle_of_iterate (p := ρ) 1 rfl
    | refl u => exact SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    obtain ⟨i, -, rfl⟩ := (sameCycle_iff_iterate ρ x y).mp h
    clear h
    have E := conn_equivalence (turnPairs ρ)
    induction i with
    | zero => exact E.refl x
    | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact E.trans ih (Relation.EqvGen.rel _ _ (mem_turnPairs ρ _))

/-- **F — so they join as many parts as the turn has orbits.** -/
theorem comps_turnPairs : comps (turnPairs ρ) = cyc ρ := by
  unfold comps cyc
  exact parts_congr (conn_turnPairs_iff ρ)

/-! ## §2 — generation -/

/-- A star's **generation** from its turn: each step takes a non-letter with its crossing back as letters
and exchanges them, either where they are not yet joined (`forward`) or where both lie on one orbit
(`back`). -/
inductive Generated : Perm X → (X → Bool) → List (X × X) → Prop
  | start : Generated ρ (fun _ => false) []
  | forward {P : Perm X} {act : X → Bool} {L : List (X × X)} {a : X} :
      Generated P act L → act a = false → ¬ Conn (L ++ turnPairs ρ) a (σ a) →
      Generated (P * swap a (σ a)) (withPair act a (σ a)) ((a, σ a) :: L)
  | back {P : Perm X} {act : X → Bool} {L : List (X × X)} {a : X} :
      Generated P act L → act a = false → SameCycle P a (σ a) →
      Generated (P * swap a (σ a)) (withPair act a (σ a)) ((a, σ a) :: L)

/-! ## §3 — what a generated state carries -/

/-- What a generated state carries. -/
structure Inv (P : Perm X) (act : X → Bool) (L : List (X × X)) : Prop where
  spec : ∀ x, P x = ρ (if act x then σ x else x)
  symm : ∀ x, act (σ x) = act x
  joined : ∀ x, act x = true → Conn (L ++ turnPairs ρ) x (σ x)
  count : 2 * cyc P + 2 * cyc ρ = 4 * comps (L ++ turnPairs ρ) + letters act

variable {ρ σ}

/-- **F — a point is joined to its image.** -/
theorem conn_image {P : Perm X} {act : X → Bool} {L : List (X × X)} (I : Inv ρ σ P act L) (x : X) :
    Conn (L ++ turnPairs ρ) x (P x) := by
  have E := conn_equivalence (L ++ turnPairs ρ)
  rw [I.spec]
  split_ifs with h
  · exact E.trans (I.joined x h)
      (Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs ρ _)))
  · exact Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs ρ _))

/-- **F — THE ORBITS LIE WITHIN THE JOINED PARTS.** -/
theorem orbit_joined {P : Perm X} {act : X → Bool} {L : List (X × X)} (I : Inv ρ σ P act L) {x y : X}
    (h : SameCycle P x y) : Conn (L ++ turnPairs ρ) x y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  have E := conn_equivalence (L ++ turnPairs ρ)
  induction n with
  | zero => exact E.refl x
  | succ n ih => rw [pow_succ_apply]; exact E.trans ih (conn_image I _)

theorem cons_append_eq (a b : X) (L l : List (X × X)) : ((a, b) :: L) ++ l = (a, b) :: (L ++ l) := rfl

theorem letters_none : letters (fun _ : X => false) = 0 := by
  unfold letters; simp

theorem letters_all : letters (fun _ : X => true) = Fintype.card X := by
  unfold letters; simp

variable (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x)
include hσ2 hσ1

/-- The joined relation after recording a pair. -/
theorem joined_step {P : Perm X} {act : X → Bool} {L : List (X × X)} (I : Inv ρ σ P act L) {a : X} :
    ∀ x, withPair act a (σ a) x = true → Conn (((a, σ a) :: L) ++ turnPairs ρ) x (σ x) := by
  intro x hx
  have E := conn_equivalence (((a, σ a) :: L) ++ turnPairs ρ)
  have eab : Conn (((a, σ a) :: L) ++ turnPairs ρ) a (σ a) :=
    Relation.EqvGen.rel _ _ List.mem_cons_self
  by_cases hxa : x = a
  · subst hxa; exact eab
  · by_cases hxb : x = σ a
    · rw [hxb, hσ2]; exact E.symm eab
    · rw [withPair_off act hxa hxb] at hx
      exact conn_mono (fun s hs => List.mem_cons_of_mem _ hs) (I.joined x hx)

/-- **F — A GENERATED STATE CARRIES THE INVARIANT.** -/
theorem generated_inv {P : Perm X} {act : X → Bool} {L : List (X × X)}
    (hg : Generated ρ σ P act L) : Inv ρ σ P act L := by
  induction hg with
  | start =>
      refine ⟨fun x => by simp, fun x => rfl, fun x h => absurd h (by simp), ?_⟩
      rw [List.nil_append, comps_turnPairs, letters_none]
      omega
  | @forward P act L a _ ha hn ih =>
      have hab : a ≠ σ a := fun h => hσ1 a h.symm
      have hb : act (σ a) = false := by rw [ih.symm]; exact ha
      have hns : ¬ SameCycle P a (σ a) := fun h => hn (orbit_joined ih h)
      have hm := merge_count hab hns
      have hc := comps_cons a (σ a) (L ++ turnPairs ρ)
      rw [if_neg hn] at hc
      have hl := letters_step ha hb hab
      refine ⟨spec_step hσ2 ih.spec ha hb, symm_step hσ2 ih.symm a, joined_step hσ2 hσ1 ih, ?_⟩
      rw [cons_append_eq, hl]
      have := ih.count
      omega
  | @back P act L a _ ha hs ih =>
      have hab : a ≠ σ a := fun h => hσ1 a h.symm
      have hb : act (σ a) = false := by rw [ih.symm]; exact ha
      have hsc := split_count hab hs
      have hc := comps_cons a (σ a) (L ++ turnPairs ρ)
      rw [if_pos (orbit_joined ih hs)] at hc
      have hl := letters_step ha hb hab
      refine ⟨spec_step hσ2 ih.spec ha hb, symm_step hσ2 ih.symm a, joined_step hσ2 hσ1 ih, ?_⟩
      rw [cons_append_eq, hl, hsc]
      have := ih.count
      omega

/-! ## §4 — a generated star returns as the arrow -/

/-- With every non-letter joined to its crossing back, the turn and the crossing back connecting the
carrier, everything is joined. -/
theorem joined_total {P : Perm X} {act : X → Bool} {L : List (X × X)} (I : Inv ρ σ P act L)
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y)
    (hrest : ∀ a, act a = false → Conn (L ++ turnPairs ρ) a (σ a)) :
    ∀ x y, Conn (L ++ turnPairs ρ) x y := by
  intro x y
  have E := conn_equivalence (L ++ turnPairs ρ)
  induction hconn x y with
  | rel u v h =>
      rcases h with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs ρ u))
      · cases hu : act u
        · exact hrest u hu
        · exact I.joined u hu
  | refl u => exact E.refl u
  | symm _ _ _ ih => exact E.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact E.trans ih1 ih2

/-- **F — THE GENERATED COUNT.** A star generated up to every point being a letter is generated up to the
turn after the crossing back, and its orbits count `2·(passage) + 2·(turn) = carrier + 4`. -/
theorem generated_count [Nonempty X]
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y)
    {P : Perm X} {L : List (X × X)} (hg : Generated ρ σ P (fun _ => true) L) :
    P = ρ * σ ∧ 2 * cyc (ρ * σ) + 2 * cyc ρ = Fintype.card X + 4 := by
  have I := generated_inv hσ2 hσ1 hg
  have hP : P = ρ * σ := all_letters I.spec (by rw [letters_all])
  have hall := joined_total hσ2 hσ1 I hconn (fun a h => absurd h (by simp))
  have h1 : comps (L ++ turnPairs ρ) = 1 := by unfold comps; exact parts_of_total hall
  have := I.count
  rw [h1, letters_all, hP] at this
  exact ⟨hP, by omega⟩

/-- **F — A GENERATED STAR KEEPS CLOSURES APART AT EVERY STEP OF EVERY RETURN.** -/
theorem generated_keeps_apart [Nonempty X]
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y)
    {P : Perm X} {L : List (X × X)} (hg : Generated ρ σ P (fun _ => true) L) :
    RET.Convergence.TheReturnLegCarriesEveryClosure.ReturnKeepsApart ρ σ :=
  RET.Convergence.TheReturnLegCarriesEveryClosure.the_count_meets_the_clause hσ2 hσ1
    (generated_count hσ2 hσ1 hconn hg).2

/-! ## §5 — a star whose count is that is generated -/

/-- **F — THE GENERATION EXISTS.** On a nonempty finite carrier connected by the turn and an involutive
crossing back with no fixed point, whose orbits count `2·(passage) + 2·(turn) = carrier + 4`, the star is
generated up to the turn after the crossing back. -/
theorem exists_generation [Nonempty X]
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y)
    (hχ : 2 * cyc (ρ * σ) + 2 * cyc ρ = Fintype.card X + 4) :
    ∃ L : List (X × X), Generated ρ σ (ρ * σ) (fun _ => true) L := by
  have key : ∀ n (P : Perm X) (act : X → Bool) (L : List (X × X)), Generated ρ σ P act L →
      Fintype.card X = letters act + 2 * n →
      ∃ L' : List (X × X), Generated ρ σ (ρ * σ) (fun _ => true) L' := by
    intro n
    induction n with
    | zero =>
        intro P act L hg hc
        have I := generated_inv hσ2 hσ1 hg
        have hP := all_letters I.spec (by omega)
        have hall : act = fun _ => true := by
          funext x
          have hu : (Finset.univ.filter fun x => act x = true) = Finset.univ :=
            Finset.eq_univ_of_card _ (by unfold letters at hc; omega)
          have : x ∈ Finset.univ.filter fun x => act x = true := by rw [hu]; exact Finset.mem_univ x
          simpa using this
        subst hP hall
        exact ⟨L, hg⟩
    | succ n ih =>
        intro P act L hg hc
        have I := generated_inv hσ2 hσ1 hg
        obtain ⟨a₀, ha₀⟩ : ∃ a, act a = false := by
          by_contra hne
          push Not at hne
          have hu : (Finset.univ.filter fun x => act x = true) = Finset.univ := by
            ext x; simp [hne x]
          have : letters act = Fintype.card X := by unfold letters; rw [hu]; rfl
          omega
        by_cases hfw : ∃ a, act a = false ∧ ¬ Conn (L ++ turnPairs ρ) a (σ a)
        · obtain ⟨a, ha, hn⟩ := hfw
          have hab : a ≠ σ a := fun h => hσ1 a h.symm
          have hb : act (σ a) = false := by rw [I.symm]; exact ha
          exact ih _ _ _ (Generated.forward hg ha hn) (by rw [letters_step ha hb hab]; omega)
        · push Not at hfw
          have hall := joined_total hσ2 hσ1 I hconn hfw
          have h1 : comps (L ++ turnPairs ρ) = 1 := by unfold comps; exact parts_of_total hall
          have hcount := I.count
          rw [h1] at hcount
          have hab : a₀ ≠ σ a₀ := fun h => hσ1 a₀ h.symm
          have hb : act (σ a₀) = false := by rw [I.symm]; exact ha₀
          have hs : SameCycle P a₀ (σ a₀) := by
            by_contra hns
            have hm := merge_count hab hns
            have hl := letters_step ha₀ hb hab
            have hfin := final_bound hσ2 hσ1 n (P * swap a₀ (σ a₀)) (withPair act a₀ (σ a₀))
              (spec_step hσ2 I.spec ha₀ hb) (symm_step hσ2 I.symm a₀) (by omega)
            omega
          exact ih _ _ _ (Generated.back hg ha₀ hs) (by rw [letters_step ha₀ hb hab]; omega)
  have heven := card_eq_mul_parts
    (RET.Convergence.TheExchangesThatConnectMustReturn.sameCycle_equivalence σ) 2
    (part_of_two σ hσ2 hσ1)
  exact key (Fintype.card X / 2) ρ (fun _ => false) [] Generated.start
    (by rw [letters_none]; omega)

end generic

/-! ## §6 — at an interior vertex -/

section star

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (StarFlag Interior rho sigma passS sigma_sigma sigma_ne connected star_nonempty the_star_count
   inv_rho_sigma)
open RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow
  (ReturnsAsTheArrow returnsAsTheArrow_iff starTotal)

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-- An interior vertex's star is **generated**: the inverse turn and the crossing back are generated up to
the passage. -/
def StarGenerated (hI : Interior G v) : Prop :=
  ∃ L, Generated (rho (G := G) v)⁻¹ (sigma hI) ((rho (G := G) v)⁻¹ * sigma hI) (fun _ => true) L

/-- **F — AN INTERIOR VERTEX RETURNS AS THE ARROW EXACTLY WHEN ITS STAR IS GENERATED.** -/
theorem returns_as_the_arrow_iff_generated (hI : Interior G v) :
    ReturnsAsTheArrow (rho (G := G) v) (sigma hI) ↔ StarGenerated hI := by
  haveI := star_nonempty (G := G) (v := v)
  obtain ⟨h3, -, -⟩ := the_star_count hI
  have hc : ∀ x y, Relation.EqvGen (fun u w => w = (rho (G := G) v)⁻¹ u ∨ w = sigma hI u) x y :=
    connected hI
  rw [returnsAsTheArrow_iff]
  unfold starTotal
  constructor
  · intro h8
    apply exists_generation (sigma_sigma hI) (sigma_ne hI) hc
    rw [cyc_inv']
    have h3' : (Fintype.card (StarFlag G v) : ℤ) = 3 * cyc (rho (G := G) v) := by exact_mod_cast h3
    have : (2 * cyc ((rho (G := G) v)⁻¹ * sigma hI) + 2 * cyc (rho (G := G) v) : ℤ) =
        Fintype.card (StarFlag G v) + 4 := by linarith
    exact_mod_cast this
  · rintro ⟨L, hg⟩
    have h := (generated_count (sigma_sigma hI) (sigma_ne hI) hc hg).2
    rw [cyc_inv'] at h
    have h3' : (Fintype.card (StarFlag G v) : ℤ) = 3 * cyc (rho (G := G) v) := by exact_mod_cast h3
    have h' : (2 * cyc ((rho (G := G) v)⁻¹ * sigma hI) + 2 * cyc (rho (G := G) v) : ℤ) =
        Fintype.card (StarFlag G v) + 4 := by exact_mod_cast h
    linarith

/-- **F — A GENERATED STAR'S RETURN KEEPS CLOSURES APART.** -/
theorem generated_star_keeps_apart (hI : Interior G v) (hg : StarGenerated hI) :
    RET.Convergence.TheReturnLegCarriesEveryClosure.TheReturnKeepsApart hI := by
  haveI := star_nonempty (G := G) (v := v)
  obtain ⟨L, hL⟩ := hg
  exact generated_keeps_apart (sigma_sigma hI) (sigma_ne hI) (connected hI) hL

/-- **F — A MESH GLUING RETURNS AS THE ARROW AT EVERY INTERIOR VERTEX EXACTLY WHEN EVERY INTERIOR STAR IS
GENERATED.** -/
theorem returning_iff_generated (G : MeshGluing M) :
    (∀ (w : M × Sub) (hI : Interior G w), ReturnsAsTheArrow (rho (G := G) w) (sigma hI)) ↔
    (∀ (w : M × Sub) (hI : Interior G w), StarGenerated hI) :=
  ⟨fun h w hI => (returns_as_the_arrow_iff_generated hI).mp (h w hI),
   fun h w hI => (returns_as_the_arrow_iff_generated hI).mpr (h w hI)⟩

end star

/-! ## §7 — capstone -/

/-- **F (capstone) — the generated star returns as the arrow.**

(i) The turn's pairs join exactly what the turn's orbits hold.
(ii) A star generated from its turn — each crossing taken with its crossing back where they are not yet
joined or where both lie on one orbit — carries `2·cyc P + 2·cyc ρ = 4·(joined parts) + letters`.
(iii) Generated up to every point being a letter, it is the turn after the crossing back with
`2·(passage) + 2·(turn) = carrier + 4`, and every step of every return keeps closures apart.
(iv) Conversely every star with that count is generated.
(v) An interior vertex returns as the arrow exactly when its star is generated. -/
theorem the_generated_star_returns_as_the_arrow :
    (∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : Perm X) (x y : X),
      Conn (turnPairs ρ) x y ↔ SameCycle ρ x y) ∧
    (∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (ρ σ : Perm X),
      (∀ x, σ (σ x) = x) → (∀ x, σ x ≠ x) →
      (∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y) →
      ((∃ L, Generated ρ σ (ρ * σ) (fun _ => true) L) ↔
        2 * cyc (ρ * σ) + 2 * cyc ρ = Fintype.card X + 4)) ∧
    (∀ {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (ρ σ : Perm X)
      (hσ2 : ∀ x, σ (σ x) = x) (hσ1 : ∀ x, σ x ≠ x),
      (∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y) →
      ∀ L, Generated ρ σ (ρ * σ) (fun _ => true) L →
      RET.Convergence.TheReturnLegCarriesEveryClosure.ReturnKeepsApart ρ σ) ∧
    (∀ {M : Type} [Fintype M] [DecidableEq M]
      (G : RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary.MeshGluing M)
      (w : M × RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.Sub)
      (hI : RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.Interior G w),
      RET.Convergence.TheVertexsReturnIsOnePassageOfTheArrow.ReturnsAsTheArrow
        (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.rho (G := G) w)
        (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.sigma hI) ↔
      StarGenerated hI) :=
  ⟨fun ρ x y => conn_turnPairs_iff ρ x y,
   fun ρ σ hσ2 hσ1 hconn =>
     ⟨fun ⟨L, hL⟩ => (generated_count hσ2 hσ1 hconn hL).2,
      fun hχ => exists_generation hσ2 hσ1 hconn hχ⟩,
   fun ρ σ hσ2 hσ1 hconn L hL => generated_keeps_apart hσ2 hσ1 hconn hL,
   fun G w hI => returns_as_the_arrow_iff_generated hI⟩

/-! ## Axiom footprint -/

#print axioms conn_turnPairs_iff
#print axioms comps_turnPairs
#print axioms orbit_joined
#print axioms generated_inv
#print axioms generated_count
#print axioms generated_keeps_apart
#print axioms exists_generation
#print axioms returns_as_the_arrow_iff_generated
#print axioms generated_star_keeps_apart
#print axioms returning_iff_generated
#print axioms the_generated_star_returns_as_the_arrow

end RET.Convergence.TheGeneratedStarReturnsAsTheArrow
