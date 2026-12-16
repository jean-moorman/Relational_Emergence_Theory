/-
Copyright (c) 2026 RET program. GPL-3.0.

# CoherentGenerationKeepsOneReturnLegPerVertex — a generation is coherent when every return step deposits
  a completed closure, a piece holding no non-letter; then at every stage any
  two boundary points of one joined part lie on one closure; so in a coherently built mesh every vertex
  has at most one boundary closure, its composed content counts two, and the two-closure star is not
  coherently generated

## §1 — the boundary of a state, and coherent generation

At a state `P` with letters `act`, a point is on the **boundary** when its orbit holds a non-letter
(`Boundary`). A generation is **coherent** (`Coherent`) when its `forward` steps are a generation's and
each `back` step leaves one of the two new orbits — through the pair's first point or through its
crossing back — off the boundary: the return deposits a completed closure. A coherent generation is a
generation (`Coherent.toGenerated`).

A non-letter's crossing goes into the outside by the return leg, so an orbit is on the boundary exactly
when it reaches the outside (`EveryReturnStepDepositsAClosure.boundary_iff_reaches_outside`), and the
return step's condition is exactly that one of the two orbits it leaves holds no point crossing into the
outside (`EveryReturnStepDepositsAClosure.back_condition_iff_deposits`). Both are proved downstream and
cited by name, since that module imports this one.

## §2 — one boundary orbit per joined part

  > **`one_boundary_orbit_per_part`** — at every stage of a coherent generation, two boundary points that
  > are joined lie on one orbit.

A `forward` step merges two orbits holding the pair, both on the boundary, and joins what each part held
(`merge_keeps`, `merge_reaches`); off those two orbits nothing moves. A coherent `back` step splits one
orbit into two lying within it (`split_a_within`, `split_b_within`, `split_cover`), one of them off the
boundary, so joined boundary points that shared the old orbit share the boundary piece.

## §3 — at every vertex of a coherently built mesh

`CoherentlyBuilt G`: the mesh's letters are coherently generated. Then at every vertex the boundary
closures number at most one (`at_most_one_boundary_closure`), the vertex counts two
(`every_vertex_counts_two`), and its composed content counts two (`composed_counts_two`).

## §4 — the two-closure star is not coherently generated

No coherent generation reaches the two-closure star (`two_closure_star_not_coherent`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.AVertexsBoundaryClosuresAreItsOneReturnLeg
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.CoherentGenerationKeepsOneReturnLegPerVertex

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn
  (cyc parts part Conn conn_equivalence conn_mono conn_cons_iff pow_succ_apply)
open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles
  (withPair withPair_off letters spec_step symm_step q sameCycle_iff_iterate sameCycle_of_iterate
   split_a_within split_b_within split_cover sameCycle_off merge_keeps merge_reaches
   iterate_mul_swap_off cyc_inv')
open RET.Convergence.TheGeneratedStarReturnsAsTheArrow
  (turnPairs mem_turnPairs Generated cons_append_eq)
open RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow (generated_spec)

/-! ## §1 — the boundary of a state, and coherent generation -/

section generic

variable {X : Type} [Fintype X] [DecidableEq X] (ρ σ : Perm X)

/-- A point is on the **boundary** of a state when its orbit holds a non-letter. -/
def Boundary (P : Perm X) (act : X → Bool) (x : X) : Prop := ∃ y, SameCycle P x y ∧ act y = false

/-- A **coherent** generation: a generation whose every return step leaves one of the two new orbits off
the boundary — the return deposits a completed closure. -/
inductive Coherent : Perm X → (X → Bool) → List (X × X) → Prop
  | start : Coherent ρ (fun _ => false) []
  | forward {P : Perm X} {act : X → Bool} {L : List (X × X)} {a : X} :
      Coherent P act L → act a = false → ¬ Conn (L ++ turnPairs ρ) a (σ a) →
      Coherent (P * swap a (σ a)) (withPair act a (σ a)) ((a, σ a) :: L)
  | back {P : Perm X} {act : X → Bool} {L : List (X × X)} {a : X} :
      Coherent P act L → act a = false → SameCycle P a (σ a) →
      (¬ Boundary (P * swap a (σ a)) (withPair act a (σ a)) a ∨
        ¬ Boundary (P * swap a (σ a)) (withPair act a (σ a)) (σ a)) →
      Coherent (P * swap a (σ a)) (withPair act a (σ a)) ((a, σ a) :: L)

variable {ρ σ}

/-- **F — a coherent generation is a generation.** -/
theorem Coherent.toGenerated {P : Perm X} {act : X → Bool} {L : List (X × X)}
    (h : Coherent ρ σ P act L) : Generated ρ σ P act L := by
  induction h with
  | start => exact Generated.start
  | forward _ ha hn ih => exact Generated.forward ih ha hn
  | back _ ha hs _ ih => exact Generated.back ih ha hs

theorem boundary_congr {P : Perm X} {act : X → Bool} {x y : X} (h : SameCycle P x y) :
    Boundary P act x ↔ Boundary P act y :=
  ⟨fun ⟨z, hz, hf⟩ => ⟨z, h.symm.trans hz, hf⟩, fun ⟨z, hz, hf⟩ => ⟨z, h.trans hz, hf⟩⟩

variable (hσ2 : ∀ x, σ (σ x) = x)
include hσ2

/-- **F — each letter is joined to its crossing back.** -/
theorem coherent_joined {P : Perm X} {act : X → Bool} {L : List (X × X)} (h : Coherent ρ σ P act L) :
    ∀ x, act x = true → Conn (L ++ turnPairs ρ) x (σ x) := by
  induction h with
  | start => intro x hx; simp at hx
  | @forward P act L a _ _ _ ih =>
      intro x hx
      have E := conn_equivalence (((a, σ a) :: L) ++ turnPairs ρ)
      have eab : Conn (((a, σ a) :: L) ++ turnPairs ρ) a (σ a) :=
        Relation.EqvGen.rel _ _ List.mem_cons_self
      by_cases hxa : x = a
      · subst hxa; exact eab
      · by_cases hxb : x = σ a
        · rw [hxb, hσ2]; exact E.symm eab
        · rw [withPair_off act hxa hxb] at hx
          exact conn_mono (fun s hs => List.mem_cons_of_mem _ hs) (ih x hx)
  | @back P act L a _ _ _ _ ih =>
      intro x hx
      have E := conn_equivalence (((a, σ a) :: L) ++ turnPairs ρ)
      have eab : Conn (((a, σ a) :: L) ++ turnPairs ρ) a (σ a) :=
        Relation.EqvGen.rel _ _ List.mem_cons_self
      by_cases hxa : x = a
      · subst hxa; exact eab
      · by_cases hxb : x = σ a
        · rw [hxb, hσ2]; exact E.symm eab
        · rw [withPair_off act hxa hxb] at hx
          exact conn_mono (fun s hs => List.mem_cons_of_mem _ hs) (ih x hx)

/-- **F — a coherent state's orbits lie within its joined parts.** -/
theorem coherent_orbit_joined {P : Perm X} {act : X → Bool} {L : List (X × X)}
    (h : Coherent ρ σ P act L) {x y : X} (hxy : SameCycle P x y) : Conn (L ++ turnPairs ρ) x y := by
  have hspec := (generated_spec hσ2 h.toGenerated).1
  have hj := coherent_joined hσ2 h
  have E := conn_equivalence (L ++ turnPairs ρ)
  have step : ∀ z, Conn (L ++ turnPairs ρ) z (P z) := by
    intro z
    rw [hspec]
    split_ifs with hz
    · exact E.trans (hj z hz) (Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs ρ _)))
    · exact Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs ρ _))
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => exact E.refl x
  | succ n ih => rw [pow_succ_apply]; exact E.trans ih (step _)

omit hσ2 in
/-- Off the two exchanged points' orbits, an exchange keeps every orbit. -/
theorem off_both {P : Perm X} {a b x y : X} (ha : ¬ SameCycle P x a) (hb : ¬ SameCycle P x b) :
    SameCycle (P * swap a b) x y ↔ SameCycle P x y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow, iterate_mul_swap_off P ha hb] at hn
    exact sameCycle_of_iterate n hn
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hn
    exact sameCycle_of_iterate n (by rw [iterate_mul_swap_off P ha hb]; exact hn)

/-! ## §2 — one boundary orbit per joined part -/

/-- **F — AT EVERY STAGE OF A COHERENT GENERATION, TWO JOINED BOUNDARY POINTS LIE ON ONE ORBIT.** -/
theorem one_boundary_orbit_per_part {P : Perm X} {act : X → Bool}
    {L : List (X × X)} (h : Coherent ρ σ P act L) (hmove : ∀ x, act x = true → σ x ≠ x) :
    ∀ x y, Boundary P act x → Boundary P act y → Conn (L ++ turnPairs ρ) x y → SameCycle P x y := by
  revert hmove
  induction h with
  | start =>
      intro _ x y _ _ hc
      exact (RET.Convergence.TheGeneratedStarReturnsAsTheArrow.conn_turnPairs_iff ρ x y).mp
        (by simpa using hc)
  | @forward P act L a hg ha hn ih =>
      intro hmove x y hx hy hc
      have hab : a ≠ σ a := fun h => hmove a (by simp [withPair]) h.symm
      have ih := ih (fun z hz => hmove z (by simp [withPair, hz]))
      have hb : act (σ a) = false := by
        rw [(generated_spec hσ2 hg.toGenerated).2]; exact ha
      have hns : ¬ SameCycle P a (σ a) := fun h => hn (coherent_orbit_joined hσ2 hg h)
      have ba : Boundary P act a := ⟨a, SameCycle.refl _ _, ha⟩
      have bb : Boundary P act (σ a) := ⟨σ a, SameCycle.refl _ _, hb⟩
      have hj : SameCycle (P * swap a (σ a)) a (σ a) :=
        sameCycle_of_iterate _ (merge_reaches hab hns)
      -- a boundary point after the merge was a boundary point before
      have old : ∀ z, Boundary (P * swap a (σ a)) (withPair act a (σ a)) z → Boundary P act z := by
        intro z hz
        by_cases hza : SameCycle P z a
        · exact (boundary_congr hza).mpr ba
        · by_cases hzb : SameCycle P z (σ a)
          · exact (boundary_congr hzb).mpr bb
          · obtain ⟨w, hw, hwf⟩ := hz
            have hw' := (off_both hza hzb).mp hw
            have hwa : w ≠ a := fun e => hza (e ▸ hw')
            have hwb : w ≠ σ a := fun e => hzb (e ▸ hw')
            rw [withPair_off act hwa hwb] at hwf
            exact ⟨w, hw', hwf⟩
      have hx' := old x hx
      have hy' := old y hy
      rw [cons_append_eq, conn_cons_iff] at hc
      rcases hc with hc | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact merge_keeps hab hns (ih x y hx' hy' hc)
      · exact (merge_keeps hab hns (ih x a hx' ba h1)).trans
          (hj.trans (merge_keeps hab hns (ih (σ a) y bb hy' h2)))
      · exact (merge_keeps hab hns (ih x (σ a) hx' bb h1)).trans
          (hj.symm.trans (merge_keeps hab hns (ih a y ba hy' h2)))
  | @back P act L a hg ha hs hcoh ih =>
      intro hmove x y hx hy hc
      have hab : a ≠ σ a := fun h => hmove a (by simp [withPair]) h.symm
      have ih := ih (fun z hz => hmove z (by simp [withPair, hz]))
      obtain ⟨m, hmL, hbm⟩ := (sameCycle_iff_iterate P a (σ a)).mp hs
      have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact hab hbm)
      have hQ : P * swap a (σ a) = q P a m := by unfold q; rw [hbm]
      have hjoin : Conn (L ++ turnPairs ρ) a (σ a) := coherent_orbit_joined hσ2 hg hs
      have hc' : Conn (L ++ turnPairs ρ) x y := by
        rw [cons_append_eq, conn_cons_iff] at hc
        have E := conn_equivalence (L ++ turnPairs ρ)
        rcases hc with hc | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hc
        · exact E.trans h1 (E.trans hjoin h2)
        · exact E.trans h1 (E.trans (E.symm hjoin) h2)
      -- the new orbits through `a` and `σ a` lie in the old one, and cover it
      have within_a : ∀ z, SameCycle (P * swap a (σ a)) a z → SameCycle P a z := by
        intro z hz; rw [hQ] at hz; exact split_a_within hm0 hmL hz
      have within_b : ∀ z, SameCycle (P * swap a (σ a)) (σ a) z → SameCycle P a z := by
        intro z hz; rw [hQ, ← hbm] at hz; exact split_b_within hm0 hmL hz
      have cover : ∀ z, SameCycle P a z →
          SameCycle (P * swap a (σ a)) a z ∨ SameCycle (P * swap a (σ a)) (σ a) z := by
        intro z hz
        rw [hQ]
        have := split_cover hm0 hmL hz
        rwa [hbm] at this
      have off : ∀ z w, ¬ SameCycle P z a →
          (SameCycle (P * swap a (σ a)) z w ↔ SameCycle P z w) := by
        intro z w hz; rw [hQ]; exact sameCycle_off hz
      -- a boundary point after the split was one before
      have old : ∀ z, Boundary (P * swap a (σ a)) (withPair act a (σ a)) z → Boundary P act z := by
        intro z hz
        obtain ⟨w, hw, hwf⟩ := hz
        have hwf' : act w = false := by
          unfold withPair at hwf; simp only [Bool.or_eq_false_iff] at hwf; exact hwf.1.1
        by_cases hza : SameCycle P z a
        · rcases cover z hza.symm with h1 | h1
          · exact ⟨w, hza.trans (within_a w (h1.trans hw)), hwf'⟩
          · exact ⟨w, hza.trans (within_b w (h1.trans hw)), hwf'⟩
        · exact ⟨w, (off z w hza).mp hw, hwf'⟩
      have hxy := ih x y (old x hx) (old y hy) hc'
      by_cases hxa : SameCycle P x a
      · have hya : SameCycle P y a := hxy.symm.trans hxa
        -- both lie in the old orbit; the completed piece holds no boundary point
        rcases hcoh with hna | hnb
        · have nx : ¬ SameCycle (P * swap a (σ a)) a x :=
            fun h => hna ((boundary_congr h).mpr hx)
          have ny : ¬ SameCycle (P * swap a (σ a)) a y :=
            fun h => hna ((boundary_congr h).mpr hy)
          have bx := (cover x hxa.symm).resolve_left nx
          have bym := (cover y hya.symm).resolve_left ny
          exact bx.symm.trans bym
        · have nx : ¬ SameCycle (P * swap a (σ a)) (σ a) x :=
            fun h => hnb ((boundary_congr h).mpr hx)
          have ny : ¬ SameCycle (P * swap a (σ a)) (σ a) y :=
            fun h => hnb ((boundary_congr h).mpr hy)
          have ax := (cover x hxa.symm).resolve_right nx
          have ay := (cover y hya.symm).resolve_right ny
          exact ax.symm.trans ay
      · exact (off x y hxa).mpr hxy

end generic

/-! ## §3 — at every vertex of a coherently built mesh -/

section mesh

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing Flag flagFace sEdge)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo (StarFlag rho flag_at)
open RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow
  (turnInvG crossBackF crossBackPerm crossBackF_involutive lettersOf Built AtVertex vertex_kept_by_turn
   vertex_kept_by_crossBack)
open RET.Convergence.EveryVertexOfABuiltMeshCountsTwo
  (crossBackV crossBackV_val crossBack_moves_iff vertex_connected)
open RET.Convergence.AVertexsBoundaryClosuresAreItsOneReturnLeg
  (OnBoundary kOf bdSet Composed boundary_law)

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M}

/-- A mesh is **coherently built** when its letters are coherently generated from the turn back by the
crossing back. -/
def CoherentlyBuilt (G : MeshGluing M) : Prop :=
  ∃ (P : Perm (M × Flag)) (L : List ((M × Flag) × (M × Flag))),
    Coherent (turnInvG (M := M)) (crossBackPerm G) P (lettersOf G) L

/-- **F — a coherently built mesh is built.** -/
theorem CoherentlyBuilt.built (h : CoherentlyBuilt G) : Built G := by
  obtain ⟨P, L, hc⟩ := h
  exact ⟨P, L, hc.toGenerated⟩

open RET.Convergence.TheGluingReadsBackThroughTheConjugate (Positive crossed_from_both_sides)
open RET.Convergence.AMeshBuiltByItsTwoLegsReturnsAsTheArrow (crossBackF_of_glued)

/-- **F — a letter is moved by the crossing back.** -/
theorem letter_moved (p : M × Flag) (h : lettersOf G p = true) : crossBackF G p ≠ p := by
  unfold lettersOf at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hpos, hz⟩ := h
  intro he
  rw [crossBackF_of_glued G p hz] at he
  obtain ⟨-, -, hc⟩ := crossed_from_both_sides G p hpos hz
  have h1 : ((RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary.glueFlag G (p.1, sEdge p.2)).1,
      sEdge (RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary.sFace
        (RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary.glueFlag G (p.1, sEdge p.2)).2)) = p := he
  rw [h1] at hc
  exact hz hc.symm

theorem letter_iff_moved (v : M × Sub) (x : StarFlag G v) :
    lettersOf G x.1 = true ↔ crossBackV v x ≠ x := by
  rw [crossBack_moves_iff]
  unfold lettersOf
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨x.2.1, h⟩⟩

/-- **F — IN A COHERENTLY BUILT MESH EVERY VERTEX HAS AT MOST ONE BOUNDARY CLOSURE.** -/
theorem at_most_one_boundary_closure (hC : CoherentlyBuilt G) (v : M × Sub) :
    kOf (rho (G := G) v)⁻¹ (crossBackV v) ≤ 1 := by
  classical
  obtain ⟨P, L, hc⟩ := hC
  have hσ2 : ∀ x, crossBackPerm G (crossBackPerm G x) = x := crossBackF_involutive G
  have hspec := (generated_spec hσ2 hc.toGenerated).1
  have hjoined := coherent_joined hσ2 hc
  -- on the vertex's flags the state is the turn back after the crossing back
  have hP : ∀ x : StarFlag G v, P x.1 = turnInvG (crossBackF G x.1) := by
    intro x
    rw [hspec]
    split_ifs with h
    · rfl
    · have hfix : crossBackV v x = x := by
        by_contra hne; exact absurd ((letter_iff_moved v x).mpr hne) (by simp [h])
      have := congrArg Subtype.val hfix
      rw [crossBackV_val] at this
      rw [this]
  have hPV : ∀ x : StarFlag G v, (P x.1) = ((((rho (G := G) v)⁻¹ * crossBackV v : Perm (StarFlag G v))) x).1 := by
    intro x; rw [hP]; rfl
  have hPiter : ∀ (n : ℕ) (x : StarFlag G v),
      (P ^ n) x.1 = ((((rho (G := G) v)⁻¹ * crossBackV v : Perm (StarFlag G v)) ^ n) x).1 := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ_apply, pow_succ_apply, ih, hPV]
  have hsc : ∀ x y : StarFlag G v,
      SameCycle P x.1 y.1 → SameCycle ((rho (G := G) v)⁻¹ * crossBackV v) x y := by
    intro x y h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [hPiter] at hn
    exact ⟨n, by rw [zpow_natCast]; exact Subtype.ext hn⟩
  have hsc' : ∀ x y : StarFlag G v,
      SameCycle ((rho (G := G) v)⁻¹ * crossBackV v) x y → SameCycle P x.1 y.1 := by
    intro x y h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨n, by rw [zpow_natCast, hPiter, hn]⟩
  -- a vertex boundary point is a boundary point of the state
  have hbd : ∀ x : StarFlag G v, OnBoundary (rho (G := G) v)⁻¹ (crossBackV v) x →
      Boundary P (lettersOf G) x.1 := by
    rintro x ⟨y, hy, hfix⟩
    refine ⟨y.1, hsc' x y hy, ?_⟩
    by_contra hl
    have hl' : lettersOf G y.1 = true := by simpa using hl
    exact (letter_iff_moved v y).mp hl' hfix
  -- the vertex's flags are joined
  have hconn : ∀ x y : StarFlag G v, Conn (L ++ turnPairs turnInvG) x.1 y.1 := by
    intro x y
    have E := conn_equivalence (L ++ turnPairs (turnInvG (M := M)))
    induction vertex_connected v x y with
    | rel u w h =>
        rcases h with rfl | rfl
        · exact Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs _ u.1))
        · by_cases hu : lettersOf G u.1 = true
          · exact hjoined u.1 hu
          · have hfix : crossBackV v u = u := by
              by_contra hne; exact hu ((letter_iff_moved v u).mpr hne)
            rw [hfix]; exact E.refl _
    | refl u => exact E.refl _
    | symm _ _ _ ih => exact E.symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact E.trans ih1 ih2
  -- two boundary closures at the vertex are one
  have hone : ∀ x y : StarFlag G v, OnBoundary (rho (G := G) v)⁻¹ (crossBackV v) x →
      OnBoundary (rho (G := G) v)⁻¹ (crossBackV v) y →
      SameCycle ((rho (G := G) v)⁻¹ * crossBackV v) x y := by
    intro x y hx hy
    exact hsc x y (one_boundary_orbit_per_part hσ2 hc (fun p hp => letter_moved p hp) x.1 y.1
      (hbd x hx) (hbd y hy) (hconn x y))
  unfold kOf
  rcases (bdSet (rho (G := G) v)⁻¹ (crossBackV v)).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he]; simp
  · have hx₀' : OnBoundary (rho (G := G) v)⁻¹ (crossBackV v) x₀ := by
      simpa [bdSet] using hx₀
    apply Finset.card_le_one.mpr
    intro A hA B hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    have ha' : OnBoundary (rho (G := G) v)⁻¹ (crossBackV v) a := by simpa [bdSet] using ha
    have hb' : OnBoundary (rho (G := G) v)⁻¹ (crossBackV v) b := by simpa [bdSet] using hb
    exact (RET.Convergence.TheExchangesThatConnectMustReturn.part_eq_iff
      (RET.Convergence.TheExchangesThatConnectMustReturn.sameCycle_equivalence _) a b).mpr
      (hone a b ha' hb')

/-- **F — AND ITS COMPOSED CONTENT COUNTS TWO.** -/
theorem composed_counts_two (hC : CoherentlyBuilt G) (v : M × Sub) :
    (2 * cyc (rho (G := G) v) : ℤ) - letters (fun x : StarFlag G v => lettersOf G x.1) +
      2 * parts (Composed (rho (G := G) v)⁻¹ (crossBackV v)) = 4 :=
  (boundary_law hC.built v).mpr (at_most_one_boundary_closure hC v)

end mesh

/-! ## §4 — the two-closure star is not coherently generated -/

open RET.Convergence.EveryVertexOfABuiltMeshCountsTwo (ρ₂ σ₂ act₂)

theorem act₂_moved : ∀ x, act₂ x = true → σ₂ x ≠ x := by decide

theorem conn₂ (L : List (Fin 6 × Fin 6)) (hj : ∀ x, act₂ x = true → Conn (L ++ turnPairs ρ₂) x (σ₂ x)) :
    ∀ x y, Conn (L ++ turnPairs ρ₂) x y := by
  have E := conn_equivalence (L ++ turnPairs ρ₂)
  have r : ∀ u, Conn (L ++ turnPairs ρ₂) u (ρ₂ u) :=
    fun u => Relation.EqvGen.rel _ _ (List.mem_append_right _ (mem_turnPairs ρ₂ u))
  have h0 : ∀ y, Conn (L ++ turnPairs ρ₂) 0 y := by
    have e03 : Conn (L ++ turnPairs ρ₂) 0 3 := hj 0 (by decide)
    intro y
    fin_cases y
    · exact E.refl _
    · exact r 0
    · exact E.trans (r 0) (r 1)
    · exact e03
    · exact E.trans e03 (r 3)
    · exact E.trans e03 (E.trans (r 3) (r 4))
  intro x y
  exact E.trans (E.symm (h0 x)) (h0 y)

/-- **F — NO COHERENT GENERATION REACHES THE TWO-CLOSURE STAR.** Its two unglued flags are joined boundary
points on two different closures. -/
theorem two_closure_star_not_coherent (P : Perm (Fin 6)) (L : List (Fin 6 × Fin 6)) :
    ¬ Coherent ρ₂ σ₂ P act₂ L := by
  intro hc
  have hσ2 : ∀ x, σ₂ (σ₂ x) = x := by decide
  have hspec := (generated_spec hσ2 hc.toGenerated).1
  have hP : P = ρ₂ * σ₂ := by
    ext x
    rw [hspec]
    revert x; decide
  have hall := conn₂ L (coherent_joined hσ2 hc)
  have h := one_boundary_orbit_per_part hσ2 hc act₂_moved 2 5
    ⟨2, SameCycle.refl _ _, by decide⟩ ⟨5, SameCycle.refl _ _, by decide⟩ (hall 2 5)
  rw [hP] at h
  exact (RET.Convergence.EveryVertexOfABuiltMeshCountsTwo.two_closure_example_has_two_boundary_closures).2.2 h

/-! ## §5 — capstone -/

/-- **F (capstone) — coherent generation keeps one return leg per vertex.**

(i) A coherent generation is a generation, and at every stage two joined boundary points lie on one
closure.
(ii) In a coherently built mesh every vertex has at most one boundary closure, and its composed content
counts two.
(iii) No coherent generation reaches the two-closure star. -/
theorem coherent_generation_keeps_one_return_leg_per_vertex :
    (∀ {X : Type} [Fintype X] [DecidableEq X] {ρ σ : Perm X}, (∀ x, σ (σ x) = x) →
      ∀ {P : Perm X} {act : X → Bool} {L : List (X × X)}, Coherent ρ σ P act L →
      (∀ x, act x = true → σ x ≠ x) →
      ∀ x y, Boundary P act x → Boundary P act y → Conn (L ++ turnPairs ρ) x y → SameCycle P x y) ∧
    (∀ {M : Type} [Fintype M] [DecidableEq M]
      (G : RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary.MeshGluing M), CoherentlyBuilt G →
      ∀ v : M × RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves.Sub,
      RET.Convergence.AVertexsBoundaryClosuresAreItsOneReturnLeg.kOf
        (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.rho (G := G) v)⁻¹
        (RET.Convergence.EveryVertexOfABuiltMeshCountsTwo.crossBackV v) ≤ 1) ∧
    (∀ (P : Perm (Fin 6)) (L : List (Fin 6 × Fin 6)), ¬ Coherent ρ₂ σ₂ P act₂ L) :=
  ⟨fun hσ2 _ _ _ hc hm => one_boundary_orbit_per_part hσ2 hc hm,
   fun G hC v => at_most_one_boundary_closure hC v,
   two_closure_star_not_coherent⟩

/-! ## Axiom footprint -/

#print axioms Coherent.toGenerated
#print axioms coherent_joined
#print axioms coherent_orbit_joined
#print axioms one_boundary_orbit_per_part
#print axioms CoherentlyBuilt.built
#print axioms letter_moved
#print axioms at_most_one_boundary_closure
#print axioms composed_counts_two
#print axioms two_closure_star_not_coherent
#print axioms coherent_generation_keeps_one_return_leg_per_vertex

end RET.Convergence.CoherentGenerationKeepsOneReturnLegPerVertex
