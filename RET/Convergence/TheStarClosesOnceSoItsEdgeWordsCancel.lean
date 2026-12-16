/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStarClosesOnceSoItsEdgeWordsCancel — a star closes once when the identifications its edge cycles
  reach, each edge cycle read along its passage and based at one cell, cancel exactly, each crossing
  against its reverse; then the product of their crossing values is the real unit, so the based lifted
  holonomies of the edges compose to the real unit; closing once is a property of the gluing alone, so
  this holds in every gauge; the regular block's star closes once, each of its edges' lifted holonomies
  is `holLift 4`, and its cells and edges satisfy `8 + Σ (4 − d) = 8`

## §1 — composition on the forty-eight

The product of two whole-level elements is its composite scaled by its magnitude
(`mul_is_scaled_comp`); with the depth-2 product associative (`mul_assoc'`) and scaling passing
through it, composition is associative (`comp_assoc`), and a product of a concatenation is the
composition of the products (`composite_append`).

## §2 — words of crossings

A word is a list of crossings, the last one first. Reducing it removes each crossing that meets its own
reverse (`red`), and leaves its product unchanged (`composite_red`). The return along a path undoes the
path (`the_return_undoes_the_path`).

## §3 — the star closes once

An edge cycle's **word** is its crossings along the passage (`edgeWord`); based at a cell by a path, its
**loop** is the path, the word, and the return (`loopWord`). A list of based edge cycles **closes once**
(`ClosesOnceAt`) when the concatenation of their loops reduces to nothing: the identifications the edge
cycles reach cancel exactly.

## §4 — the trivial word

If a list of based edge cycles closes once, the product of all their crossings is the real unit
(`the_star_word_is_trivial`), so their based lifted holonomies compose to the real unit
(`the_based_holonomies_compose_to_one`). Closing once depends on the gluing alone
(`closesOnce_regauge`), so this holds in every gauge.

## §5 — the regular block

The regular block's six edges at the shared corner, read along their passages and based at the empty
octant, close once (`the_regular_star_closes_once`). Each of their lifted holonomies is `holLift 4`
(`regular_edge_holonomy`). Every flag at the shared corner lies in exactly one of the six edge cycles
(`the_six_cover`, `the_six_are_distinct`), and the eight cells and six edges of valence four satisfy
`8 + Σ (4 − d) = 8` (`the_counting_identity`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheGluingReadsBackThroughTheConjugate
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheStarClosesOnceSoItsEdgeWordsCancel

open Function
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.ElementaryOperationsAreTheTrinarySubsets (TrinaryVertex)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub Face)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels
  (mk mul_mk mk_ext eq_mk nsc nsc_mk nsc_nsc nsc_injective levelElements act vD vS vB)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (comp comp_closed maxAbs)
open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce
  (composite holLift comp_one_left comp_one_right)
open RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading (crossing)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary
open RET.Convergence.TheValenceIsThePassagesPeriod
  (pass reach_iff regular_pass regular_valence_is_four regular_period_is_four)
open RET.Convergence.TheGluingReadsBackThroughTheConjugate

/-! ## §1 — composition on the forty-eight -/

/-- **F — the depth-2 product is associative.** -/
theorem mul_assoc' (x y z : HH) : (x * y) * z = x * (y * z) := by
  rw [eq_mk x, eq_mk y, eq_mk z]
  simp only [mul_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem mul_nsc_left (a : ℤ) (x y : HH) : nsc a x * y = nsc a (x * y) := by
  rw [eq_mk x, eq_mk y, nsc_mk, mul_mk, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem mul_nsc_right (a : ℤ) (x y : HH) : x * nsc a y = nsc a (x * y) := by
  rw [eq_mk x, eq_mk y, nsc_mk, mul_mk, mul_mk, nsc_mk, mk_ext]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem maxAbs_nsc (a : ℤ) (ha : 0 ≤ a) (y : HH) : maxAbs (nsc a y) = a * maxAbs y := by
  simp only [maxAbs, nsc, mk, abs_mul, abs_of_nonneg ha, mul_max_of_nonneg _ _ ha]

theorem maxAbs_mem : ∀ y ∈ levelElements, maxAbs y = 1 := by decide

/-- **F — a product of whole-level elements is its composite, scaled by its positive magnitude.** -/
theorem mul_is_scaled_comp : ∀ a ∈ levelElements, ∀ b ∈ levelElements,
    a * b = nsc (maxAbs (a * b)) (comp a b) ∧ 0 < maxAbs (a * b) := by
  decide +kernel

/-- **F — COMPOSITION IS ASSOCIATIVE on the whole levels.** -/
theorem comp_assoc (a b c : HH) (ha : a ∈ levelElements) (hb : b ∈ levelElements)
    (hc : c ∈ levelElements) : comp (comp a b) c = comp a (comp b c) := by
  obtain ⟨h1, p1⟩ := mul_is_scaled_comp a ha b hb
  obtain ⟨h2, p2⟩ := mul_is_scaled_comp (comp a b) (comp_closed a ha b hb) c hc
  obtain ⟨h3, p3⟩ := mul_is_scaled_comp b hb c hc
  obtain ⟨h4, p4⟩ := mul_is_scaled_comp a ha (comp b c) (comp_closed b hb c hc)
  generalize maxAbs (a * b) = m1 at h1 p1
  generalize maxAbs (comp a b * c) = m2 at h2 p2
  generalize maxAbs (b * c) = m3 at h3 p3
  generalize maxAbs (a * comp b c) = m4 at h4 p4
  have hL : (a * b) * c = nsc (m1 * m2) (comp (comp a b) c) := by
    rw [h1, mul_nsc_left, h2, nsc_nsc]
  have hR : a * (b * c) = nsc (m3 * m4) (comp a (comp b c)) := by
    rw [h3, mul_nsc_right, h4, nsc_nsc]
  have heq := hL.symm.trans ((mul_assoc' a b c).trans hR)
  have hm := congrArg maxAbs heq
  rw [maxAbs_nsc _ (by positivity), maxAbs_nsc _ (by positivity),
    maxAbs_mem _ (comp_closed _ (comp_closed a ha b hb) c hc),
    maxAbs_mem _ (comp_closed a ha _ (comp_closed b hb c hc))] at hm
  simp only [mul_one] at hm
  rw [hm] at heq
  exact nsc_injective (by positivity) heq

theorem composite_mem' (l : List HH) (hl : ∀ x ∈ l, x ∈ levelElements) : composite l ∈ levelElements :=
  RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.composite_mem l hl

/-- **F — the product of a concatenation is the composition of the products.** -/
theorem composite_append (l₁ l₂ : List HH) (h₁ : ∀ x ∈ l₁, x ∈ levelElements)
    (h₂ : ∀ x ∈ l₂, x ∈ levelElements) :
    composite (l₁ ++ l₂) = comp (composite l₁) (composite l₂) := by
  induction l₁ with
  | nil => exact (comp_one_left _ (composite_mem' l₂ h₂)).symm
  | cons a l ih =>
      have ha := h₁ a (List.mem_cons_self ..)
      have hl : ∀ x ∈ l, x ∈ levelElements := fun x hx => h₁ x (List.mem_cons_of_mem _ hx)
      show comp a (composite (l ++ l₂)) = comp (comp a (composite l)) (composite l₂)
      rw [ih hl, comp_assoc _ _ _ ha (composite_mem' l hl) (composite_mem' l₂ h₂)]

/-! ## §2 — words of crossings -/

variable {M : Type} [Fintype M] [DecidableEq M]

theorem vals_mem (G : LiftedGluing M) (w : List (M × Face)) : ∀ x ∈ w.map (val G), x ∈ levelElements := by
  intro x hx
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
  exact val_mem G z

/-- **Reduction**: remove each crossing meeting its own reverse under the face pairing `g`. -/
def red (g : M × Face → M × Face) : List (M × Face) → List (M × Face)
  | [] => []
  | a :: w =>
      match red g w with
      | b :: r => if a = g b ∧ g b ≠ b then r else a :: b :: r
      | [] => [a]

theorem red_cons (g : M × Face → M × Face) (a : M × Face) (w : List (M × Face)) :
    red g (a :: w) = match red g w with
      | b :: r => if a = g b ∧ g b ≠ b then r else a :: b :: r
      | [] => [a] := rfl

/-- **F — REDUCTION KEEPS THE PRODUCT.** -/
theorem composite_red (G : LiftedGluing M) (w : List (M × Face)) :
    composite ((red G.glue w).map (val G)) = composite (w.map (val G)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      show composite ((red G.glue (a :: w)).map (val G)) = comp (val G a) (composite (w.map (val G)))
      rw [red_cons, ← ih]
      cases hrw : red G.glue w with
      | nil => rfl
      | cons b r =>
          simp only
          split_ifs with hc
          · obtain ⟨rfl, hb⟩ := hc
            show composite (r.map (val G)) =
              comp (val G (G.glue b)) (comp (val G b) (composite (r.map (val G))))
            rw [← comp_assoc _ _ _ (val_mem G _) (val_mem G _) (composite_mem' _ (vals_mem G r)),
              backtrack G b hb, comp_one_left _ (composite_mem' _ (vals_mem G r))]
          · rfl

/-- The **return** along a path: its crossings reversed, last first. -/
def returnWord (G : LiftedGluing M) (β : List (M × Face)) : List (M × Face) := (β.map G.glue).reverse

/-- **F — the return along a path undoes it**, where the path crosses only glued faces. -/
theorem the_return_undoes_the_path (G : LiftedGluing M) (β : List (M × Face))
    (hβ : ∀ z ∈ β, G.glue z ≠ z) :
    comp (composite ((returnWord G β).map (val G))) (composite (β.map (val G))) = mk 1 0 0 0 := by
  induction β with
  | nil => show comp (mk 1 0 0 0) (mk 1 0 0 0) = mk 1 0 0 0; decide
  | cons b β ih =>
      have hb := hβ b (List.mem_cons_self ..)
      have hβ' : ∀ z ∈ β, G.glue z ≠ z := fun z hz => hβ z (List.mem_cons_of_mem _ hz)
      have hr : returnWord G (b :: β) = returnWord G β ++ [G.glue b] := by
        simp [returnWord]
      rw [hr, List.map_append, composite_append _ _ (vals_mem G _) (vals_mem G _)]
      show comp (comp (composite ((returnWord G β).map (val G))) (comp (val G (G.glue b)) (mk 1 0 0 0)))
        (comp (val G b) (composite (β.map (val G)))) = mk 1 0 0 0
      have m1 := composite_mem' _ (vals_mem G (returnWord G β))
      have m2 := composite_mem' _ (vals_mem G β)
      have vg := val_mem G (G.glue b)
      have vb := val_mem G b
      rw [comp_one_right _ vg, comp_assoc _ _ _ m1 vg (comp_closed _ vb _ m2),
        ← comp_assoc _ _ _ vg vb m2, backtrack G b hb, comp_one_left _ m2]
      exact ih hβ'

/-! ## §3 — the star closes once -/

/-- An edge cycle's **word**: its crossings along the passage from a flag, the last first. -/
noncomputable def edgeWord (G : LiftedGluing M) (p : M × Flag) (d : ℕ) : List (M × Face) :=
  (List.range d).reverse.map fun i => crossTok ((pass sEdgeM (glueFlag G.toMeshGluing))^[i] p)

/-- A **loop**: along a path, around an edge cycle's word, and back. -/
def loopWord (G : LiftedGluing M) (β w : List (M × Face)) : List (M × Face) := returnWord G β ++ w ++ β

/-- The loops of a list of based edge cycles, concatenated. -/
noncomputable def starWord (G : LiftedGluing M) (A : List (List (M × Face) × (M × Flag))) :
    List (M × Face) :=
  A.flatMap fun a => loopWord G a.1 (edgeWord G a.2 (valence G.toMeshGluing a.2))

/-- **The star closes once**: the identifications its edge cycles reach, each based at one cell, cancel
exactly — the concatenation of their loops reduces to nothing. -/
def ClosesOnceAt (G : LiftedGluing M) (A : List (List (M × Face) × (M × Flag))) : Prop :=
  red G.glue (starWord G A) = []

/-! ## §4 — the trivial word -/

/-- **F — THE STAR'S WORD IS TRIVIAL**: if the star closes once, the product of all its crossings is the
real unit. -/
theorem the_star_word_is_trivial (G : LiftedGluing M) (A : List (List (M × Face) × (M × Flag)))
    (h : ClosesOnceAt G A) : composite ((starWord G A).map (val G)) = mk 1 0 0 0 := by
  rw [← composite_red, h]; rfl

/-- An edge cycle's **based lifted holonomy**: the product of its loop's crossings. -/
noncomputable def basedHolonomy (G : LiftedGluing M) (a : List (M × Face) × (M × Flag)) : HH :=
  composite ((loopWord G a.1 (edgeWord G a.2 (valence G.toMeshGluing a.2))).map (val G))

theorem composite_flatMap (G : LiftedGluing M) (A : List (List (M × Face) × (M × Flag))) :
    composite ((starWord G A).map (val G)) = composite (A.map (basedHolonomy G)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
      unfold starWord at ih ⊢
      rw [List.flatMap_cons, List.map_append, composite_append _ _ (vals_mem G _) (vals_mem G _), ih]
      rfl

/-- **F — THE BASED LIFTED HOLONOMIES OF THE EDGES COMPOSE TO THE REAL UNIT** when the star closes
once. -/
theorem the_based_holonomies_compose_to_one (G : LiftedGluing M)
    (A : List (List (M × Face) × (M × Flag))) (h : ClosesOnceAt G A) :
    composite (A.map (basedHolonomy G)) = mk 1 0 0 0 := by
  rw [← composite_flatMap]; exact the_star_word_is_trivial G A h

/-- **F — regauging does not change how flags are glued.** -/
theorem glueFlag_regauge (G : LiftedGluing M) (s : M × Face → Bool) (hs : ∀ z, s (G.glue z) = s z) :
    glueFlag (regauge G s hs).toMeshGluing = glueFlag G.toMeshGluing := by
  funext p
  have hcm : ∀ S, cmap ((regauge G s hs).frame (p.1, flagFace p.2)) S =
      cmap (G.frame (p.1, flagFace p.2)) S := by
    intro S
    show cmap (if s _ then -G.frame _ else G.frame _) S = _
    split_ifs
    · simp only [cmap, act_neg _ (G.frame_mem _)]
    · rfl
  by_cases hz : G.glue (p.1, flagFace p.2) = (p.1, flagFace p.2)
  · have hz' : (regauge G s hs).glue (p.1, flagFace p.2) = (p.1, flagFace p.2) := hz
    rw [glueFlag_of_fixed _ p hz', glueFlag_of_fixed _ p hz]
  · have hz' : (regauge G s hs).glue (p.1, flagFace p.2) ≠ (p.1, flagFace p.2) := hz
    rw [glueFlag_of_ne _ p hz', glueFlag_of_ne _ p hz]
    refine Prod.ext rfl (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ rfl)))
    · exact hcm p.2.1
    · show diffAt _ _ = diffAt _ _
      rw [hcm, hcm]

/-- **F — CLOSING ONCE DEPENDS ON THE GLUING ALONE**: it holds in a gauge exactly when it holds in
every other. -/
theorem closesOnce_regauge (G : LiftedGluing M) (s : M × Face → Bool) (hs : ∀ z, s (G.glue z) = s z)
    (A : List (List (M × Face) × (M × Flag))) :
    ClosesOnceAt (regauge G s hs) A ↔ ClosesOnceAt G A := by
  have hg := glueFlag_regauge G s hs
  have hv : valence (regauge G s hs).toMeshGluing = valence G.toMeshGluing := by
    funext p; unfold valence edgeCycle; rw [hg]
  have hgl : (regauge G s hs).glue = G.glue := rfl
  unfold ClosesOnceAt starWord loopWord returnWord edgeWord
  rw [hg, hv, hgl]

/-! ## §5 — the regular block -/

def full : Sub := {vD, vS, vB}

/-- The positive flag at a cell's shared corner with a given leg. -/
def posFlag (T : Sub) (e : TrinaryVertex) : Sub × Flag :=
  match ([vD, vS, vB].filterMap fun n =>
      if h : e ≠ n then
        (if Positive ((Tᶜ, ⟨(e, n), h⟩) : Flag) then some (T, ((Tᶜ, ⟨(e, n), h⟩) : Flag)) else none)
      else none) with
  | p :: _ => p
  | [] => (T, (Tᶜ, ⟨(vD, vS), by decide⟩))

/-- The crossing from a cell toward its neighbour at a vertex, across the shared corner. -/
def crossAt (A : Sub) (v : TrinaryVertex) : Sub × Face := (A, (v, decide (v ∈ Aᶜ)))

/-- The path from the empty octant to the full one: crossing at `D`, then `S`, then `B`, last first. -/
def toFull : List (Sub × Face) := [crossAt {vD, vS} vB, crossAt {vD} vS, crossAt ∅ vD]

/-- The six edges at the shared corner, read along their passages and based at the empty octant. -/
def regularStar : List (List (Sub × Face) × (Sub × Flag)) :=
  [(toFull, posFlag full vD), ([], posFlag ∅ vS), ([], posFlag ∅ vD), ([], posFlag ∅ vB),
   (toFull, posFlag full vS), (toFull, posFlag full vB)]

theorem lifted_pass : pass sEdgeM (glueFlag liftedRegular.toMeshGluing) = regularPassage := by
  funext p; exact liftedRegularFlag_eq (sEdgeM p)

theorem lifted_glueFlag : glueFlag liftedRegular.toMeshGluing = glueFlag regular := by
  funext p; rw [liftedRegularFlag_eq, regularFlag_eq]

theorem posFlag_parts : ∀ T ∈ [∅, full], ∀ e ∈ [vD, vS, vB],
    (posFlag T e).1 = T ∧ (posFlag T e).2.1 = Tᶜ := by
  unfold posFlag Positive flagSign refSign; decide +kernel

theorem posFlag_shape (T : Sub) (hT : T ∈ [∅, full]) (e : TrinaryVertex) (he : e ∈ [vD, vS, vB]) :
    ∃ en : EN, posFlag T e = (T, (Tᶜ, en)) :=
  ⟨(posFlag T e).2.2, Prod.ext (posFlag_parts T hT e he).1 (Prod.ext (posFlag_parts T hT e he).2 rfl)⟩

theorem regularStar_corner : ∀ a ∈ regularStar, a.2.2.1 = a.2.1ᶜ := by
  unfold regularStar posFlag Positive flagSign refSign full; decide +kernel

theorem regularStar_shape (a : List (Sub × Face) × (Sub × Flag)) (ha : a ∈ regularStar) :
    a.2 = (a.2.1, (a.2.1ᶜ, a.2.2.2)) :=
  Prod.ext rfl (Prod.ext (regularStar_corner a ha) rfl)

theorem regularStar_valence : ∀ a ∈ regularStar, valence liftedRegular.toMeshGluing a.2 = 4 := by
  intro a ha
  have hv : valence liftedRegular.toMeshGluing = valence regular := by
    funext p; unfold valence edgeCycle; rw [lifted_glueFlag]
  rw [hv, regularStar_shape a ha]
  exact regular_valence_is_four _ _

/-- The edge words of the regular star, computed. -/
def regularWord (p : Sub × Flag) : List (Sub × Face) :=
  [3, 2, 1, 0].map fun i => crossTok (regularPassage^[i] p)

theorem regular_edgeWord : ∀ a ∈ regularStar,
    edgeWord liftedRegular a.2 (valence liftedRegular.toMeshGluing a.2) = regularWord a.2 := by
  intro a ha
  rw [regularStar_valence a ha]
  unfold edgeWord regularWord
  rw [lifted_pass]
  rfl

/-- The regular star's word, computed. -/
def regularStarWord : List (Sub × Face) :=
  regularStar.flatMap fun a => (toFullRev a.1) ++ regularWord a.2 ++ a.1
where toFullRev (β : List (Sub × Face)) : List (Sub × Face) := (β.map regularGlue).reverse

theorem starWord_regular : starWord liftedRegular regularStar = regularStarWord := by
  unfold starWord regularStarWord loopWord returnWord
  apply List.flatMap_congr
  intro a ha
  rw [regular_edgeWord a ha]
  rfl

theorem regular_red_eq : red liftedRegular.glue = red regularGlue := rfl

/-- **F — THE REGULAR STAR CLOSES ONCE.** -/
theorem the_regular_star_closes_once : ClosesOnceAt liftedRegular regularStar := by
  unfold ClosesOnceAt
  rw [starWord_regular, regular_red_eq]
  unfold regularStarWord regularStar regularWord toFull crossAt posFlag full crossTok
  decide +kernel

/-- **F — so its based lifted holonomies compose to the real unit.** -/
theorem the_regular_holonomies_compose_to_one :
    composite (regularStar.map (basedHolonomy liftedRegular)) = mk 1 0 0 0 :=
  the_based_holonomies_compose_to_one _ _ the_regular_star_closes_once

/-- **F — EACH REGULAR EDGE'S LIFTED HOLONOMY IS `holLift 4`.** -/
theorem regular_edge_holonomy : ∀ a ∈ regularStar,
    composite ((edgeWord liftedRegular a.2 (valence liftedRegular.toMeshGluing a.2)).map
      (val liftedRegular)) = holLift 4 := by
  intro a ha
  rw [regular_edgeWord a ha]
  revert a
  unfold regularStar regularWord posFlag full crossTok val liftedRegular
  decide +kernel

/-! ### the counting identity -/

/-- The six starting flags. -/
def six : List (Sub × Flag) := regularStar.map (·.2)

theorem six_shape (s : Sub × Flag) (hs : s ∈ six) : s = (s.1, (s.1ᶜ, s.2.2)) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  exact regularStar_shape a ha

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
theorem cover_cases : ∀ (T : Sub) (en : EN), ∃ s ∈ six, ∃ k ∈ [0, 1, 2, 3],
    (T, (Tᶜ, en)) = regularPassage^[k] s ∨ (T, (Tᶜ, en)) = sEdgeM (regularPassage^[k] s) := by
  unfold six regularStar posFlag full; decide +kernel

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
theorem distinct_cases : ∀ s ∈ six, ∀ s' ∈ six, s ≠ s' → ∀ k ∈ [0, 1, 2, 3],
    s' ≠ regularPassage^[k] s ∧ s' ≠ sEdgeM (regularPassage^[k] s) := by
  unfold six regularStar posFlag full; decide +kernel

/-- **F — every flag at the shared corner lies in one of the six edge cycles.** -/
theorem the_six_cover (T : Sub) (en : EN) : ∃ s ∈ six, (T, (Tᶜ, en)) ∈ edgeCycle regular s := by
  obtain ⟨s, hs, k, -, hk⟩ := cover_cases T en
  refine ⟨s, hs, ?_⟩
  rw [mem_edgeCycle, reach_iff sEdgeM_involutive (glueFlag_involutive regular)]
  unfold RET.Convergence.TheValenceIsThePassagesPeriod.Reach
  rw [regular_pass]
  exact ⟨k, hk⟩

theorem mod_four_mem (k : ℕ) : k % 4 ∈ [0, 1, 2, 3] := by
  have := Nat.mod_lt k (by norm_num : 0 < 4); interval_cases k % 4 <;> decide

/-- **F — and the six edge cycles are distinct.** -/
theorem the_six_are_distinct : ∀ s ∈ six, ∀ s' ∈ six, s ≠ s' → s' ∉ edgeCycle regular s := by
  intro s hs s' hs' hne hmem
  rw [mem_edgeCycle, reach_iff sEdgeM_involutive (glueFlag_involutive regular)] at hmem
  unfold RET.Convergence.TheValenceIsThePassagesPeriod.Reach at hmem
  rw [regular_pass] at hmem
  have hs2 : (s.1, (s.1ᶜ, s.2.2)) ∈ six := by rw [← six_shape s hs]; exact hs
  have hne2 : (s.1, (s.1ᶜ, s.2.2)) ≠ s' := by rw [← six_shape s hs]; exact hne
  rw [six_shape s hs] at hmem
  obtain ⟨k, hk | hk⟩ := hmem
  · rw [← iterate_mod_minimalPeriod_eq, regular_period_is_four] at hk
    exact (distinct_cases _ hs2 s' hs' hne2 (k % 4) (mod_four_mem k)).1 hk
  · rw [← iterate_mod_minimalPeriod_eq, regular_period_is_four] at hk
    exact (distinct_cases _ hs2 s' hs' hne2 (k % 4) (mod_four_mem k)).2 hk

/-- **F — THE COUNTING IDENTITY.** The eight cells at the shared corner and its six edges, each of
valence four, satisfy `cells + Σ (4 − d) = 8`. -/
theorem the_counting_identity :
    (Fintype.card Sub : ℤ) + (six.map fun s => (4 : ℤ) - valence regular s).sum = 8 := by
  have hv : ∀ s ∈ six, valence regular s = 4 := by
    intro s hs
    rw [six_shape s hs]
    exact regular_valence_is_four _ _
  have hsum : (six.map fun s => (4 : ℤ) - valence regular s) = six.map fun _ => (0 : ℤ) := by
    apply List.map_congr_left
    intro s hs; rw [hv s hs]; norm_num
  rw [hsum]
  simp [six, regularStar]
  decide

/-! ## §6 — capstone -/

/-- **F (capstone) — the star closes once, so its edge words cancel.**

(i) Composition on the whole levels is associative; reducing a word of crossings keeps its product; the
return along a path undoes it.
(ii) When the identifications an arrangement of edge cycles reaches cancel exactly, the product of all
its crossings is the real unit, so the based lifted holonomies compose to the real unit; and this
depends on the gluing alone, in every gauge.
(iii) The regular block's star closes once; each of its edges' lifted holonomies is `holLift 4`; the six
edge cycles are all and distinct; and `8 + Σ (4 − d) = 8`. -/
theorem the_star_closes_once_so_its_edge_words_cancel :
    (∀ a ∈ levelElements, ∀ b ∈ levelElements, ∀ c ∈ levelElements,
      comp (comp a b) c = comp a (comp b c)) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : LiftedGluing N)
      (A : List (List (N × Face) × (N × Flag))), ClosesOnceAt G A →
      composite (A.map (basedHolonomy G)) = mk 1 0 0 0) ∧
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : LiftedGluing N) (s : N × Face → Bool)
      (hs : ∀ z, s (G.glue z) = s z) (A : List (List (N × Face) × (N × Flag))),
      ClosesOnceAt (regauge G s hs) A ↔ ClosesOnceAt G A) ∧
    ClosesOnceAt liftedRegular regularStar ∧
    (∀ a ∈ regularStar, composite ((edgeWord liftedRegular a.2
      (valence liftedRegular.toMeshGluing a.2)).map (val liftedRegular)) = holLift 4) ∧
    (∀ (T : Sub) (en : EN), ∃ s ∈ six, (T, (Tᶜ, en)) ∈ edgeCycle regular s) ∧
    (Fintype.card Sub : ℤ) + (six.map fun s => (4 : ℤ) - valence regular s).sum = 8 :=
  ⟨fun a ha b hb c hc => comp_assoc a b c ha hb hc,
   fun N _ _ G A h => the_based_holonomies_compose_to_one G A h,
   fun N _ _ G s hs A => closesOnce_regauge G s hs A,
   the_regular_star_closes_once, regular_edge_holonomy, the_six_cover, the_counting_identity⟩

/-! ## Axiom footprint -/

#print axioms comp_assoc
#print axioms composite_append
#print axioms composite_red
#print axioms the_return_undoes_the_path
#print axioms the_star_word_is_trivial
#print axioms the_based_holonomies_compose_to_one
#print axioms closesOnce_regauge
#print axioms the_regular_star_closes_once
#print axioms regular_edge_holonomy
#print axioms the_six_cover
#print axioms the_six_are_distinct
#print axioms the_counting_identity
#print axioms the_star_closes_once_so_its_edge_words_cancel

end RET.Convergence.TheStarClosesOnceSoItsEdgeWordsCancel
