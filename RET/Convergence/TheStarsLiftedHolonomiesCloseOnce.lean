/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStarsLiftedHolonomiesCloseOnce — the forty-eight compose as a group; a positive flag's frame lifts to
  it, and the turn at a corner moves the lift by one element, forced to be the one whose cube is the real
  unit; read in the lifts, each transition is the quarter-turn between two lifts, a crossing back after
  its crossing is `−1`, and an edge word telescopes to its start's lift around `d` quarter-turns; so the
  arranged loops of an interior vertex that closes once compose the edges' lifted holonomies to the real
  unit, and a lone singular edge has passage period `4` modulo `8`

## §1 — the forty-eight compose as a group

Composition is associative, the real unit is a unit, and the conjugate with its magnitude divided out is
a left inverse, so the forty-eight form a group (`Lv`); a composite of a list is its product
(`composite_eq_prod`).

## §2 — the quarter-turn, its closure, and the corner

`−1` commutes with everything and squares to the real unit (`m1_comm`, `m1_sq`); four quarter-turns are `−1`
(`Q_pow_four`); the corner's lift `ω = −1 + i + j + k` closes in three steps (`ω_cube`); and
`ω⁻¹ · (1+i) · ω⁻¹ · (1+i) = −1` (`the_defect`). An edge's lifted holonomy is `d` quarter-turns against the
closure (`H_eq`), so `d` quarter-turns are it against `−1` (`Q_pow_eq_H`).

## §3 — the lifts of the flags' frames

A lift system by a rule (`liftF`) lifts every positive flag's frame and moves by `ω` under the turn at a
corner (`liftF_spec`). **The corner's lift is forced** (`the_corner_lift_is_forced`): any lift system moves
by some `w` with `w³ = 1` lifting the corner's turn, and of the two lifts of that turn only `ω` has it.

## §4 — the lifted transitions

A positive flag's frame is the turn by its lift (`frame_is_the_lift`). At an interior vertex the transition
across a flag's crossing, read in the flag's lift, is the next flag's lift after the quarter-turn
(`lifted_transition`).

## §5 — the crossing values at a star

A star flag's lifted crossing value is the next lift, the quarter-turn, this lift back (`val'`). The turn at
a corner moves the lift by `ω` (`ghat_rho`), the crossing back is the turn after the passage, and so **a
crossing back after its crossing is `−1`** (`defect_at_the_star`, `defect_at_the_star'`).

## §6 — the value of a word

A word's value composes its crossings' values, later ones after (`wordVal`). Cancelling a crossing against
its crossing back multiplies it by `−1` (`wordVal_cancel`), so `−1` taken once per pair of crossings makes
it invariant under cancellation (`normVal_of_cancels`). A path read back is the path's value reversed up to
`−1` per crossing (`wordVal_back`). **An edge word telescopes** to its start's lift around `d`
quarter-turns (`wordVal_orbit`, `wordVal_faceWord`).

## §7 — one listed flag per edge cycle

Flags one per orbit count the orbits, and their periods sum to the carrier (`one_per_orbit`).

## §8 — the star closes once

A based loop's value is its edge's lifted holonomy, the start's lift carried back along the basing path,
up to `−1` once per basing crossing and once for the closure (`wordVal_loop`). With the arrangement of
`TheStarsExchangesArrangeItsEdgeCycles`, the count `N = 2F`, and `E + F` even:

  > **`the_star_closes_once`** — at an interior vertex that closes once, the edges of the arranged loops,
  > read in reverse, each with its start's lift carried back along its basing path and its passage period
  > as valence, close once in the sense of `TheLiftedHolonomiesAtAVertexCloseOnce.ClosesOnce`;
  > **`the_lone_singular_edge`** — if every edge cycle but one has passage period `4` modulo `8`, so has
  > that one.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles
import RET.Convergence.TheStarsCountingIdentity
import RET.Convergence.TheStarClosesOnceSoItsEdgeWordsCancel
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace RET.Convergence.TheStarsLiftedHolonomiesCloseOnce

open Function Equiv Equiv.Perm
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (HH)
open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub Face)
open RET.Convergence.TheConjugationsThatTurnTheTrinaryAreWholeLevels (mk levelElements act vD vS vB)
open RET.Convergence.TheWholeLevelsDoubleCoverTheTurns (comp comp_closed cpow)
open RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce
  (inv conjBy holLift holLift_mem composite comp_one_left comp_one_right)
open RET.Convergence.TheStarClosesOnceSoItsEdgeWordsCancel (comp_assoc)
open RET.Convergence.TheTurnsAreTheSymmetriesThatKeepTheCornersReading (the_turns_keep_distance)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (Flag MeshGluing sEdge sEdgeM glueFlag)
open RET.Convergence.TheValenceIsThePassagesPeriod (pass)
open RET.Convergence.TheTransitionsAroundAnEdgeComposeToItsQuarterTurns
  (flagMap ref frame eq_frame trans hol hol_frame kappa kappa_is_the_turn_by_one_plus_i)
open RET.Convergence.TheGluingReadsBackThroughTheConjugate (Positive flagSign refSign)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (rhoF rhoInvF rhoF_positive rhoF_cube StarFlag Interior rho sigma passS glued_at)

/-! ## §1 — the forty-eight compose as a group -/

theorem inv_mem : ∀ x ∈ levelElements, inv x ∈ levelElements := by decide

theorem inv_comp : ∀ x ∈ levelElements, comp (inv x) x = mk 1 0 0 0 := by decide

theorem one_mem : mk 1 0 0 0 ∈ levelElements := by decide

/-- The forty-eight whole-level elements. -/
abbrev Lv : Type := {x : HH // x ∈ levelElements}

/-- **F — the forty-eight compose as a group**: composition is associative
(`TheStarClosesOnceSoItsEdgeWordsCancel.comp_assoc`), the real unit is a unit on both sides, and the
conjugate, magnitude divided out, is a left inverse. -/
instance : Group Lv where
  mul a b := ⟨comp a.1 b.1, comp_closed _ a.2 _ b.2⟩
  one := ⟨mk 1 0 0 0, one_mem⟩
  inv a := ⟨inv a.1, inv_mem _ a.2⟩
  mul_assoc a b c := Subtype.ext (comp_assoc a.1 b.1 c.1 a.2 b.2 c.2)
  one_mul a := Subtype.ext (comp_one_left a.1 a.2)
  mul_one a := Subtype.ext (comp_one_right a.1 a.2)
  inv_mul_cancel a := Subtype.ext (inv_comp a.1 a.2)

theorem mul_val (a b : Lv) : (a * b).1 = comp a.1 b.1 := rfl
theorem inv_val (a : Lv) : a⁻¹.1 = inv a.1 := rfl
theorem one_val : (1 : Lv).1 = mk 1 0 0 0 := rfl

/-- **F — a composite of a list is its product.** -/
theorem composite_eq_prod (l : List Lv) : composite (l.map Subtype.val) = l.prod.1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, List.prod_cons, mul_val, ← ih]; rfl

/-! ## §2 — the quarter-turn, its closure, and the corner -/

/-- The lifted quarter-turn about the first axis, `1 + i`. -/
def Q : Lv := ⟨RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.q, by decide⟩

/-- The negative of the real unit. -/
def m1 : Lv := ⟨mk (-1) 0 0 0, by decide⟩

/-- The lift of the turn at a corner, `−1 + i + j + k`. -/
def ω : Lv := ⟨mk (-1) 1 1 1, by decide⟩

theorem m1_comm_mem : ∀ x ∈ levelElements, comp (mk (-1) 0 0 0) x = comp x (mk (-1) 0 0 0) := by
  decide

/-- **F — `−1` commutes with every element.** -/
theorem m1_comm (a : Lv) : m1 * a = a * m1 := Subtype.ext (m1_comm_mem a.1 a.2)

/-- **F — and squares to the real unit.** -/
theorem m1_sq : m1 * m1 = 1 := Subtype.ext (by decide)

theorem Q_pow_val (n : ℕ) : (Q ^ n).1 = cpow RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.q n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ', mul_val, ih]; rfl

/-- **F — four quarter-turns lift to `−1`**: the one-winding closure of a loop around an edge. -/
theorem Q_pow_four : Q ^ 4 = m1 := Subtype.ext (by rw [Q_pow_val]; decide)

/-- **F — the corner's lift closes in three steps.** -/
theorem ω_cube : ω ^ 3 = 1 := Subtype.ext (by
  rw [pow_succ', pow_succ', pow_one, mul_val, mul_val]; decide)

/-- **F — THE DEFECT.** A crossing, the corner's turn back, a crossing, the corner's turn back: `−1`. -/
theorem the_defect : ω⁻¹ * Q * ω⁻¹ * Q = m1 := Subtype.ext (by
  rw [mul_val, mul_val, mul_val, inv_val]; decide)

/-- An edge's lifted holonomy, in the forty-eight. -/
def H (d : ℕ) : Lv := ⟨holLift d, holLift_mem d⟩

/-- **F — it is `d` quarter-turns against the closure.** -/
theorem H_eq (d : ℕ) : H d = Q ^ d * Q ^ 4 :=
  Subtype.ext (by rw [mul_val, Q_pow_val, Q_pow_val]; rfl)

/-- **F — so `d` quarter-turns are the lifted holonomy against `−1`.** -/
theorem Q_pow_eq_H (d : ℕ) : Q ^ d = H d * m1 := by
  rw [H_eq, Q_pow_four, mul_assoc, m1_sq, mul_one]

/-! ## §3 — the lifts of the flags' frames -/

/-- The first lift, among the forty-eight, of the turn carrying the reference flag to a flag. -/
def base (ψ : Flag) : HH :=
  (levelElements.find? (fun x => decide (flagMap (act x) ref = ψ))).getD (mk 1 0 0 0)

/-- **A lift system**, by a rule: at each corner, the lift of the flag whose leg is at the first vertex,
then the corner's lift once and twice for the flags the turn reaches from it. -/
def liftF (φ : Flag) : HH :=
  if φ.2.1.1 = vD then base φ
  else if (rhoInvF φ).2.1.1 = vD then comp (base (rhoInvF φ)) (mk (-1) 1 1 1)
  else comp (base (rhoInvF (rhoInvF φ))) (comp (mk (-1) 1 1 1) (mk (-1) 1 1 1))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 10000 in
/-- **F — the lift system lifts every positive flag's frame, and the turn at a corner moves it by the
corner's lift.** -/
theorem liftF_spec : ∀ φ : Flag, Positive φ →
    liftF φ ∈ levelElements ∧ flagMap (act (liftF φ)) ref = φ ∧
      liftF (rhoF φ) = comp (liftF φ) (mk (-1) 1 1 1) := by
  unfold Positive flagSign refSign; decide +kernel


theorem pow_val (a : Lv) (n : ℕ) : (a ^ n).1 = cpow a.1 n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ', mul_val, ih]; rfl

theorem ref_positive : Positive ref := by unfold Positive flagSign refSign ref; decide

theorem ref_lift : ∀ x ∈ levelElements, flagMap (act x) ref = ref → x = mk 1 0 0 0 ∨ x = mk (-1) 0 0 0 := by
  decide +kernel

theorem corner_lift_cases : ∀ x ∈ [mk 1 0 0 0, mk (-1) 0 0 0], ∀ y ∈ levelElements,
    flagMap (act y) ref = rhoF ref → cpow (comp (inv x) y) 3 = mk 1 0 0 0 →
      comp (inv x) y = mk (-1) 1 1 1 := by
  decide +kernel

/-- **F — THE CORNER'S LIFT IS FORCED.** Any lift system — a lift of every positive flag's frame among the
forty-eight, moved by one element `w` under the turn at a corner — moves it by `ω`: the turn returns after
three steps, so `w³ = 1`, and of the two lifts of the corner's turn only `ω` has that. -/
theorem the_corner_lift_is_forced (g' : Flag → Lv) (w : Lv)
    (h1 : ∀ φ, Positive φ → flagMap (act (g' φ).1) ref = φ)
    (h2 : ∀ φ, Positive φ → g' (rhoF φ) = g' φ * w) : w = ω := by
  have hr := ref_positive
  have hr1 := rhoF_positive _ hr
  have hr2 := rhoF_positive _ hr1
  have e1 := h2 ref hr
  have e2 := h2 _ hr1
  have e3 := h2 _ hr2
  rw [rhoF_cube] at e3
  have hw3 : w ^ 3 = 1 := by
    rw [e2, e1, mul_assoc, mul_assoc] at e3
    have := mul_left_cancel (a := g' ref) (b := w * (w * w)) (c := 1) (by rw [mul_one]; exact e3.symm)
    rw [pow_succ', pow_succ', pow_one]; exact this
  have hw : w = (g' ref)⁻¹ * g' (rhoF ref) := by rw [e1]; group
  have href := ref_lift _ (g' ref).2 (h1 ref hr)
  have hx : (g' ref).1 ∈ [mk 1 0 0 0, mk (-1) 0 0 0] := by
    rcases href with h | h <;> simp [h]
  apply Subtype.ext
  have hc := corner_lift_cases _ hx _ (g' (rhoF ref)).2 (h1 _ hr1)
    (by rw [← inv_val, ← mul_val, ← hw, ← pow_val, hw3]; rfl)
  rw [hw, mul_val, inv_val, hc]; rfl

/-! ## §4 — the lifted transitions -/

/-- **F — a positive flag's frame is the turn by its lift.** -/
theorem frame_is_the_lift (φ : Flag) (hφ : Positive φ) (S : Sub) : frame φ S = act (liftF φ) S := by
  have hk := the_turns_keep_distance _ (liftF_spec φ hφ).1
  have := eq_frame (act (liftF φ)) hk S
  rw [(liftF_spec φ hφ).2.1] at this
  exact this.symm

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-- **F — THE LIFTED TRANSITION.** At an interior vertex, the transition across a flag's crossing — the
gluing after the crossing — read in the flag's lifted frame, is the next flag's lifted frame after the
quarter-turn: the transition is `ĝ(next) · (1 + i) · ĝ(this)⁻¹`, as turns. -/
theorem lifted_transition (hI : Interior G v) (x : StarFlag G v) (S : Sub) :
    trans G x.1 (act (liftF x.1.2) S) = act (liftF (passS hI x).1.2) (act Q.1 S) := by
  have h := hol_frame G x.1 1 (fun i hi => by
    obtain rfl : i = 0 := by omega
    exact glued_at hI x (sEdge x.1.2) rfl) S
  have hpos : Positive (passS hI x).1.2 := (passS hI x).2.1
  rw [frame_is_the_lift _ x.2.1] at h
  have hp : ((pass sEdgeM (glueFlag G))^[1] x.1).2 = (passS hI x).1.2 := rfl
  rw [hp, frame_is_the_lift _ hpos, iterate_one, kappa_is_the_turn_by_one_plus_i] at h
  exact h

/-! ## §5 — the crossing values at a star -/

variable (hI : Interior G v)

/-- A star flag's lift. -/
def ghat (x : StarFlag G v) : Lv := ⟨liftF x.1.2, (liftF_spec _ x.2.1).1⟩

/-- A star flag's **lifted crossing value**: the next flag's lift, the quarter-turn, this flag's lift
back. -/
noncomputable def val' (x : StarFlag G v) : Lv := ghat (passS hI x) * Q * (ghat x)⁻¹

omit [DecidableEq M] in
theorem ghat_rho (x : StarFlag G v) : ghat (rho (G := G) v x) = ghat x * ω :=
  Subtype.ext (liftF_spec x.1.2 x.2.1).2.2

omit [DecidableEq M] in
theorem ghat_rho_inv (x : StarFlag G v) : ghat ((rho (G := G) v)⁻¹ x) = ghat x * ω⁻¹ := by
  have h := ghat_rho ((rho (G := G) v)⁻¹ x)
  rw [show (rho (G := G) v) ((rho (G := G) v)⁻¹ x) = x by simp] at h
  rw [h]; group

theorem pass_sigma (x : StarFlag G v) : passS hI (sigma hI x) = (rho (G := G) v)⁻¹ x := by
  have h := RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.sigma_sigma hI x
  rw [Perm.eq_inv_iff_eq]
  exact h

/-- **F — A CROSSING BACK AFTER ITS CROSSING IS `−1`.** -/
theorem defect_at_the_star (x : StarFlag G v) : val' hI (sigma hI x) * val' hI x = m1 := by
  unfold val'
  rw [pass_sigma, ghat_rho_inv]
  have hs : ghat (sigma hI x) = ghat (passS hI x) * ω := ghat_rho (passS hI x)
  rw [hs]
  have key : ghat x * ω⁻¹ * Q * (ghat (passS hI x) * ω)⁻¹ * (ghat (passS hI x) * Q * (ghat x)⁻¹) =
      ghat x * (ω⁻¹ * Q * ω⁻¹ * Q) * (ghat x)⁻¹ := by group
  rw [key, the_defect, ← m1_comm, mul_assoc, mul_inv_cancel, mul_one]

/-- **F — and a crossing after its crossing back.** -/
theorem defect_at_the_star' (x : StarFlag G v) : val' hI x * val' hI (sigma hI x) = m1 := by
  have := defect_at_the_star hI (sigma hI x)
  rwa [RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.sigma_sigma] at this

/-! ## §6 — the value of a word -/

open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles (CancelStep Cancels back path_then_back)

/-- The **value of a word**: its crossings' lifted values, the later ones composed after. -/
noncomputable def wordVal (w : List (StarFlag G v)) : Lv := (w.reverse.map (val' hI)).prod

theorem wordVal_nil : wordVal hI [] = 1 := rfl

theorem wordVal_append (u w : List (StarFlag G v)) : wordVal hI (u ++ w) = wordVal hI w * wordVal hI u := by
  unfold wordVal; rw [List.reverse_append, List.map_append, List.prod_append]

theorem wordVal_pair (x : StarFlag G v) : wordVal hI [x, sigma hI x] = m1 := by
  unfold wordVal
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact defect_at_the_star hI x

theorem m1_commute (a : Lv) : Commute m1 a := m1_comm a

theorem m1_inv : m1⁻¹ = m1 := inv_eq_of_mul_eq_one_right m1_sq

theorem m1_pow_two_mul (k : ℕ) : m1 ^ (2 * k) = 1 := by rw [pow_mul, sq, m1_sq, one_pow]

/-- **F — cancelling a crossing against its crossing back multiplies the value by `−1`.** -/
theorem wordVal_cancel (l₁ l₂ : List (StarFlag G v)) (x : StarFlag G v) :
    wordVal hI (l₁ ++ x :: sigma hI x :: l₂) = m1 * wordVal hI (l₁ ++ l₂) := by
  rw [show l₁ ++ x :: sigma hI x :: l₂ = l₁ ++ ([x, sigma hI x] ++ l₂) by simp,
    wordVal_append, wordVal_append, wordVal_append, wordVal_pair, ← m1_comm, mul_assoc]

/-- A word's value with `−1` taken once per pair of its crossings. -/
noncomputable def normVal (w : List (StarFlag G v)) : Lv := m1 ^ (w.length / 2) * wordVal hI w

/-- **F — CANCELLATION KEEPS THE NORMALISED VALUE.** -/
theorem normVal_of_cancels {u w : List (StarFlag G v)} (h : Cancels (sigma hI : StarFlag G v → StarFlag G v) u w) :
    normVal hI u = normVal hI w := by
  induction h with
  | rel u w hs =>
      obtain ⟨l₁, l₂, x⟩ := hs
      unfold normVal
      rw [wordVal_cancel]
      have hl : (l₁ ++ x :: sigma hI x :: l₂).length / 2 = (l₁ ++ l₂).length / 2 + 1 := by
        simp only [List.length_append, List.length_cons]; omega
      rw [hl, pow_succ, mul_assoc, ← mul_assoc m1 m1, m1_sq, one_mul]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **F — a path read back is the path's value reversed, up to `−1` per crossing.** -/
theorem wordVal_back (P : List (StarFlag G v)) :
    wordVal hI (back (sigma hI : StarFlag G v → StarFlag G v) P) = m1 ^ P.length * (wordVal hI P)⁻¹ := by
  have h := normVal_of_cancels hI (path_then_back
    (RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.sigma_sigma hI) P)
  unfold normVal at h
  rw [wordVal_nil, mul_one, wordVal_append] at h
  have hlen : (P ++ back (sigma hI : StarFlag G v → StarFlag G v) P).length / 2 = P.length := by
    simp [back]; omega
  rw [hlen] at h
  simp only [List.length_nil, Nat.zero_div, pow_zero] at h
  have h2 := eq_inv_of_mul_eq_one_right h
  rw [← inv_pow, m1_inv] at h2
  exact eq_mul_inv_of_mul_eq h2

/-- **F — THE EDGE WORD TELESCOPES**: its value is the start's lift, `d` quarter-turns, the start's lift
back. -/
theorem wordVal_orbit (x : StarFlag G v) (n : ℕ) :
    wordVal hI ((List.range n).map fun i => (passS hI)^[i] x) =
      ghat ((passS hI)^[n] x) * Q ^ n * (ghat x)⁻¹ := by
  induction n with
  | zero => simp [wordVal]
  | succ n ih =>
      rw [List.range_succ, List.map_append, wordVal_append, ih]
      unfold wordVal
      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.prod_cons, List.prod_nil, mul_one]
      unfold val'
      rw [iterate_succ_apply', pow_succ']
      simp only [mul_assoc, inv_mul_cancel_left]

theorem wordVal_faceWord (x : StarFlag G v) :
    wordVal hI (RET.Convergence.TheStarsLoopsReturnIntoTheAmbient.faceWord hI x) =
      ghat x * Q ^ minimalPeriod (passS hI) x * (ghat x)⁻¹ := by
  rw [RET.Convergence.TheStarsLoopsReturnIntoTheAmbient.faceWord, wordVal_orbit, iterate_minimalPeriod]


/-! ## §7 — one listed flag per edge cycle counts the edge cycles and the flags -/

section count

open RET.Convergence.TheExchangesThatConnectMustReturn (cyc parts part part_eq_iff mem_part sameCycle_equivalence)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **F — flags one per orbit count the orbits, and their periods sum to the carrier.** -/
theorem one_per_orbit (π : Perm X) (ys : List X) (hap : ys.Pairwise fun a b => ¬ SameCycle π a b)
    (hcov : ∀ z, ∃ y ∈ ys, SameCycle π y z) :
    ys.length = cyc π ∧ (ys.map (minimalPeriod π)).sum = Fintype.card X := by
  have hE := sameCycle_equivalence π
  have hnd : (ys.map (part (SameCycle π))).Nodup := by
    apply List.Pairwise.map _ _ hap
    intro a b hab he
    exact hab ((part_eq_iff hE a b).mp he)
  have hset : (ys.map (part (SameCycle π))).toFinset = Finset.univ.image (part (SameCycle π)) := by
    ext P
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, -, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hcov z
      exact ⟨y, hy, (part_eq_iff hE y z).mpr hyz⟩
  constructor
  · rw [← List.length_map (f := part (SameCycle π)), ← List.toFinset_card_of_nodup hnd, hset]; rfl
  · have h1 : (ys.map (minimalPeriod π)) = ((ys.map (part (SameCycle π))).map Finset.card) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro y _
      exact (RET.Convergence.TheStarsCountingIdentity.part_card_eq_minimalPeriod π y).symm
    rw [h1, ← List.sum_toFinset _ hnd, hset]
    exact RET.Convergence.TheStarsCountingIdentity.sum_card_parts hE

end count

/-! ## §8 — the based loops, and the star closing once -/

open RET.Convergence.TheExchangesThatConnectMustReturn (cyc)
open RET.Convergence.TheStarsLoopsReturnIntoTheAmbient (faceWord)

/-- The **based loop** of a listed flag: its basing path, its edge word once round, the return. -/
noncomputable def loop (e : List (StarFlag G v) × StarFlag G v) : List (StarFlag G v) :=
  e.1 ++ faceWord hI e.2 ++ back (sigma hI : StarFlag G v → StarFlag G v) e.1

/-- The **frame** of a listed flag's edge: its start's lift, carried back along its basing path. -/
noncomputable def frameOf (e : List (StarFlag G v) × StarFlag G v) : Lv := (wordVal hI e.1)⁻¹ * ghat e.2

/-- A listed flag's **edge**: its frame and its passage period. -/
noncomputable def edgeOf (e : List (StarFlag G v) × StarFlag G v) :
    RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.Edge :=
  ⟨(frameOf hI e).1, (frameOf hI e).2, minimalPeriod (passS hI) e.2⟩

/-- The edge's lifted holonomy, in the forty-eight. -/
noncomputable def liftOf (e : List (StarFlag G v) × StarFlag G v) : Lv :=
  frameOf hI e * H (minimalPeriod (passS hI) e.2) * (frameOf hI e)⁻¹

theorem H_val (d : ℕ) : (H d).1 = holLift d := rfl

theorem edgeOf_lift (e : List (StarFlag G v) × StarFlag G v) :
    (edgeOf hI e).lift = (liftOf hI e).1 := by
  unfold liftOf
  rw [mul_val, mul_val, inv_val, H_val]
  show conjBy (frameOf hI e).1 (holLift (minimalPeriod (passS hI) e.2)) = _
  unfold conjBy; rfl

theorem central_mid (a b c : Lv) : a * (b * m1) * c = m1 * (a * b * c) := by
  rw [← m1_comm b, ← mul_assoc a m1 b, ← m1_comm a]; simp only [mul_assoc]

/-- **F — A BASED LOOP'S VALUE IS ITS EDGE'S LIFTED HOLONOMY**, up to `−1` once per basing crossing and
once for the closure. -/
theorem wordVal_loop (e : List (StarFlag G v) × StarFlag G v) :
    wordVal hI (loop hI e) = m1 ^ (e.1.length + 1) * liftOf hI e := by
  unfold loop liftOf frameOf
  rw [wordVal_append, wordVal_append, wordVal_back, wordVal_faceWord, Q_pow_eq_H]
  have key : m1 ^ e.1.length * (wordVal hI e.1)⁻¹ *
      (ghat e.2 * (H (minimalPeriod (passS hI) e.2) * m1) * (ghat e.2)⁻¹ * wordVal hI e.1) =
      m1 ^ e.1.length * ((wordVal hI e.1)⁻¹ *
        (ghat e.2 * (H (minimalPeriod (passS hI) e.2) * m1) * (ghat e.2)⁻¹) * wordVal hI e.1) := by
    group
  rw [key, central_mid, ← mul_assoc ((wordVal hI e.1)⁻¹) m1, ← m1_comm, pow_succ]
  group

theorem wordVal_flatMap (xs : List (List (StarFlag G v) × StarFlag G v)) :
    wordVal hI (xs.flatMap (loop hI)) = (xs.reverse.map fun e => wordVal hI (loop hI e)).prod := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
      rw [List.flatMap_cons, wordVal_append, ih, List.reverse_cons, List.map_append, List.prod_append]
      simp

theorem prod_central {α : Type*} (l : List α) (k : α → ℕ) (a : α → Lv) :
    (l.map fun e => m1 ^ k e * a e).prod = m1 ^ (l.map k).sum * (l.map a).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.prod_cons,
        pow_add]
      have hc : Commute (a e) (m1 ^ (l.map k).sum) := ((m1_commute (a e)).pow_left _).symm
      rw [mul_assoc, ← mul_assoc (a e), hc.eq]; simp only [mul_assoc]

theorem loop_length (e : List (StarFlag G v) × StarFlag G v) :
    (loop hI e).length = 2 * e.1.length + minimalPeriod (passS hI) e.2 := by
  simp [loop, faceWord, back]; omega

theorem flatMap_loop_length (xs : List (List (StarFlag G v) × StarFlag G v)) :
    (xs.flatMap (loop hI)).length =
      2 * (xs.map fun e => e.1.length).sum + (xs.map fun e => minimalPeriod (passS hI) e.2).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, loop_length]
      simp only [List.map_cons, List.sum_cons]; ring

theorem sum_succ_map {α : Type*} (xs : List α) (k : α → ℕ) :
    (xs.map fun e => k e + 1).sum = (xs.map k).sum + xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih]; ring

/-- **F — THE STAR CLOSES ONCE.** At an interior vertex that closes once, list the based edge cycles
arranged by the exchanges; read in reverse, each edge with its start's lift carried back along its basing
path and its passage period as valence, their lifted holonomies compose to the real unit. -/
theorem the_star_closes_once (hc : RET.Convergence.TheStarsLoopsReturnIntoTheAmbient.ClosesOnce hI) :
    ∃ xs : List (List (StarFlag G v) × StarFlag G v),
      (xs.Pairwise fun e f => ¬ SameCycle (passS hI) e.2 f.2) ∧
      (∀ z, ∃ e ∈ xs, SameCycle (passS hI) e.2 z) ∧
      RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.ClosesOnce (xs.reverse.map (edgeOf hI)) := by
  obtain ⟨xs, hap, hcov, hnull⟩ :=
    RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles.the_star_arrangement hI hc
  refine ⟨xs, hap, hcov, ?_⟩
  -- the counts
  have hap' : (xs.map Prod.snd).Pairwise fun a b => ¬ SameCycle (passS hI) a b :=
    List.Pairwise.map _ (fun _ _ h => h) hap
  have hcov' : ∀ z, ∃ y ∈ xs.map Prod.snd, SameCycle (passS hI) y z := by
    intro z; obtain ⟨e, he, h⟩ := hcov z; exact ⟨e.2, List.mem_map_of_mem he, h⟩
  obtain ⟨hE, hD⟩ := one_per_orbit (passS hI) _ hap' hcov'
  rw [List.length_map] at hE
  rw [List.map_map] at hD
  obtain ⟨-, h2, -⟩ := RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo.the_star_count hI
  have hEF := RET.Convergence.TheStarsCountingIdentity.passages_and_crossings_back_are_even hI hc
  -- the arrangement's normalised value is the empty word's
  have hN := normVal_of_cancels hI hnull
  have hw : xs.flatMap (fun e => e.1 ++ faceWord hI e.2 ++
      back (sigma hI : StarFlag G v → StarFlag G v) e.1) = xs.flatMap (loop hI) := rfl
  rw [hw] at hN
  unfold normVal at hN
  rw [wordVal_flatMap, wordVal_nil, mul_one, List.length_nil, Nat.zero_div, pow_zero] at hN
  rw [List.map_congr_left (fun e _ => wordVal_loop hI e), prod_central, List.map_reverse,
    List.sum_reverse] at hN
  have hlen := flatMap_loop_length hI xs
  have hsum := sum_succ_map xs (fun e => e.1.length)
  rw [hlen, hsum] at hN
  have hD' : (xs.map fun e => minimalPeriod (passS hI) e.2).sum = 2 * cyc (sigma hI) := by
    rw [← h2]; exact hD
  rw [hD', hE] at hN
  -- collect the powers of `−1`
  set B := (xs.map fun e => e.1.length).sum
  set Pr := (xs.reverse.map (liftOf hI)).prod
  have hpow : (2 * B + 2 * cyc (sigma hI)) / 2 = B + cyc (sigma hI) := by omega
  rw [hpow, ← mul_assoc, ← pow_add] at hN
  obtain ⟨k, hk⟩ := hEF
  have hexp : B + cyc (sigma hI) + (B + cyc (passS hI)) = 2 * (B + k) := by omega
  rw [hexp, m1_pow_two_mul, one_mul] at hN
  -- read off the shipped statement
  unfold RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.ClosesOnce
  have hmap : (xs.reverse.map (edgeOf hI)).map
      RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.Edge.lift =
      (xs.reverse.map (liftOf hI)).map Subtype.val := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left (fun e _ => edgeOf_lift hI e)
  rw [hmap, composite_eq_prod, show (xs.reverse.map (liftOf hI)).prod = Pr from rfl, hN]
  rfl


open RET.Convergence.TheStarsExchangesArrangeItsEdgeCycles (sameCycle_iff_iterate mem_periodicPts_perm)

/-- **F — THE LONE SINGULAR EDGE.** At an interior vertex that closes once, if every edge cycle but one has
passage period `4` modulo `8`, so has that one. -/
theorem the_lone_singular_edge (hc : RET.Convergence.TheStarsLoopsReturnIntoTheAmbient.ClosesOnce hI)
    (x₀ : StarFlag G v)
    (hothers : ∀ y, ¬ SameCycle (passS hI) x₀ y → minimalPeriod (passS hI) y % 8 = 4) :
    minimalPeriod (passS hI) x₀ % 8 = 4 := by
  obtain ⟨xs, hap, hcov, hcl⟩ := the_star_closes_once hI hc
  obtain ⟨e₀, he₀, h0⟩ := hcov x₀
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_reverse.mpr he₀)
  have hpw : xs.reverse.Pairwise (fun e f => ¬ SameCycle (passS hI) e.2 f.2) := by
    rw [List.pairwise_reverse]; exact hap.imp (fun h h' => h h'.symm)
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨-, ⟨hpost, -⟩, hpre⟩ := hpw
  rw [hsplit, List.map_append, List.map_cons] at hcl
  have hv := RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.the_lone_edge_valence _ _ _ hcl
    (fun f hf => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact hothers e.2 (fun h => hpre e he e₀ List.mem_cons_self (h0.trans h).symm))
    (fun f hf => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      exact hothers e.2 (fun h => hpost e he (h0.trans h)))
  have hper : minimalPeriod (passS hI) e₀.2 = minimalPeriod (passS hI) x₀ := by
    obtain ⟨i, -, rfl⟩ := (sameCycle_iff_iterate (passS hI) e₀.2 x₀).mp h0
    exact (minimalPeriod_apply_iterate (mem_periodicPts_perm _ _) i).symm
  rw [← hper]; exact hv


/-! ## §9 — capstone -/

/-- **F (capstone) — the star's lifted holonomies close once.**

(i) The corner's lift closes in three steps, four quarter-turns are `−1`, and a crossing, the corner back,
a crossing, the corner back is `−1`.
(ii) Any lift system of the positive flags' frames moves by `ω` under the turn at a corner.
(iii) At an interior vertex each transition, read in the lifts, is the quarter-turn between them.
(iv) At an interior vertex that closes once, the arranged edges' lifted holonomies compose to the real unit,
and a lone singular edge has passage period `4` modulo `8`. -/
theorem the_stars_lifted_holonomies_close_once :
    (ω ^ 3 = 1 ∧ Q ^ 4 = m1 ∧ ω⁻¹ * Q * ω⁻¹ * Q = m1) ∧
    (∀ (g' : Flag → Lv) (w : Lv), (∀ φ, Positive φ → flagMap (act (g' φ).1) ref = φ) →
      (∀ φ, Positive φ → g' (rhoF φ) = g' φ * w) → w = ω) ∧
    (∀ (x : StarFlag G v) (S : Sub),
      trans G x.1 (act (liftF x.1.2) S) = act (liftF (passS hI x).1.2) (act Q.1 S)) ∧
    (RET.Convergence.TheStarsLoopsReturnIntoTheAmbient.ClosesOnce hI →
      (∃ xs : List (List (StarFlag G v) × StarFlag G v),
        (xs.Pairwise fun e f => ¬ SameCycle (passS hI) e.2 f.2) ∧
        (∀ z, ∃ e ∈ xs, SameCycle (passS hI) e.2 z) ∧
        RET.Convergence.TheLiftedHolonomiesAtAVertexCloseOnce.ClosesOnce (xs.reverse.map (edgeOf hI))) ∧
      ∀ x₀ : StarFlag G v, (∀ y, ¬ SameCycle (passS hI) x₀ y → minimalPeriod (passS hI) y % 8 = 4) →
        minimalPeriod (passS hI) x₀ % 8 = 4) :=
  ⟨⟨ω_cube, Q_pow_four, the_defect⟩, the_corner_lift_is_forced, lifted_transition hI,
   fun hc => ⟨the_star_closes_once hI hc, fun x₀ h => the_lone_singular_edge hI hc x₀ h⟩⟩

/-! ## Axiom footprint -/

#print axioms inv_mem
#print axioms inv_comp
#print axioms composite_eq_prod
#print axioms m1_comm
#print axioms m1_sq
#print axioms Q_pow_val
#print axioms Q_pow_four
#print axioms ω_cube
#print axioms the_defect
#print axioms H_eq
#print axioms Q_pow_eq_H
#print axioms liftF_spec
#print axioms pow_val
#print axioms ref_lift
#print axioms corner_lift_cases
#print axioms the_corner_lift_is_forced
#print axioms frame_is_the_lift
#print axioms lifted_transition
#print axioms ghat_rho
#print axioms ghat_rho_inv
#print axioms pass_sigma
#print axioms defect_at_the_star
#print axioms defect_at_the_star'
#print axioms wordVal_append
#print axioms wordVal_pair
#print axioms wordVal_cancel
#print axioms normVal_of_cancels
#print axioms wordVal_back
#print axioms wordVal_orbit
#print axioms wordVal_faceWord
#print axioms one_per_orbit
#print axioms edgeOf_lift
#print axioms central_mid
#print axioms wordVal_loop
#print axioms wordVal_flatMap
#print axioms prod_central
#print axioms loop_length
#print axioms flatMap_loop_length
#print axioms the_star_closes_once
#print axioms the_lone_singular_edge
#print axioms the_stars_lifted_holonomies_close_once

end RET.Convergence.TheStarsLiftedHolonomiesCloseOnce
