/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDeSitterThreeIsTheAmbientsViewCount — the ambient's content is shared across the views it is
  related to; in the complete skeleton those are the three trinary vertices; each view is reached by
  one coupling, and a coupling is a cycle, so a view's share is the reading of its cycle — the forward
  face and its return — at the one rate, hence the square of that rate; no view is privileged, so the
  shares are equal; hence the rollout rate on one view satisfies `H² = Λ/3`, and the ambient content is
  three horizons

## §1 — the ambient's views

The architecture's skeleton is complete (`CA0SkeletonIsTetrahedron.skeleton_complete`), so the
vertices the ambient `A` is related to are exactly the other three (`mem_views_iff`,
`views_eq`): `D`, `B`, `S`. Their number is `3` (`viewCount_eq`), every vertex has that many partners
(`every_vertex_has_three_partners`), and the ordered related pairs number `4 · 3 = 12`
(`ordered_pairs_are_four_times_three`).

## §2 — a view's share is the reading of its cycle

Each view is reached from the ambient by exactly one granular-ambient coupling, `σ_T`
(`one_granular_coupling_per_view`), whose forward face runs `A → T` and whose return face — its mirror
edge — runs `T → A` (`sigma_is_a_cycle`). The coupling is that cycle, and a view's share is its
reading: the forward face's multiplier times the return face's.

The forward face is the half-turn `outwardAt ℓ = −e^ℓ` (`CouplingOutwardLegInstantiation`). The return
face is its reversal, and reversal acts on the phase register — it conjugates — while the rate is the
modulus, which conjugation preserves (`reversal_preserves_the_rate`). So the two faces read at one
rate (`the_faces_read_at_one_rate`); the half-turn is in fact its own reversal
(`returnFace_eq_forwardFace`). The cycle is two half-turns, which is one full return,
`downwardAt ℓ = e^{2ℓ}` (`viewCycle_eq`, from `outwardAt_sq`), and the share is the square of the
face rate (`viewShare_eq_sq`).

## §3 — no view is privileged

A log-rate on the views is **unprivileged** when relabelling the vertices by any permutation fixing `A`
leaves it unchanged (`Unprivileged`). Such a rate is the same on every view
(`uniform_of_unprivileged`): the swap of two views fixes `A`. Constant rates satisfy the condition
(`const_unprivileged`) and a rate distinguishing `D` from `B` does not (`refutes_a_privileged_view`).

## §4 — the split, and the clock

With the shares uniform, the total over the views is the view count times one view's share
(`total_is_viewCount_shares`). The ambient content at depth `d` is `Λ(d)`
(`LambdaDepthRunning.lambdaOfDepth 0 d`). The **per-view rate** `perViewRate d = √(Λ(d)/viewCount)`
has closed form `2√π·φ^{−d}` (`perViewRate_eq`) and square `Λ(d)/3`
(`perViewRate_sq_is_lambda_over_three`); it is the face rate of every unprivileged cycle reading whose
view shares total `Λ(d)` (`the_per_view_rate_is_forced`), and one such reading exists
(`the_per_view_rate_is_realized`).

## §5 — the content is three horizons

The ambient content is `universalK = viewCount · cardyExponentCoeff 24`, which is `3 · 4π = 12π`
(`ambientContent_eq_12pi`); `Λ(d)` is that content times `φ^{−2d}` (`lambda_is_the_content_run_down`);
and one view's share is `4π·φ^{−2d}`, one horizon (`one_view_share_is_one_horizon`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.CA0SkeletonIsTetrahedron
import RET.Convergence.CA0MirrorGraph
import RET.Convergence.CouplingOutwardLegInstantiation
import RET.Convergence.LambdaDepthRunning
import RET.Convergence.NFactorCardyEInvariant
import RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices
import RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheDeSitterThreeIsTheAmbientsViewCount

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Convergence.CA0SkeletonIsTetrahedron (Adj skeleton_complete)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)
open RET.Convergence.CA0TwentyTwoBridge (bridge)
open RET.Foundations.GroundedRoutes.CA0.TheoremProper (couplingToClass)
open RET.Convergence.CouplingOutwardLegInstantiation (outwardAt downwardAt outwardAt_eq outwardAt_sq)
open RET.Convergence.LambdaDepthRunning (lambdaOfDepth lambdaOfDepth_pos baseline_ambient phi_pos)
open RET.Convergence.UnisonAndNDepth (phi)
open RET.Convergence.NFactorCardyEInvariant (cardyExponentCoeff cardyExponentCoeff_24)
open RET.Convergence.TheDeSitterConstantIsTheAmbientsOwnContent (universalK universalK_eq_12pi)

/-! ## §1 — the ambient's views -/

/-! The views and their count live upstream, in `TheAmbientsViewsAreTheOtherThreeVertices`: nothing in
them reads a depth, and the de Sitter constant and `Λ`'s running both consume them. They are
re-exported here under their original names. -/
export RET.Convergence.TheAmbientsViewsAreTheOtherThreeVertices
  (views mem_views_iff views_eq viewCount_eq every_vertex_has_three_partners
   ordered_pairs_are_four_times_three viewCount_real)

/-! ## §2 — a view's share is the reading of its cycle -/

/-- **F — each view is reached from the ambient by exactly one granular-ambient coupling.** -/
theorem one_granular_coupling_per_view :
    ∀ T : Vertex, T ≠ Vertex.A →
      (Finset.univ.filter fun e : EdgeLabel =>
        endpoints e = (Vertex.A, T) ∧ couplingToClass (bridge e) = .granularAmbient).card = 1 := by
  decide

/-- **F — that coupling is a cycle: its forward face runs `A → T` and its return face `T → A`.** -/
theorem sigma_is_a_cycle :
    (endpoints .sigma_D = (Vertex.A, Vertex.D) ∧ mirrorEndpoints .sigma_D = (Vertex.D, Vertex.A)) ∧
    (endpoints .sigma_B = (Vertex.A, Vertex.B) ∧ mirrorEndpoints .sigma_B = (Vertex.B, Vertex.A)) ∧
    (endpoints .sigma_S = (Vertex.A, Vertex.S) ∧ mirrorEndpoints .sigma_S = (Vertex.S, Vertex.A)) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The **forward face** at log-rate `ℓ`: the half-turn. -/
noncomputable def forwardFace (ℓ : ℝ) : ℂ := outwardAt ℓ

/-- The **return face**: the forward face reversed, which conjugates its phase. -/
noncomputable def returnFace (ℓ : ℝ) : ℂ := (starRingEnd ℂ) (forwardFace ℓ)

/-- **F — reversal preserves the rate.** The rate is the modulus, and conjugation acts on the phase
register alone. -/
theorem reversal_preserves_the_rate (z : ℂ) : ‖(starRingEnd ℂ) z‖ = ‖z‖ := Complex.norm_conj z

/-- **F — the forward face's rate is `e^ℓ`.** -/
theorem forwardFace_rate (ℓ : ℝ) : ‖forwardFace ℓ‖ = Real.exp ℓ := by
  unfold forwardFace
  rw [outwardAt_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos ℓ)]

/-- **F — THE TWO FACES READ AT ONE RATE.** -/
theorem the_faces_read_at_one_rate (ℓ : ℝ) : ‖returnFace ℓ‖ = ‖forwardFace ℓ‖ :=
  reversal_preserves_the_rate _

/-- **F — the half-turn is its own reversal.** -/
theorem returnFace_eq_forwardFace (ℓ : ℝ) : returnFace ℓ = forwardFace ℓ := by
  unfold returnFace forwardFace
  rw [outwardAt_eq, map_neg, Complex.conj_ofReal]

/-- The **view's cycle**: the forward face followed by its return. -/
noncomputable def viewCycle (ℓ : ℝ) : ℂ := forwardFace ℓ * returnFace ℓ

/-- **F — the cycle is two half-turns, which is one full return.** -/
theorem viewCycle_eq (ℓ : ℝ) : viewCycle ℓ = downwardAt ℓ := by
  unfold viewCycle
  rw [returnFace_eq_forwardFace, ← sq]
  exact outwardAt_sq ℓ

/-- The **share a view receives**: the rate of its cycle's reading, at the view's log-rate. -/
noncomputable def viewShare (ℓ : Vertex → ℝ) (T : Vertex) : ℝ := ‖viewCycle (ℓ T)‖

/-- **F — the share is the product of the two faces' rates.** -/
theorem viewShare_is_the_product_of_the_faces (ℓ : Vertex → ℝ) (T : Vertex) :
    viewShare ℓ T = ‖forwardFace (ℓ T)‖ * ‖returnFace (ℓ T)‖ := by
  unfold viewShare viewCycle
  exact norm_mul _ _

/-- **F — A VIEW'S SHARE IS THE SQUARE OF ITS FACE RATE.** -/
theorem viewShare_eq_sq (ℓ : Vertex → ℝ) (T : Vertex) :
    viewShare ℓ T = Real.exp (ℓ T) ^ 2 := by
  rw [viewShare_is_the_product_of_the_faces, the_faces_read_at_one_rate, forwardFace_rate, sq]

/-! ## §3 — no view is privileged -/

/-- A log-rate on the views is **unprivileged** when every relabelling of the vertices that fixes the
ambient leaves it unchanged. -/
def Unprivileged (ℓ : Vertex → ℝ) : Prop :=
  ∀ σ : Equiv.Perm Vertex, σ Vertex.A = Vertex.A → ∀ T, ℓ (σ T) = ℓ T

/-- **F — AN UNPRIVILEGED RATE IS THE SAME ON EVERY VIEW.** The swap of two views fixes the ambient. -/
theorem uniform_of_unprivileged (ℓ : Vertex → ℝ) (h : Unprivileged ℓ) (u v : Vertex)
    (hu : u ≠ Vertex.A) (hv : v ≠ Vertex.A) : ℓ u = ℓ v := by
  have hfix : Equiv.swap u v Vertex.A = Vertex.A := Equiv.swap_apply_of_ne_of_ne hu.symm hv.symm
  have hs := h (Equiv.swap u v) hfix u
  rw [Equiv.swap_apply_left] at hs
  exact hs.symm

/-- **F — constant rates are unprivileged.** -/
theorem const_unprivileged (c : ℝ) : Unprivileged (fun _ => c) := fun _ _ _ => rfl

/-- **F — a rate distinguishing two views is not.** -/
theorem refutes_a_privileged_view (ℓ : Vertex → ℝ) (h : ℓ Vertex.D ≠ ℓ Vertex.B) :
    ¬ Unprivileged ℓ :=
  fun hu => h (uniform_of_unprivileged ℓ hu Vertex.D Vertex.B (by decide) (by decide))

/-! ## §4 — the split, and the clock -/

/-- **F — THE TOTAL IS THE VIEW COUNT TIMES ONE VIEW'S SHARE.** -/
theorem total_is_viewCount_shares (ℓ : Vertex → ℝ) (hℓ : Unprivileged ℓ) (T : Vertex)
    (hT : T ≠ Vertex.A) :
    ∑ U ∈ views, viewShare ℓ U = (views.card : ℝ) * Real.exp (ℓ T) ^ 2 := by
  rw [Finset.sum_congr rfl (fun U hU => by
      rw [viewShare_eq_sq, uniform_of_unprivileged ℓ hℓ U T ((mem_views_iff U).mp hU) hT]),
    Finset.sum_const, nsmul_eq_mul]

/-- The **per-view rate** at depth `d`: the positive rate whose square is one view's share of the
ambient content `Λ(d)`. -/
noncomputable def perViewRate (d : ℝ) : ℝ := Real.sqrt (lambdaOfDepth 0 d / views.card)

theorem perViewRate_nonneg (d : ℝ) : 0 ≤ perViewRate d := Real.sqrt_nonneg _

theorem lambda_over_count_nonneg (d : ℝ) : 0 ≤ lambdaOfDepth 0 d / views.card :=
  div_nonneg (lambdaOfDepth_pos 0 d).le (by positivity)

/-- **F — its square is one view's share.** -/
theorem perViewRate_sq (d : ℝ) : perViewRate d ^ 2 = lambdaOfDepth 0 d / views.card :=
  Real.sq_sqrt (lambda_over_count_nonneg d)

/-- **F — `H² = Λ/3`.** -/
theorem perViewRate_sq_is_lambda_over_three (d : ℝ) :
    perViewRate d ^ 2 = lambdaOfDepth 0 d / 3 := by
  rw [perViewRate_sq, viewCount_real]

/-- **F — the closed form: `perViewRate d = 2√π·φ^{−d}`.** -/
theorem perViewRate_eq (d : ℝ) :
    perViewRate d = 2 * Real.sqrt Real.pi * Real.exp (-d * Real.log phi) := by
  have hnn : 0 ≤ 2 * Real.sqrt Real.pi * Real.exp (-d * Real.log phi) := by positivity
  have hsq : (2 * Real.sqrt Real.pi * Real.exp (-d * Real.log phi)) ^ 2
      = lambdaOfDepth 0 d / views.card := by
    rw [baseline_ambient, viewCount_real]
    have hπ : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have he : Real.exp (-d * Real.log phi) ^ 2 = Real.exp (-(2 * d * Real.log phi)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc (2 * Real.sqrt Real.pi * Real.exp (-d * Real.log phi)) ^ 2
        = 4 * Real.sqrt Real.pi ^ 2 * Real.exp (-d * Real.log phi) ^ 2 := by ring
      _ = 12 * Real.pi * Real.exp (-(2 * d * Real.log phi)) / 3 := by rw [hπ, he]; ring
  unfold perViewRate
  rw [← hsq, Real.sqrt_sq hnn]

/-- **F — the per-view rate is positive.** -/
theorem perViewRate_pos (d : ℝ) : 0 < perViewRate d := by
  rw [perViewRate_eq]; positivity

/-- **F — THE PER-VIEW RATE IS FORCED.** For any unprivileged cycle reading whose view shares total
the ambient content `Λ(d)`, the face rate on every view is the per-view rate. -/
theorem the_per_view_rate_is_forced (d : ℝ) (ℓ : Vertex → ℝ) (hℓ : Unprivileged ℓ)
    (htot : ∑ U ∈ views, viewShare ℓ U = lambdaOfDepth 0 d) (T : Vertex) (hT : T ≠ Vertex.A) :
    Real.exp (ℓ T) = perViewRate d := by
  have h := total_is_viewCount_shares ℓ hℓ T hT
  rw [htot] at h
  have hc : (views.card : ℝ) ≠ 0 := by rw [viewCount_real]; norm_num
  have hsq : Real.exp (ℓ T) ^ 2 = lambdaOfDepth 0 d / views.card := by
    rw [eq_div_iff hc, h]; ring
  unfold perViewRate
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]

/-- **F — and it is realized.** The constant log-rate `log (perViewRate d)` is unprivileged, and its
view shares total `Λ(d)`. -/
theorem the_per_view_rate_is_realized (d : ℝ) :
    Unprivileged (fun _ => Real.log (perViewRate d)) ∧
    ∑ U ∈ views, viewShare (fun _ => Real.log (perViewRate d)) U = lambdaOfDepth 0 d := by
  refine ⟨const_unprivileged _, ?_⟩
  rw [total_is_viewCount_shares _ (const_unprivileged _) Vertex.D (by decide),
    Real.exp_log (perViewRate_pos d), perViewRate_sq]
  have hc : (views.card : ℝ) ≠ 0 := by rw [viewCount_real]; norm_num
  field_simp

/-! ## §5 — the content is three horizons -/

/-- **F — the ambient content is the view count times one horizon, and it is `12π`.** The content is
`universalK` (`TheDeSitterConstantIsTheAmbientsOwnContent`), defined upstream of `Λ`'s running, so
the constant `Λ(d)` runs down and the constant the views share are one definition. -/
theorem ambientContent_eq_12pi :
    universalK = (views.card : ℝ) * cardyExponentCoeff 24 ∧ universalK = 12 * Real.pi := by
  refine ⟨?_, universalK_eq_12pi⟩
  rw [universalK_eq_12pi, viewCount_real, cardyExponentCoeff_24]
  ring

/-- **F — `Λ(d)` is the ambient content run down by `φ^{−2d}`.** -/
theorem lambda_is_the_content_run_down (d : ℝ) :
    lambdaOfDepth 0 d = universalK * Real.exp (-(2 * d * Real.log phi)) := by
  rw [baseline_ambient, universalK_eq_12pi]

/-- **F — ONE VIEW'S SHARE IS ONE HORIZON.** `perViewRate² = cardyExponentCoeff 24 · φ^{−2d}`. -/
theorem one_view_share_is_one_horizon (d : ℝ) :
    perViewRate d ^ 2 = cardyExponentCoeff 24 * Real.exp (-(2 * d * Real.log phi)) := by
  rw [perViewRate_sq, lambda_is_the_content_run_down, ambientContent_eq_12pi.1]
  have hc : (views.card : ℝ) ≠ 0 := by rw [viewCount_real]; norm_num
  field_simp

/-! ## §6 — capstone -/

/-- **F (capstone).**

(i) The ambient's views are the three vertices other than itself; every vertex has three partners,
and the ordered related pairs number `4 · 3`.
(ii) Each view is reached by one granular-ambient coupling, which is a cycle: forward face `A → T`,
return face `T → A`. The return face is the forward face reversed, reversal preserves the rate, so the
two faces read at one rate; the cycle is two half-turns, one full return; and the view's share is the
square of the face rate.
(iii) An unprivileged rate is the same on every view.
(iv) Every unprivileged cycle reading whose view shares total `Λ(d)` has face rate `perViewRate d` on
every view, such a reading exists, `perViewRate d ² = Λ(d)/3`, and `perViewRate d = 2√π·φ^{−d}`.
(v) The ambient content is the view count times one horizon, `12π`. -/
theorem the_de_sitter_three_is_the_ambients_view_count :
    (∀ v : Vertex, v ∈ views ↔ v ≠ Vertex.A) ∧
    views.card = 3 ∧
    ((Finset.univ.filter fun p : Vertex × Vertex => Adj p.1 p.2).card
      = Fintype.card Vertex * views.card) ∧
    (∀ T : Vertex, T ≠ Vertex.A →
      (Finset.univ.filter fun e : EdgeLabel =>
        endpoints e = (Vertex.A, T) ∧ couplingToClass (bridge e) = .granularAmbient).card = 1) ∧
    (∀ ℓ : ℝ, ‖returnFace ℓ‖ = ‖forwardFace ℓ‖) ∧
    (∀ ℓ : ℝ, viewCycle ℓ = downwardAt ℓ) ∧
    (∀ (ℓ : Vertex → ℝ) (T : Vertex), viewShare ℓ T = Real.exp (ℓ T) ^ 2) ∧
    (∀ (ℓ : Vertex → ℝ), Unprivileged ℓ → ∀ u v : Vertex, u ≠ Vertex.A → v ≠ Vertex.A →
      ℓ u = ℓ v) ∧
    (∀ (d : ℝ) (ℓ : Vertex → ℝ), Unprivileged ℓ →
      ∑ U ∈ views, viewShare ℓ U = lambdaOfDepth 0 d →
      ∀ T : Vertex, T ≠ Vertex.A → Real.exp (ℓ T) = perViewRate d) ∧
    (∀ d : ℝ, perViewRate d ^ 2 = lambdaOfDepth 0 d / 3) ∧
    (∀ d : ℝ, perViewRate d = 2 * Real.sqrt Real.pi * Real.exp (-d * Real.log phi)) ∧
    (universalK = (views.card : ℝ) * cardyExponentCoeff 24 ∧ universalK = 12 * Real.pi) :=
  ⟨mem_views_iff, viewCount_eq, ordered_pairs_are_four_times_three,
   one_granular_coupling_per_view, the_faces_read_at_one_rate, viewCycle_eq, viewShare_eq_sq,
   uniform_of_unprivileged, the_per_view_rate_is_forced, perViewRate_sq_is_lambda_over_three,
   perViewRate_eq, ambientContent_eq_12pi⟩

/-! ## Axiom footprint -/

#print axioms mem_views_iff
#print axioms viewCount_eq
#print axioms every_vertex_has_three_partners
#print axioms ordered_pairs_are_four_times_three
#print axioms one_granular_coupling_per_view
#print axioms sigma_is_a_cycle
#print axioms forwardFace_rate
#print axioms the_faces_read_at_one_rate
#print axioms returnFace_eq_forwardFace
#print axioms viewCycle_eq
#print axioms viewShare_is_the_product_of_the_faces
#print axioms viewShare_eq_sq
#print axioms uniform_of_unprivileged
#print axioms refutes_a_privileged_view
#print axioms total_is_viewCount_shares
#print axioms perViewRate_sq_is_lambda_over_three
#print axioms perViewRate_eq
#print axioms the_per_view_rate_is_forced
#print axioms the_per_view_rate_is_realized
#print axioms ambientContent_eq_12pi
#print axioms one_view_share_is_one_horizon
#print axioms the_de_sitter_three_is_the_ambients_view_count

end RET.Convergence.TheDeSitterThreeIsTheAmbientsViewCount
