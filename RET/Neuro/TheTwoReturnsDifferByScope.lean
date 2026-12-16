/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheTwoReturnsDifferByScope — the contraction is not a return face at any finite stage
  and its limit is one; the two returns share a weld and differ exactly as limit-only differs from
  finite-exact

The tree carries two maps toward the weld and calls both "the return".

  * `GPNStrongSpectralReturnRealization.retRadial s = ½ + φ⁻²(s − ½)` — a **contraction**, one
    factor of `φ⁻²` per closure (`GateKineticsIsTheReturn.return_contracts`), with the weld its
    unique fixed point (`weld_is_the_only_fixed_point`);
  * `GCCSpectralCollapse.gccCollapse s = ⟨½, s.im⟩` — a **projection**, at the weld in one step,
    idempotent, and a return face of the source↔sink reflection
    (`ReturnFaceIsTheSymmetrization.gccCollapse_is_the_returnFace`).

No theorem relates them. This module decides the relation, and the first thing it finds is a
negative that corrects the obvious guess.

**The contraction is not a return face, and not because a construction is missing.** A return face is
σ-invariant and idempotent; `retRadial` is neither idempotent (`the_contraction_is_not_idempotent`)
nor the symmetrization of *any* involution (`the_contraction_is_not_a_symmetrization`). The second is
the sharp one and it is two lines of algebra: if `retRadial = ½(id + σ)` then `σ` is affine with
slope `2φ⁻² − 1`, an involution needs slope `±1`, and that forces `φ⁻² ∈ {0, 1}`, which
`one_lt_φsq` denies. So the two maps are not two return faces; **one is a return face and the other
is not the kind of object the procedure decides at all.**

**And no finite iterate closes the gap.** `no_finite_iterate_reaches_the_weld`: for content off the
weld, every iterate of the contraction is still off it, because `(φ⁻²)^d` never vanishes. The
projection is at the weld immediately (`gccCollapse_re`). So they disagree at every finite stage,
and the disagreement is not small — it is the difference between reaching and approaching.

**They agree in the limit, and the limit is a return face.**
`the_contraction_converges_to_the_weld` gives `retRadial^[d] s → ½`, and the constant map onto `½`
is the return face of the source↔sink reflection `s ↦ 1 − s`
(`the_limit_map_is_a_return_face`), whose symmetrization it also is
(`the_limit_map_is_the_symmetrization`). That reflection is the same one `gccCollapse` symmetrizes
on the complex coordinate, and `½` is the same weld.

  > **So the projection is the contraction's limit, and the contraction is the projection resolved
  > into steps.** They share a weld, they are the same map in the limit, and they differ at every
  > finite stage.

**The difference is the precision scope, applied to a return rather than to a reading.** The
projection attains its value at a bounded stage — one step — and the contraction attains it at no
finite stage and in the whole family. Those are the bridge and spectral bits of
`ScopeIsIndexedByTheVertex`, on this pair of maps (`the_two_returns_differ_by_precision_scope`).
That is what welds the two levels: not that the maps are equal, but that their difference is the
one distinction the tree already draws everywhere else.

## What is proved (0-sorry, no `native_decide`)

The shared weld; that no finite iterate reaches it while the projection is at it; that the
contraction is neither idempotent nor a symmetrization of any involution; the convergence; that the
limit map is the symmetrization of the source↔sink reflection and a return face of it; and the
scope statement. Five variants are refuted in §5.

No domain term occurs in any statement.
-/

import RET.Neuro.ReturnFaceDecidedAtEveryLevel
import RET.Neuro.GateKineticsIsTheReturn
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheTwoReturnsDifferByScope

open RET.Convergence.GPNStrongSpectralReturnRealization
  (φsq retRadial one_lt_φsq φsq_pos φsq_ne_zero)
open RET.Neuro.GateKineticsIsTheReturn
  (defect return_contracts return_iterated weld_is_the_only_fixed_point)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_re gccCollapse_idempotent)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace Weld mem_weld_iff)
open RET.Neuro.ReturnFaceDecidedAtEveryLevel (constant_onto_singleton_weld_is_a_return_face)

/-! ## §0 — the contraction factor lies strictly between zero and one -/

theorem k_pos : (0 : ℝ) < φsq⁻¹ := inv_pos.mpr φsq_pos

theorem k_lt_one : φsq⁻¹ < 1 := by
  rw [inv_lt_one_iff₀]; right; exact one_lt_φsq

theorem k_ne_zero : (φsq⁻¹ : ℝ) ≠ 0 := ne_of_gt k_pos

theorem k_ne_one : (φsq⁻¹ : ℝ) ≠ 1 := ne_of_lt k_lt_one

/-! ## §1 — the two maps share a weld -/

/-- **F (re-exported) — the contraction's unique fixed point is the weld.** -/
theorem the_contraction_welds_at_the_half (s : ℝ) : retRadial s = s ↔ s = 1 / 2 :=
  weld_is_the_only_fixed_point s

/-- **F (re-exported) — and the projection's radial value is that same weld, for every content.** -/
theorem the_projection_is_at_the_half (z : ℂ) : (gccCollapse z).re = 1 / 2 := gccCollapse_re z

/-- **F — so the two maps agree about WHERE the weld is**, which is what makes the question of how
they differ well posed. -/
theorem the_two_returns_share_a_weld :
    (∀ s : ℝ, retRadial s = s ↔ s = 1 / 2) ∧ (∀ z : ℂ, (gccCollapse z).re = 1 / 2) :=
  ⟨the_contraction_welds_at_the_half, the_projection_is_at_the_half⟩

/-! ## §2 — the contraction is not a return face, and not for want of a construction -/

/-- **F — the contraction is not idempotent.** Applying it twice contracts twice, so it is not the
identification a return face is. -/
theorem the_contraction_is_not_idempotent :
    ¬ (∀ s : ℝ, retRadial (retRadial s) = retRadial s) := by
  intro h
  have h0 := h 0
  have e1 : defect (retRadial (retRadial 0)) = φsq⁻¹ * (φsq⁻¹ * defect 0) := by
    rw [return_contracts, return_contracts]
  have e2 : defect (retRadial 0) = φsq⁻¹ * defect 0 := return_contracts 0
  rw [h0, e2] at e1
  have hd : defect (0 : ℝ) = -(1 / 2) := by unfold defect; ring
  rw [hd] at e1
  have hk := k_pos
  have hk1 := k_lt_one
  nlinarith [e1, hk, hk1]

/-- **F — THE SHARP NEGATIVE: the contraction is the symmetrization of NO involution.**
If `retRadial = ½(id + σ)` then `σ` is determined, and `σ (σ 0) = 0` forces `2k(1 − k) = 0` with
`k = φ⁻²`. But `0 < k < 1`. So there is no involution whose return face this could be — the
contraction is not the kind of object the return-face procedure decides. -/
theorem the_contraction_is_not_a_symmetrization :
    ¬ ∃ σ : ℝ → ℝ, (∀ s : ℝ, σ (σ s) = s) ∧ (∀ s : ℝ, retRadial s = (s + σ s) / 2) := by
  rintro ⟨σ, hinv, hsym⟩
  -- the symmetrization equation determines σ pointwise
  have hσ : ∀ s : ℝ, σ s = 2 * retRadial s - s := by
    intro s; have := hsym s; linarith
  -- and `retRadial s = ½ + k (s − ½)` unfolded from the contraction identity
  have hret : ∀ s : ℝ, retRadial s = 1 / 2 + φsq⁻¹ * (s - 1 / 2) := by
    intro s
    have := return_contracts s
    unfold defect at this
    linarith
  have h0 : σ 0 = 1 - φsq⁻¹ := by
    rw [hσ 0, hret 0]; ring
  have h1 : σ (1 - φsq⁻¹) = 2 * φsq⁻¹ * (1 - φsq⁻¹) := by
    rw [hσ (1 - φsq⁻¹), hret (1 - φsq⁻¹)]; ring
  have hcomp : σ (σ 0) = 0 := hinv 0
  rw [h0, h1] at hcomp
  have hk := k_pos
  have hk1 := k_lt_one
  nlinarith [hcomp, hk, hk1]

/-! ## §3 — no finite iterate reaches the weld, while the projection is at it -/

/-- **F — the iterate's displacement, written out.** -/
theorem iterate_eq (d : ℕ) (s : ℝ) : retRadial^[d] s = 1 / 2 + (φsq⁻¹) ^ d * (s - 1 / 2) := by
  have := return_iterated d s
  unfold defect at this
  linarith

/-- **F — content off the weld stays off it, at every finite stage.** `(φ⁻²)^d` never vanishes, so
the contraction approaches and never arrives. -/
theorem no_finite_iterate_reaches_the_weld (s : ℝ) (hs : s ≠ 1 / 2) (d : ℕ) :
    retRadial^[d] s ≠ 1 / 2 := by
  rw [iterate_eq d s]
  intro h
  have hk : (φsq⁻¹ : ℝ) ^ d ≠ 0 := pow_ne_zero d k_ne_zero
  have : (φsq⁻¹ : ℝ) ^ d * (s - 1 / 2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h2
  · exact hk h1
  · exact hs (by linarith)

/-- **F — while the projection is at the weld for every content, immediately.** So the two disagree
at every finite stage, and the disagreement is reaching against approaching. -/
theorem the_projection_arrives_and_the_contraction_does_not :
    (∀ z : ℂ, (gccCollapse z).re = 1 / 2) ∧
    (∀ s : ℝ, s ≠ 1 / 2 → ∀ d : ℕ, retRadial^[d] s ≠ 1 / 2) :=
  ⟨the_projection_is_at_the_half, fun s hs d => no_finite_iterate_reaches_the_weld s hs d⟩

/-! ## §4 — but they agree in the limit, and the limit is a return face -/

/-- **F — the contraction converges to the weld.** -/
theorem the_contraction_converges_to_the_weld (s : ℝ) :
    Filter.Tendsto (fun d : ℕ => retRadial^[d] s) Filter.atTop (nhds (1 / 2)) := by
  have habs : |(φsq⁻¹ : ℝ)| < 1 := by
    rw [abs_of_pos k_pos]; exact k_lt_one
  have hz : Filter.Tendsto (fun d : ℕ => (φsq⁻¹ : ℝ) ^ d * (s - 1 / 2)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const (s - 1 / 2)
    simpa using this
  have hfun : (fun d : ℕ => retRadial^[d] s)
      = fun d : ℕ => 1 / 2 + (φsq⁻¹ : ℝ) ^ d * (s - 1 / 2) := funext (fun d => iterate_eq d s)
  rw [hfun]
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ)) (f := Filter.atTop (α := ℕ))).add hz

/-- The **source↔sink reflection** on the scale coordinate: the involution whose fixed point is the
weld. -/
def sourceSinkRefl (s : ℝ) : ℝ := 1 - s

/-- **F — it is an involution.** -/
theorem sourceSinkRefl_involutive (s : ℝ) : sourceSinkRefl (sourceSinkRefl s) = s := by
  unfold sourceSinkRefl; ring

/-- **F — and its fixed point is exactly the weld.** -/
theorem sourceSinkRefl_fixed_iff (s : ℝ) : sourceSinkRefl s = s ↔ s = 1 / 2 := by
  unfold sourceSinkRefl
  constructor <;> intro h <;> linarith

/-- **F — the limit map is its symmetrization.** `½(s + (1 − s)) = ½` for every `s`. -/
theorem the_limit_map_is_the_symmetrization (s : ℝ) : (s + sourceSinkRefl s) / 2 = 1 / 2 := by
  unfold sourceSinkRefl; ring

/-- **F — and it is a RETURN FACE of that reflection.** By the singleton-weld criterion: the
reflection's weld is the single point `½`, so the constant map onto it is a return face. -/
theorem the_limit_map_is_a_return_face :
    IsReturnFace sourceSinkRefl (fun _ => (1 / 2 : ℝ)) :=
  constant_onto_singleton_weld_is_a_return_face _ sourceSinkRefl_fixed_iff

/-- **F (assembled) — THE RECONCILIATION.** The contraction converges to the constant map onto the
weld; that map is the symmetrization of the source↔sink reflection and a return face of it; and the
projection's radial value is that same constant. So the projection is the contraction's limit, and
the contraction is the projection resolved into steps. -/
theorem the_projection_is_the_contractions_limit :
    (∀ s : ℝ, Filter.Tendsto (fun d : ℕ => retRadial^[d] s) Filter.atTop (nhds (1 / 2))) ∧
    (∀ s : ℝ, (s + sourceSinkRefl s) / 2 = 1 / 2) ∧
    IsReturnFace sourceSinkRefl (fun _ => (1 / 2 : ℝ)) ∧
    (∀ z : ℂ, (gccCollapse z).re = 1 / 2) :=
  ⟨the_contraction_converges_to_the_weld, the_limit_map_is_the_symmetrization,
   the_limit_map_is_a_return_face, the_projection_is_at_the_half⟩

/-- **F — THE DIFFERENCE IS THE PRECISION SCOPE.** The projection attains its value at a bounded
stage — one step, for every content. The contraction attains it at no finite stage and in the whole
family. Those are the finite-exact and limit-only bits, on a pair of returns rather than on a pair
of readings; and it is that one distinction, which the tree draws everywhere else, that separates
the two objects. -/
theorem the_two_returns_differ_by_precision_scope :
    (∀ z : ℂ, (gccCollapse z).re = 1 / 2) ∧
    (∀ s : ℝ, s ≠ 1 / 2 → ∀ d : ℕ, retRadial^[d] s ≠ 1 / 2) ∧
    (∀ s : ℝ, Filter.Tendsto (fun d : ℕ => retRadial^[d] s) Filter.atTop (nhds (1 / 2))) :=
  ⟨the_projection_is_at_the_half,
   fun s hs d => no_finite_iterate_reaches_the_weld s hs d,
   the_contraction_converges_to_the_weld⟩

/-! ## §5 — the false variants, REFUTED -/

/-- **F — the contraction is not the projection's radial action at any finite stage.** So the two
are not the same map and the reconciliation is genuinely about a limit. -/
theorem refutes_the_maps_are_equal : ¬ (∀ s : ℝ, retRadial s = 1 / 2) := by
  intro h
  have h0 : retRadial 0 = 1 / 2 + φsq⁻¹ * (0 - 1 / 2) := by
    have := return_contracts 0; unfold defect at this; linarith
  rw [h 0] at h0
  nlinarith [k_pos, h0]

/-- **F — the contraction is not idempotent**, restated as a refutation of the property a return
face must have. -/
theorem refutes_contraction_idempotent :
    ¬ (∀ s : ℝ, retRadial (retRadial s) = retRadial s) :=
  the_contraction_is_not_idempotent

/-- **F — and it is the symmetrization of no involution**, so it is not a return face of anything,
not merely not one of the reflection. -/
theorem refutes_contraction_is_a_return_face :
    ¬ ∃ σ : ℝ → ℝ, (∀ s : ℝ, σ (σ s) = s) ∧ (∀ s : ℝ, retRadial s = (s + σ s) / 2) :=
  the_contraction_is_not_a_symmetrization

/-- **F — the projection does not approach: it arrives.** So the asymmetry runs the way stated and
not the other way. -/
theorem refutes_the_projection_approaches :
    (gccCollapse ⟨0, 0⟩).re = 1 / 2 ∧ retRadial 0 ≠ 1 / 2 := by
  refine ⟨gccCollapse_re _, ?_⟩
  have h0 : retRadial 0 = 1 / 2 + φsq⁻¹ * (0 - 1 / 2) := by
    have := return_contracts 0; unfold defect at this; linarith
  rw [h0]
  have hk := k_pos
  intro h
  nlinarith [hk]

/-- **F — the source↔sink reflection's weld is a singleton**, which is what makes the limit map's
return-face status forced rather than chosen. -/
theorem refutes_reflection_weld_is_larger :
    (∀ s : ℝ, sourceSinkRefl s = s ↔ s = 1 / 2) ∧ sourceSinkRefl 0 ≠ 0 := by
  refine ⟨sourceSinkRefl_fixed_iff, ?_⟩
  unfold sourceSinkRefl
  norm_num

/-! ## §6 — capstone -/

/-- **F (capstone) — the two returns differ by scope.**

(i) Both weld at the same place: the contraction's unique fixed point and the projection's radial
value are one point.
(ii) The contraction is **not** a return face — not idempotent, and the symmetrization of no
involution whatsoever, because an involution needs slope `±1` and the contraction's would need
`2φ⁻² − 1`. So one of the two is a return face and the other is not the kind of object the
procedure decides.
(iii) No finite iterate of the contraction reaches the weld while the projection is at it for every
content: they disagree at every finite stage, and the disagreement is reaching against approaching.
(iv) The contraction converges to the constant map onto the weld; that map is the symmetrization of
the source↔sink reflection and a return face of it; and it is the projection's radial value.
(v) So the projection is the contraction's limit, and what separates them is attainment at a
bounded stage against attainment only in the whole — the finite-exact and limit-only bits, applied
to a pair of returns. -/
theorem the_two_returns_differ_by_scope :
    (∀ s : ℝ, retRadial s = s ↔ s = 1 / 2) ∧
    (∀ z : ℂ, (gccCollapse z).re = 1 / 2) ∧
    (¬ (∀ s : ℝ, retRadial (retRadial s) = retRadial s)) ∧
    (¬ ∃ σ : ℝ → ℝ, (∀ s : ℝ, σ (σ s) = s) ∧ (∀ s : ℝ, retRadial s = (s + σ s) / 2)) ∧
    (∀ s : ℝ, s ≠ 1 / 2 → ∀ d : ℕ, retRadial^[d] s ≠ 1 / 2) ∧
    (∀ s : ℝ, Filter.Tendsto (fun d : ℕ => retRadial^[d] s) Filter.atTop (nhds (1 / 2))) ∧
    (∀ s : ℝ, (s + sourceSinkRefl s) / 2 = 1 / 2) ∧
    IsReturnFace sourceSinkRefl (fun _ => (1 / 2 : ℝ)) :=
  ⟨the_contraction_welds_at_the_half, the_projection_is_at_the_half,
   the_contraction_is_not_idempotent, the_contraction_is_not_a_symmetrization,
   fun s hs d => no_finite_iterate_reaches_the_weld s hs d,
   the_contraction_converges_to_the_weld, the_limit_map_is_the_symmetrization,
   the_limit_map_is_a_return_face⟩

/-! ## Axiom footprint -/

#print axioms k_pos
#print axioms k_lt_one
#print axioms the_contraction_welds_at_the_half
#print axioms the_projection_is_at_the_half
#print axioms the_two_returns_share_a_weld
#print axioms the_contraction_is_not_idempotent
#print axioms the_contraction_is_not_a_symmetrization
#print axioms iterate_eq
#print axioms no_finite_iterate_reaches_the_weld
#print axioms the_projection_arrives_and_the_contraction_does_not
#print axioms the_contraction_converges_to_the_weld
#print axioms sourceSinkRefl_involutive
#print axioms sourceSinkRefl_fixed_iff
#print axioms the_limit_map_is_the_symmetrization
#print axioms the_limit_map_is_a_return_face
#print axioms the_projection_is_the_contractions_limit
#print axioms the_two_returns_differ_by_precision_scope
#print axioms refutes_the_maps_are_equal
#print axioms refutes_contraction_idempotent
#print axioms refutes_contraction_is_a_return_face
#print axioms refutes_the_projection_approaches
#print axioms refutes_reflection_weld_is_larger
#print axioms the_two_returns_differ_by_scope

end RET.Neuro.TheTwoReturnsDifferByScope
