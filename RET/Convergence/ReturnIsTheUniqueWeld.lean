/-
Copyright (c) 2026 RET program. GPL-3.0.

# ReturnIsTheUniqueWeld — the return is the unique welding object, and the FE reflection is linear
  once measured from the weld

`GCCSpectralCollapse` states the move that separates the return from the swap — *"a swap only
permutes; it does not weld"* — and `MirrorFaceReconciliation` builds the welding object as the
symmetrization `½(id + σ)` of a coupling's own involution, shows it idempotent, and identifies its
closed locus. What neither states is that it is the **only** such object. That is what this module
supplies, and the uniqueness is what makes "the return" a definite article rather than a description.

**The characterization.** A welding object for an involution `σ` is asked to do exactly two things,
both of them native readings rather than technical conveniences:

  * `P (σ x) = P x` — the return does not distinguish the two roles of what enters it. This is the
    prior=posterior identification stated on the operator: source and sink are one role, so a return
    that told them apart would not be welding them.
  * `σ x = x → P x = x` — the return fixes what already self-relates. Content whose source is its
    sink is welded, and the return acts on it as the identity.

`weld_unique` proves that these two conditions have exactly one solution, `½(id + σ)`. Idempotence is
not assumed; it follows (`weld_idempotent`). So the weld is not chosen among the projections onto its
own fixed locus — it is forced by them.

**A swap is provably not a weld.** `involution_is_a_projection_iff_trivial`: an involution that is
also idempotent is the identity. So no involution welds, and the symmetrization is not one move among
several — it is the only exit from the permuting register.

**Both conditions are load-bearing, and each has its own witness.** Drop the second and the zero map
qualifies (`zero_is_role_blind_but_not_fixing`); drop the first and the identity does
(`id_is_fixing_but_not_role_blind`). Neither is the weld, so `weld_unique` could have failed on
either hypothesis and is not a restatement of the definition.

`antiWeld σ = ½(id − σ)` is recorded alongside: a *second* idempotent built from the same `σ`, which
is role-blind only up to sign (`antiWeld_comp_involution`) and annihilates the self-dual locus where
the weld fixes it (`antiWeld_kills_selfDual`). So the symmetrization is not the only projection an
involution generates, which is why a characterization is needed at all. **No reading is attached to
`antiWeld`.** Nothing in this module identifies what its image is.

**The weld is where the reflection's coordinate origin is.** The functional-equation reflection
`zUnifier s = 1 − s̄` is *affine*, not linear — it moves `0` to `1`. Recentred on the weld it becomes
the linear involution `feRefl u = −ū` (`feRefl_recentred`), whose fixed locus is `Re u = 0`
(`feRefl_fixed_iff`). So `Re = ½` is not a value the collapse happens to take: it is the unique centre
that makes the reflection linear, and the general theorem applies at exactly that origin. Assembling,
`gcc_is_the_unique_weld` shows every welding object of the reflection reproduces `gccCollapse` — hence
`reconcile zUnifier` (`unique_weld_is_the_shipped_reconciliation`).

**One observation about the hypothesis, recorded and not built on.** Uniqueness needs `(2 : 𝕜) ≠ 0`;
the welding object is literally a halving. The minimal binary does not contain that halving, which is
consistent with `MutualForcingNoSelfMediation`'s no-register-self-mediates, but this module proves no
such connection and none is claimed.

## Scope

0-sorry, no `native_decide`. §1–§2 are general algebra over any field in which `2` is invertible; no
domain term and no complex-analytic content occurs in them. §3 instantiates at the shipped reflection
and collapse. What is derived: the characterization, its uniqueness, the non-vacuity witness, the
recentring, and the instantiation. What is cited: `gccCollapse` and its normal form
(`GCCSpectralCollapse`), `zUnifier` (`RHConverterFixedPointAssembly`), and
`reconcile_FE_eq_gccCollapse` (`MirrorFaceReconciliation`).
-/

import RET.Convergence.MirrorFaceReconciliation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Hom
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.ReturnIsTheUniqueWeld

open Complex
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.MirrorFaceReconciliation (reconcile reconcile_FE_eq_gccCollapse)

/-! ## §1 — the welding object of an involution, and its uniqueness -/

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The **welding object** of a linear involution: its symmetrization `½(id + σ)`. -/
noncomputable def weld (σ : E →ₗ[𝕜] E) : E →ₗ[𝕜] E := (2 : 𝕜)⁻¹ • (LinearMap.id + σ)

/-- The **complement** `½(id − σ)`. Present as the witness that §1's characterization is not
vacuous; no reading is attached to it. -/
noncomputable def antiWeld (σ : E →ₗ[𝕜] E) : E →ₗ[𝕜] E := (2 : 𝕜)⁻¹ • (LinearMap.id - σ)

theorem weld_apply (σ : E →ₗ[𝕜] E) (x : E) : weld σ x = (2 : 𝕜)⁻¹ • (x + σ x) := rfl

theorem antiWeld_apply (σ : E →ₗ[𝕜] E) (x : E) : antiWeld σ x = (2 : 𝕜)⁻¹ • (x - σ x) := rfl

/-- Halving undoes doubling, which is where `(2 : 𝕜) ≠ 0` enters and nowhere else. -/
theorem half_two_smul (h2 : (2 : 𝕜) ≠ 0) (y : E) : (2 : 𝕜)⁻¹ • (y + y) = y := by
  rw [← two_smul 𝕜 y, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- **The weld's output is self-dual.** What the return delivers no longer distinguishes source from
sink — this is the prior=posterior identification, read on the image. -/
theorem weld_selfDual_image {σ : E →ₗ[𝕜] E} (hσ : ∀ x, σ (σ x) = x) (x : E) :
    σ (weld σ x) = weld σ x := by
  rw [weld_apply, map_smul, map_add, hσ, add_comm (σ x) x]

/-- **The weld does not distinguish the two roles of its input.** -/
theorem weld_comp_involution {σ : E →ₗ[𝕜] E} (hσ : ∀ x, σ (σ x) = x) (x : E) :
    weld σ (σ x) = weld σ x := by
  rw [weld_apply, weld_apply, hσ, add_comm]

/-- **The weld fixes what already self-relates.** -/
theorem weld_fixes_selfDual (h2 : (2 : 𝕜) ≠ 0) {σ : E →ₗ[𝕜] E} {x : E} (hx : σ x = x) :
    weld σ x = x := by
  rw [weld_apply, hx, half_two_smul h2]

/-- **The weld is idempotent — and this is a consequence, not a hypothesis.** The characterization
below never assumes a projection; symmetrizing an involution produces one. -/
theorem weld_idempotent (h2 : (2 : 𝕜) ≠ 0) {σ : E →ₗ[𝕜] E} (hσ : ∀ x, σ (σ x) = x) (x : E) :
    weld σ (weld σ x) = weld σ x :=
  weld_fixes_selfDual h2 (weld_selfDual_image hσ x)

/-- **The complement is self-dual-annihilating**, where the weld is self-dual-fixing. This single
difference is what the uniqueness theorem's second hypothesis rules out. -/
theorem antiWeld_kills_selfDual (h2 : (2 : 𝕜) ≠ 0) {σ : E →ₗ[𝕜] E} {x : E} (hx : σ x = x) :
    antiWeld σ x = 0 := by
  rw [antiWeld_apply, hx, sub_self, smul_zero]

/-- **The complement is also idempotent and also role-blind up to sign** — enough that it is a
genuine rival, so the characterization is doing work. -/
theorem antiWeld_comp_involution {σ : E →ₗ[𝕜] E} (hσ : ∀ x, σ (σ x) = x) (x : E) :
    antiWeld σ (σ x) = - antiWeld σ x := by
  rw [antiWeld_apply, antiWeld_apply, hσ, ← smul_neg, neg_sub]

/-- **The two are genuinely different objects**, witnessed on any nonzero self-dual element. -/
theorem antiWeld_ne_weld (h2 : (2 : 𝕜) ≠ 0) {σ : E →ₗ[𝕜] E} {x : E} (hx : σ x = x) (hx0 : x ≠ 0) :
    antiWeld σ x ≠ weld σ x := by
  rw [antiWeld_kills_selfDual h2 hx, weld_fixes_selfDual h2 hx]
  exact fun h => hx0 h.symm

/-- **They decompose the identity.** -/
theorem weld_add_antiWeld (σ : E →ₗ[𝕜] E) (h2 : (2 : 𝕜) ≠ 0) (x : E) :
    weld σ x + antiWeld σ x = x := by
  rw [weld_apply, antiWeld_apply, ← smul_add]
  have : x + σ x + (x - σ x) = x + x := by abel
  rw [this, half_two_smul h2]

/-- **The first condition alone does not pin the weld.** The zero map is role-blind and fixes
nothing, so dropping "fixes what already self-relates" admits a second solution. -/
theorem zero_is_role_blind_but_not_fixing {σ : E →ₗ[𝕜] E} {x : E} (hx : σ x = x) (hx0 : x ≠ 0) :
    (∀ y, (0 : E →ₗ[𝕜] E) (σ y) = (0 : E →ₗ[𝕜] E) y) ∧ (0 : E →ₗ[𝕜] E) x ≠ x := by
  refine ⟨fun y => rfl, ?_⟩
  simpa using fun h => hx0 h.symm

/-- **The second condition alone does not pin the weld.** The identity fixes everything and tells the
two roles apart, so dropping role-blindness admits a second solution. -/
theorem id_is_fixing_but_not_role_blind {σ : E →ₗ[𝕜] E} {x : E} (hx : σ x ≠ x) :
    (∀ y, σ y = y → (LinearMap.id : E →ₗ[𝕜] E) y = y) ∧
      (LinearMap.id : E →ₗ[𝕜] E) (σ x) ≠ (LinearMap.id : E →ₗ[𝕜] E) x := by
  exact ⟨fun y _ => rfl, hx⟩

/-- **An involution is a projection only when it is the identity** — the operator form of "a swap
only permutes; it does not weld". No involution is ever a welding object. -/
theorem involution_is_a_projection_iff_trivial {σ : E →ₗ[𝕜] E} (hσ : ∀ x, σ (σ x) = x) :
    (∀ x, σ (σ x) = σ x) ↔ (∀ x, σ x = x) :=
  ⟨fun hidem x => (hidem x).symm.trans (hσ x), fun hid x => by rw [hid, hid]⟩

/-- **The uniqueness of the welding object.**

A map that (i) does not distinguish the two roles of its input and (ii) fixes what already
self-relates is *exactly* the symmetrization `½(id + σ)`. Nothing else welds.

Idempotence is not among the hypotheses; it is delivered by `weld_idempotent`. And the second
hypothesis is load-bearing: `antiWeld` satisfies a role-blindness condition too
(`antiWeld_comp_involution`) and fails only (ii) (`antiWeld_kills_selfDual`). -/
theorem weld_unique (h2 : (2 : 𝕜) ≠ 0) {σ : E →ₗ[𝕜] E} (hσ : ∀ x, σ (σ x) = x)
    (P : E →ₗ[𝕜] E) (hPσ : ∀ x, P (σ x) = P x) (hPfix : ∀ x, σ x = x → P x = x) :
    P = weld σ := by
  ext x
  -- the weld's two halves: `x = weld σ x + (x − weld σ x)`
  have hdouble : weld σ x + weld σ x = x + σ x := by
    rw [weld_apply, ← smul_add]; exact half_two_smul h2 _
  -- the self-dual half is fixed by `P`
  have hwfix : P (weld σ x) = weld σ x := hPfix _ (weld_selfDual_image hσ x)
  -- the complementary half is reversed by `σ`
  have hσa : σ (x - weld σ x) = -(x - weld σ x) := by
    rw [map_sub, weld_selfDual_image hσ x, neg_sub]
    have he : σ x - weld σ x - (weld σ x - x) = (x + σ x) - (weld σ x + weld σ x) := by abel
    exact sub_eq_zero.mp (by rw [he, hdouble, sub_self])
  -- hence annihilated by `P`
  have hPa : P (x - weld σ x) = 0 := by
    have h1 : P (x - weld σ x) = -P (x - weld σ x) := by
      have hh := hPσ (x - weld σ x)
      rw [hσa, map_neg] at hh
      exact hh.symm
    have hz : P (x - weld σ x) + P (x - weld σ x) = 0 := by nth_rewrite 2 [h1]; abel
    have h2' : (2 : 𝕜) • P (x - weld σ x) = 0 := by rw [two_smul]; exact hz
    rcases smul_eq_zero.mp h2' with h | h
    · exact absurd h h2
    · exact h
  have hx : x = weld σ x + (x - weld σ x) := by abel
  calc P x = P (weld σ x + (x - weld σ x)) := by rw [← hx]
    _ = P (weld σ x) + P (x - weld σ x) := map_add _ _ _
    _ = weld σ x + 0 := by rw [hwfix, hPa]
    _ = weld σ x := add_zero _

/-! ## §2 — assembled: the welding object is unique, and no involution is one -/

/-- **The welding object of an involution is unique, it is a projection, and the involution itself is
never one.** -/
theorem the_weld_is_unique (h2 : (2 : 𝕜) ≠ 0) {σ : E →ₗ[𝕜] E} (hσ : ∀ x, σ (σ x) = x) :
    (∀ x, weld σ (σ x) = weld σ x) ∧
    (∀ x, σ x = x → weld σ x = x) ∧
    (∀ x, weld σ (weld σ x) = weld σ x) ∧
    (∀ P : E →ₗ[𝕜] E, (∀ x, P (σ x) = P x) → (∀ x, σ x = x → P x = x) → P = weld σ) ∧
    ((∀ x, σ (σ x) = σ x) ↔ (∀ x, σ x = x)) :=
  ⟨weld_comp_involution hσ, fun x hx => weld_fixes_selfDual h2 hx, weld_idempotent h2 hσ,
   fun P hPσ hPfix => weld_unique h2 hσ P hPσ hPfix, involution_is_a_projection_iff_trivial hσ⟩

/-! ## §3 — the reflection is linear once measured from the weld -/

/-- The functional-equation reflection **recentred on the weld**: `u ↦ −ū`. Unlike `zUnifier` this is
linear, and the recentring is what makes it so. -/
noncomputable def feRefl : ℂ →ₗ[ℝ] ℂ where
  toFun u := -(starRingEnd ℂ) u
  map_add' a b := by simp only [map_add]; ring
  map_smul' r u := by
    simp only [RingHom.id_apply, starRingEnd_apply, star_smul, star_trivial, smul_neg]

@[simp] theorem feRefl_apply (u : ℂ) : feRefl u = -(starRingEnd ℂ) u := rfl

/-- **It is an involution.** -/
theorem feRefl_involutive (u : ℂ) : feRefl (feRefl u) = u := by
  simp

/-- **The recentring identity: the affine reflection becomes this linear one on the weld's
coordinate.** `zUnifier` moves `0` to `1`, so it is not linear; measured from `½` it is `u ↦ −ū`. -/
theorem feRefl_recentred (s : ℂ) : feRefl (s - 1 / 2) = zUnifier s - 1 / 2 := by
  apply Complex.ext
  · simp [zUnifier]
    ring
  · simp [zUnifier]

/-- **Its fixed locus is the recentred self-dual line.** -/
theorem feRefl_fixed_iff (u : ℂ) : feRefl u = u ↔ u.re = 0 := by
  constructor
  · intro h
    have hre : (feRefl u).re = u.re := by rw [h]
    simp only [feRefl_apply, Complex.neg_re, Complex.conj_re] at hre
    linarith
  · intro h
    apply Complex.ext
    · simp only [feRefl_apply, Complex.neg_re, Complex.conj_re, h, neg_zero]
    · simp only [feRefl_apply, Complex.neg_im, Complex.conj_im, neg_neg]

/-- **Its `(−1)`-eigenspace is the real axis.** The companion of `feRefl_fixed_iff`: the reflection
negates exactly the content with no isometric part, as it fixes exactly the content with no radial
part. -/
theorem feRefl_neg_iff (v : ℂ) : feRefl v = -v ↔ v.im = 0 := by
  rw [feRefl_apply, neg_inj, Complex.conj_eq_iff_im]

/-- **The weld of the recentred reflection is the imaginary part**: the radial coordinate is welded
away and the isometric one is conserved, which is exactly `gccCollapse`'s two-coordinate behaviour,
now read at the origin. -/
theorem weld_feRefl_re (u : ℂ) : (weld feRefl u).re = 0 :=
  (feRefl_fixed_iff _).mp (weld_selfDual_image feRefl_involutive u)

theorem weld_feRefl_im (u : ℂ) : (weld feRefl u).im = u.im := by
  have himg : feRefl (antiWeld feRefl u) = -(antiWeld feRefl u) := by
    rw [antiWeld_apply feRefl u, map_smul, map_sub, feRefl_involutive u, ← smul_neg, neg_sub]
    rfl
  have hanti : (antiWeld feRefl u).im = 0 := (feRefl_neg_iff _).mp himg
  have hsum := congrArg Complex.im (weld_add_antiWeld feRefl (by norm_num : (2 : ℝ) ≠ 0) u)
  rw [Complex.add_im, hanti, add_zero] at hsum
  exact hsum

/-- **The shipped collapse is the welding object of the reflection, recentred.** -/
theorem gccCollapse_eq_recentred_weld (s : ℂ) :
    gccCollapse s = 1 / 2 + weld feRefl (s - 1 / 2) := by
  apply Complex.ext <;>
    simp [weld_feRefl_re, weld_feRefl_im, RET.Convergence.GCCSpectralCollapse.gccCollapse]

/-- **Every welding object of the reflection reproduces the shipped collapse.** Stated on an
arbitrary `P` meeting the two conditions: there is no second candidate, so `gccCollapse` is *the*
return and not *a* return. -/
theorem gcc_is_the_unique_weld (P : ℂ →ₗ[ℝ] ℂ) (hPσ : ∀ u, P (feRefl u) = P u)
    (hPfix : ∀ u, feRefl u = u → P u = u) (s : ℂ) :
    (1 / 2 : ℂ) + P (s - 1 / 2) = gccCollapse s := by
  rw [weld_unique (by norm_num) feRefl_involutive P hPσ hPfix, ← gccCollapse_eq_recentred_weld]

/-- **And that unique object is the shipped reconciliation face.** Closing the loop onto
`MirrorFaceReconciliation`: the mirror face each coupling carries is the unique welding object of the
reflection it carries. -/
theorem unique_weld_is_the_shipped_reconciliation (P : ℂ →ₗ[ℝ] ℂ)
    (hPσ : ∀ u, P (feRefl u) = P u) (hPfix : ∀ u, feRefl u = u → P u = u) (s : ℂ) :
    (1 / 2 : ℂ) + P (s - 1 / 2) = reconcile zUnifier s := by
  rw [gcc_is_the_unique_weld P hPσ hPfix s, reconcile_FE_eq_gccCollapse]

/-! ## §4 — capstone -/

/-- **The return is the unique welding object.**

(i) The symmetrization does not distinguish the two roles of its input and fixes what already
self-relates, and it is idempotent as a consequence rather than by hypothesis.
(ii) It is the only map with those two properties.
(iii) An involution is a projection only when trivial, so no swap ever welds.
(iv) Both hypotheses are load-bearing — without the second the zero map qualifies, without the first
the identity does — and the complement `½(id − σ)` is a second idempotent from the same involution,
so (ii) could have failed.
(v) Instantiated: the functional-equation reflection is linear once measured from the weld, and every
welding object of it reproduces the shipped collapse, hence the shipped reconciliation face. -/
theorem return_is_the_unique_weld (h2 : (2 : 𝕜) ≠ 0) {σ : E →ₗ[𝕜] E} (hσ : ∀ x, σ (σ x) = x) :
    (∀ x, weld σ (weld σ x) = weld σ x) ∧
    (∀ P : E →ₗ[𝕜] E, (∀ x, P (σ x) = P x) → (∀ x, σ x = x → P x = x) → P = weld σ) ∧
    ((∀ x, σ (σ x) = σ x) ↔ (∀ x, σ x = x)) ∧
    (∀ x, σ x = x → antiWeld σ x = 0) ∧
    (∀ s : ℂ, feRefl (s - 1 / 2) = zUnifier s - 1 / 2) ∧
    (∀ s : ℂ, gccCollapse s = 1 / 2 + weld feRefl (s - 1 / 2)) :=
  ⟨weld_idempotent h2 hσ, fun P hPσ hPfix => weld_unique h2 hσ P hPσ hPfix,
   involution_is_a_projection_iff_trivial hσ, fun x hx => antiWeld_kills_selfDual h2 hx,
   feRefl_recentred, gccCollapse_eq_recentred_weld⟩

/-! ## Axiom footprint -/

#print axioms weld_selfDual_image
#print axioms weld_fixes_selfDual
#print axioms weld_idempotent
#print axioms antiWeld_kills_selfDual
#print axioms antiWeld_ne_weld
#print axioms weld_add_antiWeld
#print axioms zero_is_role_blind_but_not_fixing
#print axioms id_is_fixing_but_not_role_blind
#print axioms involution_is_a_projection_iff_trivial
#print axioms weld_unique
#print axioms the_weld_is_unique
#print axioms feRefl_involutive
#print axioms feRefl_recentred
#print axioms feRefl_fixed_iff
#print axioms gccCollapse_eq_recentred_weld
#print axioms gcc_is_the_unique_weld
#print axioms unique_weld_is_the_shipped_reconciliation
#print axioms return_is_the_unique_weld

end RET.Convergence.ReturnIsTheUniqueWeld
