/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheJitterbugsMirrorFixesTheEquilibrium — the twelve-point family carries its own involution: the
  body at `t`, scaled by `t⁻¹` and mirrored, is exactly the body at `t⁻¹`; the involution fixes only
  the equilibrium `t = 1`, exchanges the two regular configurations `φ` and `φ⁻¹`, and in the log
  coordinate normalised by their span it is `a ↦ −a`, recovering the corner address

## §1 — the body and the involution

`body t` is the twelve points `(0, a, b t)`, `(b t, 0, a)`, `(a, b t, 0)` with `a, b ∈ {1, −1}`
(`JitterbugHalfSystolePassage`'s family). `mirror (x, y, z) = (x, z, y)` exchanges two coordinates:
it preserves squared distance (`dist2_mirror`) and its matrix has determinant `−1`
(`mirror_det`), so it reverses orientation. `scale c` multiplies squared distances by `c²`
(`dist2_scale`).

  > **`the_involution`** — for `t ≠ 0`, `mirror ∘ scale t⁻¹` carries `body t` onto `body t⁻¹`.

So `body t` and `body t⁻¹` are similar by an orientation-reversing map (`the_involution_is_a_similarity`).

## §2 — what the involution fixes

`(0, 1, s) ∈ body t` forces `s = t` for `s, t > 0` (`probe_mem_body`), so bodies at distinct positive
parameters differ (`body_injective`). The involution `t ↦ t⁻¹` fixes the body exactly at `t = 1`
(`the_involution_fixes_only_the_equilibrium`), which is `JitterbugHalfSystolePassage.Equilibrium`
(`the_fixed_body_is_the_equilibrium`).

## §3 — it exchanges the two regular configurations

The cross distance equals the short side at `t` exactly when it equals the long side at `t⁻¹`
(`regularity_is_exchanged`). The first holds at `t > 0` exactly at `φ`
(`JitterbugHalfSystolePassage.allEdgesEqual_iff_phi`), the second exactly at `φ⁻¹`
(`long_regular_iff_phi_inv`). `φ ≠ φ⁻¹`, so the regular configurations are an exchanged pair and
neither is fixed (`the_regular_pair`).

## §4 — the log coordinate, normalised by the pair's span

On the scale `t`, the involution is `t ↦ t⁻¹`; in `log t` it is `u ↦ −u`. The span between the two
regular configurations is `log φ − log φ⁻¹ = 2 log φ`, which is `systole` (`the_pair_spans_a_systole`).
`jaddr t := log t / span`:

  * `jaddr 1 = 0`, `jaddr φ = ½`, `jaddr φ⁻¹ = −½` (`jaddr_values`);
  * `jaddr t⁻¹ = −jaddr t` (`the_involution_is_negation`);
  * it is injective on the positive scales (`jaddr_injective`).

Each corner's parameter `cornerParam` is the unique positive solution of its forcing condition
(`cornerParam_is_forced`), and **`ClosureCycleIsRegisterTyped.addr` is `jaddr` of it**
(`addr_is_jaddr`). The corners occupy `0` (the involution's fixed point) and `½` (one regular
configuration); the involution's image `−½` is the other one (`the_corners_and_the_mirror_icosahedron`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.JitterbugHalfSystolePassage
import RET.Convergence.ClosureCycleIsRegisterTyped
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole one_lt_phi)
open RET.Convergence.JitterbugHalfSystolePassage
  (Equilibrium AllEdgesEqual equilibrium_iff allEdgesEqual_iff_phi Corner)
open RET.Convergence.MutualForcingNoSelfMediation (phi_sq')

abbrev Pt := ℝ × ℝ × ℝ

/-! ## §1 — the body and the involution -/

/-- A **sign**: `1` or `−1`. -/
def IsSign (a : ℝ) : Prop := a = 1 ∨ a = -1

/-- The **twelve-point body** at parameter `t`. -/
def body (t : ℝ) : Set Pt :=
  {p | ∃ a b : ℝ, IsSign a ∧ IsSign b ∧
    (p = (0, a, b * t) ∨ p = (b * t, 0, a) ∨ p = (a, b * t, 0))}

/-- The **mirror**: exchange of the last two coordinates. -/
def mirror (p : Pt) : Pt := (p.1, p.2.2, p.2.1)

/-- **Scaling** by `c`. -/
def scale (c : ℝ) (p : Pt) : Pt := (c * p.1, c * p.2.1, c * p.2.2)

/-- Squared distance. -/
def dist2 (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

/-- **F — the mirror preserves squared distance.** -/
theorem dist2_mirror (p q : Pt) : dist2 (mirror p) (mirror q) = dist2 p q := by
  unfold dist2 mirror; ring

/-- **F — scaling by `c` multiplies squared distance by `c²`.** -/
theorem dist2_scale (c : ℝ) (p q : Pt) : dist2 (scale c p) (scale c q) = c ^ 2 * dist2 p q := by
  unfold dist2 scale; ring

/-- **F — the mirror is an involution.** -/
theorem mirror_involutive (p : Pt) : mirror (mirror p) = p := rfl

/-- The mirror's matrix. -/
def mirrorMat : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- **F — the mirror reverses orientation**: its matrix has determinant `−1`. -/
theorem mirror_det : mirrorMat.det = -1 := by
  simp [mirrorMat, Matrix.det_fin_three]

/-- **F — and that matrix is the mirror.** -/
theorem mirrorMat_is_mirror (p : Pt) :
    mirrorMat.mulVec ![p.1, p.2.1, p.2.2] = ![(mirror p).1, (mirror p).2.1, (mirror p).2.2] := by
  ext i; fin_cases i <;> simp [mirrorMat, mirror, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **F — THE INVOLUTION.** For `t ≠ 0`, scaling the body at `t` by `t⁻¹` and mirroring it gives
exactly the body at `t⁻¹`. -/
theorem the_involution {t : ℝ} (ht : t ≠ 0) :
    (fun p => mirror (scale t⁻¹ p)) '' body t = body t⁻¹ := by
  ext q
  constructor
  · rintro ⟨p, ⟨a, b, ha, hb, hp⟩, rfl⟩
    rcases hp with rfl | rfl | rfl
    · refine ⟨b, a, hb, ha, Or.inl ?_⟩
      simp only [mirror, scale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
    · refine ⟨b, a, hb, ha, Or.inr (Or.inr ?_)⟩
      simp only [mirror, scale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
    · refine ⟨b, a, hb, ha, Or.inr (Or.inl ?_)⟩
      simp only [mirror, scale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · rintro ⟨a, b, ha, hb, hq⟩
    rcases hq with rfl | rfl | rfl
    · refine ⟨(0, b, a * t), ⟨b, a, hb, ha, Or.inl rfl⟩, ?_⟩
      simp only [mirror, scale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
    · refine ⟨(b, a * t, 0), ⟨b, a, hb, ha, Or.inr (Or.inr rfl)⟩, ?_⟩
      simp only [mirror, scale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
    · refine ⟨(a * t, 0, b), ⟨b, a, hb, ha, Or.inr (Or.inl rfl)⟩, ?_⟩
      simp only [mirror, scale, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **F — so the two bodies are similar by an orientation-reversing map**: the map carries one onto
the other, multiplies squared distances by `t⁻²`, and its linear part has determinant `−1`. -/
theorem the_involution_is_a_similarity {t : ℝ} (ht : t ≠ 0) :
    (fun p => mirror (scale t⁻¹ p)) '' body t = body t⁻¹ ∧
    (∀ p q : Pt, dist2 (mirror (scale t⁻¹ p)) (mirror (scale t⁻¹ q)) = (t⁻¹) ^ 2 * dist2 p q) ∧
    mirrorMat.det = -1 :=
  ⟨the_involution ht, fun p q => by rw [dist2_mirror, dist2_scale], mirror_det⟩

/-! ## §2 — what the involution fixes -/

/-- **F — the probe point `(0, 1, s)` lies in the body at a positive `t` exactly when `s = t`.** -/
theorem probe_mem_body {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ((0, 1, s) : Pt) ∈ body t ↔ s = t := by
  constructor
  · rintro ⟨a, b, ha, hb, hp⟩
    rcases hp with hp | hp | hp
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨-, h1, h2⟩ := hp
      rcases hb with rfl | rfl
      · linarith
      · nlinarith
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨h0, h1, -⟩ := hp
      exact absurd h1 one_ne_zero
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨h0, -, -⟩ := hp
      rcases ha with rfl | rfl <;> norm_num at h0
  · rintro rfl
    exact ⟨1, 1, Or.inl rfl, Or.inl rfl, Or.inl (by simp)⟩

/-- **F — bodies at distinct positive parameters differ.** -/
theorem body_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : body s = body t) : s = t :=
  (probe_mem_body hs ht).mp (h ▸ (probe_mem_body hs hs).mpr rfl)

/-- **F — THE INVOLUTION FIXES ONLY THE EQUILIBRIUM.** On the positive parameters, the body at `t⁻¹`
is the body at `t` exactly when `t = 1`. -/
theorem the_involution_fixes_only_the_equilibrium {t : ℝ} (ht : 0 < t) :
    body t⁻¹ = body t ↔ t = 1 := by
  constructor
  · intro h
    have he := body_injective (inv_pos.mpr ht) ht h
    have : t * t = 1 := by
      calc t * t = t * t⁻¹ := by rw [he]
        _ = 1 := mul_inv_cancel₀ ht.ne'
    nlinarith
  · rintro rfl; simp

/-- **F — and that fixed body is the equilibrium configuration.** -/
theorem the_fixed_body_is_the_equilibrium {t : ℝ} (ht : 0 < t) :
    body t⁻¹ = body t ↔ Equilibrium t := by
  rw [the_involution_fixes_only_the_equilibrium ht, equilibrium_iff]

/-! ## §3 — the involution exchanges the two regular configurations -/

/-- **F — cross = short side at `t` exactly when cross = long side at `t⁻¹`.** The regularity
condition is carried across the involution. -/
theorem regularity_is_exchanged {t : ℝ} (ht : 0 < t) :
    (2 * t ^ 2 - 2 * t + 2 = 4) ↔ (2 * t⁻¹ ^ 2 - 2 * t⁻¹ + 2 = 4 * t⁻¹ ^ 2) := by
  have ht0 : t ≠ 0 := ht.ne'
  constructor
  · intro h
    field_simp
    nlinarith [h]
  · intro h
    field_simp at h
    nlinarith [h]

theorem phi_pos : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi

/-- **F — the regular configuration of the long side is at `φ⁻¹`.** -/
theorem long_regular_iff_phi_inv {s : ℝ} (hs : 0 < s) :
    (2 * s ^ 2 - 2 * s + 2 = 4 * s ^ 2) ↔ s = phi⁻¹ := by
  have hsi : 0 < s⁻¹ := inv_pos.mpr hs
  have key := regularity_is_exchanged hsi
  rw [inv_inv] at key
  rw [← key]
  have h := (allEdgesEqual_iff_phi hsi)
  unfold AllEdgesEqual at h
  rw [RET.Convergence.JitterbugHalfSystolePassage.cross_sq,
    RET.Convergence.JitterbugHalfSystolePassage.shortSide_sq] at h
  rw [h]
  constructor
  · intro h1; rw [← h1, inv_inv]
  · intro h1; rw [h1, inv_inv]

/-- **F — THE REGULAR PAIR.** The regular configurations are `φ` and `φ⁻¹`, the involution exchanges
them, and they are distinct, so neither is fixed. -/
theorem the_regular_pair :
    (∀ t : ℝ, 0 < t → (AllEdgesEqual t ↔ t = phi)) ∧
    (∀ s : ℝ, 0 < s → ((2 * s ^ 2 - 2 * s + 2 = 4 * s ^ 2) ↔ s = phi⁻¹)) ∧
    (∀ t : ℝ, 0 < t → ((2 * t ^ 2 - 2 * t + 2 = 4) ↔ (2 * t⁻¹ ^ 2 - 2 * t⁻¹ + 2 = 4 * t⁻¹ ^ 2))) ∧
    phi ≠ phi⁻¹ := by
  refine ⟨fun t ht => allEdgesEqual_iff_phi ht, fun s hs => long_regular_iff_phi_inv hs,
    fun t ht => regularity_is_exchanged ht, ?_⟩
  intro h
  have h1 : phi * phi = 1 := by
    calc phi * phi = phi * phi⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel₀ phi_pos.ne'
  nlinarith [one_lt_phi]

/-! ## §4 — the log coordinate, normalised by the regular pair's span -/

/-- The **span** between the two regular configurations, on the log scale. -/
noncomputable def span : ℝ := Real.log phi - Real.log phi⁻¹

/-- **F — the pair spans one systole.** -/
theorem the_pair_spans_a_systole : span = systole := by
  unfold span systole
  rw [Real.log_inv]; ring

theorem span_pos : 0 < span := by
  rw [the_pair_spans_a_systole]
  exact RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole_pos

/-- The **address** of a parameter: its log, in units of the regular pair's span. -/
noncomputable def jaddr (t : ℝ) : ℝ := Real.log t / span

/-- **F — the three distinguished addresses.** -/
theorem jaddr_values : jaddr 1 = 0 ∧ jaddr phi = 1 / 2 ∧ jaddr phi⁻¹ = -(1 / 2) := by
  have hs : span ≠ 0 := span_pos.ne'
  have hspan : span = 2 * Real.log phi := by unfold span; rw [Real.log_inv]; ring
  refine ⟨by simp [jaddr], ?_, ?_⟩
  · unfold jaddr; rw [hspan]
    have : Real.log phi ≠ 0 := (Real.log_pos one_lt_phi).ne'
    field_simp
  · unfold jaddr; rw [hspan, Real.log_inv]
    have : Real.log phi ≠ 0 := (Real.log_pos one_lt_phi).ne'
    field_simp

/-- **F — THE INVOLUTION IS NEGATION OF THE ADDRESS.** -/
theorem the_involution_is_negation (t : ℝ) : jaddr t⁻¹ = -jaddr t := by
  unfold jaddr; rw [Real.log_inv]; ring

/-- **F — the address is injective on the positive scales.** -/
theorem jaddr_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : jaddr s = jaddr t) : s = t := by
  unfold jaddr at h
  have h' : Real.log s = Real.log t := by
    have := span_pos.ne'
    field_simp at h; exact h
  exact Real.log_injOn_pos hs ht h'

/-- **F — the involution fixes exactly address `0`.** -/
theorem negation_fixes_only_zero (a : ℝ) : -a = a ↔ a = 0 := by
  constructor <;> intro h <;> linarith

/-- Each corner's **forced parameter**. -/
noncomputable def cornerParam : Corner → ℝ
  | .equilibriumPrimal => 1
  | .equilibriumDual => 1
  | .goldenPrimal => phi
  | .goldenDual => phi

/-- **F — each corner's parameter is the unique positive solution of its forcing condition.** -/
theorem cornerParam_is_forced :
    (∀ t : ℝ, Equilibrium t ↔ t = cornerParam .equilibriumPrimal) ∧
    (∀ t : ℝ, Equilibrium t ↔ t = cornerParam .equilibriumDual) ∧
    (∀ t : ℝ, 0 < t → (AllEdgesEqual t ↔ t = cornerParam .goldenPrimal)) ∧
    (∀ t : ℝ, 0 < t → (AllEdgesEqual t ↔ t = cornerParam .goldenDual)) :=
  ⟨equilibrium_iff, equilibrium_iff, fun t ht => allEdgesEqual_iff_phi ht,
   fun t ht => allEdgesEqual_iff_phi ht⟩

/-- **F — THE CORNER ADDRESS IS DERIVED.** `ClosureCycleIsRegisterTyped.addr` is `jaddr` of the
corner's forced parameter. -/
theorem addr_is_jaddr (c : Corner) :
    RET.Convergence.ClosureCycleIsRegisterTyped.addr c = jaddr (cornerParam c) := by
  obtain ⟨h0, hphi, -⟩ := jaddr_values
  cases c <;> simp [RET.Convergence.ClosureCycleIsRegisterTyped.addr, cornerParam, h0, hphi]

/-- **F — the corners sit at the involution's fixed point and at one regular configuration; the
involution's image of that one is the other regular configuration.** -/
theorem the_corners_and_the_mirror_icosahedron :
    (∀ c : Corner, jaddr (cornerParam c) = 0 ∨ jaddr (cornerParam c) = 1 / 2) ∧
    jaddr (phi⁻¹) = -jaddr phi ∧
    jaddr 1 = -jaddr 1 := by
  obtain ⟨h0, hphi, hinv⟩ := jaddr_values
  refine ⟨fun c => ?_, the_involution_is_negation phi, by rw [h0]; ring⟩
  cases c <;> simp [cornerParam, h0, hphi]

/-! ## §5 — capstone -/

/-- **F (capstone) — the jitterbug's mirror fixes the equilibrium.**

(i) Scaling the body at `t ≠ 0` by `t⁻¹` and mirroring two coordinates gives exactly the body at
`t⁻¹`; the map multiplies squared distances by `t⁻²` and its linear part has determinant `−1`.
(ii) On the positive parameters the involution fixes the body exactly at `t = 1`, the equilibrium.
(iii) It exchanges the two regular configurations `φ` and `φ⁻¹`, which are distinct.
(iv) Their log span is one systole; in the log coordinate normalised by it the involution is
negation, fixing only `0`; the equilibrium sits at `0` and the regular pair at `±½`.
(v) The closure cycle's corner address is this coordinate of each corner's forced parameter. -/
theorem the_jitterbugs_mirror_fixes_the_equilibrium :
    (∀ t : ℝ, t ≠ 0 → (fun p => mirror (scale t⁻¹ p)) '' body t = body t⁻¹) ∧
    (∀ (t : ℝ) (p q : Pt),
      dist2 (mirror (scale t⁻¹ p)) (mirror (scale t⁻¹ q)) = (t⁻¹) ^ 2 * dist2 p q) ∧
    mirrorMat.det = -1 ∧
    (∀ t : ℝ, 0 < t → (body t⁻¹ = body t ↔ Equilibrium t)) ∧
    (∀ t : ℝ, 0 < t → ((2 * t ^ 2 - 2 * t + 2 = 4) ↔ (2 * t⁻¹ ^ 2 - 2 * t⁻¹ + 2 = 4 * t⁻¹ ^ 2))) ∧
    phi ≠ phi⁻¹ ∧
    span = systole ∧
    (jaddr 1 = 0 ∧ jaddr phi = 1 / 2 ∧ jaddr phi⁻¹ = -(1 / 2)) ∧
    (∀ t : ℝ, jaddr t⁻¹ = -jaddr t) ∧
    (∀ c : Corner, RET.Convergence.ClosureCycleIsRegisterTyped.addr c = jaddr (cornerParam c)) :=
  ⟨fun t ht => the_involution ht,
   fun t p q => by rw [dist2_mirror, dist2_scale],
   mirror_det,
   fun t ht => the_fixed_body_is_the_equilibrium ht,
   fun t ht => regularity_is_exchanged ht,
   the_regular_pair.2.2.2,
   the_pair_spans_a_systole,
   jaddr_values,
   the_involution_is_negation,
   addr_is_jaddr⟩

/-! ## Axiom footprint -/

#print axioms dist2_mirror
#print axioms mirror_det
#print axioms the_involution
#print axioms the_involution_is_a_similarity
#print axioms probe_mem_body
#print axioms the_involution_fixes_only_the_equilibrium
#print axioms the_fixed_body_is_the_equilibrium
#print axioms regularity_is_exchanged
#print axioms long_regular_iff_phi_inv
#print axioms the_regular_pair
#print axioms the_pair_spans_a_systole
#print axioms jaddr_values
#print axioms the_involution_is_negation
#print axioms jaddr_injective
#print axioms addr_is_jaddr
#print axioms the_corners_and_the_mirror_icosahedron
#print axioms the_jitterbugs_mirror_fixes_the_equilibrium

end RET.Convergence.TheJitterbugsMirrorFixesTheEquilibrium
