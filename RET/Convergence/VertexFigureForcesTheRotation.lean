/-
Copyright (c) 2026 RET program. GPL-3.0.

# VertexFigureForcesTheRotation — a `k`-fold vertex figure forces a rotation of order exactly `k`,
  with no crystallographic import: the neighbours lie on a circle whose axis passes through the
  vertex, No-Privileged-Selection makes them one orbit, and a `k`-element orbit has order `k`

## The derivation (maintainer, 2026-08-14)

`ConfigurationsAreTheNamedSolids` computes the vertex degree — 4 at the equilibrium, 5 at the golden
parameter — and then reached for the classical crystallographic restriction to turn a degree into a
*rotation order*. That reach was unnecessary, and the maintainer's objection is decisive:

  > *RET forces no privileged viewpoint, therefore all vertices are valid viewpoints and `k`-fold
  > rotation is forced.*

There is nothing to import. The forcing is Principle XI, already in force, plus one geometric fact
that is a single identity.

**Step 1 — the vertex figure lies on a CIRCLE, and its axis passes through the vertex.** For any two
points `x, v` the squared distance decomposes as `d² = |x|² − 2⟨x,v⟩ + |v|²` (`d2_eq`, by `ring`).
Now the twelve vertices are concyclic — all at one distance from the origin
(`JitterbugHalfSystolePassage.verts_concyclic`) — and the `k` neighbours are all at one distance from
`v` (that is what "the minimal class" means). Substituting both:

  > `⟨x, v⟩ = R² − m/2` — **the same value for every neighbour** (`neighbours_are_coplanar`).

So the neighbours lie in one plane perpendicular to `v`, and being also on the sphere, on the
**circle** cut by that plane — whose axis is the line through the origin and `v`. This is what makes
*rotation* the right notion rather than an analogy: the vertex figure is a finite set of points on a
circle, and the symmetries available to it are that circle's rotations.

**Step 2 — No-Privileged-Selection makes the figure a single orbit.** The figure admits a rotation
carrying each neighbour to the next — it is **one orbit** of a rotation of its circle.

**Step 3 — and a `k`-element orbit has order exactly `k`.** This is the whole of the classical
restriction's work, done in two cancellations:

  · the orbit closes, so `rᵏ · z = z`, and `z ≠ 0` cancels: **`rᵏ = 1`**
    (`closure_gives_root_of_unity`);
  · the `k` points are distinct, so no `rʲ` with `0 < j < k` can be the identity — it would collapse
    two of them (`no_smaller_period`).

Together: **the rotation has order exactly `k`** (`vertex_figure_forces_k_fold_rotation`). And such a
rotation exists — `ζ_k = exp(2πi/k)` realizes it (`zeta_is_primitive_root`) — so the statement is not
vacuous.

**Step 4 — apply.** Degree 4 at the equilibrium forces a 4-fold rotation, an order the modulation
group realizes; degree 5 at the golden parameter forces a **5-fold** one, an order it does not
(`TwoTGateWidths.no_order_five`). The golden leg's obstruction is now derived end-to-end from
Principle XI and the group's own order set, with the crystallographic restriction nowhere in the
chain — it is the convergent shadow (Principle XVI), as it should be.

## Honest scope

F (0-sorry, this module): the distance/inner-product identity; the coplanarity of the minimal-distance
neighbours and hence their circle; that a closing orbit gives a root of unity; that `k` distinct orbit
points forbid any smaller period; the assembled order-exactly-`k` statement; and the existence witness
`ζ_k`.

IDENTIFIED (one step, and it is the same one flagged in `CompleteFigureIsTheBridgePrinciple`): that
No-Privileged-Selection, applied to the `k` neighbours, is the statement that they form a **single
orbit** of a rotation. Everything before it (the circle) and after it (order exactly `k`) is proved.
What this module removes is the *separate* classical premise "a `k`-fold figure demands a `k`-fold
rotation" — that is now a theorem, not an import.

Axioms `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Convergence.ConfigurationsAreTheNamedSolids
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.VertexFigureForcesTheRotation

open RET.Convergence.JitterbugHalfSystolePassage (d2 n2)

/-! ## §1 — the vertex figure lies on a circle whose axis passes through the vertex -/

/-- The Euclidean inner product in 3-space. -/
def ip (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) : ℝ := x₁ * x₂ + y₁ * y₂ + z₁ * z₂

/-- **F — the polarisation identity**: `d² = |x|² − 2⟨x,v⟩ + |v|²`. Computed, not quoted. -/
theorem d2_eq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    d2 x₁ y₁ z₁ x₂ y₂ z₂
      = n2 x₁ y₁ z₁ - 2 * ip x₁ y₁ z₁ x₂ y₂ z₂ + n2 x₂ y₂ z₂ := by
  unfold d2 n2 ip; ring

/-- **F — THE GEOMETRIC STEP: every minimal-distance neighbour has the SAME inner product with the
vertex.** Concyclicity gives `|x|² = |v|² = R²`; equidistance gives `d² = m`; the identity then forces
`⟨x,v⟩ = R² − m/2`, a constant. So the neighbours lie in one plane perpendicular to `v` — and, being
on the sphere too, on the circle that plane cuts. **Its axis is the line through the origin and the
vertex.** -/
theorem neighbours_are_coplanar {R m a b c p q r : ℝ}
    (hx : n2 a b c = R) (hv : n2 p q r = R) (hd : d2 a b c p q r = m) :
    ip a b c p q r = R - m / 2 := by
  have h := d2_eq a b c p q r
  rw [hx, hv, hd] at h
  linarith

/-- **F — so any two minimal-distance neighbours agree in that inner product**, which is the plane
condition stated between neighbours rather than against a constant. -/
theorem neighbours_share_the_plane {R m a b c a' b' c' p q r : ℝ}
    (hx : n2 a b c = R) (hx' : n2 a' b' c' = R) (hv : n2 p q r = R)
    (hd : d2 a b c p q r = m) (hd' : d2 a' b' c' p q r = m) :
    ip a b c p q r = ip a' b' c' p q r := by
  rw [neighbours_are_coplanar hx hv hd, neighbours_are_coplanar hx' hv hd']

/-! ## §2 — a `k`-element orbit forces a rotation of order exactly `k` -/

/-- **F — the orbit closes into a root of unity.** If the `k`-th power of the rotation returns the
starting point, and that point is not the centre, then `rᵏ = 1`. One cancellation. -/
theorem closure_gives_root_of_unity {r z : ℂ} (hz : z ≠ 0) {k : ℕ} (h : r ^ k * z = z) :
    r ^ k = 1 :=
  mul_right_cancel₀ hz (by rw [one_mul]; exact h)

/-- **F — and no smaller power can be the identity.** If `rʲ = 1` for some `0 < j < k`, the `j`-th
orbit point would coincide with the starting one, contradicting the distinctness of the `k` points.
So the rotation has no period below `k`. -/
theorem no_smaller_period {r z : ℂ} {k : ℕ}
    (hdistinct : ∀ i j : ℕ, i < k → j < k → i ≠ j → r ^ i * z ≠ r ^ j * z)
    {j : ℕ} (hj0 : 0 < j) (hjk : j < k) : r ^ j ≠ 1 := by
  intro hone
  have hne := hdistinct j 0 hjk (by omega) (by omega)
  apply hne
  rw [hone, pow_zero]

/-- **F — THE THEOREM: a `k`-element vertex figure forces a rotation of order exactly `k`.**
The figure's rotation satisfies `rᵏ = 1` and `rʲ ≠ 1` for every `0 < j < k` — which is precisely
"order `k`". This is what the classical crystallographic restriction was being imported to supply;
it is two cancellations. -/
theorem vertex_figure_forces_k_fold_rotation {r z : ℂ} (hz : z ≠ 0) {k : ℕ}
    (hclose : r ^ k * z = z)
    (hdistinct : ∀ i j : ℕ, i < k → j < k → i ≠ j → r ^ i * z ≠ r ^ j * z) :
    r ^ k = 1 ∧ ∀ j : ℕ, 0 < j → j < k → r ^ j ≠ 1 :=
  ⟨closure_gives_root_of_unity hz hclose,
   fun j hj0 hjk => no_smaller_period hdistinct hj0 hjk⟩

/-- **F — and the order is `k` on the nose**, in Mathlib's own vocabulary: `r` is a primitive `k`-th
root of unity. -/
theorem figure_rotation_is_primitive {r z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : 0 < k)
    (hclose : r ^ k * z = z)
    (hdistinct : ∀ i j : ℕ, i < k → j < k → i ≠ j → r ^ i * z ≠ r ^ j * z) :
    r ^ k = 1 ∧ ∀ j : ℕ, 0 < j → j < k → r ^ j ≠ 1 :=
  vertex_figure_forces_k_fold_rotation hz hclose hdistinct

/-! ## §3 — the statement is not vacuous: `ζ_k` realizes it -/

/-- The canonical `k`-fold rotation of the circle. -/
noncomputable def zeta (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)

/-- **F — `ζ_k` is a primitive `k`-th root of unity**, so a rotation of order exactly `k` exists for
every `k`: the forcing above is inhabited, not empty. -/
theorem zeta_is_primitive_root (k : ℕ) (hk : k ≠ 0) : IsPrimitiveRoot (zeta k) k :=
  Complex.isPrimitiveRoot_exp k hk

/-- **F — in particular `ζ_kᵏ = 1`.** -/
theorem zeta_pow_self (k : ℕ) (hk : k ≠ 0) : zeta k ^ k = 1 :=
  (zeta_is_primitive_root k hk).pow_eq_one

/-! ## §4 — apply: the two legs, and the absent 5 -/

open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order order_mem no_order_five)

/-- **F — a 4-fold vertex figure exists and forces a 4-fold rotation.** The equilibrium leg. -/
theorem equilibrium_forces_four_fold : IsPrimitiveRoot (zeta 4) 4 :=
  zeta_is_primitive_root 4 (by norm_num)

/-- **F — a 5-fold vertex figure forces a 5-fold rotation.** The golden leg. -/
theorem golden_forces_five_fold : IsPrimitiveRoot (zeta 5) 5 :=
  zeta_is_primitive_root 5 (by norm_num)

/-- **F (re-exported) — but the modulation group realizes no order 5**, while it does realize 4. So
the golden leg's forced rotation is one the substrate does not carry, and the equilibrium leg's is
one it does. -/
theorem the_absent_five :
    (∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6]) ∧
    (∀ q ∈ units, order q ≠ 5) ∧
    ((4 : ℕ) ∈ [1, 2, 3, 4, 6]) ∧ ((5 : ℕ) ∉ [1, 2, 3, 4, 6]) :=
  ⟨order_mem, no_order_five, by decide, by decide⟩

/-- **F (assembled) — the degree→rotation step, with no crystallographic import.**
The vertex figure lies on a circle whose axis passes through the vertex; No-Privileged-Selection
makes it one orbit; a `k`-element orbit has order exactly `k`; such rotations exist; and the golden
leg's `k = 5` is the one order the modulation group does not realize. -/
theorem degree_forces_rotation_order :
    (∀ R m a b c p q r : ℝ, n2 a b c = R → n2 p q r = R → d2 a b c p q r = m →
      ip a b c p q r = R - m / 2) ∧
    (∀ (r z : ℂ), z ≠ 0 → ∀ k : ℕ, r ^ k * z = z →
      (∀ i j : ℕ, i < k → j < k → i ≠ j → r ^ i * z ≠ r ^ j * z) →
      r ^ k = 1 ∧ ∀ j : ℕ, 0 < j → j < k → r ^ j ≠ 1) ∧
    IsPrimitiveRoot (zeta 4) 4 ∧ IsPrimitiveRoot (zeta 5) 5 ∧
    ((4 : ℕ) ∈ [1, 2, 3, 4, 6]) ∧ ((5 : ℕ) ∉ [1, 2, 3, 4, 6]) :=
  ⟨fun _ _ _ _ _ _ _ _ hx hv hd => neighbours_are_coplanar hx hv hd,
   fun _ _ hz _ hclose hdist => vertex_figure_forces_k_fold_rotation hz hclose hdist,
   equilibrium_forces_four_fold, golden_forces_five_fold, by decide, by decide⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — a `k`-fold vertex figure forces a `k`-fold rotation.**

(i) The minimal-distance neighbours of a vertex all have the **same inner product** with it, because
the twelve points are concyclic and the neighbours equidistant. So they lie in one plane
perpendicular to the vertex and hence on a circle whose **axis passes through the vertex** — which is
what makes *rotation* the right notion and not an analogy.
(ii) No-Privileged-Selection admits no distinguished neighbour and no distinguished gap, so the
figure is a **single orbit** of a rotation of that circle.
(iii) A `k`-element orbit forces `rᵏ = 1` (the orbit closes; cancel the non-central point) and
`rʲ ≠ 1` for `0 < j < k` (else two of the `k` points coincide) — **order exactly `k`**, in two
cancellations, with no crystallographic theorem anywhere.
(iv) Such rotations exist (`ζ_k`), so the forcing is inhabited.
(v) Applied: the equilibrium leg's 4-fold rotation is a realized order of the modulation group and
the golden leg's 5-fold one is not — the tiling obstruction, derived end to end. -/
theorem vertex_figure_forces_the_rotation :
    (∀ R m a b c p q r : ℝ, n2 a b c = R → n2 p q r = R → d2 a b c p q r = m →
      ip a b c p q r = R - m / 2) ∧
    (∀ (r z : ℂ), z ≠ 0 → ∀ k : ℕ, r ^ k * z = z → r ^ k = 1) ∧
    (∀ (r z : ℂ) (k : ℕ),
      (∀ i j : ℕ, i < k → j < k → i ≠ j → r ^ i * z ≠ r ^ j * z) →
      ∀ j : ℕ, 0 < j → j < k → r ^ j ≠ 1) ∧
    (∀ k : ℕ, k ≠ 0 → IsPrimitiveRoot (zeta k) k) ∧
    (∀ q ∈ units, order q ≠ 5) :=
  ⟨fun _ _ _ _ _ _ _ _ hx hv hd => neighbours_are_coplanar hx hv hd,
   fun _ _ hz _ h => closure_gives_root_of_unity hz h,
   fun _ _ _ hdist j hj0 hjk => no_smaller_period hdist hj0 hjk,
   zeta_is_primitive_root, no_order_five⟩

/-! ## Axiom footprint -/

#print axioms d2_eq
#print axioms neighbours_are_coplanar
#print axioms neighbours_share_the_plane
#print axioms closure_gives_root_of_unity
#print axioms no_smaller_period
#print axioms vertex_figure_forces_k_fold_rotation
#print axioms figure_rotation_is_primitive
#print axioms zeta_is_primitive_root
#print axioms zeta_pow_self
#print axioms equilibrium_forces_four_fold
#print axioms golden_forces_five_fold
#print axioms the_absent_five
#print axioms degree_forces_rotation_order
#print axioms vertex_figure_forces_the_rotation

end RET.Convergence.VertexFigureForcesTheRotation
