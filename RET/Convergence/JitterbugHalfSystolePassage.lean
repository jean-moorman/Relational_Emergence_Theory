/-
Copyright (c) 2026 RET program. GPL-3.0.

# JitterbugHalfSystolePassage — the vector-equilibrium ↔ golden flex is the traverse between the
  two antipodal weld presentations: the equilibrium condition forces `t = 1`, the all-edges-equal
  condition forces `t = φ`, and `1 = scaleAddress 0`, `φ = scaleAddress ½` — exactly one half-systole

## The derivation (maintainer thread 2026-07-25; nothing assumed, everything computed)

Twelve points, three mutually perpendicular rectangles of aspect ratio `t`:

  > `(0, ±1, ±t)` · `(±t, 0, ±1)` · `(±1, ±t, 0)`

All twelve are equidistant from the origin for every `t` (`verts_concyclic`, one theorem covering all
sign choices), so the family is a genuine one-parameter deformation on a sphere. Three squared
distances exhaust its metric content (`shortSide_sq`, `longSide_sq`, `cross_sq`), each computed from
the coordinates by `ring` — nothing posited.

Two conditions can be *stated* on that family, and each **forces** its parameter:

  · **equilibrium** (circumradius = the cross distance — radial extent equals connective extent):
    `1 + t² = 2t² − 2t + 2 ⟺ (t−1)² = 0 ⟺ t = 1` (`equilibrium_iff`). Equivalently the rectangles
    are *squares* (`rectangle_square_iff`).
  · **all edges equal** (the cross distance equals the rectangle's short side — full regularity):
    `2t² − 2t + 2 = 4 ⟺ t² = t + 1 ⟺ t = φ` for `t > 0` (`allEdgesEqual_iff_golden`,
    `allEdgesEqual_iff_phi`). **The golden equation is the regularity condition** — φ is an OUTPUT
    of demanding equal edges, not an input.

Those two forced parameters are exactly the two antipodal weld presentations of
`GenerationWeldReflection`: `scaleAddress 0 = 1` (ambient weld) and
`scaleAddress ½ = φ` (generation weld). So the flex from equilibrium to regularity **is** the
half-systole traverse (`passage_is_half_systole`, `passage_endpoints`), and its midpoint is the
quarter-systole mediator `√φ = scaleAddress ¼` — at which **neither** condition holds
(`midpoint_is_neither`), because `1 < √φ < φ` strictly. The mediator sits between the two named
configurations exactly as `MutualForcingNoSelfMediation.quarter_off_presentation_lattice` puts `¼`
off the presentation lattice, and `√φ` is irrational (`sqrt_phi_irrational`, reused).

## The rest of the arc (all decided, none assumed)

  · **combinatorics** (§6): the flex adds one diagonal per square — `24 + 6 = 30` edges,
    `8 + 2·6 = 20` faces, vertices fixed at `12`, Euler `= 2` on both sides (`euler_invariant`).
    The 8 triangles are the arithmetic invariant; the 6 squares are what changes.
  · **the per-square binary** (§7): a cyclically-labelled square has exactly two diagonals — the
    antipodal pairs `{i, i+2}` (`sqDiagonals_card`, `antipodal_is_diagonal`), i.e. a genuine ℤ/2 per
    square; six squares give `2⁶ = 64` choices (`total_choices`), of which the coherent (constant)
    ones inject from `ZMod 2` — **exactly two, the chiral pair** (`coherent_injective`).
  · **duality and closure** (§8): with `dual ⟨V,E,F⟩ = ⟨F,E,V⟩`, the primal leg's members dualize to
    the dual leg's (`dual_cubocta` = the rhombic dodecahedron `⟨14,24,12⟩`; `dual_icosa` = the
    dodecahedron `⟨20,30,12⟩`), and among the five Platonic solids the self-dual one is
    **unique — the tetrahedron** (`unique_selfDual`, decided over the whole family). That unique
    self-dual member is where a primal leg and its dual image can meet.

## Honest scope

F (0-sorry): every statement above, computed or decided — no `Unit` attestation, no axiom, no
identification carried inside any theorem. The names ("cuboctahedron", "icosahedron", …) are
conventional labels on the configurations; the CONTENT is the metric relations and the forced
parameters, which is what the theorems state. Not formalized (and not asserted anywhere below):
that the rhombic dodecahedron tiles 3-space while the regular dodecahedron does not (classical), and
that the cross distance is the *minimal* distance (i.e. literally an edge) at each `t` — the
conditions here are stated as relations among the three computed distances, which is what forces the
parameters. Axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`.
-/

import RET.Convergence.MutualForcingNoSelfMediation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.JitterbugHalfSystolePassage

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (scaleAddress_zero' scaleAddress_half phi_pos)
open RET.Convergence.MutualForcingNoSelfMediation
  (phi_sq' sqrt_phi_irrational isometric_mediator_is_quarter_systole)

/-! ## §1 — the family: squared distances and squared norms, computed from coordinates -/

/-- Squared Euclidean distance between two points of 3-space. -/
def d2 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) : ℝ := (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2

/-- Squared distance from the origin. -/
def n2 (x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + z ^ 2

/-- **F — all twelve vertices are concyclic, for every `t`.** One statement covering every sign
choice: with `a² = 1` and `b² = t²`, the three families `(0,a,b)`, `(b,0,a)`, `(a,b,0)` all have
squared norm `1 + t²`. So the family is a genuine one-parameter deformation on a fixed sphere. -/
theorem verts_concyclic {t a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = t ^ 2) :
    n2 0 a b = 1 + t ^ 2 ∧ n2 b 0 a = 1 + t ^ 2 ∧ n2 a b 0 = 1 + t ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold n2; rw [ha, hb]; ring

/-- **F — the circumradius²** of the family: `1 + t²`. -/
theorem circum_sq (t : ℝ) : n2 0 1 t = 1 + t ^ 2 := by unfold n2; ring

/-- **F — the rectangle's SHORT side²** (`(0,1,t)` to `(0,−1,t)`): `4`, independent of `t`. -/
theorem shortSide_sq (t : ℝ) : d2 0 1 t 0 (-1) t = 4 := by unfold d2; ring

/-- **F — the rectangle's LONG side²** (`(0,1,t)` to `(0,1,−t)`): `4t²`. -/
theorem longSide_sq (t : ℝ) : d2 0 1 t 0 1 (-t) = 4 * t ^ 2 := by unfold d2; ring

/-- **F — the CROSS distance²** between adjacent rectangles (`(0,1,t)` to `(t,0,1)`):
`2t² − 2t + 2`. This is the connective distance the flex acts on. -/
theorem cross_sq (t : ℝ) : d2 0 1 t t 0 1 = 2 * t ^ 2 - 2 * t + 2 := by unfold d2; ring

/-! ## §2 — the equilibrium condition FORCES `t = 1` -/

/-- **Equilibrium**: the radial extent (circumradius) equals the connective extent (cross distance)
— the vector-equilibrium condition, stated as a relation between two computed distances. -/
def Equilibrium (t : ℝ) : Prop := n2 0 1 t = d2 0 1 t t 0 1

/-- **F — the equilibrium condition forces `t = 1`.** `1 + t² = 2t² − 2t + 2 ⟺ (t−1)² = 0`. -/
theorem equilibrium_iff (t : ℝ) : Equilibrium t ↔ t = 1 := by
  unfold Equilibrium
  rw [circum_sq, cross_sq]
  constructor
  · intro h; nlinarith [sq_nonneg (t - 1)]
  · rintro rfl; ring

/-- **F — equivalently, the rectangles are SQUARES exactly at `t = 1`** (long side = short side),
for `t > 0`. -/
theorem rectangle_square_iff {t : ℝ} (ht : 0 < t) :
    d2 0 1 t 0 1 (-t) = d2 0 1 t 0 (-1) t ↔ t = 1 := by
  rw [longSide_sq, shortSide_sq]
  constructor
  · intro h; nlinarith
  · rintro rfl; ring

/-! ## §3 — the regularity condition FORCES the golden equation, hence `t = φ` -/

/-- **All edges equal**: the cross distance equals the rectangle's short side — full regularity of
the configuration, again a relation between computed distances. -/
def AllEdgesEqual (t : ℝ) : Prop := d2 0 1 t t 0 1 = d2 0 1 t 0 (-1) t

/-- **F — the regularity condition IS the golden equation.** `2t² − 2t + 2 = 4 ⟺ t² = t + 1`.
φ is the OUTPUT of demanding equal edges, not an input. -/
theorem allEdgesEqual_iff_golden (t : ℝ) : AllEdgesEqual t ↔ t ^ 2 = t + 1 := by
  unfold AllEdgesEqual
  rw [cross_sq, shortSide_sq]
  constructor <;> intro h <;> nlinarith [h]

/-- **F — on the positive branch the regularity condition forces `t = φ`.** The other root of
`t² = t + 1` is `1 − φ < 0`. -/
theorem allEdgesEqual_iff_phi {t : ℝ} (ht : 0 < t) : AllEdgesEqual t ↔ t = phi := by
  rw [allEdgesEqual_iff_golden]
  constructor
  · intro h
    have hfac : (t - phi) * (t + phi - 1) = 0 := by nlinarith [phi_sq', h]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith [sub_eq_zero.mp h1]
    · exfalso; have := one_lt_phi; linarith
  · rintro rfl; exact phi_sq'

/-! ## §4 — THE PASSAGE: the two forced parameters are the two weld presentations -/

/-- **F — the equilibrium parameter IS the ambient weld's presentation value** `scaleAddress 0`. -/
theorem equilibrium_at_ambient_weld : Equilibrium (scaleAddress 0) := by
  rw [equilibrium_iff]; exact scaleAddress_zero'

/-- **F — the regularity parameter IS the generation weld's presentation value**
`scaleAddress ½`. -/
theorem allEdgesEqual_at_generation_weld : AllEdgesEqual (scaleAddress (1 / 2)) := by
  rw [allEdgesEqual_iff_phi (by rw [scaleAddress_half]; exact phi_pos)]
  exact scaleAddress_half

/-- **F — the endpoints, named**: the unique equilibrium parameter is `scaleAddress 0 = 1`; the
unique positive regularity parameter is `scaleAddress ½ = φ`. -/
theorem passage_endpoints :
    (∀ t : ℝ, Equilibrium t ↔ t = scaleAddress 0) ∧
    (∀ t : ℝ, 0 < t → (AllEdgesEqual t ↔ t = scaleAddress (1 / 2))) := by
  constructor
  · intro t; rw [equilibrium_iff, scaleAddress_zero']
  · intro t ht; rw [allEdgesEqual_iff_phi ht, scaleAddress_half]

/-- **F — THE PASSAGE IS ONE HALF-SYSTOLE.** The scale-axis separation between the equilibrium
parameter and the regularity parameter is `systole/2`: the flex traverses exactly the offset between
the two antipodal weld presentations. -/
theorem passage_is_half_systole :
    Real.log (scaleAddress (1 / 2)) - Real.log (scaleAddress 0) = systole / 2 := by
  rw [show scaleAddress (1 / 2) = Real.exp (systole * (1 / 2)) from rfl,
    show scaleAddress 0 = Real.exp (systole * 0) from rfl, Real.log_exp, Real.log_exp]
  ring

/-! ## §5 — the midpoint is the mediator, and it is NEITHER configuration -/

/-- **F — the mediator lies strictly between the two presentations**: `1 < √φ < φ`. -/
theorem sqrt_phi_strictly_between : 1 < Real.sqrt phi ∧ Real.sqrt phi < phi := by
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have hpos : (0 : ℝ) < phi := phi_pos
  constructor
  · have : Real.sqrt 1 < Real.sqrt phi := Real.sqrt_lt_sqrt (by norm_num) h1
    simpa using this
  · have hsq : Real.sqrt phi ^ 2 = phi := Real.sq_sqrt hpos.le
    nlinarith [Real.sqrt_nonneg phi, hsq]

/-- **F — at the quarter-systole midpoint NEITHER condition holds.** The mediator
`√φ = scaleAddress ¼` is neither the equilibrium parameter nor the regularity parameter — there is
no distinguished configuration at the middle of the passage. -/
theorem midpoint_is_neither :
    ¬ Equilibrium (Real.sqrt phi) ∧ ¬ AllEdgesEqual (Real.sqrt phi) := by
  obtain ⟨hlo, hhi⟩ := sqrt_phi_strictly_between
  have hpos : 0 < Real.sqrt phi := by linarith
  constructor
  · rw [equilibrium_iff]; intro h; rw [h] at hlo; exact lt_irrefl 1 hlo
  · rw [allEdgesEqual_iff_phi hpos]; intro h; rw [h] at hhi; exact lt_irrefl phi hhi

/-- **F — the midpoint IS the quarter-systole address, and it is irrational** (both reused from
`MutualForcingNoSelfMediation`): the passage's mediator is off the presentation lattice. -/
theorem midpoint_is_quarter_systole :
    Real.sqrt phi = scaleAddress (1 / 4) ∧ Irrational (Real.sqrt phi) :=
  ⟨isometric_mediator_is_quarter_systole, sqrt_phi_irrational⟩

/-! ## §6 — the combinatorial flex: one diagonal per square -/

/-- Vertex / edge / face counts of a closed polyhedral surface. -/
structure PolyCount where
  V : ℕ
  E : ℕ
  F : ℕ
deriving DecidableEq, Repr

/-- The Euler characteristic `V − E + F`. -/
def euler (p : PolyCount) : ℤ := (p.V : ℤ) - (p.E : ℤ) + (p.F : ℤ)

/-- The equilibrium configuration's counts (8 triangles + 6 squares = 14 faces). -/
def cubocta : PolyCount := ⟨12, 24, 14⟩
/-- The regular configuration's counts (20 triangles). -/
def icosa : PolyCount := ⟨12, 30, 20⟩

/-- **F — the faces of the equilibrium configuration split as `8 + 6`** (rigid triangles + flexing
squares). -/
theorem cubocta_face_split : cubocta.F = 8 + 6 := by decide

/-- **F — vertices are unchanged by the flex.** -/
theorem flex_vertices : icosa.V = cubocta.V := by decide

/-- **F — the flex adds exactly one edge per square**: `24 + 6 = 30`. -/
theorem flex_edges : icosa.E = cubocta.E + 6 := by decide

/-- **F — each square becomes two triangles**: `8 + 2·6 = 20` faces. -/
theorem flex_faces : icosa.F = 8 + 2 * 6 := by decide

/-- **F — Euler characteristic is invariant across the flex** (both `= 2`). -/
theorem euler_invariant : euler cubocta = 2 ∧ euler icosa = 2 ∧ euler cubocta = euler icosa := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [euler, cubocta, icosa]

/-! ## §7 — the per-square binary and the chiral pair -/

/-- The two diagonals of a cyclically-labelled square. -/
def sqDiagonals : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}

/-- **F — a square has exactly two diagonals**: the flex's choice is a genuine ℤ/2 per square. -/
theorem sqDiagonals_card : sqDiagonals.card = 2 := by decide

/-- **F — the diagonals are exactly the antipodal pairs `{i, i+2}`**: for every vertex label `i`,
the pair `{i, i+2}` is one of the two diagonals. -/
theorem antipodal_is_diagonal : ∀ i : Fin 4, ({i, i + 2} : Finset (Fin 4)) ∈ sqDiagonals := by decide

/-- **F — six squares carry `2⁶ = 64` independent diagonal choices.** -/
theorem total_choices : Fintype.card (Fin 6 → ZMod 2) = 64 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num

/-- **F — the coherent (constant) choices inject from `ZMod 2`, hence number exactly two**: the
chiral pair. A coherent choice is one assigning the same diagonal-class to every square. -/
theorem coherent_injective :
    Function.Injective (fun b : ZMod 2 => (Function.const (Fin 6) b)) := by
  intro a b h
  exact congrFun h 0

/-- **F — there are exactly two coherent choices.** -/
theorem coherent_card : Fintype.card (ZMod 2) = 2 := by decide

/-! ## §8 — duality, the dual leg, and the unique self-dual meeting point -/

/-- Polyhedral duality on counts: vertices and faces exchange. -/
def dual (p : PolyCount) : PolyCount := ⟨p.F, p.E, p.V⟩

/-- **F — duality is an involution.** -/
theorem dual_involutive (p : PolyCount) : dual (dual p) = p := rfl

/-- Self-duality of counts. -/
def SelfDual (p : PolyCount) : Prop := dual p = p

instance (p : PolyCount) : Decidable (SelfDual p) := by unfold SelfDual; infer_instance

/-- The rhombic dodecahedron's counts — the dual of the equilibrium configuration. -/
def rhombicDodeca : PolyCount := ⟨14, 24, 12⟩

/-- **F — the DUAL LEG at the equilibrium end**: the equilibrium configuration dualizes to the
rhombic dodecahedron. -/
theorem dual_cubocta : dual cubocta = rhombicDodeca := by decide

/-- The regular dodecahedron's counts. -/
def dodeca : PolyCount := ⟨20, 30, 12⟩

/-- **F — the DUAL LEG at the golden end**: the regular configuration dualizes to the
dodecahedron. -/
theorem dual_icosa : dual icosa = dodeca := by decide

/-- **F — the dual leg's own flex mirrors the primal one**: vertices and faces exchange roles, edge
counts agree with the primal leg's. -/
theorem dual_leg_edges : rhombicDodeca.E = cubocta.E ∧ dodeca.E = icosa.E := by decide

/-- The five Platonic solids. -/
inductive Platonic
  | tetra | cube | octa | dodeca | icosa
deriving DecidableEq, Repr, Fintype

/-- Their vertex/edge/face counts. -/
def Platonic.count : Platonic → PolyCount
  | .tetra => ⟨4, 6, 4⟩
  | .cube => ⟨8, 12, 6⟩
  | .octa => ⟨6, 12, 8⟩
  | .dodeca => ⟨20, 30, 12⟩
  | .icosa => ⟨12, 30, 20⟩

/-- **F — all five satisfy Euler's relation.** -/
theorem platonic_euler : ∀ p : Platonic, euler p.count = 2 := by
  intro p; cases p <;> · unfold euler Platonic.count; norm_num

/-- **F — the tetrahedron is self-dual.** -/
theorem tetra_selfDual : SelfDual Platonic.tetra.count := by decide

/-- **F — THE MEETING POINT IS UNIQUE: the tetrahedron is the ONLY self-dual Platonic solid.**
A primal leg and its dual image can coincide only there. -/
theorem unique_selfDual : ∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra := by decide

/-- **F — the two legs' endpoints are genuinely distinct objects** (neither end of either leg is
self-dual): the flex does not close on itself; only the self-dual member closes. -/
theorem legs_not_selfDual :
    ¬ SelfDual cubocta ∧ ¬ SelfDual icosa ∧ ¬ SelfDual rhombicDodeca ∧ ¬ SelfDual dodeca := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §9 — capstone -/

/-- **F (capstone) — the jitterbug as the half-systole passage between the two weld presentations.**

(i) Twelve concyclic points, one parameter `t` (three perpendicular rectangles of aspect ratio `t`).
(ii) The equilibrium condition (radial extent = connective extent) FORCES `t = 1`.
(iii) The all-edges-equal condition FORCES the golden equation `t² = t + 1`, hence `t = φ` on the
positive branch — φ is an output of regularity, not an input.
(iv) Those two forced parameters are exactly `scaleAddress 0` and `scaleAddress ½`, separated by
`systole/2`: the flex IS the traverse between the two antipodal weld presentations.
(v) At the quarter-systole midpoint `√φ` NEITHER condition holds — the mediator is off the
presentation lattice.
(vi) Combinatorially the flex adds one edge per square (`24+6=30`) and splits each square into two
triangles (`8+2·6=20`), vertices fixed, Euler invariant; the choice is a ℤ/2 per square (a square has
exactly two diagonals), with the coherent choices exactly two — the chiral pair.
(vii) Under duality the legs exchange (`cubocta ↦ rhombicDodeca`, `icosa ↦ dodeca`), and among the
five Platonic solids the self-dual member — the only place a leg and its dual image can meet — is
uniquely the tetrahedron. -/
theorem jitterbug_half_systole_passage :
    (∀ t : ℝ, Equilibrium t ↔ t = scaleAddress 0) ∧
    (∀ t : ℝ, 0 < t → (AllEdgesEqual t ↔ t = scaleAddress (1 / 2))) ∧
    (∀ t : ℝ, AllEdgesEqual t ↔ t ^ 2 = t + 1) ∧
    (Real.log (scaleAddress (1 / 2)) - Real.log (scaleAddress 0) = systole / 2) ∧
    (¬ Equilibrium (Real.sqrt phi) ∧ ¬ AllEdgesEqual (Real.sqrt phi)) ∧
    (icosa.V = cubocta.V ∧ icosa.E = cubocta.E + 6 ∧ icosa.F = 8 + 2 * 6) ∧
    (euler cubocta = euler icosa) ∧
    (sqDiagonals.card = 2 ∧ Fintype.card (Fin 6 → ZMod 2) = 64) ∧
    (dual cubocta = rhombicDodeca ∧ dual icosa = dodeca) ∧
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) :=
  ⟨passage_endpoints.1, passage_endpoints.2, allEdgesEqual_iff_golden,
   passage_is_half_systole, midpoint_is_neither,
   ⟨flex_vertices, flex_edges, flex_faces⟩, euler_invariant.2.2,
   ⟨sqDiagonals_card, total_choices⟩, ⟨dual_cubocta, dual_icosa⟩, unique_selfDual⟩

/-! ## §10 — THE FULL SYSTOLE: one half-turn per register, closing a 4-cycle

The flex supplies a half-systole (`t : 1 → φ`) and **cannot supply the second**: within the family the
only distinguished parameters are `t = 1` and `t = φ` (§2–§3), and the flex's own weld `√φ` is hosted
by neither configuration (§5) — no register mediates its own binary. So the second half-turn must
come from the *other* register, and the other register's half-turn is **duality** (`dual_involutive`).

Hence the full closure is a **4-cycle alternating the two half-turns**, one per register:

  > cuboctahedron —flex→ icosahedron —dual→ dodecahedron —flex→ rhombic dodecahedron —dual→ cuboctahedron

Its four corners are the Klein-four orbit of the two binaries (radial × register), its three
involutions are flex / dual / their product (the *diagonal*, cuboctahedron ↔ dodecahedron), and
**no corner is a weld**: none is self-dual (`no_corner_selfDual`), while among the Platonic solids the
self-dual member is uniquely the tetrahedron (`unique_selfDual`). The cycle closes as a cycle; its
weld lies outside it. -/

/-- Face-resolved counts: vertices, edges, triangular faces, quadrilateral faces. -/
structure FaceCount where
  V : ℕ
  E : ℕ
  tri : ℕ
  sq : ℕ
deriving DecidableEq, Repr

/-- Forget the face-type split. -/
def FaceCount.toPoly (p : FaceCount) : PolyCount := ⟨p.V, p.E, p.tri + p.sq⟩

/-- **The flex rule, stated generally**: every square gains one diagonal (so the edge count rises by
the number of squares) and thereby splits into two triangles; vertices are untouched. -/
def flexRule (p : FaceCount) : FaceCount := ⟨p.V, p.E + p.sq, p.tri + 2 * p.sq, 0⟩

/-- **F — the flex preserves the Euler characteristic for EVERY input**, not merely for the two
configurations at hand: `V − (E+sq) + (tri+2sq) = V − E + (tri+sq)`. The invariance is a property of
the rule, not a numerical coincidence. -/
theorem flexRule_euler (p : FaceCount) : euler (flexRule p).toPoly = euler p.toPoly := by
  unfold euler flexRule FaceCount.toPoly
  push_cast
  ring

/-- **F — the flex leaves the vertex count fixed and empties the squares**, for every input. -/
theorem flexRule_vertices_and_squares (p : FaceCount) :
    (flexRule p).V = p.V ∧ (flexRule p).sq = 0 := ⟨rfl, rfl⟩

/-- The equilibrium configuration, face-resolved: 8 triangles + 6 squares. -/
def cuboctaFC : FaceCount := ⟨12, 24, 8, 6⟩

/-- **F — the general rule reproduces the flex on the equilibrium configuration**: it lands exactly
on the regular (all-triangle) configuration. -/
theorem flexRule_at_cubocta : flexRule cuboctaFC = ⟨12, 30, 20, 0⟩ := by decide

/-- **F — and at the level of `PolyCount` it is the primal leg** `cubocta ↦ icosa`. -/
theorem flexRule_primal_leg : cuboctaFC.toPoly = cubocta ∧ (flexRule cuboctaFC).toPoly = icosa := by
  constructor <;> decide

/-! ### The four corners and the two register half-turns -/

/-- The four corners of the closure cycle: the Klein-four orbit of (radial × register). -/
inductive Corner
  | equilibriumPrimal   -- cuboctahedron
  | goldenPrimal        -- icosahedron
  | goldenDual          -- dodecahedron
  | equilibriumDual     -- rhombic dodecahedron
deriving DecidableEq, Repr, Fintype

/-- The corners' vertex/edge/face counts. -/
def Corner.count : Corner → PolyCount
  | .equilibriumPrimal => cubocta
  | .goldenPrimal => icosa
  | .goldenDual => dodeca
  | .equilibriumDual => rhombicDodeca

/-- **F — there are exactly four corners.** -/
theorem four_corners : Fintype.card Corner = 4 := by decide

/-- The **radial half-turn**: the flex, exchanging equilibrium and golden on whichever leg. -/
def flexOp : Corner → Corner
  | .equilibriumPrimal => .goldenPrimal
  | .goldenPrimal => .equilibriumPrimal
  | .goldenDual => .equilibriumDual
  | .equilibriumDual => .goldenDual

/-- The **register half-turn**: duality, exchanging primal and dual at either parameter. -/
def dualOp : Corner → Corner
  | .equilibriumPrimal => .equilibriumDual
  | .equilibriumDual => .equilibriumPrimal
  | .goldenPrimal => .goldenDual
  | .goldenDual => .goldenPrimal

/-- The **product involution** — the diagonal move (cuboctahedron ↔ dodecahedron,
icosahedron ↔ rhombic dodecahedron): the twisted cell, both registers at once. -/
def twistOp (c : Corner) : Corner := flexOp (dualOp c)

/-- **F — `dualOp` REALIZES polyhedral duality on the counts.** Not a relabelling: applying `dualOp`
to a corner and taking counts agrees with exchanging `V` and `F`. -/
theorem count_dualOp (c : Corner) : (dualOp c).count = dual c.count := by
  cases c <;> decide

/-- **F — the two legs, at the level of counts**: the primal leg `cubocta ↦ icosa` and the dual leg
`rhombicDodeca ↦ dodeca` are the two values of `flexOp`. -/
theorem both_legs :
    (Corner.equilibriumPrimal.count = cubocta ∧
      (flexOp Corner.equilibriumPrimal).count = icosa) ∧
    (Corner.equilibriumDual.count = rhombicDodeca ∧
      (flexOp Corner.equilibriumDual).count = dodeca) := by decide

/-- **F — THE COMMUTING SQUARE**: `dual ∘ flex = flexDual ∘ dual`. The primal leg's flex followed by
duality equals duality followed by the dual leg's flex — the two half-turns are independent
coordinates. -/
theorem commuting_square (c : Corner) : dualOp (flexOp c) = flexOp (dualOp c) := by
  cases c <;> decide

/-- **F — the commuting square at the level of counts.** -/
theorem commuting_square_counts (c : Corner) :
    dual (flexOp c).count = (flexOp (dualOp c)).count := by
  cases c <;> decide

/-! ### The Klein four-group structure -/

/-- **F — both register half-turns are involutions.** -/
theorem ops_involutive (c : Corner) : flexOp (flexOp c) = c ∧ dualOp (dualOp c) = c := by
  cases c <;> exact ⟨rfl, rfl⟩

/-- **F — so is their product.** -/
theorem twist_involutive (c : Corner) : twistOp (twistOp c) = c := by cases c <;> rfl

/-- **F — no half-turn has a fixed point**: each of the three genuinely moves every corner. This is
what makes the group Klein-four rather than degenerate. -/
theorem ops_fixed_point_free (c : Corner) :
    flexOp c ≠ c ∧ dualOp c ≠ c ∧ twistOp c ≠ c := by
  cases c <;> exact ⟨by decide, by decide, by decide⟩

/-- **F — the three involutions compose as the Klein four-group**: any two distinct non-identity
elements compose to the third. -/
theorem klein_four_composition (c : Corner) :
    flexOp (dualOp c) = twistOp c ∧
    dualOp (twistOp c) = flexOp c ∧
    flexOp (twistOp c) = dualOp c := by
  cases c <;> exact ⟨rfl, rfl, rfl⟩

/-- **F — the diagonal is the twisted move**: it carries the ambient equilibrium straight to the
golden dual (cuboctahedron ↔ dodecahedron) and the golden primal to the equilibrium dual
(icosahedron ↔ rhombic dodecahedron) — both registers changing at once. -/
theorem twist_is_the_diagonal :
    twistOp .equilibriumPrimal = .goldenDual ∧
    twistOp .goldenDual = .equilibriumPrimal ∧
    twistOp .goldenPrimal = .equilibriumDual ∧
    twistOp .equilibriumDual = .goldenPrimal := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### The 4-cycle closes -/

/-- **F — THE FULL SYSTOLE CLOSES.** Alternating the two register half-turns four times returns every
corner to itself: flex, dual, flex, dual = identity. One half-turn per register, twice. -/
theorem full_cycle_closes (c : Corner) : dualOp (flexOp (dualOp (flexOp c))) = c := by
  cases c <;> rfl

/-- **F — and the cycle visits all four corners**, in the stated order, starting from the ambient
equilibrium: cuboctahedron → icosahedron → dodecahedron → rhombic dodecahedron → cuboctahedron. -/
theorem cycle_visits_all_four :
    flexOp .equilibriumPrimal = .goldenPrimal ∧
    dualOp .goldenPrimal = .goldenDual ∧
    flexOp .goldenDual = .equilibriumDual ∧
    dualOp .equilibriumDual = .equilibriumPrimal := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **F — a single register cannot close the cycle**: two flexes return you where you started
(without having visited the dual leg), and likewise two duals. Neither register alone traverses the
four corners — the closure genuinely needs both. -/
theorem single_register_does_not_close (c : Corner) :
    flexOp (flexOp c) = c ∧ dualOp (dualOp c) = c ∧
    flexOp c ≠ dualOp c := by
  cases c <;> exact ⟨rfl, rfl, by decide⟩

/-! ### The cycle's weld lies outside the cycle -/

/-- **F — NO corner of the closure cycle is self-dual.** The cycle closes as a cycle, but none of its
four members is a fixed point of the register involution. -/
theorem no_corner_selfDual (c : Corner) : ¬ SelfDual c.count := by
  cases c <;> decide

/-- **F (assembled) — the weld lies outside the cycle.** No corner is self-dual, while among the five
Platonic solids the self-dual member exists and is uniquely the tetrahedron. The locus where a leg
and its dual image coincide is therefore not on the cycle — the closure must leave the family to
reach its own weld, exactly as the flex's weld `√φ` is hosted by neither configuration (§5). -/
theorem weld_outside_the_cycle :
    (∀ c : Corner, ¬ SelfDual c.count) ∧
    SelfDual Platonic.tetra.count ∧
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) :=
  ⟨no_corner_selfDual, tetra_selfDual, unique_selfDual⟩

/-! ### §10 capstone -/

/-- **F (capstone) — the full systole is the closed 4-cycle, one half-turn per register.**

(i) The flex, stated as a general rule (one diagonal per square, each square splitting in two),
preserves the Euler characteristic for *every* input and reproduces the primal leg at the
equilibrium configuration.
(ii) The four corners carry the counts of the cuboctahedron, icosahedron, dodecahedron and rhombic
dodecahedron; `dualOp` realizes polyhedral duality on those counts.
(iii) The two register half-turns COMMUTE (`dual ∘ flex = flexDual ∘ dual`), both at corner level and
at count level.
(iv) They generate the Klein four-group: both involutions, their product an involution, all three
fixed-point-free, any two composing to the third — with the product being the diagonal
(cuboctahedron ↔ dodecahedron).
(v) Alternating them four times closes (`flex, dual, flex, dual = id`) and visits all four corners;
neither register alone traverses them.
(vi) No corner is self-dual, while the tetrahedron is uniquely so among the Platonic solids: the
cycle closes as a cycle, and its weld lies outside it. -/
theorem full_systole_is_the_closed_cycle :
    (∀ p : FaceCount, euler (flexRule p).toPoly = euler p.toPoly) ∧
    ((flexRule cuboctaFC).toPoly = icosa) ∧
    (∀ c : Corner, (dualOp c).count = dual c.count) ∧
    (∀ c : Corner, dualOp (flexOp c) = flexOp (dualOp c)) ∧
    (∀ c : Corner, flexOp (flexOp c) = c ∧ dualOp (dualOp c) = c ∧ twistOp (twistOp c) = c) ∧
    (∀ c : Corner, flexOp c ≠ c ∧ dualOp c ≠ c ∧ twistOp c ≠ c) ∧
    (∀ c : Corner, dualOp (flexOp (dualOp (flexOp c))) = c) ∧
    (∀ c : Corner, ¬ SelfDual c.count) ∧
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) :=
  ⟨flexRule_euler, flexRule_primal_leg.2, count_dualOp, commuting_square,
   fun c => ⟨(ops_involutive c).1, (ops_involutive c).2, twist_involutive c⟩,
   ops_fixed_point_free, full_cycle_closes, no_corner_selfDual, unique_selfDual⟩

/-! ## Axiom footprint -/

#print axioms flexRule_euler
#print axioms flexRule_primal_leg
#print axioms count_dualOp
#print axioms commuting_square
#print axioms commuting_square_counts
#print axioms ops_involutive
#print axioms twist_involutive
#print axioms ops_fixed_point_free
#print axioms klein_four_composition
#print axioms twist_is_the_diagonal
#print axioms full_cycle_closes
#print axioms cycle_visits_all_four
#print axioms single_register_does_not_close
#print axioms no_corner_selfDual
#print axioms weld_outside_the_cycle
#print axioms full_systole_is_the_closed_cycle

#print axioms verts_concyclic
#print axioms equilibrium_iff
#print axioms rectangle_square_iff
#print axioms allEdgesEqual_iff_golden
#print axioms allEdgesEqual_iff_phi
#print axioms equilibrium_at_ambient_weld
#print axioms allEdgesEqual_at_generation_weld
#print axioms passage_is_half_systole
#print axioms sqrt_phi_strictly_between
#print axioms midpoint_is_neither
#print axioms midpoint_is_quarter_systole
#print axioms euler_invariant
#print axioms sqDiagonals_card
#print axioms antipodal_is_diagonal
#print axioms total_choices
#print axioms coherent_injective
#print axioms dual_cubocta
#print axioms dual_icosa
#print axioms platonic_euler
#print axioms unique_selfDual
#print axioms jitterbug_half_systole_passage

end RET.Convergence.JitterbugHalfSystolePassage
