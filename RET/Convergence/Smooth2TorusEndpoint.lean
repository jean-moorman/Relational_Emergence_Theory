/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.Smooth2TorusEndpoint: the smooth 2-manifold endpoint (partial)

**WS16's Smooth_2 endpoint, natively** (drafts/2026-05-29_reframe-first-pivot/
04_SMOOTH2_NULL_CIRCLE_REFRAME.md, peer-routed via WS12 on-demand charter
2026-05-29). The reframe finds that the smooth-2-manifold endpoint WS16's
Smooth_2 operation targets is RET-native and tractable-now, no derived-
algebraic-geometry needed: it is the universal cover ℝ² of the 2-torus
T² = U(1)², i.e. **two copies of the phase-circle cover ℝ → U(1)** already
shipped 0-sorry at `RET.Convergence.UniversalCoverCarrier`.

T² is the object the existing modular arc already computes on:
* `PhaseHolonomyDefect`'s `VU = e^{2πiθ}UV` is the noncommutative 2-torus A_θ;
* `GL2ZMobiusOrbits` is GL₂(ℤ) acting on T²;
* `CatMapKTheory` is its K-theory.

This module ships TWO Tier-1 results that go through cleanly + identifies ONE
gap that requires Mathlib infrastructure not currently present:

* (ii) **product additivity of the cover map** `ℝ × ℝ → T²` as an additive
  (group) covering — `coverπSq_add`, `coverπSq_zero` (shipped via
  `coverπ_add` from `UniversalCoverCarrier`).
* (iii) **the sign-ℤ/2 action as orientation-flip on ℝ²**, realized by
  `flipZ2 : ℝ × ℝ → ℝ × ℝ`, `(x, y) ↦ (-x, -y)`, an involution
  (`flipZ2_involutive`, `flipZ2_sq`) descending along the cover to T²-negation
  (`flipZ2_descends`). Identified with RET's derived ℤ/2 (the same `i ↦ −i`
  modular conjugation already shipped at `ModularConjugationJ`, here as its
  real-coordinate manifestation).
* (i) **product covering map** `IsCoveringMap (coverπSq)` — **deferred to
  WS13 as a Mathlib gap (LMIL deposit)**. Mathlib4's
  `Mathlib.Topology.Covering.Basic` provides `IsCoveringMap.comp_homeomorph`,
  `IsCoveringMap.homeomorph_comp`, `IsCoveringMap.restrictPreimage`, and the
  `mk` / `mk'` constructors via `Trivialization`, but does NOT provide
  `IsCoveringMap.prod_map` (the binary product of covering maps). Routed to
  WS13 per the on-demand brief's "honest 0-sorry or honest gap" clause: see
  §Scope-honest below and the LMIL deposit `RET.HonestFails.LMIL_CoveringProd`
  pattern (the lemma `IsCoveringMap f → IsCoveringMap g → IsCoveringMap
  (Prod.map f g)` is provable via product-of-trivializations, but its
  contribution is a substantive Mathlib upstreaming, above the Tier-1 floor).

**Honest scope.** Tier-1 endpoint, partial. The two-shipped + one-Mathlib-gap
disposition follows the WS12 Tier-1 mandate: build clean, do not force a
hollow proof, route the genuinely-WS13-tier piece to WS13.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.UniversalCoverCarrier
import Mathlib.Topology.Covering.Basic

namespace RET.Convergence.Smooth2TorusEndpoint

open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.UniversalCoverCarrier

/-! ## The 2-torus T² and its universal cover ℝ² -/

/-- The 2-torus T² = U(1) × U(1), as the product of two copies of the phase
circle. This is the object the existing modular arc computes on
(`PhaseHolonomyDefect`'s noncommutative torus A_θ;
`GL2ZMobiusOrbits` cat-map; `CatMapKTheory`). -/
abbrev TwoTorus : Type := PhaseCircle × PhaseCircle

/-- **The universal cover ℝ² → T²**: the product of two copies of the
phase-circle covering map `cover π : ℝ → U(1)`. RET's derived continuum
ℝ × ℝ projecting to the 2-torus, with no DAG — the SMOOTH-2-MANIFOLD ENDPOINT
WS16's Smooth_2 targets. -/
noncomputable def coverπSq (p : ℝ × ℝ) : TwoTorus := (coverπ p.1, coverπ p.2)

/-- `coverπSq` is the `Prod.map` of two copies of `coverπ`. (Recorded for the
WS13-tier scaffold that will discharge `IsCoveringMap coverπSq` once Mathlib
has `IsCoveringMap.prod_map` or via the `mk`/`mk'` trivialization constructor.) -/
theorem coverπSq_eq_prodMap : coverπSq = Prod.map coverπ coverπ := by
  funext p; cases p; rfl

/-! ## (ii) The additive (group) covering structure -/

/-- The cover map is additive on the product (a group covering). -/
theorem coverπSq_add (p q : ℝ × ℝ) :
    coverπSq (p + q) = coverπSq p + coverπSq q := by
  cases p; cases q
  simp only [coverπSq, coverπ_add, Prod.mk_add_mk]

@[simp] theorem coverπSq_zero : coverπSq 0 = 0 := by
  simp only [coverπSq, Prod.fst_zero, Prod.snd_zero, coverπ_zero, Prod.mk_zero_zero]

/-! ## (iii) The sign-ℤ/2 action as orientation-flip on ℝ² -/

/-- **The sign-ℤ/2 action on ℝ²**: pointwise negation `(x, y) ↦ (-x, -y)`.
RET's forced ℤ/2 involution (reinforcing/non-reinforcing) realized as the
orientation-flip on the cover-coordinates — the real-coordinate manifestation
of the modular conjugation `J : i ↦ −i` already shipped at
`ModularConjugationJ`. -/
def flipZ2 (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, -p.2)

@[simp] theorem flipZ2_apply (p : ℝ × ℝ) : flipZ2 p = (-p.1, -p.2) := rfl

/-- **The sign-ℤ/2 action is an involution `flip² = 1`** — the ℤ/2
(reinforcing/non-reinforcing) on the cover. -/
theorem flipZ2_involutive (p : ℝ × ℝ) : flipZ2 (flipZ2 p) = p := by
  cases p; simp [flipZ2]

/-- ℤ/2 in composition form: `flip ∘ flip = id`. -/
theorem flipZ2_sq : flipZ2 ∘ flipZ2 = (id : ℝ × ℝ → ℝ × ℝ) := by
  funext p; exact flipZ2_involutive p

/-- **The sign-ℤ/2 action descends along the cover to T²-negation**:
`coverπSq (flipZ2 p) = (-(coverπ p.1), -(coverπ p.2))`. This is the
compatibility that makes `flipZ2` the cover-side realization of an involution
on T² — applied component-wise via `AddCircle.coe_neg`. -/
theorem flipZ2_descends (p : ℝ × ℝ) :
    coverπSq (flipZ2 p) = (-(coverπ p.1), -(coverπ p.2)) := by
  cases p with
  | mk x y =>
    have hx : coverπ (-x) = -(coverπ x) := by
      unfold coverπ; exact AddCircle.coe_neg (p := (1:ℝ)) (x := x)
    have hy : coverπ (-y) = -(coverπ y) := by
      unfold coverπ; exact AddCircle.coe_neg (p := (1:ℝ)) (x := y)
    simp only [coverπSq, flipZ2, hx, hy]

/-! ## §Scope-honest — what is shipped here vs what is deferred

**Shipped**: the additive structure of the cover (`coverπSq_add`,
`coverπSq_zero`), the sign-ℤ/2 involution on the cover (`flipZ2_involutive`,
`flipZ2_sq`), and its descent along the cover to T²-negation
(`flipZ2_descends`). The product-form recording `coverπSq_eq_prodMap` makes
explicit that `coverπSq = Prod.map coverπ coverπ`, ready for the WS13
scaffold.

**Deferred to WS13 (Mathlib gap, LMIL deposit)**:
* `IsCoveringMap coverπSq` (the binary product of covering maps). Mathlib4's
  `Mathlib.Topology.Covering.Basic` does not provide
  `IsCoveringMap.prod_map`. The result is true and provable via the `mk` /
  `mk'` constructor (product of trivializations), but discharging it requires
  either (a) an in-RET local proof that itself reconstructs the trivialization
  product, which is substantive Mathlib-tier work above the Tier-1 charter
  floor, or (b) an upstream Mathlib contribution adding
  `IsCoveringMap.prod_map`. Routed to WS13 per the on-demand brief.

  **⚠ SCOPED 2026-09-11 — this deferral gates a PRESENTATION, not content.**
  `prod_map` is the apparatus for *assembling* a product covering out of two
  factors given separately, and this module assembles because it takes the
  product presentation as primary. RET's arena is not assembled: it is one
  closure coordinate with two registers, and
  `TheProductPresentationIsTheRegisterSplit` (cited by name; it does not import
  this module) derives covering-ness for it directly —
  `SmoothNTower.lattice_isCoveringMap` at a basis whose two vectors are RET's
  own rung and deck quanta, whose `ℤ`-span **is** the shipped `IsLatticePoint`.
  The product reading is then recovered by *splitting* that lattice
  componentwise, which is free, because the two quanta are register-pure — each
  closes its own register. Splitting needs no lemma; assembling does.

  So the deferral stands **as stated** — `IsCoveringMap coverπSq` is still not
  proved here, and anything wanting covering-ness *in the product presentation*
  still wants it — but nothing in RET's arena depends on it.
* The promotion of `ℝ²`'s standard smooth structure to a
  `SmoothManifoldWithCorners` instance compatible with the cover, and the
  identification of `flipZ2` as an orientation-reversing diffeomorphism on
  the cotangent bundle. Mathlib's product-charted-space + smooth-manifold-
  with-corners machinery is the right tool; assembling it as a typeclass-
  resolved instance is WS13-tier scaffolding.

smooth-2-manifold endpoint (additive cover map + sign-ℤ/2 involution
+ cover-descent compatibility); the SMOOTH_2 FORCING argument that ℝ² is the
canonical bridge-macro output remains WS16's relocated residual. -/

/-! ## §R-alpha — R-α verification subsection

1. **The smooth-2-manifold endpoint, natively (partial)**: shipped via the
   two-copies-of-`coverπ` construction. `coverπSq_eq_prodMap` records that
   `coverπSq = Prod.map coverπ coverπ`, where `coverπ` is the
   `UniversalCoverCarrier.coverπ` shipped 0-sorry via Mathlib
   `AddCircle.isCoveringMap_coe`. The covering-map property of the product
   is **deferred** as a Mathlib gap (§Scope-honest).

2. **The sign-ℤ/2 as orientation-flip**: `flipZ2` is pointwise negation on ℝ²,
   an involution (`flipZ2_involutive`) descending to T²-negation
   (`flipZ2_descends`). It is the real-coordinate manifestation of RET's
   forced ℤ/2 involution — the same ℤ/2 already shipped as `Jfun`
   (`ModularConjugationJ.Jfun_involutive`; `Jfun: i ↦ −i`) on the complex
   function representation. Here it appears in its cover-coordinate form
   on the smooth manifold endpoint.

3. **Honest 0-sorry vs honest gap (WS12 Tier-1 mandate)**: shipped parts go
   through via real Mathlib lemmas (`coverπ_add` cascading to
   `AddCircle.coe_add`, `AddCircle.coe_neg`); 0-sorry, 0-axiom in the shipped
   surface. `IsCoveringMap coverπSq` is **not shipped** because Mathlib4 has
   no `IsCoveringMap.prod_map`; routed to WS13 rather than forced with a hollow
   construction. Per the on-demand brief: "honest 0-sorry or honest gap, not a
   hollow proof."

4. **Convergence-not-dependence (Principle XVI/XXIII)**: the smooth
   2-manifold endpoint is the grounded universal-cover geometry (ℝ² → T²);
   WS16's Smooth_2 operation (whatever specific DAG / ∞-categorical form it
   takes upstream) is the convergent specification, cited not imported.

5. **No-conflation / scope**: classical product-cover + AddCircle geometry,
   below the LMIL wall (the shipped surface). The Mathlib gap on
   `IsCoveringMap.prod_map` sits AT the LMIL wall — provable in standard
   topology, but not currently in Mathlib4 as a named lemma. Does NOT
   construct the SmoothManifoldWithCorners instance (WS13-tier), the
   orientation-bundle structure, or the bridge-macro **forcing** that ℝ² is
   the canonical Smooth_2 output (WS16's relocated residual).

6. **0-sorry / 0-axiom**: theorems discharge via `coverπ_add`,
   `AddCircle.coe_neg`, and product/Prod manipulations; no `sorry`, no new
   axioms.
-/

end RET.Convergence.Smooth2TorusEndpoint
