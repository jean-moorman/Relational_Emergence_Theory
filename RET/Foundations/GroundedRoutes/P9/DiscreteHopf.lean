/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.P9.DiscreteHopf

WSG-num grounded route to P9 (time-emergence + 3+1 spacetime signature)
via **discrete polytopal Hopf-content**.

## 2026-08-21 correction — the numerals are now sourced, not posited

This module previously carried three "cardinality witnesses" of the form
`(24 : ℕ) = 24` (likewise `2 = 2`, `240 = 240`), named `pi_3_s_cardinality`
etc., with a docstring describing them as a *demotion* of an earlier R-α
axiom. That framing was wrong and is retracted here. The earlier axiom
asserted `π_3^s(𝕊) ≅ ℤ/24`; the numeral identity `24 = 24` asserts nothing
at all. Replacing the first by the second **deleted the claim and kept the
name** — a fabricated closure in miniature, and one that no `#print axioms`
guard could catch, since a tautology has an empty axiom footprint.

Likewise `cuboctahedron_edges : ℕ := 24` with `cuboctahedron_edge_count`
proved `rfl` was a free numeral certifying itself.

Both are corrected the same way — by *sourcing* the numbers from substrate
that genuinely derives them, so that each statement below has content that
could have come out false:

* **the stem cardinalities `{2, 24, 240}`** now re-export
  `RET.Convergence.HopfCardinalityFromBernoulli.hopfCard`, where `2` is the
  `ℤ/2` doubling seed and `24`, `240` are the Bernoulli denominators
  `denom(B₂/4)`, `denom(B₄/8)` computed from Mathlib's `bernoulli`;
* **the polytope edge counts `{24, 30}`** are now *defined* as the edge
  fields of the shipped polytope counts and re-export
  `RET.Convergence.ConfigurationsAreTheNamedSolids.edge_count_at_equilibrium`
  / `edge_count_at_golden`, where each count is derived from the vertex
  degree, which is in turn computed from the twelve points' coordinates
  (degree 4 at the equilibrium parameter, degree 5 at the golden one).

## Honest scope

What is **derived** here: nothing — this module re-exports. Every number
below is carried by a cited theorem in another module, and the citations are
the point: the same numeral is available at three different grades in this
substrate, and this module now stands at the sourced grade rather than the
tautological one.

What remains **identified, not proved**: that the polytopal edge count `24`
and the stable-stem cardinality `24` are the *same* 24 — i.e. the
discrete↔spectral bridge functor `𝒟` at the cardinality level. That is an
open derivation (joint WS1+WS2+WS4+WS5) and `hopf_bridge_24` below states
the coincidence of two independently-derived numbers, which is what a
convergence claim is entitled to state and no more.

Also **not proved** (and no longer implied by any name in this module): that
`π_1^s(𝕊) = ℤ/2`, `π_3^s(𝕊) = ℤ/24`, `π_7^s(𝕊) ⊇ ℤ/240`. Those are the
classical stable-homotopy facts (Hopf 1931; Adams 1960; Toda 1962); stable
homotopy of spheres is not in Mathlib, and RET reaches the same numbers by
the doubling + Bernoulli route above (Principle XVI: the classical
computation is the convergent shadow, not the source).

## R-α verification

All content is re-exported from `0-sorry` modules discharging by `decide`,
`ring`, `nlinarith` or Mathlib's `bernoulli`. No axioms are introduced and
none are demoted; `#print axioms` guards below.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import RET.Convergence.HopfCardinalityFromBernoulli
import RET.Convergence.ConfigurationsAreTheNamedSolids

namespace RET.Foundations.GroundedRoutes.P9.DiscreteHopf

open RET.Convergence.JitterbugHalfSystolePassage (cubocta icosa)
open RET.Convergence.ConfigurationsAreTheNamedSolids
  (edge_count_at_equilibrium edge_count_at_golden vertex_counts)
open RET.Convergence.HopfCardinalityFromBernoulli (hopfCard)

/-! ## Part A — the polytopal edge counts, sourced from the coordinates

The cuboctahedron's 24 edges and the icosahedron's 30 are no longer free
numerals: they are the edge fields of the shipped polytope counts, and each
is derived in `ConfigurationsAreTheNamedSolids` from the vertex degree
(4 at the equilibrium parameter `t = 1`, 5 at the golden parameter `t = φ`),
which is itself computed from the twelve points' coordinates. -/

/-- **Cuboctahedron edge count** — the edge field of the equilibrium
configuration's counts, derived at `edge_count_at_equilibrium` as
`12 · 4 / 2` from twelve vertices of computed degree 4. -/
def cuboctahedron_edges : ℕ := cubocta.E

/-- **Icosahedron edge count** — the edge field of the golden configuration's
counts, derived at `edge_count_at_golden` as `12 · 5 / 2` from twelve
vertices of computed degree 5. -/
def icosahedron_edges : ℕ := icosa.E

/-- **The cuboctahedron has 24 edges** — and the count is the derived one:
twelve vertices of degree 4 give `12 · 4 / 2`. -/
theorem cuboctahedron_edge_count : cuboctahedron_edges = 24 := by
  unfold cuboctahedron_edges
  rw [← edge_count_at_equilibrium]

/-- **The icosahedron has 30 edges** — twelve vertices of degree 5 give
`12 · 5 / 2`. This is the same 30 as the Coxeter number `h(E₈)`; that
identification is arithmetic coincidence at this module's grade, not a
derivation (see `hopf_bridge_30`). -/
theorem icosahedron_edge_count : icosahedron_edges = 30 := by
  unfold icosahedron_edges
  rw [← edge_count_at_golden]

/-- **The edge counts come from the vertex degrees.** The content behind the
two numerals: both configurations have twelve vertices, and the edge count is
the handshake sum at the computed degree. -/
theorem edge_counts_from_vertex_degrees :
    cubocta.V = 12 ∧ icosa.V = 12 ∧
    12 * 4 / 2 = cuboctahedron_edges ∧ 12 * 5 / 2 = icosahedron_edges :=
  ⟨vertex_counts.1, vertex_counts.2, edge_count_at_equilibrium, edge_count_at_golden⟩

/-- **Polytopal cascade arithmetic**: `24 × 30 = 720`. -/
theorem polytopal_cascade : cuboctahedron_edges * icosahedron_edges = 720 := by
  rw [cuboctahedron_edge_count, icosahedron_edge_count]

/-! ## Part B — the Hopf-tower stem cardinalities, sourced from the doubling

`{2, 24, 240}` are re-exported from `HopfCardinalityFromBernoulli`, where
they are generated as a function of the Cayley–Dickson doubling depth: `2` is
the `ℤ/2` doubling seed at depth 1, and `24`, `240` are the Bernoulli
denominators `denom(B₂/4)`, `denom(B₄/8)` at depths 2 and 3, computed from
Mathlib's `bernoulli`.

These replace the former `pi_1_s_cardinality` / `pi_3_s_cardinality` /
`pi_7_s_cardinality`, which were numeral identities carrying no content and
whose names asserted stable-homotopy facts they did not state. The names have
been changed as well as the statements: what is now claimed is what is now
proved. -/

/-- **η-level stem cardinality `2`** — the `ℤ/2` doubling seed at depth 1
(Move 5's minimal binary; the phase circle's double cover). -/
theorem eta_stem_cardinality_from_doubling : hopfCard 1 = 2 :=
  RET.Convergence.HopfCardinalityFromBernoulli.hopfCard_eta

/-- **ν-level stem cardinality `24`** — the Bernoulli denominator
`denom(B₂/4)` at doubling depth 2, computed from Mathlib's `bernoulli`. -/
theorem nu_stem_cardinality_from_bernoulli : hopfCard 2 = 24 :=
  RET.Convergence.HopfCardinalityFromBernoulli.hopfCard_nu

/-- **σ-level stem cardinality `240`** — the Bernoulli denominator
`denom(B₄/8)` at doubling depth 3, computed from Mathlib's `bernoulli`. -/
theorem sigma_stem_cardinality_from_bernoulli : hopfCard 3 = 240 :=
  RET.Convergence.HopfCardinalityFromBernoulli.hopfCard_sigma

/-- **The three stem cardinalities, assembled.** Generated from the doubling
depth, not tabulated: the binary seed plus two Bernoulli denominators. -/
theorem stem_cardinalities_from_doubling :
    hopfCard 1 = 2 ∧ hopfCard 2 = 24 ∧ hopfCard 3 = 240 :=
  ⟨eta_stem_cardinality_from_doubling, nu_stem_cardinality_from_bernoulli,
   sigma_stem_cardinality_from_bernoulli⟩

/-! ## Part C — the discrete-spectral bridge, at the cardinality level only

The H-DS.1 discrete-spectral duality pairs the discrete face (polytopal
counts) with the spectral face (Hopf-tower cardinalities) via a structural
functor `𝒟`. What is stateable here is the *coincidence of two independently
derived numbers* — the polytope's edge count from its vertex degree, and the
stem cardinality from the Bernoulli denominator. Neither is computed from the
other, and no map between them is constructed. Full construction of `𝒟` is
open derivation (joint WS1+WS2+WS4+WS5). -/

/-- **Bridge witness at 24 — two independently derived numbers agree.** The
cuboctahedron's edge count (from twelve vertices of computed degree 4) and
the ν-level stem cardinality (from `denom(B₂/4)`) are both `24`. Neither
derivation mentions the other; the agreement is a convergence statement, not
a constructed correspondence. -/
theorem hopf_bridge_24 : cuboctahedron_edges = 24 ∧ hopfCard 2 = 24 :=
  ⟨cuboctahedron_edge_count, nu_stem_cardinality_from_bernoulli⟩

/-- **Bridge witness at 30** — the icosahedron's edge count. The link to the
Coxeter number `h(E₈) = 30` is numeral equality only: `P6/CoxeterE8` *defines*
`E8_coxeter_number := 30` rather than deriving it from a root system, so
nothing is being bridged here yet. Recorded as an open target, not a claim. -/
theorem hopf_bridge_30 : icosahedron_edges = 30 := icosahedron_edge_count

/-! ## P9 time-emergence as Hopf-fiber directionality

The `S¹` fiber of the Hopf fibration `S³ → S²` supplies the structural content
of "time-direction" without invoking continuous dynamics: the fiber's cyclic
structure is carried by the minimal binary at `ℤ/2`. This is the reading; the
theorem below is the cardinality fact it rests on. -/

/-- **The orientation binary has cardinality 2.** The minimal binary modality
structurally underlying time-direction. -/
theorem time_emergence_cardinality : Fintype.card (ZMod 2) = 2 := by decide

/-- **The ν-level polytopal substrate at 24**, re-stated at the point of use. -/
theorem time_emergence_hopf : cuboctahedron_edges = 24 := cuboctahedron_edge_count

/-! ## Axiom footprint -/

#print axioms cuboctahedron_edge_count
#print axioms icosahedron_edge_count
#print axioms edge_counts_from_vertex_degrees
#print axioms polytopal_cascade
#print axioms eta_stem_cardinality_from_doubling
#print axioms nu_stem_cardinality_from_bernoulli
#print axioms sigma_stem_cardinality_from_bernoulli
#print axioms stem_cardinalities_from_doubling
#print axioms hopf_bridge_24
#print axioms time_emergence_cardinality

end RET.Foundations.GroundedRoutes.P9.DiscreteHopf
