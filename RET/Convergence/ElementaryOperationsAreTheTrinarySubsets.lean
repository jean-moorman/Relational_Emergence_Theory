/-
Copyright (c) 2026 RET program. GPL-3.0.

# ElementaryOperationsAreTheTrinarySubsets — an elementary operation relates a nonempty collection of
  trinary vertices and carries no further datum; so the operations are the trinary's nonempty
  subsets, they number `2³ − 1 = 7`, their arity is the number of vertices related and is capped at
  three by the trinary's own cardinality, and the mirror register's arrow reversal acts on the septet
  preserving arity — three fixed, two exchanged pairs

## Why this module exists

Two seven-element types ship as bare labels — `WS1.SevenElementaries.PElementary` (T/R/G/S/U/E/⊗)
and `WS6.SevenOperations.FOperation` (cofiber / smash / chromatic / C₂-fp / Kan / Gelfand /
stabilization). Read whole, each is: an inductive with seven constructors, a cardinality theorem, an
index, and one `example`. **No arity, no law, no order.** Every constructor name on the `FOperation`
side is a classical import carried in a docstring; none is constructed.

A bijection onto a bare label set respects all the structure that set has — there is none — so all
`5040` bijections qualify equally and uniqueness cannot be posed. That is the defect in
`CayleyDicksonCascade.three_sevens` (`7 ∧ 7 ∧ 7`) and in `RET0.BridgeFunctor.B_macro` (quarantined) (a pairing by
declaration index). Neither is repaired by a better pairing; both are repaired by deriving a septet
that *has* structure. This module derives one, and then puts structure on it.

## Why the carrier is the trinary vertices and not `Aspect`

An earlier draft built the septet on `WeldIsCarryNotErasure.Aspect`. That gets the cardinality from a
genuinely derived place (`aspect_card`, reached three independent ways) but **`Aspect` is itself a
bare three-constructor label type** — it carries no relation, so no exchange can be derived on it.
Building on it would have reproduced the `PElementary` defect one stratum down.

`CA0Geom.MultiGraph.Vertex` carries derived structure instead: two position bits off the forward
skeleton (`ScopeIsIndexedByTheVertex`), a profile (`DualScopeIsTheRegisterExchange.profile`), and the
mirror register whose arrow reversal transports that profile by `Prod.swap`
(`mirrorProfile_is_the_swap`). The exchange this module needs is *already derived there*, so the
septet is built on the trinary vertices and the cardinality is checked against `aspect_card` as a
second route rather than assumed from either.

## The derivation

* **Three trinary vertices**, and the count agrees with the modulation group's odd part —
  `card_trinary_is_three` against `the_aspect_route_agrees`. Two routes, no bijection posited between
  the carriers.
* **An elementary operation relates some vertices and carries nothing else.** The module's one
  identification, named in *Honest scope*.
* **The empty collection is excluded by the principle that makes the trinary three.**
  `no_isolated_trinary_vertex` excludes the (receives-no, sends-no) vertex; an operation relating no
  vertex relates nothing. Four combinations less the isolated one gives three vertices; eight subsets
  less the empty one gives seven operations — one exclusion at two strata.
* **`card_nonempty_subsets`**, proved over an arbitrary finite carrier: the nonempty subsets of an
  `n`-set number `2ⁿ − 1`. So the seven is a *function of* the three, not a second number computed
  from the same concrete type.
* **Arity** is the number of vertices related: at least one, at most three — and the cap **is** the
  trinary's cardinality (`the_cap_is_the_trinary_cardinality`, `Finset.card_le_univ`). There is no
  arity-four operation because there is no fourth trinary vertex. No Hurwitz, no Adams.
* **The grading is `3 + 3 + 1`**: three singletons, three pairs, one triple.

## The exchange, and it is the shipped one

`vertexDual` is *presented* by cases and its values are then *computed* from the shipped reversal:

  > **`tDual_is_the_profile_swap`** — `profile (tDual v) = Prod.swap (profile v)` for every *trinary*
  > vertex, decided against `DualScopeIsTheRegisterExchange.profile`.

**And the restriction to the trinary is forced.** The ambient's profile is `(false, false)`: its
relating has both ends at Nothing (`the_ambient_has_its_own_profile`). That profile is fixed by the
swap, so on all four vertices the swap would fix two profiles; the ambient bears no distinguishing
structure and is not a position, and among the trinary the swap fixes one.

This is the house pattern (`dualScope` is likewise defined by cases and then shown to be the map the
mirror induces, `dualScope_is_induced_by_the_mirror`): the definition is a presentation, the theorem
is the content. And the presentation is not a choice — `tDual_unique` shows any map with the
profile-swap property **is** it (`tDual_unique`).

Lifted to the septet by image, `opDual`:

* **preserves arity** (`opDual_preserves_arity`) — the exchange acts *within* each grade, so it
  cannot relate operations of different arity;
* is an **involution** with **exactly three fixed points** (`opDual_fixed_card`), namely the bridge
  singleton, the discrete–spectral pair, and the whole trinary (`the_three_fixed_operations`), one
  per grade;
* so the septet splits `3 + 2·2 = 7` (`exchange_orbit_count`).

**The fixed pair is the architecture's own gap.** `{D,S}` is fixed by the exchange, and `{D,S}` is
exactly the pair CA-0 leaves with no generating edge — `CA0SkeletonIsTetrahedron.gen_DS_missing`,
reached through the bridge vertex (`gen_bridge_path`) and closed only by the derived phase edge.
`the_fixed_pair_is_the_unmediated_pair` puts the two side by side. Neither end was told about the
other: one is a fixed point of a profile swap, the other a missing generator in the coupling
skeleton.

## Honest scope

F (0-sorry, no `native_decide`, this module): the trinary's cardinality and its agreement with the
aspect count; the general nonempty-subset law and the septet's size as a function of it; the
exclusion of the empty collection and its parallel with the isolated vertex; arity, its bounds, and
that the upper bound is the trinary's cardinality; the `3+3+1` grading and the unique top-arity
element; the vertex exchange as the profile swap, its uniqueness, involutivity and unique fixed
vertex; the induced septet exchange, its arity-preservation, involutivity, three fixed points and
orbit count; the identification of the fixed pair with the unmediated pair; and the arity obstruction
against `Gen`.

**IDENTIFIED (named, and it is the only one):** that an *elementary operation* is characterized by
which trinary vertices it relates and by nothing further. Everything else is a consequence of that
reading plus shipped structure. What supports it is that an operation carrying data beyond which
vertices it relates would carry a distinguishing structure with no source, which GPN-strong forbids —
but that argument is prose in this header and is not a theorem.

**NOT claimed:** that these seven are `PElementary` or `FOperation`, or that either has structure to
compare against. Not that `Aspect` and the trinary vertices are the same object — only that their
cardinalities agree, which is stated as convergence and not as a bijection. Not that the arity
obstruction against `Gen` is the only obstruction; it is the first, and one suffices.

No classical import enters any statement. The octonion re-exports are `decide`d on the constructed
Cayley–Dickson type, not cited.
-/

import RET.Neuro.WeldIsCarryNotErasure
import RET.Convergence.OnlyTheCascadeGenerates
import RET.Convergence.CA0SkeletonIsTetrahedron
import RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ElementaryOperationsAreTheTrinarySubsets

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.DualScopeIsTheRegisterExchange (profile mirrorProfile mirrorProfile_is_the_swap)
open RET.Convergence.CanonicalCouplingOrder (Coupling)
open RET.Convergence.OnlyTheCascadeGenerates
  (ActsOnArrivals arrivals_excludes_only_the_bedrock)

/-! ## §1 — the carrier: the trinary vertices -/

/-- A **trinary vertex**: one of the three aspects, the ambient excluded. The ambient is the arena
the three act relative to, not a peer among them
(`IRCVertexSelfRelations.the_ambient_is_prior_and_posterior`). -/
abbrev TrinaryVertex : Type := {v : Vertex // v ≠ Vertex.A}

/-- **F — the trinary has three vertices.** -/
theorem card_trinary_is_three : Fintype.card TrinaryVertex = 3 := by decide

/-- **F — and the aspect count agrees.** `WeldIsCarryNotErasure` reaches `3` three independent ways
— the odd prime dividing `|units| = 24`, the unique odd prime element-order, and the aspect count.
Stated as a cardinality agreement: no bijection between the carriers is posited here. -/
theorem the_aspect_route_agrees :
    Fintype.card TrinaryVertex = Fintype.card RET.Neuro.WeldIsCarryNotErasure.Aspect := by
  rw [card_trinary_is_three, RET.Neuro.WeldIsCarryNotErasure.aspect_card]

/-- **F (re-exported) — nothing in the architecture is isolated.** The (receives-no, sends-no)
combination is carried by no trinary vertex; this is the exclusion the septet's own exclusion
mirrors. -/
theorem nothing_is_isolated :
    ∀ v : Vertex, v ≠ Vertex.A →
      RET.Neuro.ScopeIsIndexedByTheVertex.ReceivesFromWithin v ∨
      RET.Neuro.ScopeIsIndexedByTheVertex.SendsWithin v :=
  RET.Neuro.ScopeIsIndexedByTheVertex.no_isolated_trinary_vertex

/-- **F — THE AMBIENT HAS ITS OWN PROFILE, `(false, false)`.** Its relating has both ends at
Nothing, so it neither receives nor sends a within-step; it is distinct from every trinary profile and
fixed by the swap. -/
theorem the_ambient_has_its_own_profile :
    profile Vertex.A = (false, false) ∧ profile Vertex.A ≠ profile Vertex.D ∧
    Prod.swap (profile Vertex.A) = profile Vertex.A := by decide

/-! ## §2 — an elementary operation: a nonempty collection of trinary vertices -/

/-- An **elementary operation**: the nonempty collection of trinary vertices it relates, and nothing
else. The empty collection is excluded — an operation relating no vertex relates nothing. -/
abbrev ElemOp : Type := {s : Finset TrinaryVertex // s.Nonempty}

/-- The **arity** of an elementary operation: how many vertices it relates. -/
def arity (o : ElemOp) : ℕ := o.val.card

/-- **F — THE GENERAL LAW, over an arbitrary finite carrier.** The nonempty subsets of an `n`-element
set number `2ⁿ − 1`. Stated for arbitrary `α` so the septet's size is a *function of* the trinary's
cardinality rather than a second number computed from the same concrete type. -/
theorem card_nonempty_subsets (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card {s : Finset α // s.Nonempty} = 2 ^ Fintype.card α - 1 := by
  classical
  have e : {s : Finset α // s.Nonempty} ≃ {s : Finset α // ¬ (s = ∅)} :=
    Equiv.subtypeEquivRight (fun s => Finset.nonempty_iff_ne_empty)
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_finset,
    Fintype.card_subtype_eq]

/-- **F — THE SEPTET, as a function of the trinary's cardinality.** The seven is not a numeral and
not a second computation: it is the general law applied to the carrier, so a different trinary size
would give a different septet size. -/
theorem seven_is_two_pow_trinary_minus_one :
    Fintype.card ElemOp = 2 ^ Fintype.card TrinaryVertex - 1 :=
  card_nonempty_subsets TrinaryVertex

/-- **F — and it evaluates to seven.** -/
theorem card_is_seven : Fintype.card ElemOp = 7 := by
  rw [seven_is_two_pow_trinary_minus_one, card_trinary_is_three]
  norm_num

/-- **F — no elementary operation is empty.** -/
theorem no_empty_operation (o : ElemOp) : o.val ≠ ∅ :=
  Finset.nonempty_iff_ne_empty.mp o.property

/-! ## §3 — the arity grading -/

/-- **F — arity is at least one.** Nothing relates nothing. -/
theorem arity_pos (o : ElemOp) : 1 ≤ arity o := Finset.card_pos.mpr o.property

/-- **F — so there is no operation of arity zero.** -/
theorem no_arity_zero (o : ElemOp) : arity o ≠ 0 := by
  have := arity_pos o; omega

/-- **F — AND THE CAP IS THE TRINARY'S CARDINALITY.** There is no arity-four operation because there
is no fourth trinary vertex. The bound is not a numeral and not Hurwitz's — it is
`Finset.card_le_univ` against the carrier. -/
theorem the_cap_is_the_trinary_cardinality (o : ElemOp) :
    arity o ≤ Fintype.card TrinaryVertex :=
  Finset.card_le_univ o.val

theorem arity_le_three (o : ElemOp) : arity o ≤ 3 := by
  have h := the_cap_is_the_trinary_cardinality o
  rwa [card_trinary_is_three] at h

/-- **F — every operation sits at exactly one of three arities.** -/
theorem arity_trichotomy (o : ElemOp) : arity o = 1 ∨ arity o = 2 ∨ arity o = 3 := by
  have h1 := arity_pos o
  have h3 := arity_le_three o
  omega

/-- **F — THE GRADING: three singletons, three pairs, one triple.** -/
theorem arity_grading :
    (Finset.univ.filter (fun o : ElemOp => arity o = 1)).card = 3 ∧
    (Finset.univ.filter (fun o : ElemOp => arity o = 2)).card = 3 ∧
    (Finset.univ.filter (fun o : ElemOp => arity o = 3)).card = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem grading_sums : 3 + 3 + 1 = Fintype.card ElemOp := by rw [card_is_seven]

/-- **F — the arity-three operation is unique**: the one relating the whole trinary. -/
theorem unique_top_arity : ∃! o : ElemOp, arity o = 3 := by
  have huniv : (Finset.univ : Finset TrinaryVertex).card = 3 := by
    rw [Finset.card_univ]; exact card_trinary_is_three
  refine ⟨⟨Finset.univ, ?_⟩, ?_, ?_⟩
  · rw [← Finset.card_pos, huniv]; norm_num
  · show (Finset.univ : Finset TrinaryVertex).card = 3
    exact huniv
  · intro y hy
    refine Subtype.ext (Finset.eq_univ_of_card _ ?_)
    rw [card_trinary_is_three]
    exact hy

/-! ## §4 — the exchange on the trinary, computed from the shipped reversal -/

/-- The exchange's action on the underlying vertex, presented by cases. Its values are not asserted:
`tDual_is_the_profile_swap` computes them from the shipped mirror register, and `tDual_unique` shows
the presentation is forced. -/
def vertexDual : Vertex → Vertex
  | .D => .S
  | .B => .B
  | .S => .D
  | .A => .A

theorem vertexDual_ne_A (v : Vertex) (h : v ≠ Vertex.A) : vertexDual v ≠ Vertex.A := by
  revert h; cases v <;> decide

theorem vertexDual_involutive (v : Vertex) : vertexDual (vertexDual v) = v := by
  cases v <;> rfl

/-- The **trinary exchange**. -/
def tDual (v : TrinaryVertex) : TrinaryVertex :=
  ⟨vertexDual v.val, vertexDual_ne_A v.val v.property⟩

/-- **F — THE EXCHANGE IS THE PROFILE SWAP.** For every trinary vertex, the exchange's image carries
exactly the swapped position profile. Decided against the shipped `profile`, so the map's values are
computed from the mirror register's arrow reversal rather than assigned. -/
theorem tDual_is_the_profile_swap (v : TrinaryVertex) :
    profile (tDual v).val = Prod.swap (profile v.val) := by
  revert v; decide

/-- **F (re-exported) — and that swap is the mirror register's own.** `mirrorProfile` *is*
`Prod.swap ∘ profile`, shipped; so the exchange is the reversal, not an analogy to it. -/
theorem the_swap_is_the_mirror : ∀ v : Vertex, mirrorProfile v = Prod.swap (profile v) :=
  mirrorProfile_is_the_swap

/-- **F — THE PRESENTATION IS FORCED.** Any trinary self-map whose image carries the swapped profile
**is** `tDual`. So nothing was chosen: there is exactly one map with the defining property. -/
theorem tDual_unique (f : TrinaryVertex → TrinaryVertex)
    (hf : ∀ v, profile (f v).val = Prod.swap (profile v.val)) : f = tDual := by
  revert f; decide

theorem tDual_involutive (v : TrinaryVertex) : tDual (tDual v) = v :=
  Subtype.ext (vertexDual_involutive v.val)

theorem tDual_injective : Function.Injective tDual :=
  Function.LeftInverse.injective tDual_involutive

/-- **F — it fixes the bridge and only the bridge.** -/
theorem tDual_fixes_only_the_bridge (v : TrinaryVertex) :
    tDual v = v ↔ v.val = Vertex.B := by
  revert v; decide

/-! ## §5 — the exchange on the septet -/

/-- The **septet exchange**: apply the trinary exchange to every vertex an operation relates. -/
def opDual (o : ElemOp) : ElemOp := ⟨o.val.image tDual, o.property.image tDual⟩

/-- **F — THE EXCHANGE PRESERVES ARITY.** The trinary exchange is injective, so the image has the
same cardinality: the exchange acts *within* each grade and can never relate operations of different
arity. This is what makes the grading and the exchange independent structure rather than one datum
twice. -/
theorem opDual_preserves_arity (o : ElemOp) : arity (opDual o) = arity o :=
  Finset.card_image_of_injective _ tDual_injective

/-- **F — and it is an involution.** -/
theorem opDual_involutive (o : ElemOp) : opDual (opDual o) = o := by
  refine Subtype.ext ?_
  show (o.val.image tDual).image tDual = o.val
  rw [Finset.image_image]
  have h : (tDual ∘ tDual) = id := funext tDual_involutive
  rw [h, Finset.image_id]

/-- **F — so it is a bijection of the septet.** -/
theorem opDual_bijective : Function.Bijective opDual :=
  Function.Involutive.bijective opDual_involutive

/-! ## §6 — its fixed points, and the orbit count -/

/-- **F — the exchange has exactly three fixed operations.** -/
theorem opDual_fixed_card :
    (Finset.univ.filter (fun o : ElemOp => opDual o = o)).card = 3 := by decide

/-- The bridge alone. -/
def bridgeOnly : ElemOp := ⟨{⟨Vertex.B, by decide⟩}, Finset.singleton_nonempty _⟩

/-- The discrete–spectral pair. -/
def discreteSpectralPair : ElemOp :=
  ⟨{⟨Vertex.D, by decide⟩, ⟨Vertex.S, by decide⟩}, Finset.insert_nonempty _ _⟩

/-- The whole trinary. -/
def wholeTrinary : ElemOp := ⟨Finset.univ, by decide⟩

/-- **F — THE THREE FIXED OPERATIONS, identified.** The bridge singleton (arity 1), the
discrete–spectral pair (arity 2), and the whole trinary (arity 3): one fixed point in each grade. -/
theorem the_three_fixed_operations :
    opDual bridgeOnly = bridgeOnly ∧
    opDual discreteSpectralPair = discreteSpectralPair ∧
    opDual wholeTrinary = wholeTrinary ∧
    arity bridgeOnly = 1 ∧ arity discreteSpectralPair = 2 ∧ arity wholeTrinary = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — and they are the only ones**, so the exchange fixes exactly one operation per grade. -/
theorem fixed_operations_are_exactly_these (o : ElemOp) :
    opDual o = o ↔ (o = bridgeOnly ∨ o = discreteSpectralPair ∨ o = wholeTrinary) := by
  revert o; decide

/-- **F — THE ORBIT COUNT: `3 + 2·2 = 7`.** Three fixed operations and four moved ones — two
exchanged pairs — exhaust the septet: one fixed point and one 2-cycle in the singleton grade,
likewise in the pair grade, and the triple fixed alone. -/
theorem exchange_orbit_count :
    (Finset.univ.filter (fun o : ElemOp => opDual o = o)).card = 3 ∧
    (Finset.univ.filter (fun o : ElemOp => opDual o ≠ o)).card = 4 ∧
    3 + 4 = Fintype.card ElemOp := by
  refine ⟨by decide, by decide, ?_⟩
  rw [card_is_seven]

/-- **F — the exchange is not the identity**, so the orbit structure is genuine. -/
theorem opDual_ne_id : ∃ o : ElemOp, opDual o ≠ o := by decide

/-! ## §7 — the fixed pair IS the architecture's unmediated pair -/

/-- **F (re-exported) — the discrete–spectral pair has no generating edge.** -/
theorem DS_has_no_generating_edge :
    ¬ RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.D Vertex.S :=
  RET.Convergence.CA0SkeletonIsTetrahedron.gen_DS_missing

/-- **F (re-exported) — and it is reached only through the bridge.** -/
theorem DS_goes_through_the_bridge :
    RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.D Vertex.B ∧
    RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.B Vertex.S :=
  RET.Convergence.CA0SkeletonIsTetrahedron.gen_bridge_path

/-- **F (assembled) — THE FIXED PAIR IS THE UNMEDIATED PAIR.** The exchange's fixed operation of
arity two is `{D,S}`, and `{D,S}` is exactly the pair the coupling skeleton leaves with no generating
edge, reached only through the bridge. The two ends share no step — one is a fixed point of a
position-profile swap, the other a missing generator in the multigraph — so this is convergence, and
it places the septet's arity-2 fixed point at the architecture's own gap. -/
theorem the_fixed_pair_is_the_unmediated_pair :
    opDual discreteSpectralPair = discreteSpectralPair ∧
    arity discreteSpectralPair = 2 ∧
    ¬ RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.D Vertex.S ∧
    (RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.D Vertex.B ∧
      RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.B Vertex.S) :=
  ⟨the_three_fixed_operations.2.1, the_three_fixed_operations.2.2.2.2.1,
   DS_has_no_generating_edge, DS_goes_through_the_bridge⟩

/-! ## §8 — the convergence with the constructed octonion

Fully qualified: `associator`, `e1`, `e2` collide with Mathlib names under `import Mathlib`. -/

/-- **F (re-exported) — arity below three is reducible.** The associator vanishes when an argument
repeats: fewer than three distinct directions associate. Gluing. -/
theorem below_three_is_reducible :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2 = 0 :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.alternativity_witness

/-- **F (re-exported) — arity three is irreducible.** -/
theorem three_is_irreducible :
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL ≠ 0 :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator_e1_e2_eL_ne_zero

/-- **F (assembled) — the unique top-arity operation sits at the irreducible arity.** The septet has
exactly one arity-three element; arity three is exactly where the constructed Cayley–Dickson
algebra's associator stops vanishing. Two independent routes — one from the trinary's cardinality,
one by `decide` on the octonion — and neither was told about the other. -/
theorem the_unique_triple_is_the_irreducible_one :
    (∃! o : ElemOp, arity o = 3) ∧
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2 = 0 ∧
    RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e1
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.e2
      RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.eL ≠ 0 :=
  ⟨unique_top_arity, below_three_is_reducible, three_is_irreducible⟩

/-! ## §9 — THE TEST: `Gen`'s seven are not these seven -/

/-- **F (re-exported) — exactly one coupling receives nothing.** The positional form of nullarity,
decided over all seven: the bedrock is the pure source, and it is the only one. -/
theorem exactly_one_coupling_receives_nothing (c : Coupling) :
    ¬ ActsOnArrivals c ↔ c = Coupling.irc :=
  arrivals_excludes_only_the_bedrock c

theorem the_bedrock_receives_nothing : ¬ ActsOnArrivals Coupling.irc :=
  (exactly_one_coupling_receives_nothing Coupling.irc).mpr rfl

/-- **F — THE OBSTRUCTION.** Read a coupling's arity as the number of prior contents it consumes —
so a coupling has arity zero exactly when it receives nothing within, which is the bedrock and only
the bedrock. Then no arity-preserving map onto the elementary operations exists, because the bedrock
would have to land on an operation of arity zero and there is none.

The reading is a *hypothesis* on an arbitrary `a`, not an assumption baked into a definition, so the
conclusion holds for every assignment meeting it. -/
theorem no_arity_preserving_bijection
    (a : Coupling → ℕ) (ha : ∀ c, a c = 0 ↔ ¬ ActsOnArrivals c)
    (f : Coupling → ElemOp) (hf : ∀ c, arity (f c) = a c) : False := by
  have h0 : a Coupling.irc = 0 := (ha Coupling.irc).mpr the_bedrock_receives_nothing
  have h1 : arity (f Coupling.irc) = 0 := by rw [hf, h0]
  exact no_arity_zero (f Coupling.irc) h1

/-! ## §10 — capstone -/

/-- **F (capstone) — the elementary operations are the trinary's nonempty subsets, and the mirror
register acts on them.**

(i) The carrier is the trinary vertices, which carry derived structure (position bits, profile,
mirror reversal); their count is three and agrees with the aspect route. The ambient's profile is
`(false, false)`, both ends at Nothing, fixed by the swap.
(ii) An elementary operation relates a nonempty collection of them; the empty collection is excluded
by the principle that excludes the isolated vertex.
(iii) The septet's size is `2^(trinary) − 1`, by a law proved over an arbitrary finite carrier — so
the seven is a function of the three.
(iv) Arity is the number of vertices related: at least one, at most the trinary's cardinality. There
is no arity-four operation because there is no fourth vertex — no Hurwitz, no Adams.
(v) The grading is `3 + 3 + 1`, with a unique top-arity element sitting exactly where the constructed
octonion's associator stops vanishing.
(vi) The exchange is the profile swap, its presentation is forced, and it lifts to the septet
**preserving arity**: an involution with exactly three fixed points — one per grade — and two
exchanged pairs, `3 + 2·2 = 7`.
(vii) Its arity-2 fixed point is `{D,S}`, exactly the pair the coupling skeleton leaves without a
generating edge.
(viii) And `Gen`'s seven are **not** these seven: exactly one coupling receives nothing, no
elementary operation has arity zero, so no arity-preserving map exists. -/
theorem elementary_operations_are_the_trinary_subsets :
    Fintype.card TrinaryVertex = Fintype.card RET.Neuro.WeldIsCarryNotErasure.Aspect ∧
    (profile Vertex.A = (false, false) ∧ profile Vertex.A ≠ profile Vertex.D ∧
      Prod.swap (profile Vertex.A) = profile Vertex.A) ∧
    Fintype.card ElemOp = 2 ^ Fintype.card TrinaryVertex - 1 ∧
    (∀ o : ElemOp, o.val ≠ ∅) ∧
    (∀ o : ElemOp, 1 ≤ arity o ∧ arity o ≤ Fintype.card TrinaryVertex) ∧
    ((Finset.univ.filter (fun o : ElemOp => arity o = 1)).card = 3 ∧
      (Finset.univ.filter (fun o : ElemOp => arity o = 2)).card = 3 ∧
      (Finset.univ.filter (fun o : ElemOp => arity o = 3)).card = 1) ∧
    (∃! o : ElemOp, arity o = 3) ∧
    (∀ v : TrinaryVertex, profile (tDual v).val = Prod.swap (profile v.val)) ∧
    (∀ f : TrinaryVertex → TrinaryVertex,
      (∀ v, profile (f v).val = Prod.swap (profile v.val)) → f = tDual) ∧
    (∀ o : ElemOp, arity (opDual o) = arity o) ∧
    (∀ o : ElemOp, opDual (opDual o) = o) ∧
    ((Finset.univ.filter (fun o : ElemOp => opDual o = o)).card = 3) ∧
    (opDual discreteSpectralPair = discreteSpectralPair ∧
      ¬ RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj Vertex.D Vertex.S) ∧
    (∀ (a : Coupling → ℕ), (∀ c, a c = 0 ↔ ¬ ActsOnArrivals c) →
      ∀ f : Coupling → ElemOp, (∀ c, arity (f c) = a c) → False) :=
  ⟨the_aspect_route_agrees, the_ambient_has_its_own_profile,
   seven_is_two_pow_trinary_minus_one, no_empty_operation,
   fun o => ⟨arity_pos o, the_cap_is_the_trinary_cardinality o⟩,
   arity_grading, unique_top_arity,
   tDual_is_the_profile_swap, tDual_unique,
   opDual_preserves_arity, opDual_involutive, opDual_fixed_card,
   ⟨the_three_fixed_operations.2.1, DS_has_no_generating_edge⟩,
   fun a ha f hf => no_arity_preserving_bijection a ha f hf⟩

/-! ## Axiom footprint -/

#print axioms card_trinary_is_three
#print axioms the_aspect_route_agrees
#print axioms nothing_is_isolated
#print axioms the_ambient_has_its_own_profile
#print axioms card_nonempty_subsets
#print axioms seven_is_two_pow_trinary_minus_one
#print axioms card_is_seven
#print axioms no_empty_operation
#print axioms arity_pos
#print axioms no_arity_zero
#print axioms the_cap_is_the_trinary_cardinality
#print axioms arity_trichotomy
#print axioms arity_grading
#print axioms unique_top_arity
#print axioms tDual_is_the_profile_swap
#print axioms the_swap_is_the_mirror
#print axioms tDual_unique
#print axioms tDual_involutive
#print axioms tDual_fixes_only_the_bridge
#print axioms opDual_preserves_arity
#print axioms opDual_involutive
#print axioms opDual_bijective
#print axioms opDual_fixed_card
#print axioms the_three_fixed_operations
#print axioms fixed_operations_are_exactly_these
#print axioms exchange_orbit_count
#print axioms opDual_ne_id
#print axioms DS_has_no_generating_edge
#print axioms the_fixed_pair_is_the_unmediated_pair
#print axioms below_three_is_reducible
#print axioms three_is_irreducible
#print axioms the_unique_triple_is_the_irreducible_one
#print axioms exactly_one_coupling_receives_nothing
#print axioms no_arity_preserving_bijection
#print axioms elementary_operations_are_the_trinary_subsets

end RET.Convergence.ElementaryOperationsAreTheTrinarySubsets
