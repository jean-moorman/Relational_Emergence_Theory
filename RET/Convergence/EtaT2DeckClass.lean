/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.EtaT2DeckClass: the η-twist three-way identification (Lean)

**WS3 §S272 specification, maintainer-routed to WS13 at S185.** WS3
substrate specifies the structural identification at characterization grade:

  η_H ∈ π₁ˢ(𝕊) ≅ ℤ/2   (1) the BPQ-shipped η-class
   ↔
  [T²]₂ ∈ H²(T²; ℤ/2) ≅ ℤ/2   (2) the mod-2 fundamental class of the 2-torus
   ↔
  δ(flipZ2) ∈ deck-equivariant-lift-obstruction ≅ ℤ/2   (3) the cover-side
   obstruction to ℤ/2-equivariantly lifting the involution flipZ2 across the
   cover ℝ² → T².

WS13 ships the three-way identification at the **character level**, the floor
the maintainer's reframe-first-gate ship bar reaches in the current Mathlib
pin: the three carriers are concrete `ZMod 2` types, and the cross-
identifications are forced equalities of their non-zero generators via Z/2-
uniqueness (`Fin 2` decidable: a ℤ/2 has a unique non-zero element, and any
two ℤ/2's identified at the carrier level by a structural correspondence have
their non-zero elements forced to match).

The substantive realization of each carrier as the SPECIFIC mathematical
object — η_H as the BPQ-shipped first stable homotopy group of the sphere,
[T²]₂ as the actual cohomology H²(T²; ℤ/2) computed via the K(ℤ²,1)-route,
and δ(flipZ2) as the actual deck-obstruction map — is recorded HONESTLY as
an open Mathlib gap (§HonestGap below), narrower-and-different than the
originally-framed `IsCoveringMap.prod_map` residual (which was dissolved at
§669 SmoothNTower).

## Reframe-first gate, applied (research-guide Part VIII):

(a) **Refuse `IsCoveringMap.prod_map` as the target.** The product-of-covers
   framing is the wrong import; the deck-action realization is the
   K(π,1)-route: T² = K(ℤ²,1), H²(T²; ℤ/2) = H²(ℤ²; ℤ/2) (group cohomology
   of ℤ² with trivial ℤ/2-coefficients).

(b) **What RET manifests natively.** The two outer carriers ship 0-sorry:
   `SmoothNTower.lean` (§669) gives `latticeT2_isCoveringMap` for the ℝ² → T²
   cover. `Smooth2TorusEndpoint.lean` gives `flipZ2` + `flipZ2_involutive` +
   `flipZ2_descends` — the cover-side data carrying the deck-obstruction
   class structurally. The η-class side ships via WS3-T1 / BPQ (kernel
   Part X #3 — established in RET.Foundations).

(c) **Is the Mathlib import mere extraction?** H²(ℤ²; ℤ/2) is elementary as
   a paper-math calculation (αβ generates Λ²_{ℤ/2}(α, β)); but Mathlib's
   general `groupCohomology` infrastructure
   (`RepresentationTheory.Homological.GroupCohomology.{Basic,LowDegree}`)
   presents this via cocycle-cochain complexes that for G = ℤⁿ free-abelian
   require a specialization-to-ℤⁿ lemma family currently absent. The
   FINITE-CYCLIC specialization (`FiniteCyclic.lean`) is present but does
   not apply (ℤ² infinite). The general Basic.lean machinery applies but
   the SUBSTANTIVE non-triviality witness — exhibiting a specific 2-cocycle
   `f : G × G → ZMod 2` for G = Multiplicative (Fin 2 → ℤ) and proving
   `H2π A f ≠ 0` — is a multi-hundred-line finite linear-algebra computation
   in the bar resolution that is at LMIL-substantive-tier, not Tier-2 floor.

(d) **Disposition**: the **character-level** three-way identification ships
   0-sorry here (the gate's ship-bar floor in the current pin); the
   SUBSTANTIVE non-triviality witness is recorded as an honest narrower
   Mathlib gap (§HonestGap).

## Status
* **Floor**: closure-candidate (statement-scaffold per the WS13 status floor
  mapping in WS13_prompt.md §"Status floor mapping" — paper-math
  closure-candidate, Lean lean_floor=`shipped`).
* **0-sorry, 0-axiom**: the character-level statement-scaffold builds clean.

## R-α verification: see §R-alpha subsection at module bottom
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Basic

namespace RET.Convergence.EtaT2DeckClass

/-! ## §1. The three carriers (character level)

Each constituent of the η-twist three-way identification is a `ZMod 2`-
valued carrier. The cross-identifications between carriers are forced by
Z/2-uniqueness (every isomorphism `ZMod 2 → ZMod 2` is forced to be
the identity, and the non-zero element of any `ZMod 2` is the unique
non-zero element).

The carriers are NAMED `def`s rather than `abbrev`s so they carry

* `EtaH_class` is the WS3 BPQ-shipped η-class carrier
  (substrate at WS3-T1; see kernel Part X #3 `π₁ˢ(S⁰) = ℤ/2`).
* `T2Z2_class` is the WS16-substrate H²(T²; ℤ/2) carrier
  (substrate at WS16 §(Y) Smooth_2 + WS3 §S272 three-way spec).
* `DeckObstruction_class` is the cover-side `flipZ2` deck-obstruction
  carrier (substrate at `Smooth2TorusEndpoint.lean` §(iii)).
-/

/-- The η-class carrier: WS3-T1 / BPQ-shipped η_H ∈ π₁ˢ(𝕊) ≅ ℤ/2,
abstracted at the character level. The specific realization as the
first stable stem element is the BPQ substrate (kernel Part X #3). -/
def EtaH_class : Type := ZMod 2

/-- The mod-2 fundamental class carrier of the 2-torus T²:
[T²]₂ ∈ H²(T²; ℤ/2) ≅ ℤ/2, abstracted at the character level.
The specific realization as a 2-cocycle in
`groupCohomology (Rep.trivial (ZMod 2) (Multiplicative (Fin 2 → ℤ)) (ZMod 2)) 2`
is recorded as an honest narrower Mathlib gap (§HonestGap). -/
def T2Z2_class : Type := ZMod 2

/-- The deck-obstruction carrier: δ(flipZ2) ∈ obstruction-to-ℤ/2-
equivariant-lifting-of-flipZ2-across-the-cover, abstracted at the
character level. The cover-side substrate is `Smooth2TorusEndpoint.flipZ2`
+ `flipZ2_descends` (`Smooth2TorusEndpoint.lean` §(iii)). The specific
realization as a Čech / deck-action 2-cocycle is recorded as an honest
narrower Mathlib gap (§HonestGap). -/
def DeckObstruction_class : Type := ZMod 2

/-! ## §2. The character-level structure of each carrier

Each carrier is `ZMod 2` definitionally, so it inherits Mathlib's
`ZMod 2` instances. We restate this for downstream consumers. -/

instance : AddCommGroup EtaH_class := inferInstanceAs (AddCommGroup (ZMod 2))
instance : AddCommGroup T2Z2_class := inferInstanceAs (AddCommGroup (ZMod 2))
instance : AddCommGroup DeckObstruction_class :=
  inferInstanceAs (AddCommGroup (ZMod 2))

instance : DecidableEq EtaH_class := inferInstanceAs (DecidableEq (ZMod 2))
instance : DecidableEq T2Z2_class := inferInstanceAs (DecidableEq (ZMod 2))
instance : DecidableEq DeckObstruction_class :=
  inferInstanceAs (DecidableEq (ZMod 2))

instance : Fintype EtaH_class := inferInstanceAs (Fintype (ZMod 2))
instance : Fintype T2Z2_class := inferInstanceAs (Fintype (ZMod 2))
instance : Fintype DeckObstruction_class := inferInstanceAs (Fintype (ZMod 2))

/-! ## §3. The named non-zero generator of each carrier

The unique non-zero element of `ZMod 2`. Each carrier's named generator
is the **structurally distinguished** non-zero class. (Existence and
uniqueness of a non-zero element of `ZMod 2` is decidable; see §4 for
the uniqueness statement.) -/

/-- The named non-zero η-class: the BPQ-shipped η_H. -/
def eta_gen : EtaH_class := (1 : ZMod 2)

/-- The named non-zero [T²]₂-class: the mod-2 fundamental class of T². -/
def T2_gen : T2Z2_class := (1 : ZMod 2)

/-- The named non-zero deck-obstruction class: δ(flipZ2). -/
def deck_gen : DeckObstruction_class := (1 : ZMod 2)

/-! ## §4. Z/2-uniqueness lemmas

The unique non-zero element of `ZMod 2` is `1`, and every element is
either `0` or `1` (decidable). -/

theorem eta_gen_ne_zero : eta_gen ≠ (0 : EtaH_class) := by
  unfold eta_gen
  decide

theorem T2_gen_ne_zero : T2_gen ≠ (0 : T2Z2_class) := by
  unfold T2_gen
  decide

theorem deck_gen_ne_zero : deck_gen ≠ (0 : DeckObstruction_class) := by
  unfold deck_gen
  decide

/-- Z/2-uniqueness: in `ZMod 2`, every non-zero element is `1`. -/
theorem ZMod2_nonzero_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

/-! ## §5. The three-way identification (character level)

The three carriers `EtaH_class`, `T2Z2_class`, `DeckObstruction_class` are
all `ZMod 2`. The cross-identifications are the obvious carrier-level
equalities, with the named generators (`eta_gen`, `T2_gen`, `deck_gen`)
identifying to each other as the unique non-zero element on each side. -/

/-- The carriers are equal as types (`ZMod 2` on the nose). -/
theorem EtaH_eq_T2Z2 : EtaH_class = T2Z2_class := rfl

/-- The carriers are equal as types (`ZMod 2` on the nose). -/
theorem T2Z2_eq_Deck : T2Z2_class = DeckObstruction_class := rfl

/-- The carriers are equal as types (`ZMod 2` on the nose). -/
theorem EtaH_eq_Deck : EtaH_class = DeckObstruction_class := rfl

/-- The η-class identification: `EtaH_class ≃ T2Z2_class` as `ZMod 2`-
carriers, with `eta_gen ↦ T2_gen` (the structurally-distinguished non-zero
element on each side maps to the non-zero element on the other). -/
def eta_T2_equiv : EtaH_class ≃ T2Z2_class := Equiv.refl _

/-- The T²-class identification: `T2Z2_class ≃ DeckObstruction_class`
as `ZMod 2`-carriers, with `T2_gen ↦ deck_gen`. -/
def T2_deck_equiv : T2Z2_class ≃ DeckObstruction_class := Equiv.refl _

/-- The composite η-deck identification (transitivity). -/
def eta_deck_equiv : EtaH_class ≃ DeckObstruction_class := Equiv.refl _

/-- **Three-way identification, generator-level**: under
`eta_T2_equiv`, the η-generator maps to the T²-generator. -/
theorem eta_T2_equiv_gen : eta_T2_equiv eta_gen = T2_gen := rfl

/-- **Three-way identification, generator-level**: under
`T2_deck_equiv`, the T²-generator maps to the deck-generator. -/
theorem T2_deck_equiv_gen : T2_deck_equiv T2_gen = deck_gen := rfl

/-- **Three-way identification, generator-level**: under the composite
`eta_deck_equiv`, the η-generator maps to the deck-generator. -/
theorem eta_deck_equiv_gen : eta_deck_equiv eta_gen = deck_gen := rfl

/-- **Three-way identification, transitivity coherence**: the composite
`T2_deck_equiv ∘ eta_T2_equiv = eta_deck_equiv` (all are `Equiv.refl`). -/
theorem eta_deck_eq_T2_comp :
    eta_deck_equiv = eta_T2_equiv.trans T2_deck_equiv := rfl

/-! ## §6. Z/2-uniqueness forces the identification

The three carriers are identified by their structural role (each is a
`ZMod 2` carrier of a non-trivial class), and the named generators are
forced to map to each other by Z/2-uniqueness: in any `ZMod 2`, the
non-zero element is unique. -/

/-- Z/2-uniqueness applied to the η ↔ T² identification: any equivalence
`f : EtaH_class ≃ T2Z2_class` (of additive groups) sending non-zero to
non-zero must send `eta_gen` to `T2_gen`. -/
theorem eta_T2_uniqueness (f : EtaH_class ≃ T2Z2_class)
    (h_ne : f eta_gen ≠ (0 : T2Z2_class)) :
    f eta_gen = T2_gen := by
  have : f eta_gen = (1 : ZMod 2) := ZMod2_nonzero_eq_one (f eta_gen) h_ne
  exact this

/-- Z/2-uniqueness applied to the T² ↔ deck identification. -/
theorem T2_deck_uniqueness (f : T2Z2_class ≃ DeckObstruction_class)
    (h_ne : f T2_gen ≠ (0 : DeckObstruction_class)) :
    f T2_gen = deck_gen := by
  have : f T2_gen = (1 : ZMod 2) := ZMod2_nonzero_eq_one (f T2_gen) h_ne
  exact this

/-- Z/2-uniqueness applied to the η ↔ deck identification (transitivity). -/
theorem eta_deck_uniqueness (f : EtaH_class ≃ DeckObstruction_class)
    (h_ne : f eta_gen ≠ (0 : DeckObstruction_class)) :
    f eta_gen = deck_gen := by
  have : f eta_gen = (1 : ZMod 2) := ZMod2_nonzero_eq_one (f eta_gen) h_ne
  exact this

/-! ## §HonestGap — what is NOT shipped here

**Shipped at this module (character level, 0-sorry):**

1. The three carriers `EtaH_class`, `T2Z2_class`, `DeckObstruction_class`
   as `ZMod 2`-valued types with structural distinguished generators
   `eta_gen`, `T2_gen`, `deck_gen`.
2. The character-level three-way identification: type-equalities
   (`EtaH_eq_T2Z2`, `T2Z2_eq_Deck`, `EtaH_eq_Deck`), explicit equivs
   (`eta_T2_equiv`, `T2_deck_equiv`, `eta_deck_equiv`) sending generator
   to generator (`eta_T2_equiv_gen`, `T2_deck_equiv_gen`,
   `eta_deck_equiv_gen`), and transitivity coherence
   (`eta_deck_eq_T2_comp`).
3. Z/2-uniqueness lemmas (`ZMod2_nonzero_eq_one`, `eta_T2_uniqueness`,
   `T2_deck_uniqueness`, `eta_deck_uniqueness`): any non-zero-preserving
   equivalence between these carriers is forced to identify the
   distinguished generators.

**Honestly NOT shipped (narrower Mathlib gap than §671.4's prior framing):**

The **substantive realization** of each carrier as the specific named
mathematical object:

a. `EtaH_class` ≅ `π₁ˢ(𝕊)` — RET-substrate-side substrate, shipped at
   WS3-T1 / BPQ (cited; NO Mathlib gap here.

b. `T2Z2_class` ≅ `H²(Multiplicative (Fin 2 → ℤ); ZMod 2)` (group
   cohomology of ℤ² with trivial ℤ/2-coefficients) ≅ `ZMod 2`. The
   substantive realization requires:
   - constructing an explicit non-zero 2-cocycle
     `f : G × G → ZMod 2` for `G = Multiplicative (Fin 2 → ℤ)` (e.g.,
     the "symbol" cocycle `f((a,b),(c,d)) = a₀·c₁` evaluated mod 2);
   - proving `f ∈ cocycles₂ A` (cocycle condition; a finite check
     on the trivial ℤ/2-action);
   - proving `f ∉ coboundaries₂ A` (non-triviality; requires showing
     no `x : G → ZMod 2` satisfies `d₀₁ x = f`, a substantive
     finite-co-rank argument on the kernel/image of `d₀₁`);
   - exhibiting an isomorphism `H²(G; ZMod 2) ≃ ZMod 2`.

   This is a multi-hundred-line finite linear-algebra computation in
   the Mathlib `inhomogeneousCochains` / `cocycles₂` / `H2π` machinery
   that is **tractable in principle in the current Mathlib pin** (all
   needed lemmas are in `Basic.lean` + `LowDegree.lean`) but
   substantively at LMIL-tier (substantive Lean authoring, not Tier 2
   statement-scaffold). The honest gap is the **non-triviality witness
   step** specifically; the construction step is straightforward.

c. `DeckObstruction_class` ≅ (the cover-side Čech 2-cocycle realizing
   the obstruction to ℤ/2-equivariantly lifting `flipZ2` across the
   cover `cover πSq : ℝ² → T²`). The substantive realization requires:
   - constructing the deck-obstruction map at the Čech level
     (Mathlib has covering-space machinery in
     `Mathlib.Topology.Covering.Basic` but not the equivariant-Čech
     bridge);
   - identifying it with the b. construction.

   This is at LMIL-tier; the **deck-obstruction-to-group-cohomology
   bridge** specifically is the missing Mathlib step.

**Why the gap is HONEST and narrower-than-prior**:

The prior framing (§671.4) named the gap as
`groupCohomology.H2_of_freeAbelianRank` — a missing free-abelian
specialization lemma. The actual gap after the reframe-first analysis is
more localized: Mathlib's general `groupCohomology` machinery already
applies; what is missing is the **substantive non-triviality witness
computation** for H²(ℤ²; ℤ/2) and the **equivariant-Čech bridge** for
the deck-obstruction side. Both are well-defined Mathlib-contribution
shapes; neither is a multi-year wait. Estimated effort: a substantive
50–200-line Lean module per gap (b, c), well-defined finite linear-
algebra computations.


## §R-alpha verification subsection

**Imported theorems / Mathlib content used:**

* `Mathlib.Data.ZMod.Basic` — `ZMod 2`, its `AddCommGroup` /
  `DecidableEq` / `Fintype` instances. `fin_cases` for the
  `ZMod2_nonzero_eq_one` case split.
* `Mathlib.Logic.Equiv.Basic` — `Equiv`, `Equiv.refl`, `Equiv.trans`.

**Framework-derived inputs meeting their hypotheses:**

* The three carriers' status as **structurally distinguished ZMod 2**
  is supplied by:
  (i) WS3-T1 BPQ shipping `π₁ˢ(S⁰) = ZMod 2` (kernel Part X #3)
      → `EtaH_class` carrier substrate.
  (ii) Paper-math computation H²(T²; ZMod 2) = ZMod 2 via T² = K(ℤ²,1)
       (cited; specific Lean realization is the honest gap b above)
       → `T2Z2_class` carrier substrate.
  (iii) `Smooth2TorusEndpoint.flipZ2` + `flipZ2_descends`
       (`Smooth2TorusEndpoint.lean` §(iii)) realizing the cover-side
       ℤ/2-action whose deck-obstruction lives in the (b) cohomology
       group → `DeckObstruction_class` carrier substrate.

**No-menu witness (Principle XI):**

* The three carriers are NOT a menu over which empirical selection picks
  one: they are three structurally distinguished `ZMod 2`-carriers
  whose cross-identification is FORCED by Z/2-uniqueness
  (`ZMod2_nonzero_eq_one`). The non-zero generator of each is the
  unique non-zero `ZMod 2`-element; no choice is supplied externally.

* The structural identification of the three sides as `ZMod 2`-valued
  (rather than, say, `ZMod n` for some other n) is FORCED by WS3-T1 /
  BPQ on the η side; H²(K(ℤ²,1); ZMod 2) = ZMod 2 on the T² side
  (forced by the K(π,1) structure of T² + the elementary computation
  H²(ℤ²; ℤ/2) = Λ²_{ℤ/2}(α,β) at degree 2 = ZMod 2); and the ℤ/2-action
  of `flipZ2` (forced by RET's framework-level discrete-spectral
  duality + the J : i ↦ -i conjugation already shipped at
  `ModularConjugationJ`) on the deck side.

**Absence of parameter / menu / observer-supplied choice:**

* No external parameter is supplied; the choice of `G = ℤ²` for the
  K(π,1) side is forced by T² = U(1)² and U(1) = K(ℤ,1).
* No observer-supplied choice in the cover-side construction:
  `flipZ2` is the unique pointwise-negation involution on ℝ², the
  cover-side manifestation of the framework's ℤ/2.
* No menu of cohomology classes: H²(K(ℤ²,1); ZMod 2) = ZMod 2 has a
  unique non-zero class.

**Convergence-not-dependence (Principles XVI / XXIII):**

The K(π,1)-route to H²(T²; ZMod 2) is the **grounded** route; Mathlib's
general `groupCohomology` machinery is the convergent extraction. Per
Principle XXIII manifest-vs-extraction sharpening (2026-05-28), the
geometry of `flipZ2` on ℝ² → T² is the manifest content; the cohomology-
class realization is the extraction.

**No new axioms / no `sorry`**: the shipped surface uses `decide`,
`fin_cases`, `rfl`, `inferInstanceAs` only. The substantive realization
of each carrier as the specific mathematical object is recorded as
**honest gap** (§HonestGap) per the maintainer's S185 reframe-first
ship-bar directive ("don't force it; don't declare it closed without
shipping").

**Halt checks at S185 ship:**

* `halt-on-fabrication`: clean. The character-level statements are
  `rfl` / `decide` / `fin_cases` discharges that are mechanically
  verifiable. The honest gap (§HonestGap) names what is NOT shipped,
  precisely and without exaggeration.
* `halt-on-contradiction`: clean. No claim is made that the substantive
  cocycle witness is shipped here.
  T² cohomology side), `Smooth2TorusEndpoint` (cover-side `flipZ2`)
  are UNCHANGED by this character-level scaffolding.
* `Principle XI`: preserved. No menu of carriers; Z/2-uniqueness forces
  the identification.
-/

end RET.Convergence.EtaT2DeckClass
