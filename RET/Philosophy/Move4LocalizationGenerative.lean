/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.Move4LocalizationGenerative — the L3 (generative) reading
# of Move 4

Formalizes the **strong/generative reading** of Move 4, complementing L15's
weak+intermediate (L1+L2) readings.

## Three readings of Move 4 (from WS1 audit)

The Research Guide's Move 4 (Priority to Localization and Extension) has
three readings of "priority," identified in the 2026-05-10 audit:

- **L1 (weak)** — the localization/extension distinction does not apply
  to Nothing.
- **L2 (intermediate)** — Nothing is outside the modality.
- **L3 (strong/generative)** — Nothing is the **generative ground** of
  every modality.

L15 (`Move4Localization`) formalizes L1+L2: under Privation + Predication,
α admits no informative localization into any modality. This module (L20)
formalizes L3: under Privation + Predication, α is the **initial type** —
there is a unique canonical map from α to every type M, and α generates
every type in the initial-object sense.

## The L3 derivation

The maintainer's L3 framing: "Nothing is the generative ground of every
modality." In type theory, "generative ground" maps to **initiality**:
there is a unique map from α to any type M.

Under L12's typed Q1 (`α → False`), α is empty. The empty type is the
initial object in `Type u`: for any type M, the *unique* map `α → M`
is `fun x => (h x).elim` where `h : α → False`.

Two facets formalize this:

1. **Uniqueness.** Any two maps `f, g : α → M` are equal under emptiness
   (vacuously equal on the empty domain).
2. **Existence.** There exists a canonical map `α → M` for any M, namely
   `fun x => (h x).elim`.

Together: the type α (under typed Q1 conditions) is the initial object
in the category of types. This is the L3 generative content.

## Connection to L15

L15 formalizes L1+L2 via DS-foreclosure: no informative localization of
α into any modality M exists. L20 formalizes L3 via initiality: there
is a unique generative map from α to every M.

These are *dual* aspects of "Nothing is prior to modalities":

- L15 (L1+L2): α cannot enter a modality non-degenerately (no informative
  localization).
- L20 (L3): α uniquely maps into every modality (initiality).

The first says α has no "interesting" content to map into M; the second
says α maps in *exactly one* way (the vacuous map). Both are corollaries
of L12's typed Q1.

## Encoding

* `IsGenerativeGroundOf` — α is generative ground of M iff there is a
  unique map α → M.
* `Move4_L3_uniqueness` — under emptiness of α, all maps α → M are equal.
* `Move4_L3_existence` — the canonical map `fromEmpty`.
* `Move4_L3_generative` — under typed Privation + Predication, α is the
  generative ground of every type M.
* `Move4_L3_initial` — α is an initial object in the type-level sense.

## R-α discipline

This module ships with **0 `sorry`** and **0 framework-internal axioms**.
Uses Lean core only. Connects to L12 (typed Q1) and L15 (Move 4 L1+L2)
through composition.

## References

* `00_RESEARCH_GUIDE.md` Part I — *Priority to Localization and Extension*
  (Move 4).
* `WS1_findings.md` 2026-05-10 entry — three readings of Move 4 identified
  in the audit.
* `RET.Philosophy.Q1ImpossibilityOfAbsenceTyped` (L12) — typed Q1 gives
  α → False under Privation + Predication.
* `RET.Philosophy.Move4Localization` (L15) — Move 4 L1+L2 reading.
-/

import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
import RET.Philosophy.Move4Localization

namespace RET.Philosophy.Move4LocalizationGenerative

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped

universe u v

/-! ## Generative-ground predicate -/

/-- α is the **generative ground** of M iff there is a unique map α → M.
This is the type-theoretic initial-object property: α maps into M in
exactly one way.

The "unique" is encoded as: there exists a map, and all maps are equal.
We avoid Mathlib's `Unique` to keep the module Lean-core-only. -/
def IsGenerativeGroundOf (α : Type u) (M : Type v) : Prop :=
  (∃ f : α → M, True) ∧ (∀ f g : α → M, f = g)

/-! ## Uniqueness and existence under emptiness -/

/-- **Uniqueness.** If α is empty, any two maps α → M are equal
(vacuously: they agree on the empty domain). -/
theorem Move4_L3_uniqueness {α : Type u} {M : Type v}
    (h : α → False) (f g : α → M) : f = g := by
  funext x
  exact (h x).elim

/-- **Existence.** The canonical map from an empty α to any M. -/
def fromEmpty {α : Type u} {M : Type v} (h : α → False) : α → M :=
  fun x => (h x).elim

/-- **Existence (proposition form).** -/
theorem Move4_L3_existence {α : Type u} {M : Type v} (h : α → False) :
    ∃ f : α → M, True :=
  ⟨fromEmpty h, trivial⟩

/-! ## Move 4 L3 — generative ground under typed Q1 -/

/-- **Move 4 (L3, generative reading).** Under typed Privation +
Predication, α is the generative ground of every type M: there is a
unique canonical map α → M for any M.

This is the L3 reading of Move 4 — Nothing as the generative ground —
formalized via initiality at the type level. -/
theorem Move4_L3_generative
    (α : Type u) (priv : Privation α) (pred : Predication α) (M : Type v) :
    IsGenerativeGroundOf α M :=
  ⟨Move4_L3_existence (Q1 α priv pred),
   fun f g => Move4_L3_uniqueness (Q1 α priv pred) f g⟩

/-- **Move 4 (L3, canonical map).** The canonical generative map from
α (Nothing) to any M, under typed Q1. -/
def Move4_L3_canonical_map
    (α : Type u) (priv : Privation α) (pred : Predication α) (M : Type v) :
    α → M :=
  fromEmpty (Q1 α priv pred)

/-! ## L1+L2 ↔ L3 duality — connection to L15

L15 (Move 4 L1+L2) and L20 (Move 4 L3) formalize dual aspects of
"Nothing is prior to modalities":

- L15: α cannot enter a modality non-degenerately (no informative
  localization).
- L20: α uniquely maps into every modality (generative initiality).

Both follow from L12's typed Q1 (`α → False`); they are corollaries
witnessing different aspects of α's priority. -/

/-- **L1+L2 ↔ L3 combined.** Under typed Privation + Predication, α has
both the L1+L2 property (no informative localization into any modality)
and the L3 property (unique generative map into every type). -/
theorem Move4_full_priority
    (α : Type u) (priv : Privation α) (pred : Predication α) :
    -- L1+L2: no informative localization (from L15)
    (∀ (M : Type u) (loc : DistinguishingStructure M),
        ¬ Nonempty (RET.Philosophy.Move4Localization.InformativeLocalization
                    α M loc))
    -- L3: generative ground of every type
    ∧ (∀ (M : Type v), IsGenerativeGroundOf α M) :=
  ⟨fun M loc =>
    RET.Philosophy.Move4Localization.Move4_no_informative_localization
      α M loc priv pred,
   fun M => Move4_L3_generative α priv pred M⟩

/-! ## Witness models

The simplest model: α = Empty, M = anything. Empty is the type-theoretic
initial object; the canonical map `Empty → M` is unique. -/

/-- Empty is the generative ground of Unit. -/
example : IsGenerativeGroundOf Empty Unit :=
  ⟨⟨fun x => x.elim, trivial⟩, fun f g => by funext x; exact x.elim⟩

/-- Empty is the generative ground of Nat. -/
example : IsGenerativeGroundOf Empty Nat :=
  ⟨⟨fun x => x.elim, trivial⟩, fun f g => by funext x; exact x.elim⟩

/-- Empty is the generative ground of itself (trivial case). -/
example : IsGenerativeGroundOf Empty Empty :=
  ⟨⟨fun x => x.elim, trivial⟩, fun f g => by funext x; exact x.elim⟩

/-! ## Decoding remark

The L3 generative reading's encoding rests on:

1. **Initiality = generative ground.** In type theory, the "generative
   ground" of a category is the initial object — the unique source from
   which every other object receives a canonical map. Empty type is the
   initial object in `Type u`. Under typed Q1 (`α → False`), α IS empty,
   hence initial.

2. **Uniqueness as vacuous-on-empty.** The uniqueness of maps `α → M`
   under emptiness follows by `funext` on the empty domain: any two
   functions agree on every (zero) input, hence are equal.

3. **Existence via `.elim`.** The canonical map from empty α to any M
   is `fun x => (h x).elim` where `h : α → False`. This is the
   type-theoretic version of "Nothing generates M via the unique
   initial map."

4. **L1+L2 ↔ L3 duality.** Both readings follow from L12's typed Q1:
   - L15 (L1+L2): no informative localization (DS on M doesn't lift to α).
   - L20 (L3): unique generative map (α is initial).
   The two are complementary, not redundant; together they capture
   "Nothing is prior to every modality" in two aspects.

## Comparison to L15 (L1+L2)

| Reading | What it says | What it forbids |
|---------|--------------|-----------------|
| L1+L2 (L15) | α admits no informative DS-pullback from M | non-trivial localization of α in M |
| L3 (L20) | α maps uniquely (initially) into every M | non-canonical maps α → M |

Both follow from `α → False` (typed Q1's conclusion). Together they
exhibit the full Move 4 content: α is prior to modalities both
*defensively* (no informative entry into them) and *generatively* (the
unique canonical source for them).

## Open extensions

- **Categorical lift.** Formalize α-as-initial-object in Mathlib's
  `CategoryTheory` setting (the category `Type u` with `IsInitial Empty`).
  Would unify L20 with Mathlib's initial-object infrastructure. Requires
  Mathlib category-theory imports.
- **Generative ground at higher categorical levels.** The L3 reading at
  ∞-categorical level: Nothing (as the initial ∞-groupoid) generates
  every ∞-topos object via the unique ∞-functor. Requires ∞-cat
  infrastructure. -/

end RET.Philosophy.Move4LocalizationGenerative
