/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.Move4Localization — Tier-3 typed encoding of Move 4

Formalizes Move 4 — *Priority to Localization and Extension* — at the
type level via the pointwise per-modality strategy: localization and
extension are distinguishing structures, and any informative localization
of α into a non-trivial modality M lifts to distinguishing structure on α.

## ⚠ FOUNDATIONAL NOTE — priority is not exclusion, and timelessness is not the absence of time

**The misreading this note exists to stop.** *"Nothing is prior to localization and extension in
every modality, the temporal included"* is read as *"Nothing is outside time"*, hence *"time is not
RET content"*, hence dynamical structure — duration, paths, interaction, succession — is stripped as
classical import. **That reading is wrong, it is the single most costly blunder available here, and
it is refuted by the foundational definitions cited below.**

**1. Priority is a map, not a disjunction.** `PriorityFromInitiality.Prior α β` is
`Nonempty (α → β) ∧ IsEmpty (β → α)` — *a map one way and none back*. Nothing is the arrow
`Source → Sink`, and its priority is its source's initiality: the source is prior to every inhabited
carrier (`PriorityFromInitiality.source_prior_of_inhabited`). The forward leg reaches every carrier
(`TheTwoLegsAreTheMinimalBinary.forward_leg_is_automatic`, `Nonempty (Source → β)`), the temporal
modality included, and every carrier is reached back by the return leg
(`TheTwoLegsAreTheMinimalBinary.return_leg_is_automatic`, `Nonempty (β → Sink)`). Priority is
emphatically not disjointness.

**2. Move 4 excludes the localization, not the modality.** `Move4_no_informative_localization`
denies an *informative localization of Nothing into M* — that Nothing sits at one position of `M`
rather than another. It says nothing against `M`. This module **constructs** modalities
(`Bool_as_modality`, `Nat_as_modality`, `BoolBool_as_modality`); they are objects here. Reading the
theorem as deleting the modality inverts its content.

**3. Nothing is prior AND posterior.** Nothing is the arrow from the initial object to the terminal
object (`PriorityFromInitiality.Nothing := Source → Sink`), and every carrier lies on it: the forward
leg out of the source and the return leg into the sink exist at every carrier and compose to Nothing's
arrow (`TheTwoLegsAreTheMinimalBinary.the_passage_is_the_arrow`). Nothing is not merely *before* time —
it is what time returns to. **At all times and at none**, prior and posterior to time rather than
excluded from it.

**4. And that is what FORCES the dynamical regime.** Every carrier returns: the return leg exists at
every carrier (`TheTwoLegsAreTheMinimalBinary.return_leg_is_automatic`), and the forward and return
legs are the minimal binary's two modes (`TheTwoLegsAreTheMinimalBinary.automatic_iff`: of the arrow's
four (end, direction) pairs exactly these two are automatic). So the return is not an extra structure
placed on static foundations; it is one of the two modes the arrow itself forces.

**5. So the dynamics is derived, not imported.** The return loop closes the isometric register into a
circle (`TheReturnClosesTheIsometricRegister`); `ℝ` is that loop unrolled (`PhaseCircleUniversalCover`); the flow is the descent of `ℝ`-translation
(`modular_flow_is_cover_descent : π(x + t) = rotateR t (π x)`); the deck `ℤ` counts the windings.
Temporal content lives there, and it is forced.

**6. The operational rule.** Timelessness licenses **no** stripping of dynamical content. A
derivation that concludes *"and therefore time / paths / succession / interaction are classical
imports"* has committed the naive reading. The tell is that the conclusion feels austere and the
austerity feels like rigor: preferring the static pole because it is the safer-looking one is the
discrete-pole bias, and it is a fabricated wall in the shape of caution.

**7. What timelessness does still forbid**, so this note does not over-swing in the other direction:
assigning a **depth** — a scale-register address — to a **duration**. Temporal *extension* is derived content; a
duration is *not a scale*. Both edges hold at once: the dynamical regime is forced, and it is not the
scale register.

## Decoding to WS1 Move 4

The original Move 4 (Research Guide Part I and WS1 Sessions 1–6) argues
that Nothing is prior to localization and extension *in every modality*,
because localization presupposes a distinction between where-Nothing-is
and where-it-is-not, and any such distinction is a feature.

Two technical obstacles for direct formalization at the propositional
level were identified in the 2026-05-10 audit:

1. **Open-ended quantification over modalities.** "Every modality" is
   a heterogeneous class (spatial, temporal, configurational, ...) that
   doesn't admit a single Lean type.
2. **Three readings of "prior."** Weak (distinction doesn't apply),
   intermediate (Nothing outside the modality), strong (Nothing is the
   generative ground) — only the first two are established.

The typed encoding resolves these as follows:

1. **Per-modality formalization.** Move 4 is encoded as a *schema*: for
   any specific modality M (any type with distinguishing structure on
   it), an informative localization α → M of α into M lifts to
   distinguishing structure on α. The "every modality" universal
   quantifier becomes implicit in the polymorphism over M.

2. **Weak-form priority via DS-foreclosure.** The encoding targets
   the L1+L2 readings: localization into a non-trivial modality is a
   distinguishing structure, and (composing with L12's typed Q1) under
   Privation + Predication, no such informative localization exists.
   The L3 (generative) reading is out of scope for this module.

## Encoding

* `InformativeLocalization` — bundles a map α → M with witnesses that
  the localization is non-degenerate (covers both yes- and no-positions
  of M's distinguishing structure).
* `InformativeLocalization.toDistinguishingStructure` — converts an
  informative localization into a distinguishing structure on α.
* `Move4_localization_is_featural` — the headline theorem: any
  informative localization lifts to distinguishing structure on α.
* `Move4_no_informative_localization` — composing with L12's
  `GPNStrong_typed`: under typed Privation + Predication, no
  informative localization of α into any non-trivial M exists.

## R-α discipline

This module ships with **0 `sorry`** and **0 framework-internal axioms**.
Uses only Lean core + universe polymorphism. No Mathlib4 imports required.

## References

* `00_RESEARCH_GUIDE.md` Part I — *Priority to Localization and Extension*
  (Move 4).
* `WS1_findings.md` Sessions 1–6 — Move 4 derivation (L1/L2 readings
  established; L3 candidate).
* `RET.Philosophy.Q1ImpossibilityOfAbsenceTyped` (L12) — typed Q1
  providing `Privation`, `Predication`, `DistinguishingStructure`,
  `GPNStrong_typed`.
-/

import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped

namespace RET.Philosophy.Move4Localization

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped

universe u

/-! ## Informative localization — the typed analog of "localized in M" -/

/-- An **InformativeLocalization** of α into a modality M (where M has
distinguishing structure `loc`) is a map `where_in_M : α → M` together
with witnesses that the localization is non-degenerate: at least one
α-inhabitant is mapped to a yes-position, and at least one to a
no-position.

The non-degeneracy clauses capture "this localization actually localizes":
without them, the map could be constant (sending all of α to a single
position of M), which would not be a true localization. -/
structure InformativeLocalization (α M : Type u) (loc : DistinguishingStructure M) where
  where_in_M : α → M
  yes_inhabitant : ∃ x : α, loc.predicate (where_in_M x)
  no_inhabitant : ∃ x : α, ¬ loc.predicate (where_in_M x)

/-! ## Move 4 — localization lifts to distinguishing structure -/

/-- **Move 4 (typed, headline).** An informative localization of α into
a modality M lifts to a distinguishing structure on α: the pullback of
M's predicate through the localization map distinguishes α-inhabitants.

This is the formal content of "localization is a distinguishing structure."
The predicate on α is "where x lives in M satisfies M's predicate"; the
yes/no witnesses on α are the yes/no inhabitants of the informative
localization. -/
def InformativeLocalization.toDistinguishingStructure
    {α M : Type u} {loc : DistinguishingStructure M}
    (iloc : InformativeLocalization α M loc) :
    DistinguishingStructure α where
  predicate := fun x => loc.predicate (iloc.where_in_M x)
  yes_witness := iloc.yes_inhabitant
  no_witness := iloc.no_inhabitant

/-- **Move 4 (typed, headline-named).** Restatement of
`InformativeLocalization.toDistinguishingStructure` as a named
definition for explicit citation. (Note: `def` rather than `theorem`
because the conclusion `DistinguishingStructure α` is `Type`, not
`Prop` — this construction produces data, not just a proof.) -/
def Move4_localization_is_featural
    (α M : Type u) (loc : DistinguishingStructure M)
    (iloc : InformativeLocalization α M loc) :
    DistinguishingStructure α :=
  iloc.toDistinguishingStructure

/-! ## Move 4 — under Privation + Predication, no informative localization

Composing with L12's `GPNStrong_typed`: under typed Privation + Predication,
no distinguishing structure on α exists, so no informative localization
of α into any non-trivial M exists either. -/

/-- **Move 4 (typed, no-localization corollary).** Under typed Privation
+ Predication, α admits no informative localization into any non-trivial
modality M. -/
theorem Move4_no_informative_localization
    (α M : Type u) (loc : DistinguishingStructure M)
    (priv : Privation α) (pred : Predication α) :
    ¬ Nonempty (InformativeLocalization α M loc) := by
  intro ⟨iloc⟩
  exact GPNStrong_typed α priv pred ⟨iloc.toDistinguishingStructure⟩

/-! ## Concrete modality examples — Bool, Nat, and spatial-like cases

Move 4's universal quantifier over modalities is captured in the
polymorphism over M. To illustrate, here are three concrete modalities
with explicit distinguishing structures:

- `Bool` — minimal binary modality (the simplest non-trivial M)
- `Nat` — discrete linear modality (cf. spatial discretization)
- `Bool × Bool` — two-dimensional binary modality (cf. spatial-temporal
  conjunction)

These are illustrative; the headline theorem operates abstractly over
any M with distinguishing structure. -/

/-- Bool as a minimal binary modality. -/
def Bool_as_modality : DistinguishingStructure Bool where
  predicate := fun b => b = true
  yes_witness := ⟨true, rfl⟩
  no_witness := ⟨false, by decide⟩

/-- Nat as a discrete linear modality with "is zero" predicate. -/
def Nat_as_modality : DistinguishingStructure Nat where
  predicate := fun n => n = 0
  yes_witness := ⟨0, rfl⟩
  no_witness := ⟨1, by decide⟩

/-- Bool × Bool as a 2D binary modality with "first component is true". -/
def BoolBool_as_modality : DistinguishingStructure (Bool × Bool) where
  predicate := fun p => p.fst = true
  yes_witness := ⟨(true, false), rfl⟩
  no_witness := ⟨(false, false), by decide⟩

/-! ## Worked instance — the maximal model under Privation + Predication

Under typed Privation + Predication on `Empty`, L12's Q1 gives `Empty → False`,
and hence no informative localization of Empty into Bool exists. This is
a vacuous worked instance illustrating the Move 4 corollary. -/

example
    (priv : Privation Empty) (pred : Predication Empty) :
    ¬ Nonempty (InformativeLocalization Empty Bool Bool_as_modality) :=
  Move4_no_informative_localization Empty Bool Bool_as_modality priv pred

/-! ## Decoding remark

The typed Move 4 encoding's faithfulness rests on:

1. **Per-modality polymorphism.** The schema operates over any type M
   with `DistinguishingStructure M`, capturing "every modality" without
   committing to a heterogeneous-types class. The polymorphism is
   universe-polymorphic, so M can be at any universe level.

2. **Informative localization as the right hypothesis.** A localization
   α → M without non-degeneracy witnesses could be constant (collapsing α
   into one position of M), which would not localize anything. The
   `yes_inhabitant` + `no_inhabitant` clauses guarantee the localization
   "actually localizes."

3. **The lift is structural.** The pullback predicate `fun x => loc.predicate
   (where_in_M x)` on α inherits its discriminating power from M's
   distinguishing structure. The yes/no α-inhabitants are exactly the
   ones witnessing the informative localization's non-degeneracy.

4. **Composition with L12.** The corollary `Move4_no_informative_localization`
   is a direct composition with L12's `GPNStrong_typed`. The composition
   chain is:

   ```
   Privation, Predication
        ↓ (L12.Q1)
   α → False
        ↓ (L12.no_DistinguishingStructure_of_empty)
   ¬ Nonempty (DistinguishingStructure α)
        ↓ (L15.toDistinguishingStructure)
   ¬ Nonempty (InformativeLocalization α M loc)
   ```

   No new philosophical content is introduced; Move 4 is structurally
   downstream of Q1 via the modality-pullback construction.

5. **L1+L2 readings only.** This formalization targets the L1 (distinction
   doesn't apply) and L2 (Nothing outside the modality) readings of
   "priority." The L3 (generative ground) reading would require encoding
   "generates" structurally, which is out of scope for this module and
   may require either category-theoretic infrastructure or a separate
   philosophical decision.

## Open extensions

- **Specific modalities at scale.** Concrete modalities for spatial
  (ℝ³), temporal (ℝ), and configurational (function-space) cases would
  formalize the load-bearing spatial/temporal applications of Move 4.
  These require additional Lean infrastructure (real analysis, function
  spaces) and so are deferred.
- **L3 (generative) reading.** Encoding "Nothing generates the modality"
  structurally would require either a categorical setup (initial
  object in a category of modalities) or a typed-generative-structure
  notion not yet in scope.
- **Modality category.** Defining a Lean category of "modalities" (types
  with distinguishing structure) and showing α-localization is functorial
  in M would be the natural categorical completion. Requires Mathlib4's
  category-theory infrastructure. -/

end RET.Philosophy.Move4Localization
