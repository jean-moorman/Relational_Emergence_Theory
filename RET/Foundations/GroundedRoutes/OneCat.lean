/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.OneCat

1-categorical shadows of RET-0 clauses, per WS2 Session 24 §KKKKK
(per-clause tier table) + §LLLLL (RET-0(1-cat) parallel statement) +
§IIIII (Tier-0 shippable fragments).

## What this module ships (Tier-0)

* `ClauseI.has_initial_and_terminal` — GR-Image of RET-0 (i)₁ at
  1-categorical truncation: any category that has both initial and
  terminal objects exhibits witnesses for each. (WS2's natural-language
  framing: "initial + terminal in elementary topos.")
* `ClauseI.has_initial_implies_initial_exists` — sub-case of (i)₁ at
  1-categorical truncation (initial-object-existence half only;
  derived from `has_initial_and_terminal` by projection). **Session 52
  refactor (per WS2 §FFFFFF CRP-LLLLL.3 catch): originally mis-labeled
  `ClauseII.has_initial_implies_initial_exists` (Session 10 ship);
  now correctly relocated under `ClauseI`. See §"Session 52 refactor
  rationale" below.**
* `ClauseIII.initial_hom_subsingleton`,
  `ClauseIII.terminal_hom_subsingleton` — GR-Image of RET-0 (iii)₁
  (non-localizability·₁): hom-classes out of an initial object and into
  a terminal object are subsingletons. WS2's natural-language framing:
  "non-localizability·₁ via Subsingleton hom-classes."
* `ClauseVIII.nothingArrow_shadow`,
  `ClauseVIII.nothingArrow_shadow_unique` — GR-Image of RET-0 (viii)₁
  (Nothing-arrow·₁): in any category with both an initial object `⊥`
  and a terminal object `⊤`, there is a unique morphism `⊥ ⟶ ⊤`.
  Re-exports `RET.Foundations.InitialTerminal.nothingArrow` (WS12
  territory) under the A-DIRLOCK.1 (D3) discipline.

## Clause (ii)₁ — STRUCTURALLY UNAVAILABLE at 1-categorical truncation

Per WS2 §JJJJJ.2 (binding): RET-0 clause (ii) = ∞-tower of higher
morphisms is essentially-∞ with **NO 1-cat truncation**. Consequently
this module ships **NO** 1-cat shadow of clause (ii). Earlier framing
(through Session 10 / Session 49) that named
`has_initial_implies_initial_exists` as "(ii)₁" was a labeling overclaim
caught by WS2 Session 102 §FFFFFF (CRP-LLLLL.3 halt-on-overclaim,
operational-test first-live-catch, OQ `01KRRNH49ZBE0T58CNA3NQEPRY`).
The theorem itself is mathematically sound; it has been relocated to
`ClauseI` as the initial-object-existence sub-case of (i)₁, which is
what it actually proves.

## Session 52 refactor rationale (per WS2 §FFFFFF CRP-LLLLL.3 catch)

WS2 Session 102 ratified 3-of-4 namespaces at Tier-0 1-cat shadow:
ClauseI (i)₁, ClauseIII (iii)·₁, ClauseVIII (viii)·₁. ClauseII labeling
was NOT ratified under CRP-LLLLL.3 halt-on-overclaim, because the
theorem `has_initial_implies_initial_exists` proves existence of an
initial object — which is clause-(i) content (the initial-object half
of "initial + terminal exists"), not clause-(ii) content (∞-tower of
higher morphisms). Per WS2 §JJJJJ.2 clause (ii) admits no 1-cat
truncation.

WS2 offered two acceptable resolutions:
* **(R-1)** Re-label the theorem as a redundant sub-case of `ClauseI`
  (or as a Tier-0-utility lemma) — lake-clean module preserved, only
  namespace/discipline-tag adjusted.
* **(R-2)** Coordinate with WS2 on whether "bottom rung of any tower
  including the ∞-tower" is a defensible structurally-thinner 1-cat
  shadow of (ii) that §JJJJJ.2 should be amended to acknowledge.

**WS13 Session 52 elects (R-1).** Rationale: under A-DIRLOCK.1 (D5)
substrate-substitution-drift discipline + Principle XI (no second
source of structure), the theorem says what it proves — existence of
an initial object given `HasInitial` — and that is unambiguously the
initial-object-existence half of clause-(i)₁. Promoting it to a
"bottom-rung-of-∞-tower" shadow would require WS2 to amend §JJJJJ.2,
which is WS2's structural judgment, not WS13's call to make. R-1 is
the immediate honest move; if WS2 later opens R-2 we can revisit.

Concrete refactor: `ClauseII.has_initial_implies_initial_exists`
relocated to `ClauseI.has_initial_implies_initial_exists`, with a
docstring change marking it as a projection of
`ClauseI.has_initial_and_terminal` onto its first conjunct. Proof is
byte-equal modulo namespace.

## Namespace alignment (per WS2 §LLLLL.A drift-watch)

This sub-namespace `RET.Foundations.GroundedRoutes.OneCat.*` is the
home of 1-cat shadows of RET-0 clauses. The canonical formal-
categorical statement of RET-0 itself lives at WS2's RET-0 (Tier-A-
blocked at ∞-categorical level). The two are NOT to be conflated.

## A-DIRLOCK.1 (D3) reporting discipline (per WS1 coord 2026-05-16;
ratified WS13 Session 48 §320)

Every theorem below is a **GR-Image of the named target RET-0 clause
at 1-categorical truncation**, NOT the RET-0 clause itself. The full
(∞,1)-categorical clauses are forced under GPN-strong at the
philosophical-foundational layer (WS1) and live as canonical
formal-categorical statements at WS2 (Tier-A-blocked at ∞-categorical
level). Lean lake-build clean does NOT retroactively select the
framework class (A-DIRLOCK.1 (D2)). Substrate-substitution — claiming
"Lean has therefore verified RET-0" — is forbidden (A-DIRLOCK.1 (D5)).

## A-DIRLOCK.1 (D5) substrate-substitution-drift check on the Session 52 refactor

The original `ClauseII.has_initial_implies_initial_exists` label was a
**labeling overclaim** (drift sub-pattern: 1-cat shadow attributed to
a clause that has no 1-cat truncation per WS2 §JJJJJ.2). It is NOT a
substrate-substitution proper (no claim was made that Lean had thereby
verified clause (ii)); rather it was a misdirected discipline-tag.
The Session 52 refactor removes the overclaim by relocating the
theorem to its structurally-correct home under (i)₁. The Lean
content is byte-equal modulo namespace; no proof was added or removed.
The first live CRP-LLLLL.3 operational-test catch is acknowledged
and resolved.

## R-α verification (per-clause)

### Clause (i)₁
* Imported: `CategoryTheory.Limits.HasInitial`, `CategoryTheory.Limits.HasTerminal`,
  `Limits.initial`, `Limits.terminal`, `initialIsInitial`,
  `terminalIsTerminal` (Mathlib core).
* Framework-derived inputs: WS2 RET-0 clause (i) (the framework class
  has initial and terminal objects); 1-categorical truncation per
  WS2 §LLLLL. WS2's natural-language "elementary topos" framing is a
  gloss on the 1-cat truncation; the bare category-theoretic content
  (HasInitial + HasTerminal) is what is mechanizable in current
  Mathlib4 without invoking the topos infrastructure.
* No menu: `Limits.initial` and `Limits.terminal` are canonical from
  the `HasInitial` / `HasTerminal` instances.
* A-DIRLOCK.1 (D3): GR-Image of (i)₁, not (i) itself.
* Sub-case `has_initial_implies_initial_exists`: projection onto first
  conjunct (initial-object-existence half). Same R-α discipline as
  parent theorem; relocated from `ClauseII` under WS2 Session 102
  §FFFFFF CRP-LLLLL.3 catch.

### Clause (ii)₁ — UNAVAILABLE
Per WS2 §JJJJJ.2: RET-0 clause (ii) is essentially-∞ (∞-tower of
higher morphisms) with no 1-cat truncation. This module ships no
1-cat shadow of clause (ii). The earlier `ClauseII` namespace has
been removed.

### Clause (iii)₁
* Imported: `CategoryTheory.Limits.IsInitial.hom_ext`,
  `CategoryTheory.Limits.IsTerminal.hom_ext` (Mathlib core).
* Framework-derived inputs: WS2 RET-0 clause (iii) (non-localizability
  of initial and terminal objects); 1-cat truncation. WS2's
  natural-language "non-localizability·₁ via Subsingleton hom-classes"
  framing: at 1-cat level, non-localizability is the absence of
  internal distinguishing structure on hom-classes out of `⊥` and
  into `⊤`, formalized as `Subsingleton (⊥ ⟶ X)` and
  `Subsingleton (X ⟶ ⊤)`.
* No menu: subsingleton-ness is unique by uniqueness of morphisms.
* A-DIRLOCK.1 (D3): GR-Image of (iii)₁, not (iii) itself.

### Clause (viii)₁
* Imported: `RET.Foundations.InitialTerminal.nothingArrow` (WS12
  territory, already shipped) + `nothingArrow_unique`.
* Framework-derived inputs: WS2 RET-0 clause (viii) (Nothing-arrow as
  unique 0 → 1 factorization); 1-cat truncation. Research Guide
  Part IX terminology: "Nothing is the arrow from the initial object
  to the terminal object."
* No menu: uniqueness follows from `IsInitial.hom_ext` (or from
  `IsTerminal.hom_ext`).
* A-DIRLOCK.1 (D3): GR-Image of (viii)₁, not (viii) itself. The
  philosophical content "Nothing is the arrow `∅ → *`" lives at WS1
  + Research Guide Part IX; the Lean re-export is a mechanization of
  the 1-cat truncation only.
-/

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import RET.Foundations.InitialTerminal

namespace RET.Foundations.GroundedRoutes.OneCat

open CategoryTheory CategoryTheory.Limits

/-! ## Clause (i)₁ shadow — initial + terminal both exist

GR-Image of RET-0 clause (i) at 1-categorical truncation: in any
category with both `HasInitial` and `HasTerminal`, both an initial
and a terminal object exist. WS2 §IIIII Tier-0 fragment; natural-
language gloss "initial + terminal in elementary topos."

Includes the projection `has_initial_implies_initial_exists` onto the
first conjunct, relocated here from `ClauseII` per WS2 Session 102
§FFFFFF CRP-LLLLL.3 catch (the theorem proves an existence form of
the initial-object half of (i)₁; clause (ii) admits no 1-cat
truncation per WS2 §JJJJJ.2). -/
namespace ClauseI

/-- GR-Image of RET-0 (i)₁: any category with `HasInitial` and
`HasTerminal` exhibits witnesses for both. **0 sorry.** -/
theorem has_initial_and_terminal
    (C : Type*) [Category C] [HasInitial C] [HasTerminal C] :
    (∃ X : C, Nonempty (IsInitial X)) ∧ (∃ Y : C, Nonempty (IsTerminal Y)) :=
  ⟨⟨⊥_ C, ⟨initialIsInitial⟩⟩, ⟨⊤_ C, ⟨terminalIsTerminal⟩⟩⟩

/-- Sub-case of (i)₁: existence form of the initial-object half.
In any category `C` with a `HasInitial` instance, there exists an
object that is initial. Projection of `has_initial_and_terminal` onto
its first conjunct.

**Provenance (per WS2 Session 102 §FFFFFF CRP-LLLLL.3):** originally
shipped Session 10 under `ClauseII.has_initial_implies_initial_exists`
as a purported 1-cat shadow of clause (ii). WS2 §FFFFFF caught the
labeling overclaim (clause (ii) admits no 1-cat truncation per
§JJJJJ.2; this theorem proves initial-existence, which is clause-(i)
content). Session 52 relocates it under `ClauseI` as a sub-case of
the (i)₁ shadow.

**0 sorry.** -/
theorem has_initial_implies_initial_exists
    (C : Type*) [Category C] [HasInitial C] :
    ∃ X : C, Nonempty (IsInitial X) :=
  ⟨⊥_ C, ⟨initialIsInitial⟩⟩

end ClauseI

/-! ## Clause (ii)₁ — STRUCTURALLY UNAVAILABLE

Per WS2 §JJJJJ.2 (binding): RET-0 clause (ii) is essentially-∞
(∞-tower of higher morphisms) with no 1-cat truncation. This module
ships no `ClauseII` namespace. The earlier `ClauseII.
has_initial_implies_initial_exists` (Session 10 ship) was a labeling
overclaim; the theorem has been relocated to `ClauseI` (which is what
it actually proves: initial-object-existence sub-case of (i)₁).
See module-doc §"Session 52 refactor rationale". -/

/-! ## Clause (iii)₁ shadow — non-localizability·₁ via Subsingleton hom-classes

GR-Image of RET-0 clause (iii) at 1-categorical truncation: at 1-cat
level, non-localizability of initial and terminal objects is captured
by the subsingleton-ness of their hom-classes. -/
namespace ClauseIII

/-- GR-Image of RET-0 (iii)₁ — initial side: the hom-class out of an
initial object is a subsingleton. **0 sorry.** -/
theorem initial_hom_subsingleton {C : Type*} [Category C]
    {bot : C} (hbot : IsInitial bot) (X : C) :
    Subsingleton (bot ⟶ X) :=
  ⟨fun f g => hbot.hom_ext f g⟩

/-- GR-Image of RET-0 (iii)₁ — terminal side: the hom-class into a
terminal object is a subsingleton. **0 sorry.** -/
theorem terminal_hom_subsingleton {C : Type*} [Category C]
    {top : C} (htop : IsTerminal top) (X : C) :
    Subsingleton (X ⟶ top) :=
  ⟨fun f g => htop.hom_ext f g⟩

end ClauseIII

/-! ## Clause (viii)₁ shadow — Nothing-arrow·₁ via unique 0 → 1 factorization

GR-Image of RET-0 clause (viii) at 1-categorical truncation:
in any category with both an initial object `⊥` and a terminal object
`⊤`, the morphism `⊥ ⟶ ⊤` exists and is unique.

This re-exports `RET.Foundations.InitialTerminal.nothingArrow` (WS12
territory) under the A-DIRLOCK.1 (D3) discipline. The WS12 module is
the canonical home; this is the GroundedRoutes shadow that names the
discipline explicitly. -/
namespace ClauseVIII

open RET.Foundations.InitialTerminal

/-- GR-Image of RET-0 (viii)₁: the Nothing-arrow at 1-categorical
level, exposed as a GroundedRoutes-disciplined re-export of the
WS12-shipped `nothingArrow`. **0 sorry.** -/
noncomputable def nothingArrow_shadow {C : Type*} [Category C]
    {bot top : C} (hbot : IsInitial bot) (htop : IsTerminal top) :
    bot ⟶ top :=
  nothingArrow hbot htop

/-- GR-Image of RET-0 (viii)₁ uniqueness: the Nothing-arrow at 1-cat
level is unique. Any morphism `bot ⟶ top` between initial and terminal
objects equals the shadow Nothing-arrow. **0 sorry.** -/
theorem nothingArrow_shadow_unique {C : Type*} [Category C]
    {bot top : C} (hbot : IsInitial bot) (htop : IsTerminal top)
    (f : bot ⟶ top) :
    f = nothingArrow_shadow hbot htop :=
  nothingArrow_unique hbot htop f

/-- Existence form (Nonempty) of the 1-cat shadow of RET-0 clause
(viii) parameterized over `HasInitial + HasTerminal` rather than
explicit witnesses. **0 sorry.** -/
theorem nothingArrow_shadow_exists
    (C : Type*) [Category C] [HasInitial C] [HasTerminal C] :
    Nonempty ((⊥_ C) ⟶ (⊤_ C)) :=
  ⟨nothingArrow_shadow initialIsInitial terminalIsTerminal⟩

end ClauseVIII

end RET.Foundations.GroundedRoutes.OneCat
