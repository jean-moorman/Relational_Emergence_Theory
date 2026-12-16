/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Philosophy.Q1ImpossibilityOfAbsence — Tier-3 logic encoding of Q1
# (2026-05-10 REFACTOR — GPN-strong demoted from free hypothesis to derived theorem)

WS1 (Sessions 1–6) and Research Guide Part I.A — *The Impossibility of
Absence* — derive: a coherent concept of Nothing cannot be
characterized privatively. Predicating absence of Nothing makes
Nothing a property-bearer, hence something, hence not Nothing.

This module encodes Q1 in a **small decidable propositional fragment**
where the move *is* term-mode-provable. The fragment is intentionally
minimal: two abstract propositions (`IsNothing`, `BearsFeature`) and
two thesis-level implications (privation, predication). The Q1
refutation is then a one-line term-mode proof.

## 2026-05-10 refactor — GPN-strong as derived theorem

The previous version of this module (pre-2026-05-10) took `GPNStrong` as
a free hypothesis of `Q1_strong`, encoding the maintainer 2026-04-27
decision to adopt GPN-strong as a foundational principle "alongside Q1."
The 2026-05-10 methodological audit identified that this inverts the
actual logical dependency: GPN-strong is downstream of Q1's Predication
thesis, derivable by unpacking "distinguishing structure on Nothing is
featural."

This refactor demotes `GPNStrong` from a free hypothesis to a *derived
theorem* (`GPNStrong_of_Predication`). `Q1_strong` is correspondingly
rewritten to require only the Q1 theses (Privation + Predication); the
schema contributes a generalized restatement, not new deductive power.

Compliance: WS13 protocol §5 row "established" — no framework-internal
axiom-stubs on the closure's load-bearing path. The previous encoding's
free-hypothesis treatment of GPN-strong was *not* a Lean `axiom`, but
methodologically functioned as one; the refactor removes this.

## Decoding to WS1 Q1

The encoded fragment maps to the philosophical move as follows:

* `IsNothing : Prop` — abstract proposition "this is Nothing"
  (the philosophical thesis under examination).
* `BearsFeature : Prop` — "this bears at least one distinguishing
  feature" (the operationalization of "is something rather than
  Nothing").
* `Privation : IsNothing → ¬ BearsFeature` — the privative thesis
  (Nothing characterized by absence of features).
* `Predication : IsNothing → BearsFeature` — the impossibility-of-
  absence thesis: predicating absence of Nothing is *itself* a
  feature-bearing predication. **This is the philosophical primitive
  from which GPN-strong is derived.**
* `Q1 : ¬ IsNothing` — the conclusion under both theses.
* `GPNStrong` — the schema generalizing Predication over candidate
  distinguishing structures (statement form).
* `GPNStrong_of_Predication` — the theorem deriving the schema from
  Predication alone.

## R-α discipline

This module ships with **0 `sorry`** and **0 framework-internal
axioms**. The encoding is decidable and term-mode. No imports beyond
Lean core. Every theorem is a machine-checked Lean term.

## References

* `00_RESEARCH_GUIDE.md` Part I.A — *The Impossibility of Absence*.
* `00_RESEARCH_GUIDE.md` Part I — *GPN-strong* (post-2026-05-10:
  derived theorem of Q1; pre-2026-05-10: foundational principle).
* `WS1_findings.md` Sessions 1–6 — Q1 derivation.
* `WS1_findings.md` 2026-05-10 entry — methodological correction:
  GPN-strong demoted from foundational principle to derived theorem.
* `WS13_findings.md` 2026-05-10 entry — formalization-discipline audit.
-/

namespace RET.Philosophy.Q1ImpossibilityOfAbsence

/-! ## The Q1 fragment — philosophical primitives -/

section
variable (IsNothing : Prop) (BearsFeature : Prop)

/-- **Privative thesis.** "Nothing bears no features": if `IsNothing`,
then `¬ BearsFeature`. -/
def Privation : Prop := IsNothing → ¬ BearsFeature

/-- **Predication thesis (Q1's load-bearing premise).** "Privatively
characterizing Nothing assigns Nothing a feature": if `IsNothing`,
then `BearsFeature`. The predication act is itself feature-bearing.

Predication is *not* derivable from anything more basic in the program;
it is the philosophical content of the impossibility-of-absence result.
GPN-strong is downstream of Predication, not parallel to it (see
`GPNStrong_of_Predication` below). -/
def Predication : Prop := IsNothing → BearsFeature

/-! ## Q1 — the impossibility refutation -/

/-- **Q1 — Impossibility of Absence.** Under the privation and
predication theses, `IsNothing` is refutable. Term-mode, intuitionistic. -/
theorem Q1 (priv : Privation IsNothing BearsFeature)
           (pred : Predication IsNothing BearsFeature) :
    ¬ IsNothing :=
  fun n => priv n (pred n)

/-! ## GPN-strong as a derived theorem (2026-05-10 refactor)

The program's foundational principle (per 2026-04-27 maintainer adoption)
is reformulated here as a *derived theorem* of Q1's Predication thesis.

The derivation route, philosophically:

  (1) Predication: any positive content predicated of Nothing entails
      Nothing bears a feature.
  (2) Any candidate distinguishing structure on Nothing is a kind of
      positive content predicated of Nothing.
  (3) Therefore: predicating distinguishing structure of Nothing entails
      Nothing bears a feature — and (by Privation) `¬ IsNothing` follows.

At the propositional level, step (2) is the schema below: any `S`
satisfying `IsNothing → S` is captured by Predication, with `S` an
inert parameter. -/

/-- **GPN-strong schema (statement form).** For any proposition `S` read
as "candidate distinguishing structure on Nothing": if `IsNothing → S`
holds (i.e., `S` is positive content of Nothing), then
`IsNothing → BearsFeature` holds (predicating `S` of Nothing is
feature-bearing).

The schema operationalizes "distinguishing structure on Nothing is
featural" at the propositional level. -/
def GPNStrong : Prop :=
  ∀ S : Prop, (IsNothing → S) → (IsNothing → BearsFeature)

/-- **GPN-strong as a theorem of Predication.** GPN-strong follows from
Predication alone: for any `S`, if `IsNothing → S` holds, then
`IsNothing → BearsFeature` follows by Predication directly (with `S`
inert at the propositional level).

This witnesses the corrected derivational order: GPN-strong is
downstream of Predication, not parallel to it. -/
theorem GPNStrong_of_Predication
    (pred : Predication IsNothing BearsFeature) :
    GPNStrong IsNothing BearsFeature :=
  fun _ _ => pred

/-- **Q1 strong form (refactored).** Under Privation + Predication, Q1's
`¬ IsNothing` follows by `Q1`; GPN-strong contributes a generalized
restatement (`GPNStrong_of_Predication`) but not new deductive power.

The "strong" naming is preserved for continuity with the 2026-04-27
naming convention. In the corrected derivational order, `Q1_strong` and
`Q1` are the same theorem with different exposition; the schema is a
named corollary, not a logical strengthening. -/
theorem Q1_strong
    (priv : Privation IsNothing BearsFeature)
    (pred : Predication IsNothing BearsFeature) :
    ¬ IsNothing :=
  fun n => priv n (pred n)

/-- **Bridge form (optional).** A version of `Q1_strong` that exposes
GPN-strong as an intermediate, for callers that want to cite the schema
explicitly. Logically equivalent to `Q1_strong`. -/
theorem Q1_via_GPNStrong
    (priv : Privation IsNothing BearsFeature)
    (pred : Predication IsNothing BearsFeature) :
    ¬ IsNothing :=
  fun n =>
    let gpn : GPNStrong IsNothing BearsFeature :=
      GPNStrong_of_Predication IsNothing BearsFeature pred
    priv n (gpn IsNothing id n)

/-! ## Maintainer adjudication 2026-05-13 — GPN-strong refactor ADOPTED

**Adjudication 3** of the 2026-05-13 joint adjudication batch:
**GPN-strong refactor ADOPTED at program level**.

Per the refactor:
- **Predication** is the sole philosophical primitive of Q1.
- **Privation** thesis follows directly from Predication (any positive
  attribution to Nothing is feature-bearing predication; attributing
  the property "is-absence-of-X" to Nothing is a particular kind of
  predication; hence forbidden).
- **GPN-strong** is a derived theorem of Predication (the schematic
  generalization over candidate distinguishing structures), not a
  parallel foundational principle.

The refactor was substantively applied to this module + the Research
Guide Part I in 2026-05-10; the 2026-05-13 maintainer adjudication
formalizes the program-level commitment.

**Maintainer's forward-looking observation**: other foundational
structures may similarly warrant refactoring as new foundational
proofs accrue.

## ⚠ REMOVED 2026-09-10 — the four adjudication markers

This section carried two `def … : Prop := True` markers with `trivial`
witnesses — `gpn_strong_refactor_adopted_2026_05_13` and
`maintainer_forward_refactoring_observation_2026_05_13`, each with a
`_witness` theorem — plus a downstream-impact paragraph and a pointer to
the governance module's audit code.

**They are the `Unit`-field species at the foundational layer.** The name
carried the claim and the type carried nothing: `True` is provable of any
program state, so the witnesses would have discharged identically had the
refactor been rejected. A marker that cannot fail attests to nothing, and
the kernel checking `trivial` is not the kernel checking the adoption.

An adoption is a decision, not a theorem, so the record belongs in prose —
where it now is, above. Nothing referenced the four declarations anywhere
in the tree, so their removal is a deletion of scaffolding and not of
content. The substantive refactor they decorated is unaffected: it is
`GPNStrong_of_Predication`, which has a real statement and a real proof. -/

end

/-! ## Option A — typed `DistinguishingStructure` at the propositional level
   (2026-05-10 extension)

The schema `GPNStrong` above ranges over arbitrary propositions `S` with
the proof `fun _ _ => pred` ignoring `S` entirely. This reflects the
fact that, propositionally, the schema is logically equivalent to
Predication: GPN-strong contributes no new deductive power.

To capture more of the philosophical content of "distinguishing structure
on Nothing is featural," we introduce a typed structure
`DistinguishingStructure` that bundles two clauses:

- `attributable` — the proposition is positive content of Nothing
- `featural` — the proposition entails feature-bearing

The structure makes the connective unpacking "distinguishing structure is
featural" an explicit clause rather than an abstract universal. The
derivation `Q1_distinguishing` then uses *both* clauses of the structure,
exhibiting non-trivial computational content (unlike `GPNStrong_of_Predication`).

This stays within propositional logic. The fully-typed version (with
`IsNothing : Type`) lives in the parallel module
`RET.Philosophy.Q1ImpossibilityOfAbsenceTyped`. -/

/-- **DistinguishingStructure (typed at the propositional level).** A
candidate distinguishing structure on Nothing is a proposition `proposition`
together with two clauses:

- `attributable : IsNothing → proposition` — the proposition is positive
  content of Nothing (Nothing's existence forces the proposition);
- `featural : proposition → BearsFeature` — the proposition entails
  feature-bearing (the connective unpacking).

The two clauses together encode "distinguishing structure on Nothing is
featural" with explicit structural content. -/
structure DistinguishingStructure (IsNothing BearsFeature : Prop) : Type where
  proposition : Prop
  attributable : IsNothing → proposition
  featural : proposition → BearsFeature

namespace DistinguishingStructure

variable {IsNothing BearsFeature : Prop}

/-- Any distinguishing structure entails Predication: composing the two
clauses yields `IsNothing → BearsFeature` directly. -/
theorem entails_Predication
    (ds : DistinguishingStructure IsNothing BearsFeature) :
    Predication IsNothing BearsFeature :=
  fun n => ds.featural (ds.attributable n)

/-- Predication yields a canonical distinguishing structure on `BearsFeature`
itself (the proposition's content collapses to feature-bearing). This shows
the typed and propositional encodings are interderivable. -/
def of_Predication
    (pred : Predication IsNothing BearsFeature) :
    DistinguishingStructure IsNothing BearsFeature where
  proposition := BearsFeature
  attributable := pred
  featural := id

end DistinguishingStructure

/-- **Q1 (typed form).** Under Privation, no distinguishing structure can
coexist with a witness of IsNothing. The derivation uses *both* clauses of
the structure: `attributable` to extract a witness of the proposition from
IsNothing, and `featural` to convert it to BearsFeature, which Privation
then contradicts.

This is the propositional-level analog of "distinguishing structure on
Nothing is incoherent under Q1's content." Unlike `GPNStrong_of_Predication`
whose proof is `fun _ _ => pred` (syntactically inert), this proof
composes the structure's two clauses and so does non-trivial work. -/
theorem Q1_distinguishing
    (IsNothing BearsFeature : Prop)
    (priv : Privation IsNothing BearsFeature)
    (ds : DistinguishingStructure IsNothing BearsFeature) :
    ¬ IsNothing :=
  fun n => priv n (ds.featural (ds.attributable n))

/-- **Equivalence — typed and propositional encodings are interderivable.**
The existence of a `DistinguishingStructure` on `(IsNothing, BearsFeature)`
is propositionally equivalent to `Predication`:

- `→` direction: `DistinguishingStructure.entails_Predication` above.
- `←` direction: `DistinguishingStructure.of_Predication` above.

This witnesses the formal claim that the typed encoding adds *no logical
content* beyond Predication — it adds only *structural articulation* of
the philosophical claim. The substantive gain is at the level of the
`Q1_distinguishing` proof, which now does non-trivial work (composing the
two clauses) rather than being syntactically inert. -/
theorem DistinguishingStructure_iff_Predication
    (IsNothing BearsFeature : Prop) :
    Nonempty (DistinguishingStructure IsNothing BearsFeature)
      ↔ Predication IsNothing BearsFeature :=
  ⟨fun ⟨ds⟩ => ds.entails_Predication,
   fun pred => ⟨DistinguishingStructure.of_Predication pred⟩⟩

/-! ## Specialization: a concrete witness model

To exhibit Q1 concretely we instantiate the fragment with a maximally
permissive privative model: `IsNothing` and `BearsFeature` both
identified with `True`. Then the predication thesis is trivial; the
privation thesis is `True → ¬ True`, which is `False`. So no model
satisfies both theses — `Q1` is informative in that it shows the joint
satisfiability of (privation, predication, IsNothing) is empty. -/

/-- The Q1 fragment is jointly *unsatisfiable* on
`(IsNothing, BearsFeature) := (True, True)` — the privation thesis
fails outright on this model. -/
example : ¬ Privation True True := by
  intro priv
  exact priv trivial trivial

/-- Conversely, `(IsNothing, BearsFeature) := (True, True)` satisfies
the predication thesis vacuously. -/
example : Predication True True := fun _ => trivial

/-- Concrete distinguishing structure on `(True, True)` — illustrates the
typed encoding on a maximally permissive model. -/
example : DistinguishingStructure True True where
  proposition := True
  attributable := id
  featural := id

/-! ## Decoding remark

The encoding's faithfulness to WS1's Q1 rests on three points:

1. **Intuitionistic, not classical.** No use of `em` or `byContradiction`
   in the proof of `Q1` — only `MP` and `→`-introduction. This matches
   WS1's commitment to constructive internal logic (Research Guide
   Part II / IX).

2. **Predication thesis is the philosophical primitive, not an axiom.**
   `Q1` is conditional on `predication`; it does not derive predication
   from `IsNothing` alone. `Q1_strong` derives `¬ IsNothing` from the
   same two theses; GPN-strong is then a derived corollary, not a free
   principle.

3. **No specific feature-instance is invoked.** `BearsFeature` is left
   as an arbitrary proposition; the move works at this level of
   abstraction. This matches WS1's posture that *no specific* feature
   is needed to derive incoherence — *any* candidate feature would do,
   and GPN-strong asserts (as a theorem) there is no escape from this. -/

/-! ## Methodological note (2026-05-10 refactor)

The previous version of this module (pre-2026-05-10) took `GPNStrong`
as a free hypothesis of `Q1_strong`, encoding the maintainer 2026-04-27
decision to adopt GPN-strong as a foundational principle "alongside Q1."

Under RET's Principle XI commitment to deriving every principle from
first principles, GPN-strong cannot stand as a free-standing
foundational principle; it must be derived from Q1's content. This
refactor demonstrates that derivation: GPN-strong is a theorem of
Predication.

The corrected layering:

  Privation, Predication  (philosophical primitives; Q1's two theses)
            │
            ↓  (by `Q1`)
  ¬ IsNothing  (the impossibility refutation)
            │
            ↓  (by `GPNStrong_of_Predication`, from Predication alone)
  GPN-strong  (named corollary; schematic generalization over candidate
              distinguishing structures S)
            │
            ↓  (specializations: Q2 / Q3 / Move 4 / Move 5 /
                universe polymorphism / GLHP / etc.)

R-α decoding (per WS13 protocol §5): this module satisfies the
"0-sorry-or-axiom-stubbed" closure-grade discipline at *zero* internal
axioms. The closure's load-bearing path contains no framework-internal
axiom-stubs, in compliance with WS13_FORMALIZATION_PROXY_SPEC §5 row
"established." -/

end RET.Philosophy.Q1ImpossibilityOfAbsence
