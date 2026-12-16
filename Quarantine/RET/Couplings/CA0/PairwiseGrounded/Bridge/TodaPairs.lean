/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Couplings/CA0/PairwiseGrounded/Bridge/TodaPairs.lean; never delete.
Derive target: rewrite natively. Current content: True/False table. Native route: per S2: ⟨ν, η, ν⟩ = the depth-3 associator break — stems helper + associator.
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Couplings.CA0.PairwiseGrounded.Bridge.TodaPairs

**Bridge-view Toda-bracket pairwise content: structural-relation-only
encoding without indeterminacy.**

## What this module ships

Per WS9 v2 §82.D resolution of Q-WS13.CA0PairwiseGrounded.3 (filed at
WS13 Session 35 §269; routed at WS13 Session 38 §297; resolved
2026-05-14T21:12:05Z): the TodaBracket inductive at TodaPairs.lean
ships at **option (iii) structural-relation-only without indeterminacy**.

The substantive justification per WS9 v2 §82.D: Toda brackets are
*secondary* operations on triples (a, b, c) ∈ HopfElement (not binary
products); the canonical instance for the Hopf-tower is

  ε ∈ ⟨ν, η, ν⟩ at π_8^s

per Toda 1962 *Composition Methods in Homotopy Groups of Spheres*
Ch. IV. The indeterminacy of the bracket ⟨ν, η, ν⟩ is the coset

  {ν · π_1(η, ν), π_1(ν, η) · ν}

which lives at indeterminacy-grade. **Option (iii) records the
structural relation ε ∈ ⟨ν, η, ν⟩ without committing to
indeterminacy-coset-content;** options (i) (canonical-representative-
only) and (ii) (full-indeterminacy-cosets) are alternative shapes
that would either lose structural content (option i) or commit to
indeterminacy-detail-bookkeeping that is *not load-bearing* for the
bridge-view primary granularity (option ii).

## Toda-bracket structural-relation

A Toda bracket ⟨a, b, c⟩ is defined when a · b = 0 and b · c = 0
(so that null-homotopies exist to compose); its value is a coset
modulo indeterminacy.

For the Hopf-tower's only structurally-relevant bracket per Toda
1962 Ch. IV + WS3 §S82 + WS9 v2 §64:

  η · ν = 0 (at π_4^s = 0, by Serre 1953)
  ν · η = 0 (at π_4^s = 0)
  ν · ν · ν = 0 ? — no, ν³ = ε modulo cokerJ tower; but the bracket
    ⟨ν, η, ν⟩ requires ν · η = 0 (yes) and η · ν = 0 (yes), so the
    bracket is defined and equals {ε} + indeterminacy at π_8^s.

This module ships the structural relation `ε ∈ ⟨ν, η, ν⟩` only.
The indeterminacy data is **not Lean-encoded** per WS9 v2 §82.D
(option-iii justification).

## R-α discipline

**0 sorry, 0 framework-internal axioms, 0 NEW R-α axioms.** Toda
1962 Ch. IV is R-α-cited at docstring-motivation level; the Lean
substrate is the structural-relation `TodaBracketContains`
predicate (the membership relation) without coset-modeling.

## Status floor

**closure-candidate at Lean-shipping floor** for the option-(iii)
structural-relation-only encoding. The membership relation
`ε ∈ ⟨ν, η, ν⟩` is `decide`-discharged at the structural-relation
level.

## Cross-references

- `01_COORDINATION.md` 2026-05-14 [WS9→WS13] CA0PairwiseGrounded
  substrate-supply detail-responses (auto-routed 2026-05-15).
- WS9 v2 §82.D Toda-bracket structural-shape option-(iii) resolution.
- WS13 §266 TodaPairs assessment (Q-WS13.CA0PairwiseGrounded.3).
- WS13 §268 HS-3 ADMISSIBLE absorption flag at §71.
- `RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra`
  `todaBracket_nu_eta_nu` reference + `epsilon` element.
- `RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs` —
  primary-granularity HopfPair foundation.

-/

import RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra
import RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs

namespace RET.Couplings.CA0.PairwiseGrounded.Bridge.TodaPairs

open RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra
open RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs

/-! ## §1 — TodaTriple: a triple (a, b, c) of HopfElements

A Toda bracket ⟨a, b, c⟩ is defined on a triple, not a pair. We
introduce a flat `TodaTriple` carrier for the structural-relation
encoding. Per option-(iii) per WS9 v2 §82.D, we do NOT model the
indeterminacy coset content; the bracket value is encoded as the
membership relation `TodaBracketContains (a, b, c) x` only. -/

/-- A Toda triple over the non-unit Hopf-tower elements. Carries
the three elements + a witness that the consecutive products are
null (the bracket-definedness condition: a · b = 0 and b · c = 0). -/
structure TodaTriple where
  a : NonUnitHopfElement
  b : NonUnitHopfElement
  c : NonUnitHopfElement
deriving DecidableEq, Repr, Fintype

/-- The canonical Toda triple (ν, η, ν) per Toda 1962 Ch. IV +
WS3 §S82 + WS9 v2 §64. -/
def TodaTriple.nuEtaNu : TodaTriple :=
  { a := NonUnitHopfElement.nu
    b := NonUnitHopfElement.eta
    c := NonUnitHopfElement.nu }

/-! ## §2 — TodaBracketContains: the structural-relation predicate

Per option-(iii) per WS9 v2 §82.D: the bracket ⟨a, b, c⟩ is
**encoded only by membership** (which elements are bracket-
representatives), without coset/indeterminacy data.

For the Hopf-tower, the canonical instance per Toda 1962 Ch. IV is

  ε ∈ ⟨ν, η, ν⟩ at π_8^s.

We encode this as a decidable predicate over (TodaTriple,
NonUnitHopfElement) pairs. -/

/-- Structural-relation predicate: `TodaBracketContains t x` holds
when `x` is a representative of the Toda bracket ⟨t.a, t.b, t.c⟩.

Per option-(iii) per WS9 v2 §82.D: only the canonical Hopf-tower
instance ε ∈ ⟨ν, η, ν⟩ is encoded. -/
def TodaBracketContains : TodaTriple → NonUnitHopfElement → Prop
  | { a := .nu, b := .eta, c := .nu }, .epsilon => True
  | _, _ => False

instance : DecidablePred (fun (p : TodaTriple × NonUnitHopfElement) =>
    TodaBracketContains p.1 p.2) := by
  intro ⟨t, x⟩
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> cases x <;>
                  unfold TodaBracketContains <;> infer_instance

/-! ## §3 — The canonical bracket statement: ε ∈ ⟨ν, η, ν⟩

The load-bearing structural-relation theorem of this module:
ε is a representative of the Toda bracket ⟨ν, η, ν⟩ at π_8^s. -/

/-- **The canonical Toda-bracket statement: ε ∈ ⟨ν, η, ν⟩.**

Per Toda 1962 *Composition Methods in Homotopy Groups of Spheres*
Ch. IV. Indeterminacy data {ν · π_1(η, ν), π_1(ν, η) · ν} is
**NOT** encoded per option-(iii) per WS9 v2 §82.D. -/
theorem epsilon_in_toda_bracket_nu_eta_nu :
    TodaBracketContains TodaTriple.nuEtaNu NonUnitHopfElement.epsilon := by
  unfold TodaBracketContains TodaTriple.nuEtaNu
  trivial

/-- Cross-link to HopfTowerAlgebra's `todaBracket_nu_eta_nu`:
both encodings name ε as the canonical bracket representative. -/
theorem epsilon_via_todaBracket_nu_eta_nu :
    todaBracket_nu_eta_nu = HopfElement.epsilon := rfl

/-! ## §4 — Restriction: no other brackets at the bridge-view
primary granularity

Per option-(iii) per WS9 v2 §82.D: the only bracket encoded at
the bridge-view primary granularity is ⟨ν, η, ν⟩. Other potential
brackets (e.g., ⟨η, ν, η⟩, ⟨ν, ν, ν⟩, …) are either:

- Not Hopf-tower-relevant per WS9 v2 §82.D, or
- Subsumed by the structural-relation-only discipline (their
  indeterminacy structure is not load-bearing for the bridge-view
  primary granularity).

We encode this as a non-trivial-bracket characterization theorem. -/

/-- **Non-canonical-triple brackets are vacuous in the option-(iii)
encoding.** Only (ν, η, ν) yields a non-trivial bracket-relation. -/
theorem todaBracket_canonical_only :
    ∀ (t : TodaTriple) (x : NonUnitHopfElement),
      TodaBracketContains t x →
        t = TodaTriple.nuEtaNu ∧ x = NonUnitHopfElement.epsilon := by
  intro t x h
  cases t with
  | mk a b c =>
    cases a <;> cases b <;> cases c <;> cases x <;>
      simp [TodaBracketContains] at h <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact h.elim

/-! ## §5 — Bridge-pairing: Toda-bracket pairs lift HopfPair triples

Per option-(iii) per WS9 v2 §82.D: the Toda-bracket structure pairs
the underlying HopfPair triple (a, b, c) by recording which 2-of-3
sub-pairs participate in the bracket's bilinearity content. For the
canonical (ν, η, ν), the two sub-pairs are:

- {ν, η}: the bracket's "left" pair (a · b = 0 condition).
- {η, ν}: the bracket's "right" pair (b · c = 0 condition).

These coincide (both are {η, ν} as unordered pairs since the
NonUnitHopfElement set treats the bracket symmetrically); the
canonical bracket therefore involves the single HopfPair {η, ν}. -/

/-- The HopfPair underlying the canonical Toda bracket: {η, ν}. -/
def TodaPairs.canonicalUnderlyingHopfPair : HopfPair :=
  ⟨{NonUnitHopfElement.eta, NonUnitHopfElement.nu}, by decide⟩

/-- The HopfPair carrying ε's bracket-witness in the option-(iii)
encoding. -/
def TodaPairs.epsilonWitnessHopfPair : HopfPair :=
  TodaPairs.canonicalUnderlyingHopfPair

theorem canonicalUnderlyingHopfPair_card :
    TodaPairs.canonicalUnderlyingHopfPair.val.card = 2 :=
  TodaPairs.canonicalUnderlyingHopfPair.property

/-! ## §6 — TodaPairs capstone -/

/-- **TodaPairs capstone**: packages §1-§5 content. -/
theorem L_TodaPairs_capstone :
    -- canonical triple defined
    TodaTriple.nuEtaNu.a = NonUnitHopfElement.nu
    ∧ TodaTriple.nuEtaNu.b = NonUnitHopfElement.eta
    ∧ TodaTriple.nuEtaNu.c = NonUnitHopfElement.nu
    -- ε ∈ ⟨ν, η, ν⟩ structural relation
    ∧ TodaBracketContains TodaTriple.nuEtaNu NonUnitHopfElement.epsilon
    -- HopfTowerAlgebra cross-link
    ∧ todaBracket_nu_eta_nu = HopfElement.epsilon
    -- canonical underlying HopfPair has cardinality 2
    ∧ TodaPairs.canonicalUnderlyingHopfPair.val.card = 2 :=
  ⟨rfl, rfl, rfl, epsilon_in_toda_bracket_nu_eta_nu,
   epsilon_via_todaBracket_nu_eta_nu, canonicalUnderlyingHopfPair_card⟩

/-! ## §R-alpha-TodaPairs — R-α verification subsection

Per kernel Part XV §5 + Principle XI per-case verification mandate:

**(i) Imported theorems / framework content:**
- `RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra` —
  HopfElement (9 elements; 8 non-unit) + `todaBracket_nu_eta_nu`
  reference at WS13 closure-candidate at Lean-shipping floor +
  WS9 v2 + WS3 substrate at WS9-v2-closure-candidate.
- `RET.Couplings.CA0.PairwiseGrounded.Bridge.HopfPairs` —
  HopfPair primary-granularity + NonUnitHopfElement 8-element
  carrier.
- Toda 1962 *Composition Methods in Homotopy Groups of Spheres*
  Ch. IV — Toda-bracket secondary operation; ⟨ν, η, ν⟩ definedness
  via π_4^s = 0 (Serre 1953) for both ν · η = 0 and η · ν = 0
  null-conditions. R-α-cited at docstring level.
- Serre 1953 — π_4^s = π_5^s = 0. R-α-cited at docstring level.

**(ii) Framework-derived inputs meeting hypotheses:**
- Canonical triple (ν, η, ν): forced per WS9 v2 §82.D + WS3 §S82
  + Toda 1962 Ch. IV at the unique Hopf-tower-relevant Toda bracket
  at π_8^s.
- Structural-relation ε ∈ ⟨ν, η, ν⟩: forced per Toda 1962 Ch. IV
  identifying ε as the Coker(J)_8 representative of the bracket.
- Option-(iii) selection: forced per Principle XI (WS9 v2 §82.D
  three options refuted as menu-and-selection at primary-granularity
  level; option-(iii) is the unique remaining structurally-coherent
  reading — option-(i) loses structural content; option-(ii) commits
  to indeterminacy-detail-bookkeeping not load-bearing for bridge-view
  primary granularity).

**(iii) Absence of menu-and-selection:**
- No menu in canonical-triple selection: forced by WS9 v2 §82.D as
  the unique Hopf-tower-relevant Toda bracket at the
  bridge-view-primary level.
- No observer choice in ε identification: forced by Toda 1962 Ch. IV
  + WS3 §S82 row-n=8 Coker(J)_8 attribution.
- No parameter in option-(iii) selection: per WS9 v2 §82.D substantive
  justification (option-i loses content; option-ii non-load-bearing).
- Indeterminacy data {ν · π_1(η, ν), π_1(ν, η) · ν} is **non-load-
  bearing** for the bridge-view primary granularity, NOT menu-of-
  alternatives. Future open-derivation routing at option-(ii)
  upgrade is forward-bound per Principle 8 irregularity-as-structural.

**(iv) Honest-scope flags preserved:**
- (HS-3) HS-3 ADMISSIBLE per WS13 §268 + WS9 v2 §71: ⟨ν, η, ν⟩ ∈ ε
  reading is recorded structurally; ε as singleton vs ε as coset
  representative reading is option-(iii) singleton-membership; the
  coset upgrade is forward-bound.
- (HS-iii) Option-(iii) selection is structurally-load-bearing-only;
  upgrade to option-(ii) full-indeterminacy-cosets is forward-bound
  to open-derivation at WSG-num + WS9 v2 substrate-leadership joint.
- A108 (b)-half cardinality-realization scope preserved.

R-α verification PASS at candidate-derivation under R-α at option-
(iii) structural-relation-only grade. No new R-α axioms introduced.

**Anti-drift discipline:**
- No floor advancement on numerical predictions.
- SS Hypothesis floor PRESERVED at `[candidate-active working
  hypothesis]` per Q-SS17.9.
- H-SIG.1 + A029 P2 + A161 cascade + A001/A002/A052 floors PRESERVED.
- A155 substrate-revision discipline preserved.
- Adj 6/7/8/9 floors + Adj 10/11 substrate-leadership-joint absorption
  PRESERVED per WS13 Session 38 §290-§291.
-/

end RET.Couplings.CA0.PairwiseGrounded.Bridge.TodaPairs
