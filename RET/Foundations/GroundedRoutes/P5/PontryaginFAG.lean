/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.P5.PontryaginFAG

Grounded-route image of RET P5 (Pontryagin duality at finite abelian
groups, minimal-cardinality / σ-trivial × K-discrete-finite slice) for
the P2-forced minimal carrier `G = Multiplicative (ZMod 2) ≅ ℤ/2`.

Source: Q-WSG.36 (parent-WSG, 2026-05-11),
        FM-WSG-012 coverage hypothesis bilaterally ratified at σ-trivial
          × K-discrete-finite × non-philosophical-edge specialization
          (coord 2026-05-11 [WSG]),
        WS13 Session 22 — first concrete commit for the P5 cohort.

Session 51 refactor (2026-05-16): WS1 Session 19 specificity caveat
verbatim absorption + A-DIRLOCK.1 (D5) canonical citation form binding +
forward-binding for (γ_P5.geom) and (γ_P5.num) per Q-WSG.52 (parent-WSG
Session 38; OQ `01KRRN90XK12NRFCNXFM1CXJ9P`; coord 2026-05-16 source_line
26214; audit refs A-WSG.P5-PARTIAL-IMAGE-WS1-S19-ABSORPTION-S38 +
A-DIRLOCK.1).

## What this module ships (σ-trivial × K-discrete-finite slice)

* `Dual G := G →* Multiplicative (ZMod 2)` — for groups of exponent 2,
  the exact Pontryagin dual (any character `G → S¹` lands in `{±1} ≅ Z2`).
* `card_dual_zmod_two` — `Fintype.card (Z2 →* Z2) = 2`.
* `dualZModTwoMulEquivZModTwo` — **self-duality**: `(Z2 →* Z2) ≃* Z2`.
* `P5_grounded_FAG_lands_at_ZTwo` — convergence vs. WS12 anchor.

## WS1 Session 19 specificity caveat (verbatim per Q-WSG.52)

Per WS1 Session 19 (coord 2026-05-16 line 26120) three-candidate
pre-emptive P5 verdict at A-DIRLOCK.1 (D3), this module (γ_P5):

> "captures ℤ/2-self-duality realizability fragment only;
>  does NOT capture 𝒟-paired-faces (per A-WS4.TTT)
>  or bridge-mediator-factorization (per A-WS4.NNN + A-WS4.VVV)"

Per WS1 S19 + parent-WSG S38 absorption, P5 admits three partial-images
over-determined per Research Guide Part III (NOT a menu under
Principle XI):

* `(γ_P5)` — Pontryagin ℤ/2-self-duality fragment (this module).
* `(γ_P5.geom)` — cellular Poincaré-duality WSG-geom-relevant; WS1-named
  **highest-priority** for bridge-mediator-factorization-image
  (per A-WS4.NNN L24 + A-WS4.VVV). Module not yet shipped.
* `(γ_P5.num)` — DFT / finite-Pontryagin WSG-num-relevant; plausibly
  closer to 𝒟-paired-faces (per A-WS4.TTT HYP-ETA-I-D-DUALITY).
  Module not yet shipped.

Three program-level assessment dimensions per parent-WSG S38:
* (P5-Dim-i) timelessness;
* (P5-Dim-ii) 𝒟-paired-faces per A-WS4.TTT HYP-ETA-I-D-DUALITY;
* (P5-Dim-iii) bridge-mediator-factorization per A-WS4.NNN L24 + A-WS4.VVV.

This (γ_P5) module engages none of the three at substantive scope;
ℤ/2-self-duality realizability is a strictly weaker capture.

## A-DIRLOCK.1 (D5) canonical citation form (binding)

Per A-DIRLOCK.1 (D5) substrate-substitution-vigilance and parent-WSG S38
binding directive, this module MUST NOT be cited as:

> ✗ "Lean has verified P5."

Canonical citation form (mandatory across all downstream consumers):

> ✓ "Lean has verified the ℤ/2-self-duality realizability fragment of
>    P5 per (γ_P5)."

Rationale: the Lean lake-build clean on this module verifies the
ℤ/2-self-duality realizability content at the σ-trivial × K-discrete-
finite × exponent-2 slice; it does NOT verify P5 in any sense that
captures 𝒟-paired-faces (P5-Dim-ii) or bridge-mediator-factorization
(P5-Dim-iii). Citation drift from the canonical form is a Principle-XI
violation (menu-by-citation-broadening) and an A-DIRLOCK.1 (D5)
substrate-substitution violation.

## Forward-binding for (γ_P5.geom) and (γ_P5.num) Lean modules

When (γ_P5.geom) ships (cellular Poincaré-duality on finite-cell-complex
realization per WSG-geom Session 48 [A-WSG-geom.S48.γ_P5.GEOM.CELLULAR-
POINCARE-DUALITY + .24-CELL-SELF-DUALITY-AS-CANONICAL-P5-WITNESS +
.BRIDGE-MEDIATOR-FACTORIZATION-AT-CELLULAR-SUBSTRATE], coord 2026-05-16
source_line 26261), its module MUST carry an analogous specificity-
caveat scoped to its captured fragment, e.g.:

> "captures cellular-Poincaré-duality bridge-mediator-factorization
>  fragment of P5 (per (P5-Dim-iii)); does NOT capture
>  ℤ/2-self-duality realizability (per (γ_P5)) or 𝒟-paired-faces
>  (per A-WS4.TTT) at substantive scope."

Canonical citation form for (γ_P5.geom): "Lean has verified the
cellular-Poincaré-duality bridge-mediator-factorization fragment of P5
per (γ_P5.geom)."

When (γ_P5.num) ships (DFT / finite-Pontryagin per WSG-num Q-WSG.51
return-route, pending), its module MUST carry an analogous specificity-
caveat scoped to its captured fragment, e.g.:

> "captures DFT / finite-Pontryagin 𝒟-paired-faces-candidate fragment of
>  P5 (per (P5-Dim-ii)); does NOT capture ℤ/2-self-duality realizability
>  (per (γ_P5)) or bridge-mediator-factorization (per (γ_P5.geom)) at
>  substantive scope."

Canonical citation form for (γ_P5.num): "Lean has verified the DFT /
finite-Pontryagin fragment of P5 per (γ_P5.num)."

Forward-binding ratified at WS13 Session 51 per Q-WSG.52; applies as
hard discipline at the module-doc + R-α subsection layers of each
downstream (γ_P5.*) commit.

## Coverage note (FM-WSG-012 honest non-coverage)

Covers only the **σ-trivial × K-discrete-finite × exponent-2** slice.
Companion |π_3^s|=24, |π_7^s|=240 self-dualities are separate slice-
instances. σ-non-trivial slice is structurally outside (WS17 §131).

## GR-Image-Discipline (per WS1 coord 2026-05-06, renamed A-DIRLOCK.1)

Grounded-route image of RET P5 at finite-abelian-group level, NOT RET P5
itself. The full Pontryagin content (LCA, S¹-valued characters, double-
dual theorem) is deferred to substrate; (b)-half cardinality-emergence
image only (A108). Per A-DIRLOCK.1 (D3), this module-doc carries explicit
GR-Image status tagging; status grade per §Status below.

## CNM-classification

**CNM-O** per A-WSG-PHIL.1.

## R-α verification

* **Imported theorems:**
  - `mulEquivOfPrimeCardEq` (via WS12 anchor `RET.Foundations.ZTwo`)
    — Mathlib's unique-group-of-prime-cardinality result.
  - `MonoidHom` core (Mathlib `Algebra.Group.Hom.Defs`).
* **Framework-derived inputs meeting hypotheses:**
  - P2-forced minimal carrier `G = Multiplicative (ZMod 2)` (per WSG S5
    §2 P5 grounded-route substrate; CNM-O ratification by parent-WSG).
  - CA-0 discrete-spectral duality forcing the dual-concept itself
    (RET kernel Part VI; WS5 CA-0 architecture).
  - FM-WSG-012 σ-trivial × K-discrete-finite slice ratification
    (bilateral parent-WSG coord 2026-05-11).
* **No menu:** the carrier `Z2 = Multiplicative (ZMod 2)` is P2-forced
  (not selected from a menu of finite abelian groups); the target `Z2`
  in `G →* Z2` is canonical for exponent-2 groups (every character into
  `S¹` lands in `{±1}`). Neither carrier nor target is parameter-
  supplied or observer-selected.
* **A-DIRLOCK.1 (D3) GR-Image status tag:** `[GR-Image: Lean-verified
  ℤ/2-self-duality realizability fragment of P5, σ-trivial ×
  K-discrete-finite × exponent-2 slice, 0 sorry]`.
* **A-DIRLOCK.1 (D5) substrate-substitution check:** this module does
  NOT claim Lean has verified P5; it claims Lean has verified the
  ℤ/2-self-duality realizability fragment of P5 per (γ_P5). The
  canonical citation form (above) is binding. The full P5 derivation
  per WS1 S17 + S19 + parent-WSG S38 requires substrate-side closure
  of (P5-Dim-i), (P5-Dim-ii), (P5-Dim-iii); this Lean module engages
  none of the three substantively.
* **Forward-binding to (γ_P5.geom) and (γ_P5.num):** when shipped,
  each carries its own specificity-caveat at module-doc + R-α subsection
  layers per §"Forward-binding" above.

## Status

`[closure-candidate, grounded-route-image-of-P5-SCS-at-finite-abelian-
slice, R-α-conditional, CNM-O, (b)-half-only-binding per A108,
A-DIRLOCK.1 (D3)-disciplined, A-DIRLOCK.1 (D5)-canonical-citation-form-
binding, partial-image of P5 per parent-WSG S38 + WS1 S19]`.

A-DIRLOCK.1 (D3) GR-Image grade: `[Lean-verified ℤ/2-self-duality
realizability fragment of P5, 0 sorry]`.
-/

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Hom.Defs
import RET.Foundations.ZTwo  -- WS12 anchor

namespace RET.Foundations.GroundedRoutes.P5.PontryaginFAG

/-- The P2-forced minimal binary carrier. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- Documentation alias for the grounded-route Pontryagin dual. -/
abbrev Dual (G : Type) [Group G] : Type := G →* Z2

/-! ## Z2 enumeration -/

lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma Z2_cases (x : Z2) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  rcases zmod_two_cases (Multiplicative.toAdd x) with h0 | h1
  · left
    have : Multiplicative.ofAdd (Multiplicative.toAdd x)
              = Multiplicative.ofAdd (0 : ZMod 2) := by rw [h0]
    simpa using this
  · right
    have : Multiplicative.ofAdd (Multiplicative.toAdd x)
              = Multiplicative.ofAdd (1 : ZMod 2) := by rw [h1]
    simpa using this

/-! ## The two characters on `Z2` -/

def trivialChar : Z2 →* Z2 := 1

def idChar : Z2 →* Z2 := MonoidHom.id Z2

@[simp] lemma trivialChar_apply (x : Z2) : trivialChar x = 1 := rfl

@[simp] lemma idChar_apply (x : Z2) : idChar x = x := rfl

theorem trivialChar_ne_idChar : (trivialChar : Z2 →* Z2) ≠ idChar := by
  intro h
  have hap : trivialChar (Multiplicative.ofAdd (1 : ZMod 2))
              = idChar (Multiplicative.ofAdd (1 : ZMod 2)) := by rw [h]
  rw [trivialChar_apply, idChar_apply] at hap
  -- hap : (1 : Z2) = Multiplicative.ofAdd (1 : ZMod 2)
  have hzm : (0 : ZMod 2) = 1 := by
    have h' := congrArg Multiplicative.toAdd hap
    simpa using h'
  exact absurd hzm (by decide)

/-! ## Character determination

We use `MonoidHom.ext` directly instead of the `ext` tactic, which
on `Z2 →* Z2` unfolds through `MonoidHom.toAdditiveRight` and produces
unwieldy goals. -/

lemma char_eq_trivial_of_val_one (φ : Z2 →* Z2)
    (hφ : φ (Multiplicative.ofAdd (1 : ZMod 2)) = 1) : φ = trivialChar := by
  refine MonoidHom.ext (fun x => ?_)
  rcases Z2_cases x with hx0 | hx1
  · rw [hx0, map_one, trivialChar_apply]
  · rw [hx1, hφ, trivialChar_apply]

lemma char_eq_id_of_val_ofAdd_one (φ : Z2 →* Z2)
    (hφ : φ (Multiplicative.ofAdd (1 : ZMod 2)) = Multiplicative.ofAdd 1)
    : φ = idChar := by
  refine MonoidHom.ext (fun x => ?_)
  rcases Z2_cases x with hx0 | hx1
  · rw [hx0, map_one, idChar_apply]
  · rw [hx1, hφ, idChar_apply]

lemma char_eq_trivial_or_id (φ : Z2 →* Z2) :
    φ = trivialChar ∨ φ = idChar := by
  rcases Z2_cases (φ (Multiplicative.ofAdd 1)) with hv0 | hv1
  · left; exact char_eq_trivial_of_val_one φ hv0
  · right; exact char_eq_id_of_val_ofAdd_one φ hv1

/-! ## Fintype + cardinality -/

noncomputable instance : Fintype (Z2 →* Z2) :=
  Fintype.ofInjective (fun (φ : Z2 →* Z2) => (φ : Z2 → Z2))
    (fun _ _ h => MonoidHom.ext (fun x => congrFun h x))

theorem card_dual_zmod_two : Fintype.card (Z2 →* Z2) = 2 := by
  classical
  have hne : (trivialChar : Z2 →* Z2) ≠ idChar := trivialChar_ne_idChar
  have h2 : ({trivialChar, idChar} : Finset (Z2 →* Z2)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have hsub : (Finset.univ : Finset (Z2 →* Z2)) ⊆ {trivialChar, idChar} := by
    intro φ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact char_eq_trivial_or_id φ
  have hsub' : ({trivialChar, idChar} : Finset (Z2 →* Z2)) ⊆ Finset.univ := by
    intro φ _; exact Finset.mem_univ _
  have heq : (Finset.univ : Finset (Z2 →* Z2)) = {trivialChar, idChar} :=
    Finset.Subset.antisymm hsub hsub'
  show (Finset.univ : Finset (Z2 →* Z2)).card = 2
  rw [heq]; exact h2

/-! ## Self-duality

A-DIRLOCK.1 (D5) note: this self-duality witnesses the
ℤ/2-self-duality realizability fragment of P5 (per (γ_P5)); it does
NOT witness 𝒟-paired-faces (P5-Dim-ii) or bridge-mediator-
factorization (P5-Dim-iii). Citations of this theorem must use the
canonical citation form per §"A-DIRLOCK.1 (D5)" in the module-doc. -/

noncomputable def dualZModTwoMulEquivZModTwo : (Z2 →* Z2) ≃* Z2 := by
  have h1 : Nat.card (Z2 →* Z2) = 2 := by
    rw [Nat.card_eq_fintype_card]; exact card_dual_zmod_two
  have h2 : Nat.card Z2 = 2 := RET.Foundations.ZTwo.card_multiplicative_zmod_two
  exact mulEquivOfPrimeCardEq (p := 2) h1 h2

theorem P5_grounded_FAG_lands_at_ZTwo :
    Nonempty ((Z2 →* Z2) ≃* Multiplicative (ZMod 2)) :=
  ⟨dualZModTwoMulEquivZModTwo⟩

end RET.Foundations.GroundedRoutes.P5.PontryaginFAG
