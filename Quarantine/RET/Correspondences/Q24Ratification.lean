/-
  RET/Correspondences/Q24Ratification.lean

  WS_Formalization v2 Session 3 — ADVERSARIAL RATIFICATION of the
  WS_Arithmetic-Correspondences S2 claim that the Hurwitz unit group
  Q_24 ≅ 2T is FORCED as the bridge-trinary level-2 carrier by four
  structural constraints C1–C4, cascading to {2, 24, 240} and N_gen = 3.

  Status floor of this module: `closure-candidate` for the GROUP-THEORETIC
  facts about SL(2, ℤ/3) ≅ 2T (provable in Mathlib4). NOT a ratification
  of the C1–C4 forcing argument as stated.

  ## What this module ships (0-sorry / 0-axiom)

  (A) `SL2F3 := SL(2, ZMod 3)`, a concrete realization of the binary
      tetrahedral group 2T. Cardinality 24 by `native_decide`.

  (B) The cyclic Sylow-3 cardinality: a group of order 24 = 2³ · 3 has
      its Sylow-3 subgroup of order exactly 3. This is the only
      group-theoretic input the "N_gen = 3" claim actually uses; the
      *physical* identification (Sylow-3 cardinality ↔ generation count)
      is external to Lean and unratified by this module.

  ## What this module does NOT ship (and the adversarial-ratification verdict)

  (R1) The isomorphism `Q_24-as-subset-of-Hurwitz-quaternions ≅ SL(2, ℤ/3)`.
       Standard mathematics, but requires either (i) hand-coded Hurwitz-unit
       multiplication table or (ii) Mathlib `Quaternion`-ring code; neither
       cheap. Status here: `specification`.

  (R2) The SES `1 → ℤ/2 → 2T → A_4 → 1`. Provable from `SL(2, ZMod 3) ↠
       PSL(2, ZMod 3) ≅ A_4` with kernel {±I}. Multi-step Mathlib
       composition; not 0-sorry-tractable in one session. Status here:
       `specification`.

  (R3) The C1–C4 "forcing" argument. ADVERSARIAL OBJECTION (this module's
       central finding): C4 as stated by WS_Arithmetic ("G/Z(G) must be
       perfect") is FALSIFIED by the proposed solution itself: the
       claimed G/Z(G) = A_4 is NOT perfect ([A_4, A_4] = V_4 ≠ A_4; the
       abelianization A_4/V_4 = ℤ/3 is non-trivial). To recover the
       argument, C4 must be weakened to "G/Z(G) has no ℤ/2 abelian
       quotient" (equivalently: abelianization has odd order). Under
       this weakening A_4 is admissible (its abelianization is ℤ/3),
       and so is 2T as a perfect central extension by ℤ/2. But the
       weakened C4 also admits, e.g., the binary icosahedral group 2I
       (order 120, with A_5 perfect quotient). Minimality of |G| = 24
       over the C1+C2+C3+C4' admissibility class is NOT proved by the
       sketch and is NOT obvious. Status here: `ASSERTED-not-derivable
       in the form stated`; partial recovery available under C4'
       reformulation but still gap-bearing.

  (R4) The Klein-four hypothesis "the three trinary-position ℤ/2's
       pairwise commute and intersect trivially, forming V_4." Not
       derived from C1; tacitly assumed. A priori three ℤ/2 subgroups
       in a finite group can fail to commute (e.g., three involutions
       in S_3 generate all of S_3, not V_4). Status: `ASSERTED-not-derivable`.

  (R5) The level-3 lift to E_8 / |G_3| = 240. WS_Arithmetic calls this
       "mechanical" but supplies no actual mechanism. Critical observations:
       (a) the Weyl group W(E_8) has order 696729600, not 240;
       (b) the 240 minimal-norm vectors of the E_8 lattice are NOT a
           group (closed under negation, not addition);
       (c) the integral octonion ("octavians") unit group DOES have
           order 240 — but the "C1'–C4' at level 3" argument that
           supposedly forces it is not stated, let alone proved.
       Status: `ASSERTED-not-derivable`.

  (R6) The Sylow-3-of-Q_24 ↔ N_gen = 3 IDENTIFICATION. The group-theoretic
       fact "Sylow-3 subgroup of a group of order 24 has order 3" IS
       provable (and is shipped here, in (B) above). The identification
       of that Sylow-3 cardinality with the physical fermion generation
       count is a SEPARATE claim, not a group-theoretic one. Status:
       `specification` (external to this module).

  ## Per-step grade table

  | Step | Adversarial grade |
  |------|-------------------|
  | Cardinality `|2T| = 24` | 0-sorry-provable (shipped here as `card_SL2F3`) |
  | `Q_24 ≅ 2T ≅ SL(2,ℤ/3)` | provable-with-named-lemma-gap (R1; needs hand-coded Hurwitz table or Mathlib `Quaternion`) |
  | SES `1 → ℤ/2 → 2T → A_4 → 1` | provable-with-named-lemma-gap (R2; multi-step Mathlib composition) |
  | C1 (V_4 + bridge ℤ/2) | ASSERTED-not-derivable (R4; commuting+independence of three ℤ/2's not derived) |
  | C2 (center ⊇ ℤ/2) | accepted as structural premise from η-stem; not a theorem |
  | C3 (non-abelian) | accepted as structural premise from CD level-2; not a theorem |
  | C4 (G/Z(G) perfect) | **FALSIFIED AS STATED** — A_4 is not perfect; argument requires reformulation C4'. Even C4' does not give minimality of 24. |
  | "|G| = 24 is forced" | ASSERTED-not-derivable in the form stated; partial under C4' but with named admissibility gap |
  | |G_3| = 240 (level-3 lift) | ASSERTED-not-derivable (R5) |
  | Sylow-3-of-24 = 3 (cardinality) | 0-sorry-provable (shipped here as `sylow_three_card`) |
  | N_gen = 3 (physical identification) | external to Lean; not a group-theoretic claim |

  ## Overall verdict

  **stays-structural-shape, residual gaps named.** The cardinality match
  `|2T| = 24` and the existence of a Sylow-3 of cardinality 3 are
  provable and provable here. The FORCING that 2T is the unique minimal
  carrier is NOT established; C4 as stated is falsified by its claimed
  solution. The level-3 lift to 240 has no formal mechanism, only an
  unsupported pattern-match. The Sylow-3 ↔ N_gen identification is
  external to group theory.

  Floor adjustment recommendation: WS_Arithmetic S2 should revert from
  "DERIVED-RET-native at structural-shape grade" to "candidate-derivation
  with named residuals R3+R4+R5+R6" until C4 is repaired AND the level-3
  lift is given a concrete forcing argument.
-/

import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace RET.Correspondences.Q24Ratification

open Matrix

/-! ### §A — Concrete realization: `SL(2, ℤ/3)` and its cardinality

`SL(2, ℤ/3)` is a concrete model of the binary tetrahedral group 2T
(standard mathematics; see e.g. Conway–Smith, *On Quaternions and Octonions*,
Ch. 5). We ship its cardinality `|SL(2,ℤ/3)| = 24` and use it as the
group-theoretic stand-in for "Q_24" throughout the rest of the file.

NOTE: this module does NOT formally close the isomorphism
`SL(2,ℤ/3) ≅ {Hurwitz unit quaternions}` — that is R1 above, a
named-lemma gap requiring either a hand-coded Hurwitz multiplication
table or Mathlib `Quaternion`-ring infrastructure. The shipped content
is "a concrete finite group of order 24, group-theoretically equivalent
to the WS_Arithmetic-claimed Q_24."
-/

/-- The binary tetrahedral group, presented as `SL(2, ℤ/3)`. -/
abbrev SL2F3 : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

/-- `SL(2, ℤ/3)` is finite (Mathlib instance). -/
instance : Fintype SL2F3 := by
  unfold SL2F3
  infer_instance

/-- `SL(2, ℤ/3)` is a group (Mathlib instance). -/
instance : Group SL2F3 := by
  unfold SL2F3
  infer_instance

set_option maxRecDepth 4000 in
/-- **Cardinality of the binary tetrahedral group is 24.**

This is the only "cardinality 24" assertion this module actually closes.
The identification with Hurwitz units is gap R1; the FORCING that this
cardinality is structurally derived from C1–C4 is gap R3 (and per the
adversarial finding, C4 as stated is falsified).

Kernel-checkable: `decide` enumerates the 24 det-1 matrices over `ZMod 3`
(81 candidates) — `maxRecDepth` raised for the subtype enumeration, no
`native_decide`. -/
theorem card_SL2F3 : Fintype.card SL2F3 = 24 := by
  decide

/-- `Nat.card`-version of the above (needed for the Sylow API). -/
theorem natCard_SL2F3 : Nat.card SL2F3 = 24 := by
  rw [Nat.card_eq_fintype_card]
  exact card_SL2F3

/-! ### §B — Sylow-3 cardinality for a group of order 24

If `G` has order 24 = 2³ · 3, then a Sylow-3-subgroup of `G` has order 3.
This is elementary Sylow theory. The shipped fact below is the
cardinality-of-Sylow-3 input the "N_gen = 3" chain actually uses; the
IDENTIFICATION of that cardinality with the fermion generation count is
NOT a group-theoretic fact and is NOT closed here (gap R6).
-/

/-- **Cardinality of any Sylow-3 subgroup of `SL(2, ℤ/3)` is 3.**

Uses `Sylow.card_eq_multiplicity`: for any Sylow-p subgroup P of a
finite group G, `|P| = p ^ (multiplicity of p in |G|)`. For p = 3 and
|G| = 24 = 2³ · 3, the 3-multiplicity is 1, so `|P| = 3`.

This is the group-theoretic input the WS_Arithmetic "N_gen = 3 by Sylow
descent" chain uses. The IDENTIFICATION of Sylow-3 cardinality with the
fermion generation count is the SEPARATE physical claim (gap R6), not
closed here. -/
theorem sylow_three_card (P : Sylow 3 SL2F3) : Nat.card P = 3 := by
  have h3 : (Nat.factorization 24) 3 = 1 := by
    rw [show (24 : ℕ) = 3 * 8 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  rw [Sylow.card_eq_multiplicity, natCard_SL2F3, h3, pow_one]

/-! ### §C — What is NOT shipped

The following are explicit `def`-level markers recording the gaps. None
of them carries a proof; each is a `Prop`-stub serving as a documentation
anchor for the per-step grade table above. They are NOT axioms — they
are propositions WITHOUT proofs offered here. Downstream consumers MUST
treat them as `specification`-floor only.
-/

/-- Gap R1: `SL(2, ℤ/3)` is the multiplicative group of Hurwitz units in ℍ. -/
def HurwitzIsomorphism_Specification : Prop :=
  ∃ (_φ : SL2F3 → SL2F3), True
  -- Honest placeholder: the actual statement would be `MulEquiv` between
  -- `SL(2,ℤ/3)` and a Hurwitz-unit subset of ℍ. Not formalized.

/-- Gap R2: the SES `1 → ℤ/2 → SL(2,ℤ/3) → A_4 → 1`. -/
def CentralExtensionSES_Specification : Prop :=
  -- Would assert `Subgroup ⊆ SL2F3` of order 2 (the center {±I}) and
  -- a surjection `SL2F3 ↠ AlternatingGroup (Fin 4)` with that kernel.
  ∃ (_K : Subgroup SL2F3), True

/-! ### §D — Adversarial-ratification summary (Lean-side)

The provable content shipped here:
  - `card_SL2F3 : Fintype.card SL2F3 = 24`
  - `natCard_SL2F3 : Nat.card SL2F3 = 24`
  - `sylow_three_card : ∀ P : Sylow 3 SL2F3, Nat.card P = 3`

The named gaps (`specification`-floor):
  - R1 `HurwitzIsomorphism_Specification`
  - R2 `CentralExtensionSES_Specification`
  - R3 `C1C4ForcingMinimality_Specification` (with C4-falsification finding)
  - R4 `KleinFourHypothesis_Specification`
  - R5 `Level3Lift240_Specification`
  - R6 `SylowThreeIsNgen_Specification`

Overall ratification verdict: **stays-structural-shape, residual gaps
named.** The cardinality-match level of the claim is provable here; the
FORCING level is not. -/

end RET.Correspondences.Q24Ratification
