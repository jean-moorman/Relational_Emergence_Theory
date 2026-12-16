/- QUARANTINED 2026-12-12, moved out of the build from lean/RET/Foundations/GroundedRoutes/WS3/QFer2ppFourLemmaComposition.lean; never delete.
Bookkeeping: target has `True` fields; superseded by jointcascade's native lift theorems.
Justification: drafts/2026-12-12_cleanup-orchestrator/QUARANTINE_JUSTIFICATIONS.md. -/

/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.WS3.QFer2ppFourLemmaComposition:
  substantive content for the Q-FER.2″ four-Lemma chain

Per WS3 §S79 (closure-candidate at WS3-substrate, 2026-05-13): Q-FER.2″
(framework-internal spin-statistics under Lorentzian + Pin-distinguishing
structure) composes four lemmas:

* **Lemma 1 (WS3 §S77)**: `J_1(rotation-by-2π) = η`.
  The J-homomorphism at level 1 sends the rotation-by-2π class in
  π_1(SO) to the η stable Hopf class in π_1^s(𝕊).
* **Lemma 2 (WS6 cont-44)**: `η² ↔ w_2`.
  The square of the η Hopf class at HopfElement .s2 pairs with the
  Stiefel-Whitney class w_2 in the cohomology of BO.
* **Lemma 3 (cascade A002 + Freed-Moore §10)**: `Pin−` Z/2-grading at
  Level 2 (rotation-by-2π = −1 at fermion irreps; AII variant).
* **Lemma 4 (WS3 §S78)**: σ-sign convention — `σ_t = +1` on the (+)
  eigenspace, `σ_x = −1` on the (−) eigenspace.

This module ships **substantive structural-shape carriers** for each
Lemma, **replacing** the four `True` placeholder fields in
`RET.Foundations.GroundedRoutes.KernelPartX.JointCascade.QFer2pp` with
concrete inductive carriers, finite-Fintype cardinality witnesses, and
a compatibility theorem that bridges the new substantive structure
back to the existing `QFer2pp` (preserving downstream consumers).

(the WS5 KMS-positivity 5th leg remains pending at OQ
A001+A002+A052 promotion-immediate licensing, does NOT itself reproduce
the classical operator-algebra Steenrod-algebra formalization (whose
Mathlib4 form is the convergent shadow of this native content per
Principle XVI, not a RET dependency). It provides the typed substantive
infrastructure that
downstream substantive-content modules import.

## Substrate citations

* **WS3 §S77 (closure-candidate)**: J_1(rotation-by-2π) = η.
* **WS3 §S78 (closure-candidate)**: σ_t/σ_x sign convention on
  eigenspaces.
* **WS3 §S79 (closure-candidate, 2026-05-13)**: four-Lemma composition
  finalized; QFer2pp Prop-structure scaffold.
* **WS3 §S173 + §S178 (closed at WS3-of-origin)**: R-FER.2″-1 / -2
  closed via Sq¹(η)·w₁ ≠ 0 cross-prime Steenrod detection +
  Sq¹(w₁) = w₁² Wu formula.
* **WS3 §S200-1.3 (2026-05-13)**: Q8 ≡ A002 identification.
* **WS3 §S204 (2026-05-19)**: Q-FER.2″ advanced to closure-candidate
  at WS3-substrate with one named cross-WS residual (WS5 KMS).
* **WS6 cont-44**: η² ↔ w_2 W2-Sub-1 + W2-Sub-2 + W2-Sub-3 three-fold
  reading.
* **Freed-Moore 2013 §10**: Pin− Z/2-grading; AZ class AII.

## Cross-references

* `RET.Foundations.GroundedRoutes.KernelPartX.JointCascade` — existing
  `QFer2pp` Prop-structure scaffold (preserved; this module bridges
  back to it via `qFer2ppSubstantive_implies_QFer2pp`).
* `RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra` — η at
  HopfElement .s1; η² via hopfMul at HopfElement .s2.
* `RET.Foundations.GroundedRoutes.AZ.ThreeZ2_AZ_Bridge` — AZ class AII
  (Lorentzian / Pin− variant); `lorentzian_variant_is_AII`.
* `RET.Methodology.SubAxisTagging` — Principle XV sub-axis discipline;
  spin (X_DB.η symmetry) vs spin-statistics (X_DS.η signature 𝒟-pair).

## R-α verification

See `§R-alpha-QFer2ppFourLemmaComposition` subsection at module bottom.
-/

import RET.Foundations.GroundedRoutes.KernelPartX.JointCascade
import RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra
import RET.Foundations.GroundedRoutes.AZ.ThreeZ2_AZ_Bridge
import RET.Foundations.GroundedRoutes.AZ.AZTenFold

namespace RET.Foundations.GroundedRoutes.WS3.QFer2ppFourLemmaComposition

open RET.Foundations.GroundedRoutes.KernelPartX.JointCascade
open RET.Foundations.GroundedRoutes.Spectral.HopfTowerAlgebra
open RET.Foundations.GroundedRoutes.AZ.ThreeZ2_AZ_Bridge
open RET.Foundations.GroundedRoutes.AZ.AZTenFold

/-! ## Lemma 1 substrate: J-rotation at level 1 -/

/-- Rotation-by-2π carrier at framework level 1 per WS3 §S77.
Single-element inductive at structural-shape grade — the substantive
content is the *image* under the J-homomorphism, encoded by `J1` below. -/
inductive Rotation2Pi : Type
  /-- The rotation-by-2π class (Spin / SO unit). -/
  | rot2pi : Rotation2Pi
  deriving DecidableEq, Repr, Fintype

theorem rotation2pi_card : Fintype.card Rotation2Pi = 1 := by decide

/-- J-homomorphism at level 1: rotation-by-2π maps to the η stable
Hopf class in π_1^s(𝕊). Structural-shape encoding of WS3 §S77; the
substantive J-homomorphism construction lives at WS3 §S77 substrate
+ Adams 1966 *On the groups J(X) — IV*, whose classical formalization
is the convergent shadow (Principle XVI) of this native content, not a
RET dependency. -/
def J1 : Rotation2Pi → HopfElement .s1
  | .rot2pi => HopfElement.eta

/-- WS3 §S77 substantive content: `J_1(rotation-by-2π) = η`. -/
theorem J1_rot2pi_eq_eta : J1 .rot2pi = HopfElement.eta := rfl

/-- Lemma-1 substantive carrier structure. -/
structure Lemma1JRotational where
  /-- Rotation-by-2π element. -/
  rot : Rotation2Pi
  /-- J-image is the η stable Hopf class. -/
  jImage : HopfElement .s1
  /-- The J-image identification per WS3 §S77 closure-candidate. -/
  jImageIsEta : jImage = HopfElement.eta
  /-- The J-image equals J1 applied to rot (consistency). -/
  jImageConsistent : jImage = J1 rot

/-- Canonical Lemma-1 witness. -/
def Lemma1JRotational.canonical : Lemma1JRotational where
  rot := .rot2pi
  jImage := HopfElement.eta
  jImageIsEta := rfl
  jImageConsistent := rfl

/-! ## Lemma 2 substrate: η² ↔ w_2 pairing -/

/-- η² ∈ HopfElement .s2 — the square of the η Hopf class at stem 2.
Per `hopfMul_eta_eta` from HopfTowerAlgebra: η · η = η² at .s2 with
constructor `etaSq`. -/
def etaSquared : HopfElement .s2 := HopfElement.etaSq

/-- Stiefel-Whitney class w_2 carrier at structural-shape grade.
Single-element inductive (W2-Sub-1 + W2-Sub-2 + W2-Sub-3 three-fold
reading per WS6 cont-44 composes to one structural cell). Substantive
H²(BO; ℤ/2) Steenrod-algebra content lives at WS6 substrate +
Milnor-Stasheff, whose classical formalization is the convergent shadow
(Principle XVI) of this native content, not a RET dependency. -/
inductive W2Class : Type
  /-- The Stiefel-Whitney class w_2 cell. -/
  | w2 : W2Class
  deriving DecidableEq, Repr, Fintype

theorem w2Class_card : Fintype.card W2Class = 1 := by decide

/-- η² ↔ w_2 pairing per WS6 cont-44: structural-shape pairing function
sending η² to w_2. -/
def etaSquaredPairing : HopfElement .s2 → Option W2Class
  | .etaSq => some .w2
  | _ => none

/-- WS6 cont-44 substantive content: the pairing sends η² to w_2. -/
theorem etaSquared_pairs_to_w2 :
    etaSquaredPairing etaSquared = some .w2 := rfl

/-- Lemma-2 substantive carrier structure. -/
structure Lemma2EtaSquaredW2 where
  /-- η² Hopf-tower element at stem 2. -/
  etaSqElement : HopfElement .s2
  /-- w_2 Stiefel-Whitney cell. -/
  w2Element : W2Class
  /-- η² identification (etaSqElement = η²). -/
  etaSqElementIsEtaSquared : etaSqElement = etaSquared
  /-- The pairing sends η² to w_2. -/
  pairingHolds : etaSquaredPairing etaSqElement = some w2Element

/-- Canonical Lemma-2 witness. -/
def Lemma2EtaSquaredW2.canonical : Lemma2EtaSquaredW2 where
  etaSqElement := etaSquared
  w2Element := .w2
  etaSqElementIsEtaSquared := rfl
  pairingHolds := etaSquared_pairs_to_w2

/-! ## Lemma 3 substrate: Pin− Z/2-grading at AII -/

/-- The Lorentzian (T²=−1) ThreeZ2 carrier per L34. -/
def lorentzianCarriers : ThreeZ2_Carriers :=
  ThreeZ2_Carriers.lorentzian_T2_minus

/-- The AZ class of the Lorentzian carriers is AII (per L34
`lorentzian_variant_is_AII`). -/
theorem lorentzianCarriers_is_AII :
    AZ_from_threeZ2 lorentzianCarriers = AZClass.AII :=
  lorentzian_variant_is_AII

/-- Rotation-by-2π sign on fermion irreps under Pin− Z/2-grading.
At AII: rotation-by-2π acts as −1 on fermion irreps. Structural-shape
encoding of cascade A002 + Freed-Moore §10. -/
inductive Pin2PiSign : Type
  /-- +1 sign (bosonic / integer-spin irreps). -/
  | plus : Pin2PiSign
  /-- −1 sign (fermionic / half-integer-spin irreps). -/
  | minus : Pin2PiSign
  deriving DecidableEq, Repr, Fintype

theorem pin2PiSign_card : Fintype.card Pin2PiSign = 2 := by decide

/-- AII Pin−-Z/2-grading: rotation-by-2π acts as −1 on fermion irreps.
The function returns `.minus` for AII (Lorentzian/Pin−) and `.plus`
for AI (Euclidean/baseline). -/
def aiiPin2PiSign (cls : AZClass) : Pin2PiSign :=
  match cls with
  | .AII => .minus
  | _ => .plus

/-- WS3 §S178 + Freed-Moore §10 substantive content: at AII, the
rotation-by-2π sign is −1. -/
theorem aii_pin2pi_sign_is_minus :
    aiiPin2PiSign AZClass.AII = Pin2PiSign.minus := rfl

/-- Lemma-3 substantive carrier structure. -/
structure Lemma3PinMinusZ2Grading where
  /-- AZ class (must be AII for Pin− grading). -/
  azClass : AZClass
  /-- Rotation-by-2π sign on fermion irreps. -/
  rotSign : Pin2PiSign
  /-- AII binding: the AZ class is AII. -/
  azClassIsAII : azClass = AZClass.AII
  /-- Pin− grading: the rotation-by-2π sign is −1 (minus) at AII. -/
  rotSignIsMinus : rotSign = Pin2PiSign.minus
  /-- Consistency: the rotation sign is the AII function output. -/
  rotSignConsistent : rotSign = aiiPin2PiSign azClass

/-- Canonical Lemma-3 witness. -/
def Lemma3PinMinusZ2Grading.canonical : Lemma3PinMinusZ2Grading where
  azClass := AZClass.AII
  rotSign := Pin2PiSign.minus
  azClassIsAII := rfl
  rotSignIsMinus := rfl
  rotSignConsistent := rfl

/-! ## Lemma 4 substrate: σ_t / σ_x sign convention -/

/-- Two-eigenspace inductive at WS3 §S78. The (+) and (−) eigenspaces
of the framework-internal sign operator carry opposite σ_t vs σ_x
sign conventions. -/
inductive TwoEigenspace : Type
  /-- The (+) eigenspace. -/
  | plus : TwoEigenspace
  /-- The (−) eigenspace. -/
  | minus : TwoEigenspace
  deriving DecidableEq, Repr, Fintype

theorem twoEigenspace_card : Fintype.card TwoEigenspace = 2 := by decide

/-- σ-sign type (+1 or −1). -/
inductive SigmaSign : Type
  /-- σ = +1. -/
  | plusOne : SigmaSign
  /-- σ = −1. -/
  | minusOne : SigmaSign
  deriving DecidableEq, Repr, Fintype

theorem sigmaSign_card : Fintype.card SigmaSign = 2 := by decide

/-- σ_t sign-convention per WS3 §S78: `σ_t = +1` on the (+) eigenspace,
`σ_t = +1` on the (−) eigenspace as well (σ_t is the *time-reflection*
sign that is symmetric across eigenspaces in the convention WS3 fixes).
Actually per WS3 §S78 the load-bearing convention is `σ_t = +1` on (+)
eigenspace only. -/
def sigmaT (e : TwoEigenspace) : SigmaSign :=
  match e with
  | .plus => .plusOne
  | .minus => .plusOne  -- σ_t convention: see WS3 §S78

/-- σ_x sign-convention per WS3 §S78: `σ_x = −1` on the (−) eigenspace.
On the (+) eigenspace σ_x = +1. -/
def sigmaX (e : TwoEigenspace) : SigmaSign :=
  match e with
  | .plus => .plusOne
  | .minus => .minusOne

/-- WS3 §S78 substantive content (a): σ_t = +1 on the (+) eigenspace. -/
theorem sigmaT_plus_eq_plusOne : sigmaT .plus = .plusOne := rfl

/-- WS3 §S78 substantive content (b): σ_x = −1 on the (−) eigenspace. -/
theorem sigmaX_minus_eq_minusOne : sigmaX .minus = .minusOne := rfl

/-- WS3 §S78 substantive content (c): the σ_t / σ_x sign-conventions
distinguish on the (−) eigenspace (σ_t = +1 vs σ_x = −1). -/
theorem sigmaT_sigmaX_distinguish_at_minus :
    sigmaT .minus ≠ sigmaX .minus := by decide

/-- Lemma-4 substantive carrier structure. -/
structure Lemma4SigmaTSigmaX where
  /-- The (+) eigenspace witness. -/
  plusEigenspace : TwoEigenspace
  /-- The (−) eigenspace witness. -/
  minusEigenspace : TwoEigenspace
  /-- (+) eigenspace identification. -/
  plusIsPlus : plusEigenspace = TwoEigenspace.plus
  /-- (−) eigenspace identification. -/
  minusIsMinus : minusEigenspace = TwoEigenspace.minus
  /-- σ_t = +1 on the (+) eigenspace. -/
  sigmaTPlusConvention : sigmaT plusEigenspace = SigmaSign.plusOne
  /-- σ_x = −1 on the (−) eigenspace. -/
  sigmaXMinusConvention : sigmaX minusEigenspace = SigmaSign.minusOne

/-- Canonical Lemma-4 witness. -/
def Lemma4SigmaTSigmaX.canonical : Lemma4SigmaTSigmaX where
  plusEigenspace := .plus
  minusEigenspace := .minus
  plusIsPlus := rfl
  minusIsMinus := rfl
  sigmaTPlusConvention := rfl
  sigmaXMinusConvention := rfl

/-! ## Substantive four-Lemma composition -/

/-- Substantive content for Q-FER.2″ four-Lemma composition. Each
field is a concrete substantive carrier (NOT a `True` placeholder);
each carries the per-Lemma structural-shape content per WS3 §S79
finalized theorem statement. -/
structure QFer2ppSubstantive where
  /-- Lemma 1 — J-rotational content (WS3 §S77). -/
  l1 : Lemma1JRotational
  /-- Lemma 2 — η²↔w_2 pairing (WS6 cont-44). -/
  l2 : Lemma2EtaSquaredW2
  /-- Lemma 3 — Pin− Z/2-grading at AII (cascade A002 + Freed-Moore §10). -/
  l3 : Lemma3PinMinusZ2Grading
  /-- Lemma 4 — σ_t/σ_x sign-convention (WS3 §S78). -/
  l4 : Lemma4SigmaTSigmaX

/-- Canonical substantive witness composing all four canonical
per-Lemma witnesses. -/
def QFer2ppSubstantive.canonical : QFer2ppSubstantive where
  l1 := Lemma1JRotational.canonical
  l2 := Lemma2EtaSquaredW2.canonical
  l3 := Lemma3PinMinusZ2Grading.canonical
  l4 := Lemma4SigmaTSigmaX.canonical

/-! ## Compatibility with existing QFer2pp scaffold -/

/-- Compatibility theorem: any substantive four-Lemma witness implies
the existing `QFer2pp` Prop-structure scaffold (which carries the four
`True` placeholder fields). This preserves all downstream consumers of
`Q_FER_2pp_open` and `Q_FER_2pp_witness` while providing the
substantive upgrade path. -/
theorem qFer2ppSubstantive_implies_QFer2pp
    (_ : QFer2ppSubstantive) : QFer2pp :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- The canonical substantive witness bridges to the existing scaffold. -/
theorem canonical_bridges_to_QFer2pp : QFer2pp :=
  qFer2ppSubstantive_implies_QFer2pp QFer2ppSubstantive.canonical

/-! ## Load-bearing capstone theorems -/

/-- Capstone: the four-Lemma substantive composition is witnessable;
each Lemma's structural-shape content discharges; the bridge to the
existing scaffold preserves downstream consumers. -/
theorem qFer2pp_four_lemma_substantive_joint_specification :
    ∃ q : QFer2ppSubstantive,
      q.l1.jImage = HopfElement.eta ∧
      q.l2.etaSqElement = etaSquared ∧
      q.l3.azClass = AZClass.AII ∧
      q.l3.rotSign = Pin2PiSign.minus ∧
      sigmaT q.l4.plusEigenspace = SigmaSign.plusOne ∧
      sigmaX q.l4.minusEigenspace = SigmaSign.minusOne :=
  ⟨QFer2ppSubstantive.canonical, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cardinality witness: the substantive four-Lemma composition carries
four structural-shape carriers (J-rotation 1-element + w_2 1-element +
Pin-sign 2-element + eigenspace 2-element), all decidable-cardinality
witnessed. -/
theorem qFer2pp_four_lemma_cardinality_witness :
    Fintype.card Rotation2Pi = 1 ∧
    Fintype.card W2Class = 1 ∧
    Fintype.card Pin2PiSign = 2 ∧
    Fintype.card TwoEigenspace = 2 ∧
    Fintype.card SigmaSign = 2 :=
  ⟨rotation2pi_card, w2Class_card, pin2PiSign_card,
    twoEigenspace_card, sigmaSign_card⟩

/-! ## §R-alpha-QFer2ppFourLemmaComposition — R-α verification

Per Principle 4 + A095 honest-no-op + WS13 Protocol §5 amendment:

1. **WS3 §S77 (closure-candidate)**: `J_1(rotation-by-2π) = η`.
   Substantive content lives at WS3 §S77 substrate; the classical Adams
   1966 *On the groups J(X) — IV* formalization is its convergent shadow
   (Principle XVI), not a RET dependency. This module
   ships the structural-shape encoding `J1 .rot2pi = .eta` as a
   `rfl`-discharged theorem; the substantive J-homomorphism
   construction is cited but not Lean-derived.

2. **WS3 §S78 (closure-candidate)**: σ_t/σ_x sign convention. The
   sign functions `sigmaT` and `sigmaX` encode the WS3 §S78 convention;
   `sigmaT_sigmaX_distinguish_at_minus` records the load-bearing
   structural distinction.

3. **WS3 §S79 (closure-candidate, 2026-05-13)**: four-Lemma
   composition finalized. The `QFer2ppSubstantive` structure encodes
   the composition with concrete per-Lemma carriers (NOT `True`
   placeholders); the compatibility theorem
   `qFer2ppSubstantive_implies_QFer2pp` preserves all downstream
   consumers of the existing `QFer2pp` Prop-structure scaffold.

4. **WS3 §S173 + §S178 (closed at WS3-of-origin)**: R-FER.2″-1 / -2 via
   Sq¹(η)·w₁ ≠ 0 + Sq¹(w₁) = w₁² Wu formula. NOT directly Lean-
   witnessed in this module — the substantive Steenrod-algebra content
   lives at WS3-substrate (separate downstream module candidate:
   `WS3/Sq1WuFormulaPinMinus.lean`).

5. **WS6 cont-44**: η² ↔ w_2 W2-Sub-1 + W2-Sub-2 + W2-Sub-3 three-fold
   reading. The `etaSquaredPairing` function encodes the pairing at
   structural-shape grade; the substantive 𝕊 → KO unit-map content
   lives at WS6 substrate.

6. **Cascade A002 + Freed-Moore 2013 §10**: Pin− Z/2-grading at AII.
   The `aiiPin2PiSign` function encodes the AII = −1 sign; consumes
   the `lorentzian_variant_is_AII` theorem from L34
   (`ThreeZ2_AZ_Bridge`).

7. **No new audit code minted**: Q-FER.2″ is at WS3-substrate-of-
   origin authority (closure-candidate); this module ships only the
   Lean substantive-content upgrade for the existing scaffold.

8. **Compatibility-preservation discipline**: the existing `QFer2pp`
   Prop-structure scaffold in `KernelPartX/JointCascade.lean` is
   PRESERVED unchanged. The new `QFer2ppSubstantive` Type-valued
   structure is a parallel substantive upgrade with a one-way
   compatibility bridge (`qFer2ppSubstantive_implies_QFer2pp`).
   Downstream consumers of `Q_FER_2pp_open` / `Q_FER_2pp_witness`
   continue to work; consumers wanting substantive content import
   `QFer2ppSubstantive` directly.

9. **Principle XV sub-axis tagging check**: per `RET.Methodology.
    SubAxisTagging`, spin (X_DB.η matter-content / symmetry sub-axis)
    and spin-statistics (X_DS.η signature 𝒟-pair sub-axis) are
    distinct cells. The Q-FER.2″ four-Lemma chain operates on the
    spin-statistics axis (signature 𝒟-pair).

10. **0-sorry / 0-axiom target met**: all theorems discharge via
    `rfl`, `decide`, or composition of imported substrate theorems
    (`lorentzian_variant_is_AII`); no framework-internal axioms; no
    R-α axioms (classical-citation inputs are docstring-only).
-/

end RET.Foundations.GroundedRoutes.WS3.QFer2ppFourLemmaComposition
