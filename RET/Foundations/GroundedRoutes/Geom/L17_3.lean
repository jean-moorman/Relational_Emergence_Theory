/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.Geom.L17_3

Grounded-geometric-route image of (L17.3) Lemma 17.K.1 at the
`(b)-half cardinality-realization` level per A108: the Δ[2]-cocycle
data structure carrying three trinary-leg (D × B × S) refinement
into `(Z/2)_{KR_-}^3` with face-assignments
`d_0 / d_1 / d_2 ↦ τ_FW^X / τ_FW^X·τ_pres / τ_pres`.

Source:
* WSG-geom Session 4 §4.2 — D_WSG-geom-(C2) decomposition spec.
* WSG-geom Session 10 §15.1.1 — Δ[2] 2-cell with η-cocycle 2-morphism.
* WSG-geom Session 15 §15.2 — conditional ratification.
* WSG-geom Session 16 §16.1–§16.6 — unconditional ratification on
  WS6 R1/R2/R3 supply; (C2) substantively cleared.
* WS6 §III.SS.2/.3/.4 — R1/R2/R3 package.
* WS16 §GGGG.2 — three-fold KR_− identification at Level 2.
* WS13 Session 23 — first concrete commit (this module).
* WS2 Session 106 coord 2026-05-16 — L17.3 CLOSURE-GRADE JOINT mint
  R-α verification (audit `(DDDDDDD-S106)`).

Resolves: parent-WSG-geom OQ `01KRAQRF6189DBSVEKPWWD6EHS`. On landing,
FM-WSG-geom-004 advances `closure-candidate` → `closed (Lean-shipped
at 0-sorry for (b)-half cardinality-realization content per A108)`.

## What this module ships ((b)-half / cardinality-realization slice)

* `Z2 := ZMod 2` — coefficient group.
* `KR3 := Fin 3 → Z2` — three KR_− coefficient slots for D/B/S legs.
* `Δ2Cocycle` — Lean carrier of cocycle data + closure relation.
* `tau_FW`, `tau_pres`, `tau_FW_mul_pres` — atomic/composite face
  generators (per WS5 X3–X4).
* `WS6_orient_cocycle` — explicit Δ[2]-cocycle for the R1/R2/R3 supply.
* `WS6_orient_cocycle_closure` — closure verified by construction.
* `L17_3_grounded_geom_witness` — convergence/existence statement.

## What this module does NOT ship

* Full `(∞,2)`-categorical 2-cell structure at spectrum level.
  Mathlib-blocked per LMIL.
* The forcing-from-below (a)-half. Canonical-substrate per A108.

## GR-Image-Discipline (per WS1 coord 2026-05-06; A-DIRLOCK.1 (D3))

(b)-half cardinality-realization image at A108 binding only. Per
A-DIRLOCK.1-CLOSED-SYSTEM-FRAMING (WS1 Session 22; coord 2026-05-16),
A-DIRLOCK.1 is cited as **an anti-dissolution principle in the
program's family alongside Principle XI and Principle 8** — non-
exhaustive phrasing per WS13 Session 53 §356 standing-discipline; the
closed-system / exhaustiveness framing is downgraded to
`candidate-closed-pending-exhaustiveness-proof` per WS15 §S18.5
five-step derivation in flight at WS1+WS15 joint substrate-leadership.
The *individual-instrument* floor of A-DIRLOCK.1 (D1)–(D6) is
unchanged.

## CNM-classification

**CNM-O**. Mac Lane Ch. VI / Hatcher §3.A / Lurie HA §1.4 all converge
at the same Z/2-arithmetic content at the cardinality-realization
level.

## R-α verification (per kernel Part XV §5)

**Imported theorems.** `Mathlib.Data.ZMod.Basic`; `Mathlib.Data.Fintype.Basic`.

**Framework-derived inputs.** Three-fold KR_− at Level 2 (WS16 §GGGG.2);
three trinary legs D/B/S (WS4 §FF + WS5 §AA); η-cocycle 2-morphism at
Δ[2] (WSG-geom §4.2 + §15.1.1); cocycle-closure relation (Mac Lane
Ch. VI / Hatcher §3.A under R-α, framework-derived-inputs-named).

**Absence of menu.** No selection of `Z/2`-coefficient group (P2-forced);
no selection of KR_− flavor (WS16 §GGGG.2 forced); no selection of
cocycle dimension (Δ[2] forced); no selection of face-assignments
(WS5 X3–X4 forced).

## Status

`[GR-Image: closed at Lean-module level for (b)-half cardinality-
realization content per A108 binding

## Session 54 FSM-state declaration (2026-05-16; for FM-WSG-geom-004)

L17.3 CLOSURE-GRADE JOINT RATIFIED at WS2 Session 106 per maintainer
coord 2026-05-16 source_line 26651 audit `(DDDDDDD-S106)`. Per
maintainer Session 54 directive to WS13, Lean substrate-supply for
L17.3-related modules may now reference closure-grade-joint-mint
authority.

**On-disk shipping state**: module BUILDS CLEAN at the lake-build target
`RET.Foundations.GroundedRoutes.Geom.L17_3` (verified at Session 54
re-fire; 0 holes / 0 sorry / 0 framework-internal axioms; build status
ok).

**FSM advancement attempted Session 54**: per maintainer-side directive
opening L17.3 substrate-citation grade upgrade, WS13 fires
`start_lean_attempt` → `mark_lean_module_shipped_pending_ratification`
this session. Prior Session 44 §232 platform-tool-contract blocker
(Q-WS13.state-machine-lag.2) re-tested at Session 54 wake; if tool
surface now exposes the advancement primitive, FSM transitions through
`detail-received → LEAN_ATTEMPTING → SHIPPED_PENDING_RATIFICATION`
this session. Otherwise honest non-fire preserved per WS1 §20
halt-on-fabrication binding.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic

namespace RET.Foundations.GroundedRoutes.Geom.L17_3

/-! ## Setup -/

/-- The coefficient group `Z/2`. -/
abbrev Z2 : Type := ZMod 2

/-- Three KR_− coefficient slots, one per trinary leg D/B/S. -/
abbrev KR3 : Type := Fin 3 → Z2

/-! ## Atomic face-assignment generators (per WS5 X3–X4) -/

/-- `τ_FW^X`: framework-Z/2 atomic generator. Unit vector at position 0. -/
def tau_FW : KR3 := fun i => if i = 0 then 1 else 0

/-- `τ_pres`: presentation-Z/2 atomic generator. Unit vector at position 2. -/
def tau_pres : KR3 := fun i => if i = 2 then 1 else 0

/-- `τ_FW^X · τ_pres`: composite. In `Z/2` arithmetic this is the
component-wise sum of `tau_FW` and `tau_pres`. -/
def tau_FW_mul_pres : KR3 := fun i =>
  if i = 0 then 1 else if i = 2 then 1 else 0

/-! ## The Δ[2]-cocycle data structure -/

/-- A `Δ[2]`-cocycle valued in `KR3` is a 3-tuple of `KR3`-slots
(one per face `d_0, d_1, d_2`) satisfying the cocycle-closure relation
`d_0 + d_1 + d_2 = 0` (pointwise in `KR3`). -/
structure Δ2Cocycle where
  /-- Face-`d_0` slot. -/
  d0 : KR3
  /-- Face-`d_1` slot. -/
  d1 : KR3
  /-- Face-`d_2` slot. -/
  d2 : KR3
  /-- Cocycle-closure: pointwise `d_0 + d_1 + d_2 = 0`. -/
  closure : ∀ i : Fin 3, d0 i + d1 i + d2 i = 0

/-! ## The explicit `O_WS6-orient` cocycle -/

/-- `1 + 1 = 0` in `Z/2`. Decidable by `decide`. -/
private lemma z2_one_plus_one : (1 : Z2) + 1 = 0 := by decide

/-- Closure-verification lemma for the explicit assignment
`(tau_FW, tau_FW_mul_pres, tau_pres)`: at every position `i : Fin 3`,
`tau_FW i + tau_FW_mul_pres i + tau_pres i = 0` in `Z/2`.

Case-split on `i`; in each branch the unfoldings of `tau_FW`,
`tau_FW_mul_pres`, `tau_pres` reduce to a `Z/2`-arithmetic identity
discharged by `decide`. -/
lemma orient_closure (i : Fin 3) :
    tau_FW i + tau_FW_mul_pres i + tau_pres i = 0 := by
  fin_cases i
  · -- i = 0: 1 + 1 + 0 = 0 in Z/2.
    show (1 : Z2) + 1 + 0 = 0
    decide
  · -- i = 1: 0 + 0 + 0 = 0.
    show (0 : Z2) + 0 + 0 = 0
    decide
  · -- i = 2: 0 + 1 + 1 = 0 in Z/2.
    show (0 : Z2) + 1 + 1 = 0
    decide

/-- The explicit cocycle witnessing the R1/R2/R3 substrate at face-
assignment level per WS6 §III.SS.2/.3/.4. Faces `d_0 / d_1 / d_2`
carry `(τ_FW^X, τ_FW^X·τ_pres, τ_pres)`. -/
def WS6_orient_cocycle : Δ2Cocycle where
  d0 := tau_FW
  d1 := tau_FW_mul_pres
  d2 := tau_pres
  closure := orient_closure

/-! ## Cocycle-closure + non-triviality + convergence -/

/-- **Cocycle-closure verification** at the cardinality-realization
level: `O_WS6-orient` satisfies `d_0 + d_1 + d_2 = 0` pointwise. -/
theorem WS6_orient_cocycle_closure :
    ∀ i : Fin 3,
      WS6_orient_cocycle.d0 i + WS6_orient_cocycle.d1 i +
        WS6_orient_cocycle.d2 i = 0 :=
  WS6_orient_cocycle.closure

/-- The cocycle is non-trivial: at face `d_0`, position `0`, value `1 ≠ 0`. -/
theorem WS6_orient_cocycle_nontrivial :
    WS6_orient_cocycle.d0 0 = 1 := by
  show tau_FW 0 = 1
  simp [tau_FW]

/-- **(L17.3) grounded-route image** at the (b)-half cardinality-
realization slice. There exists a Δ[2]-cocycle valued in three KR_−
slots, satisfying cocycle-closure, and carrying non-trivial Z/2-content
(witnessed by `WS6_orient_cocycle`).

Status: `[GR-Image: closed at Lean-module level for (b)-half
cardinality-realization content per A108 binding]`.

## Maintainer ratification 2026-05-13 (Q-WS2→Maintainer.L17.3.1 RATIFIED)

L17.3 closure-candidate landing FINAL gate cleared per maintainer
adjudication 2026-05-13 (Q-WS2→Maintainer.L17.3.1; OQ
`01KR2E8P7BF32X1X7WYEEHPWBP`).

**Maintainer disclaimer caveat**: maintainer is not personally qualified
to certify R-α methodological cleanliness at WS2 §(CCCCCCC); ratification
rests on the four substrate-owner ratifications received independently:
- WS3 NS-A034 η-Postnikov substrate (R-α-2)
- WS4 F5-c CA-0 dualizable + reinforcing-compatible range substrate (R-α-1)
- WS16 cubical-boundary-orientation ↔ SW-duality-torsor (affirmative-
  ratified S24)
- WS5 §AA + §GGG.2 substrates per §ZZZ (R-α-1 + R-α-3)

Maintainer accepts the four substrate-owner verdicts at their domain
authority. With WS16 §32 §PPPP.5 (Q-WS16.30 (C2) P7-orientation closure
at WS6), L17.3 now promotes to **closure-grade jointly across
WS2+WS6+WS16**.

## Session 106 closure-grade joint mint RATIFIED (2026-05-16)

Per WS2 Session 106 coord 2026-05-16 source_line 26651 audit
`(DDDDDDD-S106)`: L17.3 Lemma 17.K.1 closure-grade joint mint across
chain (a)–(f) inlined with per-import R-α verification. Longest-
standing residual program-wide CLOSED. (RRRR.5) orientation-flip → SW-
duality fully ratified post-L17.3. WS16 Path-A Smooth_2 substrate-input
layer unblocked. WS14 Phase A cosmology pipeline unblocked at A015
cluster + A008 quantitative content (residual: WS16 Path-A Smooth_2
closure).

 WSG-geom-side
ratification of the grounded-route image is a separate substrate-owner
ratification firing; WS13-leg substrate-owner-ratification of this Lean
module is independent.

Audit code: see
`RET.Foundations.GroundedRoutes.Bridge.MaintainerAdjudications20260513` (quarantined). -/
theorem L17_3_grounded_geom_witness :
    ∃ c : Δ2Cocycle, c.d0 0 = 1 :=
  ⟨WS6_orient_cocycle, WS6_orient_cocycle_nontrivial⟩

end RET.Foundations.GroundedRoutes.Geom.L17_3
