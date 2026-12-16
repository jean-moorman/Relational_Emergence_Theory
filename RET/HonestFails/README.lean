/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.HonestFails — namespace for failed-but-valuable Lean attempts

Per `WS13_FORMALIZATION_PROXY_SPEC.md` §10, this namespace hosts Lean
modules that failed to ship at 0-sorry / ratified status — but whose
failure is structural information, not a silent drop.

A claim deposits to `RET.HonestFails.WS{n}.Closures.Claim_{claim_id}`
when WS13's Lean attempt produces:

  - `MATHLIB_GAP` — Mathlib4 lacks required infrastructure.
  - `CROSS_WS_BLOCKER` (unresolved within session-budget).
  - `LEAN_AUTHOR_LIMITATION` (escalated, not yet resolved).

Each HonestFails module carries:

  1. **Statement-level scaffold.** The Lean statement of the claim,
     type-checking, with a top-level `axiom` or `sorry` standing in for
     the proof. The statement compiles; only the proof is deferred.

  2. **Comment block — iteration record.** A docstring documenting the
     full iteration_history (Spec §5.6) for the `claim_id`: which
     detail-requests were issued, which Mathlib lemmas were attempted,
     which proof tactics were tried, which encoding strategies were
     ruled out and why.

  3. **Comment block — named blockers.** Explicit named references to
     the LMIL entries (for MATHLIB_GAP) or cross-WS blocker IDs (for
     CROSS_WS_BLOCKER). Each named blocker carries:
        @blocker: LMIL-{nnn}
        @blocker: Q-WS13.{ulid}

  4. **Paper-math claim status preservation.**
        @paper_math_status: closure-candidate
     The HonestFails deposit does NOT downgrade the paper-math status;
     it records that Lean witness is unavailable, not that the
     substantive claim is unsupported.

## Re-attempt cycle (Spec §12.3)

When a named LMIL blocker resolves (Mathlib upstream PR lands), every
HonestFails module referencing that blocker has its `claim_id`
transitioned from `failed-honest-negative` back to `queued`, and WS13
picks it up on the next session with the iteration_history
pre-populated. The HonestFails module persists during re-attempt; on
SUCCESS, the new ratified module replaces it and the HonestFails
module is moved to `RET.Retracted.HonestFails.*` with a deprecation
header pointing to the successful module.

## This file

This README is intentionally minimal — it ships only to register the
namespace as a non-empty directory in the build graph. Actual
HonestFails modules will be authored by WS13 sub-instances when the
first MATHLIB_GAP / CROSS_WS_BLOCKER / LEAN_AUTHOR_LIMITATION
disposition is raised through the protocol's `escalate_lean_failure`
endpoint.
-/

namespace RET.HonestFails
end RET.HonestFails
