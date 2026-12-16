/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Retracted — namespace for deprecated / refactored Lean modules

Per `WS13_FORMALIZATION_PROXY_SPEC.md` §11, when WS{n} retracts a
substantive closure, WS13 chooses one of three retraction-disposition
options:

  - **(a) delete** — module removed outright (only if no downstream Lean
    dependents).
  - **(b) deprecate** — module moved here, to `RET.Retracted.*`, with a
    deprecation header naming the retracting WS{n}, the retraction
    audit-ledger reference, and (if known) the post-retraction
    substantive status.
  - **(c) refactor** — module re-encoded against the post-retraction
    substrate; old version moved here for historical reference.

Sub-namespace `RET.Retracted.HonestFails.*` holds HonestFails modules
that were succeeded by a ratified module (per Spec §10.3 re-attempt
cycle); their deprecation header points to the successor.

## Module template (deprecate disposition)

```
/-
@retraction_audit_ref: WS5_findings.md §UUU.5 retraction (2026-MM-DD)
@retracted_by: WS5
@post_retraction_status: closure-candidate (re-formulated)
@successor_module: (none yet — WS5 substrate amendment in progress)
-/
```

## This file

Like `RET.HonestFails`, this README ships only to register the
namespace. Actual retracted modules will land here when the retraction
lifecycle (Spec §11.1 propagation) fires its first event.
-/

namespace RET.Retracted
end RET.Retracted
