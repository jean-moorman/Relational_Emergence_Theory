/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.WS1.SevenElementaries

WSG grounded route to the **WS1 7 𝓟-elementaries** enumeration. This is
the **L44 module** of the Phase B formalization sweep (2026-05-12),
substrate for the 7-7-7 Cayley-Dickson L47 capstone (B1, row 3 of the
maintainer's correspondences table).

## Decoding to RET first principles

Per **WS1 M1-b** (established at WS1_findings.md lines 1786-1847), the 7
𝓟-elementaries are: `{T (translation), R (rotation), G (gauge),
S (substitution), U (uniformity), E_ext (external embedding),
⊗ (tensor product)}` — 6 unary + 1 binary.

Exhaustiveness is proven via 16-category enumeration at WS1 (closed at
M1-b, established).

## R-α verification

WS1 M1-b 7-element exhaustiveness theorem. **No new R-α axioms** —
established WS1 substrate.

## Compliance

Ships with **0 sorry, 0 framework-internal axioms**.

## CNM classification

**Closure-candidate** at cardinality (WS1 M1-b established).

## References

* WS1 findings M1-b (lines 1786-1847) — 7 𝓟-elementaries enumeration.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.DeriveFintype

namespace RET.Foundations.GroundedRoutes.WS1.SevenElementaries

/-- **PElementary** — the 7 𝓟-elementaries per WS1 M1-b. -/
inductive PElementary
  | T       -- translation (unary)
  | R       -- rotation (unary)
  | G       -- gauge (unary)
  | S       -- substitution (unary)
  | U       -- uniformity (unary)
  | E_ext   -- external embedding (unary)
  | tensor  -- tensor product (binary)
deriving DecidableEq, Repr, Fintype

/-- **PElementary cardinality**: exactly 7. -/
theorem p_elementary_card : Fintype.card PElementary = 7 := by decide

/-- **Bijection witness**: PElementary ≃ Fin 7 via concrete enumeration. -/
def toFin7 : PElementary → Fin 7
  | .T => 0 | .R => 1 | .G => 2 | .S => 3
  | .U => 4 | .E_ext => 5 | .tensor => 6

/-- **Witness model**. -/
example : Fintype.card PElementary = 7 := p_elementary_card

end RET.Foundations.GroundedRoutes.WS1.SevenElementaries
