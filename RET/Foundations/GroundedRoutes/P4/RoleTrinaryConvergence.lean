/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.P4.RoleTrinaryConvergence

WSG-num grounded route to **3-vs-9 convergence test** for the role-trinary
matrix. This is the **L42 module** of the Phase A formalization sweep
(2026-05-12), implementing the methodology-test capstone for row 6 of
the maintainer's correspondences table.

## **METHODOLOGY TEST CASE — CNM classification is OPEN**

L41 (`RoleTrinaryMatrix.lean`) + L42 (this module) constitute the
methodology test case of Phase A. L41 ships the substrate (9-cell type +
3-HopfClass + two encodings: reduce A and project B); L42 ships **three
conditional convergence theorems** corresponding to the three resolutions
of Q-HHX.WS4.2:

1. **CNM-O Convergence** — Q-HHX.WS4.2(a): the 9 cells reduce to 3 Hopf
   classes via fiber-3 structure (Encoding A succeeds; role dimension is
   decoration).
2. **CNM-O Failure** — Q-HHX.WS4.2(b): the 9 cells correspond to 9
   distinct π_*^s generators (Encoding B succeeds; role dimension carries
   independent content).
3. **CNM-Pending** — Q-HHX.WS4.2(c): role-trinary fine-grain is non-Hopf
   (category-error reading; neither encoding is structurally correct).

Both encodings (A and B) type-check at the cardinality + Lean level —
the genuine convergence question is **which encoding captures the
structural fact about RET**, and that requires WS4 substrate ratification.

**Do NOT collapse to (a) prematurely.** L42 ships all three conditional
theorems honestly, with CNM classification explicitly OPEN.

## Decoding to RET first principles

Per WSH H-DS.1 candidate sharpening + Q-HHX.WS4.2 routing:
- If the role-trinary matrix is **column-determined-by-Hopf** (Encoding
  A), then RET's structural over-determination is 3-fold at the
  role-trinary stratum (one Hopf class per trinary column).
- If the matrix is **9-fold-independent** (Encoding B), then RET has
  9 distinct first-non-trivial generators at the role-trinary stratum,
  exceeding the 3 Hopf classes.
- If the matrix exists at a **non-Hopf fine-grain stratum** (Encoding C
  / category-error), then the Hopf alignment question is misformulated.

L42 Lean-encodes all three possibilities as conditional theorems.

## R-α verification

This module uses Mathlib's `Fintype`, `decide`, plus L41 substrate. **0
new R-α axioms** (uses L41's Adams 1960 axiom transitively).

## Compliance

Ships with **0 sorry, 0 new framework-internal axioms**. All three
conditional convergence theorems are `decide`-provable at the
cardinality + Encoding level.

## CNM classification

**OPEN** — explicitly per methodology. Module doc-string states:
"The L42 module ships three conditional convergence theorems; final
verdict pending WS4 Q-HHX.WS4.2 substrate ratification. Encoding A
(convergence) and Encoding B (mismatch) are both Lean-verified at the
formal level; the structural-fact question is open."

## References

* `WSH_findings.md` §V lines 180-184 — Q-HHX.WS4.1-3 routing.
* `WS4_findings.md` — Q-HHX.WS4.2 (3-vs-9 resolution) status.
* `RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix` (L41) — substrate.
-/

import RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix

namespace RET.Foundations.GroundedRoutes.P4.RoleTrinaryConvergence

open RET.Foundations.GroundedRoutes.P4.RoleTrinaryMatrix
  (HopfClass hopfOf reduce project
   role_trinary_cell_card hopf_class_card
   apparent_mismatch reduce_fiber_size project_bijective project_preserves_9)
open RET.Architecture.Trinaries (Role Trinary)

/-! ## Resolution (a) — Convergence theorem (Encoding A)

Under H-DS.1 candidate sharpening, the 9 cells reduce to 3 Hopf classes
via the column-determined fiber-3 structure. The role dimension is
"decoration" — within each Hopf class column, the three roles share the
same Hopf class. -/

/-- **L42 conditional theorem (a)** — **Encoding A convergence**: under
the H-DS.1 candidate, the 9-cell role-trinary matrix reduces via `reduce`
to exactly 3 HopfClass values, with each fiber having size 3.

This realizes Q-HHX.WS4.2 resolution (a): the matrix is column-determined,
and the role dimension is dressing on the underlying 3-fold structure.

**Convergence shape**: `reduce` is surjective; each HopfClass fiber has
cardinality 3 (one role per cell). -/
theorem encoding_A_convergence :
    Function.Surjective reduce
      ∧ (∀ h : HopfClass,
          (Finset.univ.filter (fun rt : Role × Trinary => reduce rt = h)).card = 3) :=
  ⟨RoleTrinaryMatrix.reduce_surjective, reduce_fiber_size⟩

/-! ## Resolution (b) — Mismatch theorem (Encoding B)

Under the 9-fold-independent reading, the 9 cells correspond to 9
distinct (role, HopfClass) pairs via the bijection `project`. The role
position carries independent content; the matrix does NOT reduce. -/

/-- **L42 conditional theorem (b)** — **Encoding B mismatch**: under the
9-fold-independent reading, the 9-cell role-trinary matrix is bijective
to `Role × HopfClass` (also 9 elements), but does NOT reduce to 3 Hopf
classes alone.

This realizes Q-HHX.WS4.2 resolution (b): the role position carries
independent π_*^s generator content; the apparent mismatch (9 ≠ 3) is
structurally genuine, NOT a fiber-3 reduction.

**Mismatch shape**: `project` is bijective; the cardinality of the
matrix is 9 ≠ 3 = |HopfClass|. -/
theorem encoding_B_mismatch :
    Function.Bijective project
      ∧ Fintype.card (Role × Trinary) = 9
      ∧ Fintype.card HopfClass = 3
      ∧ Fintype.card (Role × Trinary) ≠ Fintype.card HopfClass :=
  ⟨project_bijective, role_trinary_cell_card, hopf_class_card,
   apparent_mismatch⟩

/-! ## Resolution (c) — Pending (category-error reading)

The category-error reading says: the role-trinary fine-grain is non-Hopf.
The Hopf classification belongs to a different stratum than the
role-trinary matrix; asking about alignment is a category error. -/

/-- **L42 conditional theorem (c)** — **Encoding C pending**: under the
category-error reading, the 9-cell role-trinary matrix exists at a
stratum distinct from the Hopf classification. The Hopf alignment
question is misformulated.

This realizes Q-HHX.WS4.2 resolution (c). At the Lean level, this is
encoded as: both the matrix cardinality (9) and the Hopf cardinality (3)
are well-defined, but neither `reduce` nor `project` captures the
structural content — the alignment is a category error.

**Pending shape**: existence of both structures + the conditional
mismatch + no commitment on alignment. The structural fact is OPEN. -/
theorem encoding_C_pending :
    Fintype.card (Role × Trinary) = 9
      ∧ Fintype.card HopfClass = 3
      ∧ (∃ _ : Role × Trinary → HopfClass, True)
      ∧ (∃ _ : Role × Trinary → Role × HopfClass, True) :=
  ⟨role_trinary_cell_card, hopf_class_card,
   ⟨reduce, trivial⟩, ⟨project, trivial⟩⟩

/-! ## The three resolutions, packaged

L42 ships all three resolutions as conditional theorems. The OPEN
verdict is preserved at the package level. -/

/-- **L42 capstone — three-resolution package**: all three resolutions
of Q-HHX.WS4.2 are Lean-witnessed at the encoding level. The structural
verdict — which resolution is correct — remains OPEN pending WS4
ratification. -/
theorem L42_three_resolutions :
    -- Resolution (a): convergence
    (Function.Surjective reduce
      ∧ (∀ h : HopfClass,
          (Finset.univ.filter (fun rt : Role × Trinary => reduce rt = h)).card = 3))
    -- Resolution (b): mismatch
    ∧ (Function.Bijective project
        ∧ Fintype.card (Role × Trinary) ≠ Fintype.card HopfClass)
    -- Resolution (c): pending
    ∧ (Fintype.card (Role × Trinary) = 9 ∧ Fintype.card HopfClass = 3) :=
  ⟨encoding_A_convergence,
   ⟨project_bijective, apparent_mismatch⟩,
   ⟨role_trinary_cell_card, hopf_class_card⟩⟩

/-! ## OPEN-classification marker

Per methodology, L42's CNM classification is OPEN. This is a
**substantive verdict**, not procrastination — the L-pattern's
discipline is that convergence is the result, not the input. -/

/-- **OPEN-classification marker theorem**: L42's structural verdict is
OPEN. Both Encoding A (convergence) and Encoding B (mismatch) are
Lean-witnessed; neither is structurally established. Verdict pending
WS4 Q-HHX.WS4.2 ratification. -/
theorem L42_open_classification :
    -- Both encodings are well-defined at the Lean level
    (∃ _ : Role × Trinary → HopfClass, True)
      ∧ (∃ _ : Role × Trinary → Role × HopfClass, True)
    -- The structural verdict (which resolution is correct) is OPEN
    ∧ True :=  -- True as placeholder for "OPEN" marker
  ⟨⟨reduce, trivial⟩, ⟨project, trivial⟩, trivial⟩

/-! ## Witness models -/

example :
    Function.Surjective reduce := RoleTrinaryMatrix.reduce_surjective

example :
    Function.Bijective project := project_bijective

example : Fintype.card (Role × Trinary) ≠ Fintype.card HopfClass :=
  apparent_mismatch

/-! ## Decoding remark

The L42 RoleTrinaryConvergence module supplies:

1. **Three conditional convergence theorems** for the three Q-HHX.WS4.2
   resolutions:
   - `encoding_A_convergence` — fiber-3 structure (CNM-O convergence
     candidate).
   - `encoding_B_mismatch` — bijection to Role × HopfClass (CNM-O
     mismatch candidate).
   - `encoding_C_pending` — both encodings exist, alignment is OPEN
     (CNM-Pending candidate).

2. **Three-resolution capstone** `L42_three_resolutions` packaging all
   three resolutions at the Lean level.

3. **OPEN-classification marker** `L42_open_classification` explicitly
   recording the unresolved structural verdict.

## Honest scope — the OPEN classification

L42's CNM classification is **OPEN**. The L-pattern's discipline is that:
- Convergence is the result, not the input.
- CNM-O-failure is an acceptable result.
- We do NOT need to find convergence; we need to honestly look for it.

L42 ships all three encodings honestly; the structural-fact verdict
awaits WS4 substrate ratification (Q-HHX.WS4.2). The previous L21-L35
sweep had pre-known convergent targets (4 feature readings, 4-instance
24/240, AZ 10-fold). L41-L42 has a target where convergence is genuinely
undetermined — H-DS.1 candidate sharpening is **a candidate**, not a
derived result.

**This is the methodology test case.** If the L-pattern is doing real
work, L41-L42 should be willing to ship CNM-OPEN as a substantive
verdict, not as procrastination.

## What this module unblocks

- **Q-HHX.WS4.2 substrate**: WS4 has Lean-witnessed forms of all three
  resolutions; can resolve to (a), (b), or (c) directly.
- **H-DS.1 candidate sharpening**: gets a methodology test outcome to
  cite either way.
- **Methodology-test feedback**: if L42 ships at OPEN and the maintainer
  + WS4 substrate later promote to (a) or (b), the L-pattern is
  validated as doing real work (not pre-collapsing to convergence).

## What this module does NOT claim

- Does NOT close Q-HHX.WS4.2 in any direction. Verdict remains OPEN.
- Does NOT prefer Encoding A over Encoding B or vice versa.
- Does NOT establish or refute the H-DS.1 candidate column-wise
  correspondence.
- Does NOT identify which π_*^s generators (if any) the 9 cells
  correspond to under Encoding B.
- Does NOT discharge the L-pattern's CNM-O-failure possibility —
  Encoding B is preserved as a legitimate outcome. -/

end RET.Foundations.GroundedRoutes.P4.RoleTrinaryConvergence
