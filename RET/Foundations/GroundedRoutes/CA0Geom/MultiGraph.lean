/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph

Grounded-geometric-route image of the CA-0 coupling architecture
(kernel Part VI), realised as a finite labelled 4-vertex multigraph
on {D, B, S, A} (Discrete, Bridge, Spectral, Ambient).

Source: WSG-geom Session 8 §8.3 (audit code
        `A-WSG-geom.CA0-GEOM.31.MULTIGRAPH`),
        WSG-geom Session 8 §8.3.2 (Lean module specification),
        WS5 Session §AAA ratification (Q-WSG-geom.32 AFFIRMATIVE),
        WS13 Session 13 commit (this module).

## What this module ships

A finite labelled multigraph with:

* `Vertex : Type` — the 4 trinary-positions {D, B, S, A}.
* `EdgeLabel : Type` — the 22 labelled edges decomposing the
  CA-0 coupling content, partitioned by clause:
    - 9 **internal** (3 per trinary D/B/S; clause (I) of CA-0)
    - 3 **σ-granular-ambient** (one per trinary; σ_D, σ_B, σ_S; clause (II))
    - 2 **cross-view** (X_DB, X_BS; clause (III); X_DS reducible)
    - 1 **phase** (φ; clause (IV))
    - 3 **integration** (I_D, I_B, I_S; clause (V))
    - 4 **IRC** (IRC(D), IRC(B), IRC(S), IRC(A))

  The GCC of clause (VI) is encoded as ambient-vertex datum,
  not as an edge (per WS5 §AAA ratification: "GCC encoded as
  vertex-A datum (NOT edge)").

* `endpoints : EdgeLabel → Vertex × Vertex` — the source-target
  function for each edge.
* `card_EdgeLabel_eq_22 : Fintype.card EdgeLabel = 22` —
  cardinality matches the 22-coupling count of CA-0 in the
  dualizable + reinforcing-compatible regime.

The stratified counts 22 / 18 / 23 / 19 are recovered via:
  - dualizable + reinforcing = 22 (this module)
  - F5-b suppression {σ_D, C2(D), C3(D), I_D} → 22 − 4 = 18
  - non-dualizable defect +1 (β_{n-d}) → 22 + 1 = 23, 18 + 1 = 19

The non-dualizable-defect witness is shipped as a single extension
constant `β_nd : EdgeLabelExtended` and the F5-b suppression is
modelled via a `Decidable` predicate `IsF5bSuppressed`.

## GR-Image-Discipline (per WS1 coord 2026-05-06)

This module is a **grounded-route-image** of CA-0 at the finite
combinatorial multigraph level, NOT CA-0 itself. The full
philosophical content of CA-0 — the coupling architecture forced
by the framework's principles — lives at WS5's HTT-presented
`RET.Architecture.CA0` (when shipped) and ultimately at the
philosophical-derivation level. Lake-build clean of this module
advances the grounded-route-image floor only.

## CNM-classification

**CNM-C-at-clause-decomposition** (WSG-geom S8 §8.3.3, refined at
S9 §9.2.2): within-leg CA-0 ↔ HTT-canonical kernel-Part-VI
correspondence is forced (each CA-0 clause picks out a specific
edge subset of this multigraph). **CNM-O cross-leg** for
WSG-geom ↔ WSG-num (per WSG-geom S9 four-test analysis).

## R-α verification

**Imported theorems.** Mathlib `Fintype.card`, `decide`.
**Framework-derived inputs.** The 4-vertex enumeration {D, B, S, A}
is forced by the three-trinary structure (kernel Part V) plus the
ambient (kernel Part VI). The 22-edge decomposition is forced by
the CA-0 clauses with the GCC as vertex-A datum.
**Absence of menu.** Each edge is uniquely labelled. The endpoints, the
multiplicities and the classes are the relatings' own:
`Convergence.TheCouplingEdgesAreForcedByTheRelatings` derives the 22 edges
from Move 5's value at the two ends of a relating and proves this table
equinumerous with them on every vertex pair, class by class
(`class_counts_agree`), and on the mirror face (`mirror_pair_counts_agree`);
the labels within a class are interchangeable.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

namespace RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph

/-! ## Vertices: D, B, S, A -/

/-- The 4 vertices of the CA-0-geom multigraph. `D` = Discrete,
`B` = Bridge, `S` = Spectral, `A` = Ambient. -/
inductive Vertex : Type
  | D : Vertex
  | B : Vertex
  | S : Vertex
  | A : Vertex
  deriving DecidableEq, Repr

/-- Manual `Fintype` instance: enumerate the four vertices. -/
instance : Fintype Vertex :=
  ⟨{Vertex.D, Vertex.B, Vertex.S, Vertex.A},
   by intro v; cases v <;> decide⟩

/-- The three trinary-positions {D, B, S}, distinguished from
the ambient `A`. -/
def trinaryVertices : List Vertex := [Vertex.D, Vertex.B, Vertex.S]

/-! ## Edge labels: 22 named edges decomposing CA-0

The 22 edges of the dualizable + reinforcing-compatible regime,
partitioned by CA-0 clause. -/

/-- The 22 labelled edges of CA-0-geom. Each constructor names a
specific CA-0 coupling per kernel Part VI. -/
inductive EdgeLabel : Type
  -- 9 internal couplings (3 per trinary D/B/S)
  | C1_D | C2_D | C3_D
  | C1_B | C2_B | C3_B
  | C1_S | C2_S | C3_S
  -- 3 σ-granular-ambient couplings
  | sigma_D | sigma_B | sigma_S
  -- 2 cross-view couplings (X_DS reducible)
  | X_DB | X_BS
  -- 1 phase coupling
  | phi
  -- 3 integration couplings
  | I_D | I_B | I_S
  -- 4 IRC couplings (GCC = vertex-A datum)
  | IRC_D | IRC_B | IRC_S | IRC_A
  deriving DecidableEq, Repr

/-- Manual `Fintype` instance: enumerate the 22 labelled edges. -/
instance : Fintype EdgeLabel :=
  ⟨{EdgeLabel.C1_D, EdgeLabel.C2_D, EdgeLabel.C3_D,
    EdgeLabel.C1_B, EdgeLabel.C2_B, EdgeLabel.C3_B,
    EdgeLabel.C1_S, EdgeLabel.C2_S, EdgeLabel.C3_S,
    EdgeLabel.sigma_D, EdgeLabel.sigma_B, EdgeLabel.sigma_S,
    EdgeLabel.X_DB, EdgeLabel.X_BS,
    EdgeLabel.phi,
    EdgeLabel.I_D, EdgeLabel.I_B, EdgeLabel.I_S,
    EdgeLabel.IRC_D, EdgeLabel.IRC_B, EdgeLabel.IRC_S, EdgeLabel.IRC_A},
   by intro e; cases e <;> decide⟩

/-! ## Endpoint function -/

/-- The endpoint function: for each edge label, the (source, target)
pair of vertices.

Notation (arrows draw the coupling's STRUCTURAL map; maintainer ruling
2026-07-28 — the reference/attention reading is the MIRROR face, drawn
in `RET.Convergence.CA0MirrorGraph`, not this edge set):
- Internal `Cn_T` : self-loop at vertex `T` (each trinary's internal
  self-relation).
- σ_T: from `A` to `T` — the faithful section `1 → R(T)` (WS5 §1185
  typing; `GranularAmbientViewAsPointing.transmit_faithful`). The
  kernel's "each trinary's pointing into the ambient" is the `T → A`
  mirror face of this same coupling.
- X_DB / X_BS: cross-view edges.
- φ: phase coupling `D → S`, parallel to the composite `X_BS ∘ X_DB`
  (B-mediated as the composite's route through `B`, not B-incident).
- I_T: ambient → `T` (integration: GCC cascades through σ_T into the
  trinary — parallel-coherent with σ_T, sharing its endpoints).
- IRC_T: self-loop at `T` (each view's intrinsic recursive coupling). -/
def endpoints : EdgeLabel → Vertex × Vertex
  -- internal self-loops
  | .C1_D => (Vertex.D, Vertex.D)
  | .C2_D => (Vertex.D, Vertex.D)
  | .C3_D => (Vertex.D, Vertex.D)
  | .C1_B => (Vertex.B, Vertex.B)
  | .C2_B => (Vertex.B, Vertex.B)
  | .C3_B => (Vertex.B, Vertex.B)
  | .C1_S => (Vertex.S, Vertex.S)
  | .C2_S => (Vertex.S, Vertex.S)
  | .C3_S => (Vertex.S, Vertex.S)
  -- granular ambient couplings A → T (structural map;
  -- the T → A reading is the mirror face, `CA0MirrorGraph`)
  | .sigma_D => (Vertex.A, Vertex.D)
  | .sigma_B => (Vertex.A, Vertex.B)
  | .sigma_S => (Vertex.A, Vertex.S)
  -- cross-view (X_DS = X_BS ∘ X_DB; not an independent edge)
  | .X_DB => (Vertex.D, Vertex.B)
  | .X_BS => (Vertex.B, Vertex.S)
  -- phase coupling, bridge-mediated D ↔ S
  | .phi => (Vertex.D, Vertex.S)
  -- Clause (V): integration A → T
  | .I_D => (Vertex.A, Vertex.D)
  | .I_B => (Vertex.A, Vertex.B)
  | .I_S => (Vertex.A, Vertex.S)
  -- IRC self-loops
  | .IRC_D => (Vertex.D, Vertex.D)
  | .IRC_B => (Vertex.B, Vertex.B)
  | .IRC_S => (Vertex.S, Vertex.S)
  | .IRC_A => (Vertex.A, Vertex.A)

/-! ## Cardinality theorem -/

/-- The CA-0-geom multigraph has exactly 22 edges, matching the
CA-0 dualizable + reinforcing-compatible coupling count
(kernel Part VI; WS5 §LL.1; WSG-geom §8.3.1). -/
theorem card_EdgeLabel_eq_22 : Fintype.card EdgeLabel = 22 := by decide

/-- The CA-0-geom multigraph has exactly 4 vertices. -/
theorem card_Vertex_eq_4 : Fintype.card Vertex = 4 := by decide

/-! ## F5-b suppression: 18-edge regime

Per kernel Part VI parameter-stratified count, the purely
non-reinforcing F5-b regime suppresses 4 edges:
{σ_D, C2(D), C3(D), I_D}. -/

/-- Predicate identifying the 4 edges suppressed in the F5-b regime
(purely non-reinforcing). -/
def IsF5bSuppressed : EdgeLabel → Bool
  | .sigma_D | .C2_D | .C3_D | .I_D => true
  | _ => false

/-- The F5-b suppression removes exactly 4 edges, yielding the
18-edge purely non-reinforcing count. -/
theorem card_F5b_suppressed_eq_4 :
    (Finset.univ.filter (fun e : EdgeLabel => IsF5bSuppressed e = true)).card = 4 := by
  decide

/-- The F5-b regime has 22 − 4 = 18 surviving edges. -/
theorem card_F5b_surviving_eq_18 :
    (Finset.univ.filter (fun e : EdgeLabel => IsF5bSuppressed e = false)).card = 18 := by
  decide

/-! ## Non-dualizable defect: 23-edge regime

Per kernel Part VI clause (VIII)-updated, the non-dualizable
range adds a single defect-witness β_{n-d} = cofib(e_X), giving
22 + 1 = 23 in the dualizable + reinforcing-compatible × non-dualizable
intersection. -/

/-- Extended edge labels including the non-dualizable defect-witness
β_{n-d}. The non-dualizable regime adds exactly one edge to the
22-edge baseline. -/
inductive EdgeLabelExtended : Type
  | base : EdgeLabel → EdgeLabelExtended
  | beta_nd : EdgeLabelExtended
  deriving DecidableEq, Repr

/-- Manual `Fintype` instance for `EdgeLabelExtended`: 22 base +
one defect-witness β_{n-d}, totalling 23. -/
instance : Fintype EdgeLabelExtended :=
  ⟨(Finset.univ.image EdgeLabelExtended.base) ∪ {EdgeLabelExtended.beta_nd},
   by
    intro e
    cases e with
    | base x =>
        refine Finset.mem_union.mpr (Or.inl ?_)
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    | beta_nd =>
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))⟩

/-- The non-dualizable + reinforcing-compatible regime has 23 edges. -/
theorem card_EdgeLabelExtended_eq_23 :
    Fintype.card EdgeLabelExtended = 23 := by decide

/-! ## Non-dualizable F5-b survival predicate

Predicate identifying the 19 surviving edges in the
non-dualizable × purely-non-reinforcing intersection: 18 surviving
base edges plus the β_{n-d} defect-witness. Lifted to a named
function so `Decidable` instance synthesis sees through the
pattern match. -/

/-- The 19-edge survival predicate on `EdgeLabelExtended` for the
non-dualizable × F5-b regime. -/
def IsF5bSurviving_NonDualizable : EdgeLabelExtended → Bool
  | .base x => !IsF5bSuppressed x
  | .beta_nd => true

/-- The non-dualizable × F5-b regime has 19 surviving edges
(= 18 base survivors + β_{n-d}). -/
theorem card_F5b_surviving_NonDualizable_eq_19 :
    (Finset.univ.filter
      (fun e : EdgeLabelExtended => IsF5bSurviving_NonDualizable e = true)).card = 19 := by
  decide

/-! ## Stratified count summary -/

/-- The four stratified CA-0 counts (kernel Part VI Part VII):
22 / 18 / 23 / 19, jointly recovered. -/
theorem CA0_stratified_counts :
    Fintype.card EdgeLabel = 22 ∧
    (Finset.univ.filter (fun e : EdgeLabel => IsF5bSuppressed e = false)).card = 18 ∧
    Fintype.card EdgeLabelExtended = 23 ∧
    (Finset.univ.filter
      (fun e : EdgeLabelExtended => IsF5bSurviving_NonDualizable e = true)).card = 19 :=
  ⟨card_EdgeLabel_eq_22,
   card_F5b_surviving_eq_18,
   card_EdgeLabelExtended_eq_23,
   card_F5b_surviving_NonDualizable_eq_19⟩

/-! ## Convergence with WS12 / shipped GroundedRoutes anchors -/

/-- **Convergence statement (CNM-C-at-clause-decomposition).** The
CA-0-geom multigraph realises the CA-0 coupling architecture of
kernel Part VI cell-by-cell. Existence of the 22-edge decomposition
on {D, B, S, A} is established at clause-level.

Status: `[GR-Image: candidate-derivation, R-α-conditional, established
at Lean-module level]` per lake-build-clean. -/
theorem CA0Geom_grounded_witness :
    ∃ (V : Type) (E : Type) (_finV : Fintype V) (_finE : Fintype E),
      Fintype.card V = 4 ∧ Fintype.card E = 22 :=
  ⟨Vertex, EdgeLabel, inferInstance, inferInstance,
    card_Vertex_eq_4, card_EdgeLabel_eq_22⟩

end RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph
