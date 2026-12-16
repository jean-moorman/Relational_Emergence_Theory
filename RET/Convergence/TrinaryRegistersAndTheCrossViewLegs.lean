/-
Copyright (c) 2026 RET program. GPL-3.0.

# TrinaryRegistersAndTheCrossViewLegs — the three poles' registers exhibited, and the cross-view
  coupling's legs constructed on them: the retraction runs along the MIRROR edge, not the forward one

`CrossViewLegsAreASectionRetraction` derives what follows once a coupling carries a section/retraction
pair, but supplies no pair — the registers were a variable family and `X_DB`'s legs a hypothesis
discharged by typing. This module removes the hypothesis: it takes the three registers off the shipped
scope theorems and builds the pair.

**The registers are the scope theorems' own carriers**, not new objects:

  * **discrete** — `TrinaryScopeFormalization.discrete_lossy` states the pole's non-injectivity on
    `Int.fract : ℝ → ℝ`, the e-invariant residue `ℝ → ℝ/ℤ`. The register the residue *lands in* is
    `[0,1)`, and it is the register on which the reading is its own identity.
  * **bridge** — the continuous closure coordinate the bridge reads exactly (`bridge_radial_leg`
    carries the radial leg on `ℝ`; `bridge_finite_exact` is the composition law on it).
  * **spectral** — `TowerLimitOnlyScope.TowerElement`, where no finite rung determines the content
    and the whole family does.

**The pair, constructed.** `residue : ℝ → [0,1)` and `represent : [0,1) → ℝ` satisfy
`residue (represent d) = d` on the nose, so they are a `ScopeLegs`: `represent` is a section,
`residue` a retraction, and the round trip on the continuous register is `Int.fract` itself
(`roundTrip_is_fract`). It is **non-degenerate, and the witness is shipped**: `discrete_lossy` says
exactly that the retraction is not injective, which by `roundTrip_eq_id_iff_fwd_injective` is exactly
that the round trip is not the identity (`crossView_is_non_degenerate`).

**And it runs the other way from what the edge orientation suggested.** The retraction is the
*residue* — it runs from the continuous register to `[0,1)`, i.e. from the bridge to the discrete
pole, i.e. along `mirrorEndpoints X_DB = (B, D)`. The section is the representative, running
`D → B` along `endpoints X_DB = (D, B)`. So on the cross-view coupling:

  > the **forward** leg is the **section** — it identifies nothing;
  > the **mirror/return** leg is the **retraction** — it is where the identification happens.

That is the reading the rest of the substrate already carries and which the leg *naming* in
`GPNStrongReturnFlow` inverts: `outward_nonidempotent` makes the outward leg non-idempotent;
`idempotent_is_downward` puts every idempotent face on the downward leg; `gccCollapse` — the mirror
face — is the non-injective one; and `WeldIsCarryNotErasure` makes the return the operation that
*identifies*. `GPNStrongReturnFlow`'s `fwd`/`ret` are named for the radial out/return, and on the
radial both legs are invertible (`VerticalCycleThroughCouplings.verticalCycle_radial`, `×φ²` against
`×φ⁻²`), so that module's one-sidedness is a fact about its inductive presentation and does not fix
which CA-0 leg carries the retraction. This module fixes it, on the scope theorems.

**What this instance does not carry.** `Int.fract` is not additive, so this pair is a `ScopeLegs` and
not a linear `Legs`: the section/retraction content instantiates, the welding content of
`ReturnIsTheUniqueWeld` does not apply to it. The two are genuinely different requirements, and
saying so is cheaper than manufacturing a linear structure the residue does not have.

## Scope

0-sorry, no `native_decide`. Derived: the plain-function core of the legs and its three consequences;
the construction of `residue`/`represent` and their closure law; the round trip's identification with
`Int.fract`; non-degeneracy from `discrete_lossy`; and the edge orientation. Identified: that these
three carriers are *the* registers of the three poles — they are the carriers the shipped scope
theorems are stated on, and this module reads them off rather than deriving that no others would do.
The ambient's register is not supplied and is not needed for `X_DB`.
-/

import RET.Convergence.CrossViewLegsAreASectionRetraction
import RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TrinaryRegistersAndTheCrossViewLegs

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)
open RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization
  (discrete_lossy discrete_undetermines)

/-! ## §1 — the plain-function core of a coupling's legs

`CrossViewLegsAreASectionRetraction.Legs` asks for linear maps because its §2 builds the welding
object. The section/retraction content needs no algebra at all, and the registers below do not carry
any, so it is separated out here. -/

/-- A coupling's **two legs** as plain maps: out, back, and the closure law. -/
structure ScopeLegs (Src Tgt : Type*) where
  fwd : Src → Tgt
  ret : Tgt → Src
  closes : ∀ y, fwd (ret y) = y

/-- Every linear pair is one of these; the algebra is extra structure, not part of the law. -/
def ofLinear {𝕜 Src Tgt : Type*} [Field 𝕜] [AddCommGroup Src] [Module 𝕜 Src]
    [AddCommGroup Tgt] [Module 𝕜 Tgt]
    (L : CrossViewLegsAreASectionRetraction.Legs 𝕜 Src Tgt) : ScopeLegs Src Tgt :=
  ⟨L.fwd, L.ret, L.closes⟩

variable {Src Tgt : Type*}

theorem ret_injective (L : ScopeLegs Src Tgt) : Function.Injective L.ret := by
  intro a b h; rw [← L.closes a, ← L.closes b, h]

theorem fwd_surjective (L : ScopeLegs Src Tgt) : Function.Surjective L.fwd :=
  fun y => ⟨L.ret y, L.closes y⟩

/-- The **round trip at the source**. -/
def roundTrip (L : ScopeLegs Src Tgt) (x : Src) : Src := L.ret (L.fwd x)

theorem roundTrip_idempotent (L : ScopeLegs Src Tgt) (x : Src) :
    roundTrip L (roundTrip L x) = roundTrip L x := by
  unfold roundTrip; rw [L.closes]

/-- **The round trip is the identity exactly when nothing is identified.** -/
theorem roundTrip_eq_id_iff_fwd_injective (L : ScopeLegs Src Tgt) :
    (∀ x, roundTrip L x = x) ↔ Function.Injective L.fwd := by
  constructor
  · intro h a b hab
    rw [← h a, ← h b]; unfold roundTrip; rw [hab]
  · intro h x
    exact h (by unfold roundTrip; rw [L.closes])

/-! ## §2 — the three registers, off the scope theorems -/

/-- The **discrete register**: where the e-invariant residue lands. `discrete_lossy` is stated on
`Int.fract`, whose image is exactly this. -/
abbrev DiscreteRegister : Type := ↥(Set.Ico (0 : ℝ) 1)

/-- The **bridge register**: the continuous closure coordinate, on which the bridge's composition law
is exact (`bridge_radial_leg` carries the radial leg here). -/
abbrev BridgeRegister : Type := ℝ

/-- The **spectral register**: the tower on which no finite rung determines the content. -/
abbrev SpectralRegister : Type :=
  RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.TowerElement

/-- The spectral register is limit-only, cited on its own carrier: at every rung two distinct
elements read alike. -/
theorem spectral_register_is_limit_only (k : ℕ) :
    ∃ x y : SpectralRegister, x ≠ y ∧ x.view k = y.view k :=
  RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.no_rung_determines k

/-! ## §3 — the cross-view legs, constructed -/

/-- The **retraction**: the e-invariant residue, from the continuous register into the discrete one. -/
noncomputable def residue (x : BridgeRegister) : DiscreteRegister :=
  ⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x⟩

/-- The **section**: the canonical representative, from the discrete register back into the
continuous one. -/
def represent (d : DiscreteRegister) : BridgeRegister := (d : ℝ)

/-- **The closure law holds on the nose.** Reducing a canonical representative returns it. -/
theorem residue_represent (d : DiscreteRegister) : residue (represent d) = d := by
  apply Subtype.ext
  exact Int.fract_eq_self.mpr ⟨d.2.1, d.2.2⟩

/-- **The cross-view coupling's legs, constructed** — no longer a hypothesis discharged by typing. -/
noncomputable def crossViewLegs : ScopeLegs BridgeRegister DiscreteRegister :=
  ⟨residue, represent, residue_represent⟩

/-- **The round trip on the continuous register is the residue itself.** -/
theorem roundTrip_is_fract (x : BridgeRegister) : roundTrip crossViewLegs x = Int.fract x := rfl

/-- **The retraction is not injective** — the shipped `discrete_lossy`, transported to the leg. -/
theorem residue_not_injective : ¬ Function.Injective residue := by
  intro h
  refine discrete_lossy ?_
  intro a b hab
  exact h (Subtype.ext hab)

/-- **The instance is non-degenerate, and the witness is shipped.** The round trip is not the
identity, which by `roundTrip_eq_id_iff_fwd_injective` is exactly the discrete pole's lossiness. So
this is a genuine section/retraction pair and not an isomorphism wearing the name. -/
theorem crossView_is_non_degenerate : ¬ (∀ x, roundTrip crossViewLegs x = x) := by
  intro h
  exact residue_not_injective ((roundTrip_eq_id_iff_fwd_injective crossViewLegs).mp h)

/-- **What the round trip identifies is exactly what the discrete pole undetermines**: a whole
closure apart, read alike. This is `discrete_undetermines` as a statement about the legs. -/
theorem roundTrip_identifies_one_closure (x : BridgeRegister) :
    roundTrip crossViewLegs (x + 1) = roundTrip crossViewLegs x ∧ x + 1 ≠ x := by
  rw [roundTrip_is_fract, roundTrip_is_fract]
  exact discrete_undetermines x

/-! ## §4 — the orientation: the retraction runs along the mirror edge -/

/-- **The retraction runs from the bridge register to the discrete one**, hence along
`mirrorEndpoints X_DB = (B, D)`; the section runs the other way, along `endpoints X_DB = (D, B)`.
So on the cross-view coupling the forward leg is the section and the return leg is the retraction —
the identification happens on the mirror face. -/
theorem retraction_runs_along_the_mirror_edge :
    endpoints EdgeLabel.X_DB = (Vertex.D, Vertex.B) ∧
    mirrorEndpoints EdgeLabel.X_DB = (Vertex.B, Vertex.D) ∧
    (∀ x : BridgeRegister, crossViewLegs.fwd x = residue x) ∧
    (∀ d : DiscreteRegister, crossViewLegs.ret d = represent d) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## §5 — capstone -/

/-- **The three registers are exhibited and the cross-view legs are constructed on them.**

(i) The registers are the scope theorems' own carriers: the residue's image, the continuous closure
coordinate, and the tower on which no finite rung determines.
(ii) `residue` and `represent` satisfy the closure law on the nose, so they are a genuine
section/retraction pair.
(iii) The pair is non-degenerate, witnessed by the shipped `discrete_lossy`: the round trip is not
the identity, and what it identifies is exactly one closure.
(iv) The retraction runs from the bridge register into the discrete one — along the mirror edge —
so the forward leg is the section and the return leg is the retraction. -/
theorem trinary_registers_and_the_cross_view_legs :
    (∀ d : DiscreteRegister, residue (represent d) = d) ∧
    (∀ x : BridgeRegister, roundTrip crossViewLegs x = Int.fract x) ∧
    (¬ Function.Injective residue) ∧
    (¬ (∀ x, roundTrip crossViewLegs x = x)) ∧
    (∀ x : BridgeRegister, roundTrip crossViewLegs (x + 1) = roundTrip crossViewLegs x) ∧
    (endpoints EdgeLabel.X_DB = (Vertex.D, Vertex.B) ∧
      mirrorEndpoints EdgeLabel.X_DB = (Vertex.B, Vertex.D)) :=
  ⟨residue_represent, roundTrip_is_fract, residue_not_injective, crossView_is_non_degenerate,
   fun x => (roundTrip_identifies_one_closure x).1, ⟨rfl, rfl⟩⟩

/-! ## Axiom footprint -/

#print axioms ret_injective
#print axioms fwd_surjective
#print axioms roundTrip_idempotent
#print axioms roundTrip_eq_id_iff_fwd_injective
#print axioms spectral_register_is_limit_only
#print axioms residue_represent
#print axioms roundTrip_is_fract
#print axioms residue_not_injective
#print axioms crossView_is_non_degenerate
#print axioms roundTrip_identifies_one_closure
#print axioms retraction_runs_along_the_mirror_edge
#print axioms trinary_registers_and_the_cross_view_legs

end RET.Convergence.TrinaryRegistersAndTheCrossViewLegs
