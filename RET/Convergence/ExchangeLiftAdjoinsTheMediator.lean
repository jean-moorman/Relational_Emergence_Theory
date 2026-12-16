/-
Copyright (c) 2026 RET program. GPL-3.0.

# ExchangeLiftAdjoinsTheMediator — the closure cycle's exchange and the trinary's scope exchange are
  ONE reflection about the mediator, presented on two carriers; the coarse carrier omits the
  mediator and therefore shows the exchange as fixed-point-free, and adjoining the mediator — which
  no register may host — restores exactly one fixed point, the bridge

## What this closes

Two shipped statements identify the discrete↔spectral exchange with two different maps, and neither
composes with the other:

* `DualScopeIsTheRegisterExchange.duality_realizes_the_discrete_spectral_exchange` — the exchange is
  `dualScope`, which swaps the two poles and **fixes** the bridge scope
  (`dualScope_fixes_only_the_bridge`);
* `BridgeIsTheSelfDualBody` — the exchange is the closure cycle's register half-turn, which is
  **fixed-point-free** (`no_corner_selfDual_derived`).

An exchange with a fixed point and an exchange without one are not obviously the same object, and
`faces_coordinatise` proves the cycle's two binaries are genuinely independent, so they are not
trivially the same map either.

They are the same object, and the difference is a **lift artifact** of exactly the kind
`WeldSetIsTheFixedLocus.open_axis_sees_only_one` records for the level's weld presentations: *the
single fixed point of the open axis is the cover artifact.* Here it runs the other way — the fixed point is **absent** from the
coarse presentation — and the mechanism is the same one.

## The derivation

**1. Both exchanges are the same reflection.** `ClosureCycleIsRegisterTyped` proves the flex acts on
the scale address as `a ↦ ½ − a`, which is the reflection about `¼` (`reflAbout (1/4)`). Placing the
three scopes on the line so that the two poles sit at the presentation lattice's points `{0, ½}`,
`dualScope` acts as **the same** `reflAbout (1/4)` (`scope_exchange_is_the_reflection`). One
reflection, two carriers.

**2. The bridge's coordinate is not chosen.** `bridge_position_is_forced`: *any* placement carrying
`dualScope` to a reflection with the poles pinned at `0` and `½` must put the centre at `¼` **and**
the bridge there. Nothing about `¼` is written down — the bridge is where the exchange's fixed point
has to be, and the mediator is where the two poles put it.

**3. The two carriers differ by exactly the mediator.** The corners realise `{0, ½}`
(`addr_mem`), the scopes realise `{0, ¼, ½}`, and
`cornerLattice_is_scopeLattice_without_the_mediator` states the difference is the one point.

**4. So the fixed point appears exactly when the mediator is present** — general, over any subset of
the line (`fixed_point_iff_centre_present`). The corner presentation shows the exchange as
fixed-point-free **because** `¼` is off its lattice; that is
`ClosureCycleIsRegisterTyped.flexOp_fixedPointFree_derived` re-derived as an instance of a criterion
rather than as a fact about four corners.

**5. And the omission is forced, not incidental.** `MutualForcingNoSelfMediation` proves no register
hosts the weld of its own binary: `¼ ∉ ½ℤ` (`quarter_off_presentation_lattice`), and the mediator is
hosted one register over as `√φ = scaleAddress ¼`, irrational. So the coarse presentation *cannot*
contain its own exchange's fixed point, and the two presentations *must* differ in this way.

**6. The coarse carrier cannot distinguish the exchange from its own half-turn.** In the address
coordinate the dual half-turn acts as the **identity** (`dualOp_preserves_addr`), so the flex and the
twist induce the *same* map (`coarse_presentation_sees_one_exchange`): the cycle's Klein four-group is
presented there as a single `ℤ/2`. That is why one shipped module attributes the exchange to the
register half-turn and the other to the scope reflection — in the presentation where the exchange is
visible, the two differ by a map that presentation cannot see.

## Honest scope

F (0-sorry, no `native_decide`, this module): the reflection and its unique fixed point; the general
appearance criterion over an arbitrary subset of the line; both intertwinings; the forcing of the
centre and of the bridge's coordinate from the two pole pins; the two lattices and their difference;
the fixed-point-freeness of the corner presentation re-derived from the criterion; the invisibility
of the dual half-turn in the address coordinate and the resulting indistinguishability of flex and
twist there; and the re-exported forcing that the mediator is off the lattice and hosted one register
over.

NOT claimed: that `flexOp` and `dualOp` are the same map on `Corner` — they are not
(`commuting_square` and `faces_coordinatise` keep them independent). What is proved is that each is
the mediator-reflection *in the coordinate that sees it*, and that the coarse coordinate sees only
one of them.

NOT claimed: any register naming. Whether the address coordinate is called radial or isometric is
not used anywhere below; `ClosureCycleIsRegisterTyped`'s own scope note records that naming as
applied rather than proved, and nothing here depends on it.

IDENTIFIED (named): that `scopeAddr` places the two poles at the presentation lattice's points. The
*bridge's* coordinate is then forced (§3), and the pole placement is the input — it is the statement
that the scope exchange's two poles are the two weld presentations, which sit at `s = 0` and
`s = ½` on the scale axis (`GenerationWeldReflection.one_weld_two_presentations`); this module does
not re-derive that.

No domain term occurs in any theorem.
-/

import RET.Neuro.DualScopeIsTheRegisterExchange
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ExchangeLiftAdjoinsTheMediator

open RET.Convergence.JitterbugHalfSystolePassage (Corner flexOp dualOp twistOp)
open RET.Convergence.ClosureCycleIsRegisterTyped
  (addr addr_mem dualOp_preserves_addr flexOp_is_reflection_about_the_quarter
   no_corner_at_the_quarter flexOp_fixedPointFree_derived)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Neuro.DualScopeIsTheRegisterExchange
  (dualScope dualScope_involutive dualScope_swaps_the_poles dualScope_fixes_only_the_bridge
   duality_realizes_the_discrete_spectral_exchange)

/-! ## §1 — the reflection, and where its fixed point can be -/

/-- The **reflection of a coordinate about a centre**. -/
def reflAbout (m a : ℝ) : ℝ := 2 * m - a

theorem reflAbout_involutive (m a : ℝ) : reflAbout m (reflAbout m a) = a := by
  unfold reflAbout; ring

/-- **F — a reflection has exactly one fixed point, and it is the centre.** -/
theorem reflAbout_fixed_iff (m a : ℝ) : reflAbout m a = a ↔ a = m := by
  unfold reflAbout
  constructor <;> intro h <;> linarith

/-- **F — so on a carrier missing the centre the reflection fixes nothing.** -/
theorem no_fixed_point_off_centre {m : ℝ} {S : Set ℝ} (h : m ∉ S) :
    ∀ a ∈ S, reflAbout m a ≠ a := by
  intro a ha hfix
  exact h ((reflAbout_fixed_iff m a).mp hfix ▸ ha)

/-- **F — THE APPEARANCE CRITERION.** A reflection exhibits a fixed point on a carrier **exactly
when** that carrier contains the centre. General, over any subset of the line: whether the exchange
looks fixed-point-free is a property of the presentation, not of the exchange. -/
theorem fixed_point_iff_centre_present (m : ℝ) (S : Set ℝ) :
    (∃ a ∈ S, reflAbout m a = a) ↔ m ∈ S := by
  constructor
  · rintro ⟨a, ha, hfix⟩
    exact (reflAbout_fixed_iff m a).mp hfix ▸ ha
  · intro hm
    exact ⟨m, hm, (reflAbout_fixed_iff m m).mpr rfl⟩

/-- The reflection about the mediator, in the form the shipped corner theorem states it. -/
theorem reflAbout_quarter (a : ℝ) : reflAbout (1 / 4) a = 1 / 2 - a := by
  unfold reflAbout; ring

/-! ## §2 — the coarse presentation: the corner carrier -/

/-- The **presentation lattice**: the two points the corners realise. -/
def cornerLattice : Set ℝ := {0, 1 / 2}

theorem addr_mem_lattice (c : Corner) : addr c ∈ cornerLattice := by
  rcases addr_mem c with h | h <;> rw [h] <;> norm_num [cornerLattice]

/-- **F — THE CORNER EXCHANGE IS THE REFLECTION ABOUT THE MEDIATOR.** The shipped
`flexOp_is_reflection_about_the_quarter`, stated in the reflection's own vocabulary. -/
theorem corner_exchange_is_the_reflection (c : Corner) :
    addr (flexOp c) = reflAbout (1 / 4) (addr c) := by
  rw [reflAbout_quarter]
  exact flexOp_is_reflection_about_the_quarter c

/-- **F — the mediator is off the presentation lattice.** -/
theorem mediator_off_cornerLattice : (1 / 4 : ℝ) ∉ cornerLattice := by
  norm_num [cornerLattice]

/-- **F — hence the coarse presentation shows the exchange as fixed-point-free**, and this is now an
instance of the general criterion rather than a fact about four corners. -/
theorem corner_exchange_is_fixed_point_free (c : Corner) : addr (flexOp c) ≠ addr c := by
  rw [corner_exchange_is_the_reflection]
  exact no_fixed_point_off_centre mediator_off_cornerLattice (addr c) (addr_mem_lattice c)

/-- **F (re-exported) — and the shipped corner-level statement agrees.** -/
theorem shipped_corner_fixed_point_freeness (c : Corner) : flexOp c ≠ c :=
  flexOp_fixedPointFree_derived c

/-! ## §3 — the fine presentation: the scope carrier, with the bridge's coordinate FORCED -/

/-- A **placement of the three scopes on the line**, with the two poles at the presentation
lattice's points. The bridge's coordinate is not chosen here — `bridge_position_is_forced` shows any
placement with those two pins must put it at the mediator. -/
noncomputable def scopeAddr : Scope → ℝ
  | .lossy => 0
  | .finiteExact => 1 / 4
  | .limitOnly => 1 / 2

theorem scopeAddr_lossy : scopeAddr Scope.lossy = 0 := rfl
theorem scopeAddr_bridge : scopeAddr Scope.finiteExact = 1 / 4 := rfl
theorem scopeAddr_limitOnly : scopeAddr Scope.limitOnly = 1 / 2 := rfl

/-- **F — THE SCOPE EXCHANGE IS THE SAME REFLECTION.** `dualScope` acts on the placement as
`reflAbout (1/4)` — the very map the corner exchange induces on the address. -/
theorem scope_exchange_is_the_reflection (s : Scope) :
    scopeAddr (dualScope s) = reflAbout (1 / 4) (scopeAddr s) := by
  cases s
  · show (1 / 2 : ℝ) = reflAbout (1 / 4) 0
    rw [reflAbout_quarter]; norm_num
  · show (1 / 4 : ℝ) = reflAbout (1 / 4) (1 / 4)
    rw [reflAbout_quarter]; norm_num
  · show (0 : ℝ) = reflAbout (1 / 4) (1 / 2)
    rw [reflAbout_quarter]; norm_num

/-- **F — THE BRIDGE'S COORDINATE IS FORCED, AND SO IS THE CENTRE.** Any placement of the three
scopes that carries the shipped exchange to *a* reflection, and puts the two poles at the
presentation lattice's points, must put the centre at the mediator **and** the bridge exactly there.

Two pins and the exchange determine the third point. Nothing about `¼` is written down: it is where
the exchange's fixed point has to be, and the bridge is the scope that sits at it. -/
theorem bridge_position_is_forced (f : Scope → ℝ) (m : ℝ)
    (hint : ∀ s : Scope, f (dualScope s) = reflAbout m (f s))
    (h0 : f Scope.lossy = 0) (h1 : f Scope.limitOnly = 1 / 2) :
    m = 1 / 4 ∧ f Scope.finiteExact = 1 / 4 := by
  have hl : f Scope.limitOnly = reflAbout m (f Scope.lossy) := hint Scope.lossy
  rw [h0, h1] at hl
  have hm : m = 1 / 4 := by
    unfold reflAbout at hl; linarith
  refine ⟨hm, ?_⟩
  have hb : f Scope.finiteExact = reflAbout m (f Scope.finiteExact) := hint Scope.finiteExact
  have hfix := (reflAbout_fixed_iff m (f Scope.finiteExact)).mp hb.symm
  rw [hm] at hfix
  exact hfix

/-- The **completed lattice**: the three points the scopes realise. -/
def scopeLattice : Set ℝ := {0, 1 / 4, 1 / 2}

theorem scopeAddr_mem_lattice (s : Scope) : scopeAddr s ∈ scopeLattice := by
  cases s <;> norm_num [scopeLattice, scopeAddr]

theorem mediator_in_scopeLattice : (1 / 4 : ℝ) ∈ scopeLattice := by
  norm_num [scopeLattice]

/-! ## §4 — THE LIFT: the two carriers differ by exactly the mediator -/

/-- **F — the coarse lattice IS the completed one with the mediator removed.** The two presentations
differ in one point, and it is the exchange's centre. -/
theorem cornerLattice_is_scopeLattice_without_the_mediator (a : ℝ) :
    a ∈ cornerLattice ↔ (a ∈ scopeLattice ∧ a ≠ (1 / 4 : ℝ)) := by
  simp only [cornerLattice, scopeLattice, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by norm_num⟩
    · exact ⟨Or.inr (Or.inr rfl), by norm_num⟩
  · rintro ⟨(rfl | rfl | rfl), hne⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact Or.inr rfl

/-- **F — adjoining the mediator to the coarse lattice gives the completed one.** -/
theorem adjoining_the_mediator : insert (1 / 4 : ℝ) cornerLattice = scopeLattice := by
  unfold cornerLattice scopeLattice
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **F — THE APPEARANCE, ON THE TWO CARRIERS.** The same reflection has no fixed point on the
coarse lattice and exactly one on the completed lattice, and the criterion of §1 says why in one
word: the mediator. -/
theorem the_fixed_point_appears_exactly_at_the_mediator :
    (¬ ∃ a ∈ cornerLattice, reflAbout (1 / 4) a = a) ∧
    (∃ a ∈ scopeLattice, reflAbout (1 / 4) a = a) := by
  constructor
  · rw [fixed_point_iff_centre_present]
    exact mediator_off_cornerLattice
  · rw [fixed_point_iff_centre_present]
    exact mediator_in_scopeLattice

/-- **F — and the fixed point is the bridge.** The scope that sits at the mediator is exactly the
scope `dualScope` fixes. -/
theorem the_fixed_scope_is_at_the_mediator :
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) ∧
    scopeAddr Scope.finiteExact = 1 / 4 :=
  ⟨dualScope_fixes_only_the_bridge, rfl⟩

/-! ## §5 — the omission is FORCED: no register hosts its own mediator -/

/-- **F (re-exported) — the mediator is off the presentation lattice**, which is the arithmetic form
of the coarse carrier's omission. -/
theorem the_mediator_is_off_the_presentation_lattice :
    ¬ ∃ n : ℤ, (1 / 4 : ℝ) = (n : ℝ) / 2 :=
  RET.Convergence.MutualForcingNoSelfMediation.quarter_off_presentation_lattice

/-- **F (re-exported) — and it is hosted one register over**, as the quarter-systole `√φ`, which is
irrational. So the coarse presentation cannot contain its own exchange's fixed point: the two
presentations *must* differ in exactly the way §4 records. -/
theorem the_mediator_is_hosted_one_register_over :
    Real.sqrt RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
      = RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.scaleAddress
          (1 / 4) ∧
    Irrational (Real.sqrt
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi) :=
  ⟨RET.Convergence.MutualForcingNoSelfMediation.isometric_mediator_is_quarter_systole,
   RET.Convergence.MutualForcingNoSelfMediation.sqrt_phi_irrational⟩

/-! ## §6 — why the coarse carrier attributes the exchange to the other half-turn -/

/-- **F — THE OTHER HALF-TURN IS INVISIBLE IN THIS COORDINATE, AND THEREFORE THE FLEX AND THE TWIST
INDUCE THE SAME MAP.** The dual acts on the address as the identity, so the flex and its composite
with the dual are indistinguishable there: the cycle's Klein four-group is presented on the address
as a single `ℤ/2`.

This is why one shipped module attributes the discrete↔spectral exchange to the register half-turn
and another to the scope reflection. In the presentation where the exchange is visible at all, the
two candidates differ by a map that presentation cannot see. -/
theorem coarse_presentation_sees_one_exchange (c : Corner) :
    addr (dualOp c) = addr c ∧
    addr (flexOp c) = reflAbout (1 / 4) (addr c) ∧
    addr (twistOp c) = reflAbout (1 / 4) (addr c) := by
  refine ⟨dualOp_preserves_addr c, corner_exchange_is_the_reflection c, ?_⟩
  show addr (flexOp (dualOp c)) = reflAbout (1 / 4) (addr c)
  rw [corner_exchange_is_the_reflection, dualOp_preserves_addr]

/-- **F — and the two are genuinely different maps on the cycle**, so the indistinguishability is a
property of the coordinate rather than an identity of maps. -/
theorem flex_and_twist_differ_on_the_cycle : flexOp Corner.equilibriumPrimal ≠
    twistOp Corner.equilibriumPrimal := by decide

/-! ## §7 — the content the two presentations carry -/

/-- **F (re-exported) — the scope exchange swaps the two poles and fixes the bridge.** -/
theorem the_scope_exchange_content :
    (dualScope Scope.lossy = Scope.limitOnly ∧ dualScope Scope.limitOnly = Scope.lossy) ∧
    (∀ s : Scope, dualScope (dualScope s) = s) :=
  ⟨dualScope_swaps_the_poles, dualScope_involutive⟩

/-- **F (re-exported) — and it is the discrete↔spectral exchange**, on the shipped skeleton. -/
theorem the_exchange_is_discrete_spectral :
    dualScope
        (RET.Neuro.ScopeIsIndexedByTheVertex.scopeAt
          RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D)
      = RET.Neuro.ScopeIsIndexedByTheVertex.scopeAt
          RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.S ∧
    dualScope
        (RET.Neuro.ScopeIsIndexedByTheVertex.scopeAt
          RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.S)
      = RET.Neuro.ScopeIsIndexedByTheVertex.scopeAt
          RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D :=
  ⟨duality_realizes_the_discrete_spectral_exchange.1,
   duality_realizes_the_discrete_spectral_exchange.2.1⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — one exchange, two presentations, differing by the mediator.**

(i) A reflection has exactly one fixed point and it is the centre, so a reflection exhibits a fixed
point on a carrier **exactly when** the carrier contains the centre — general, over any subset of the
line.
(ii) The corner exchange acts on the scale address as `reflAbout (1/4)`, and the scope exchange acts
on the scope placement as the *same* map.
(iii) The bridge's coordinate is not chosen: two pole pins plus the exchange force the centre to the
mediator and the bridge onto it.
(iv) The corners realise `{0, ½}` and the scopes `{0, ¼, ½}` — the two carriers differ by exactly the
mediator — so the exchange is fixed-point-free on the one and has exactly one fixed point on the
other, by the criterion and for that reason.
(v) The omission is forced: the mediator is off the presentation lattice and hosted one register
over, so no register may contain its own exchange's fixed point.
(vi) And the coarse coordinate cannot distinguish the exchange from its composite with the invisible
half-turn — the flex and the twist induce one map on the address while differing on the cycle. -/
theorem exchange_lift_adjoins_the_mediator :
    (∀ m a : ℝ, reflAbout m a = a ↔ a = m) ∧
    (∀ (m : ℝ) (S : Set ℝ), (∃ a ∈ S, reflAbout m a = a) ↔ m ∈ S) ∧
    (∀ c : Corner, addr (flexOp c) = reflAbout (1 / 4) (addr c)) ∧
    (∀ s : Scope, scopeAddr (dualScope s) = reflAbout (1 / 4) (scopeAddr s)) ∧
    (∀ (f : Scope → ℝ) (m : ℝ), (∀ s : Scope, f (dualScope s) = reflAbout m (f s)) →
      f Scope.lossy = 0 → f Scope.limitOnly = 1 / 2 →
      m = 1 / 4 ∧ f Scope.finiteExact = 1 / 4) ∧
    (∀ a : ℝ, a ∈ cornerLattice ↔ (a ∈ scopeLattice ∧ a ≠ (1 / 4 : ℝ))) ∧
    ((¬ ∃ a ∈ cornerLattice, reflAbout (1 / 4) a = a) ∧
      (∃ a ∈ scopeLattice, reflAbout (1 / 4) a = a)) ∧
    (∀ s : Scope, dualScope s = s ↔ s = Scope.finiteExact) ∧
    (¬ ∃ n : ℤ, (1 / 4 : ℝ) = (n : ℝ) / 2) ∧
    (∀ c : Corner, addr (dualOp c) = addr c ∧
      addr (flexOp c) = reflAbout (1 / 4) (addr c) ∧
      addr (twistOp c) = reflAbout (1 / 4) (addr c)) :=
  ⟨reflAbout_fixed_iff,
   fixed_point_iff_centre_present,
   corner_exchange_is_the_reflection,
   scope_exchange_is_the_reflection,
   fun f m hint h0 h1 => bridge_position_is_forced f m hint h0 h1,
   cornerLattice_is_scopeLattice_without_the_mediator,
   the_fixed_point_appears_exactly_at_the_mediator,
   dualScope_fixes_only_the_bridge,
   the_mediator_is_off_the_presentation_lattice,
   coarse_presentation_sees_one_exchange⟩

/-! ## Axiom footprint -/

#print axioms reflAbout_fixed_iff
#print axioms no_fixed_point_off_centre
#print axioms fixed_point_iff_centre_present
#print axioms corner_exchange_is_the_reflection
#print axioms mediator_off_cornerLattice
#print axioms corner_exchange_is_fixed_point_free
#print axioms scope_exchange_is_the_reflection
#print axioms bridge_position_is_forced
#print axioms cornerLattice_is_scopeLattice_without_the_mediator
#print axioms adjoining_the_mediator
#print axioms the_fixed_point_appears_exactly_at_the_mediator
#print axioms the_fixed_scope_is_at_the_mediator
#print axioms the_mediator_is_off_the_presentation_lattice
#print axioms the_mediator_is_hosted_one_register_over
#print axioms coarse_presentation_sees_one_exchange
#print axioms flex_and_twist_differ_on_the_cycle
#print axioms the_exchange_is_discrete_spectral
#print axioms exchange_lift_adjoins_the_mediator

end RET.Convergence.ExchangeLiftAdjoinsTheMediator
