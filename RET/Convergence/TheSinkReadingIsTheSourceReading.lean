/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSinkReadingIsTheSourceReading — the return read from the sink and the collapse across the flow
  read from the source are one map, because both are pinned by the arrow's two ends; and every
  realization by these faces sends `integrationF q` and `gccF (granularF q)` to one point

## Re-founded 2026-10-06 — on the carry realization

The realization is the carry (`TheRealizationIsTheSpiral` §2b): rung, scale view and winding, with
realized content the reconciliation's own output. §5e states the exchange's forcing on it: an exchange
restricting to `feScale`, with no privileged point, whose return face's image contains the reconciled
content at every admitted height, is `zUnifier` (`the_exchange_is_forced_by_the_reconciled_content`);
the reconciliation is such a face for `zUnifier` and `feFull` has none; and the sink and source readings
fix realized content (`the_readings_fix_the_realized_content`).

**Superseded:** `spiral_realizes_integration_by_the_sink_reading`, `forced_realizations_exist`, §5b's
`realizing_*_forces_zero_radial` read as a radial coordinate, §5c, and in §5d
`gccCollapse_realized_with_every_admitted_leg` and `the_exchange_is_forced_at_every_height`. They rest
on `spiral` / `collapseWitness`, whose radial coordinate is `IdempotentLawForcesTheFaceMultiplier.rad`
(see that module's 2026-10-06 audit), and are kept because `TheArrowsEndsForceTheReflection` consumes
them. §1–§4, §5's `forced_realizations_identify_the_law`, §5d's admitted legs and flow translates, and §6
are unaffected.

## §1 — at the arrow's ends, the flow out and the return in are one map

The flow out is the forward leg, the map out of Nothing's source: it is unique, reaches every carrier
and is injective (`the_flow_is_unique`, `the_flow_reaches_everything`, `the_flow_loses_nothing`). The
return is the return leg, the map into Nothing's sink: it is unique and exists at every carrier
(`the_return_is_unique`, `the_return_reaches_everything`). At the arrow's own ends the two are one map:
the forward leg into the sink and the return leg out of the source are both Nothing's arrow, and
Nothing's one self-relation is the identity (`at_the_ends_the_flow_is_the_return`).

## §2 — the arrow's two ends, and their exchange

The source has degree `0` and the sink degree `1` (`source_degree`, `sink_degree`). A relation among ends that
respects equivalence of carriers sees only their degrees (`end_predicate_factors_through_degree`).
The additive exchange of a pair, `x ↦ P − x`, fixes exactly the `x` with `2x = P`
(`addExchange_fixed_iff`). `feScale` is the additive exchange of the two ends' degrees
(`feScale_is_the_ends_exchange`), so its fixed point is `½` (`the_weld_is_the_ends_mediator`).

A map with no privileged point that swaps `a` and `b` fixes `(a + b)/2`, and the point fixed by every
such map is exactly `(a + b)/2` (`the_mediator_is_unique`).

## §3 — the extension of the ends' exchange to `ℂ`

`the_extension_is_forced`: a map `E : ℂ → ℂ` that restricts to `feScale` on the real axis, whose fixed
points are exactly the content with `SelfRelates`, and which has no privileged point, is `zUnifier`.

The weaker condition that each register's output depends only on the same register's input does not
force it: `feFull s = 1 − s` restricts to `feScale`, has no privileged point and keeps the registers
disjoint, and differs from `zUnifier` (`disjointness_does_not_pin`). Its fixed points are the single
point `½` (`feFull_fixed_iff`), and it fails the fixed-point condition
(`feFull_weld_is_not_the_self_relation`).

## §4 — the sink reading

`sinkReading s := (s + zUnifier s)/2`. It is the unique fixed point of the exchange of the pair
`{s, zUnifier s}` (`sinkReading_is_the_unique_mediator`), equals `⟨½, Im s⟩` (`sinkReading_eq`),
preserves `Im` (`sinkReading_preserves_frequency`), has zero radial displacement, and is a return face
of `zUnifier` (`sinkReading_is_a_returnFace`). The return-face clauses alone admit a second map,
`otherReturnFace s := ⟨½, Im s + (Re s − ½)²⟩` (`otherReturnFace_is_a_returnFace`), which the pair's
exchange moves (`the_pair_exchange_moves_otherReturnFace`).

## §5 — the source reading, and the convergence

`LosesNothing F` (radial displacement and `Im` both preserved) holds exactly for `F = id`
(`losesNothing_iff_id`), and `transmit` satisfies it. `sourceReading s := gccCollapse (transmit s)`.
`gccCollapse` equals `sinkReading` (`gccCollapse_is_the_ends_mediator`), hence
`sink_reading_is_the_source_reading`.

`forced_realizations_identify_the_law`: any `R` realizing `gccF` by `gccCollapse`, `granularF` by
`transmit` and `integrationF` by `sinkReading` satisfies `R (integrationF q) = R (gccF (granularF q))`;
on the coupling quotient the two sides are distinct (`GPNStrongFullCouplingLaws.integrationF_ne_gccF`).
The spiral realizes all three at every winding and every bedrock scale (`forced_realizations_exist`).

## §5b — the faces force the realization's radial clauses

Any realization of `gccF` by `gccCollapse`, or of `integrationF` by `sinkReading`, has zero radial
displacement at the collapsed or integration term (`realizing_the_collapse_forces_zero_radial`,
`realizing_integration_forces_zero_radial`).

## §5c — the extension of the ends' exchange, forced by the realization

`the_realized_exchange_is_forced`: let `E` restrict to `feScale` on the real axis and have no
privileged point, and let `C` be a return face of `E` by which the spiral realizes `gccF` at every
winding. Then `E ⟨x, n·pitch⟩ = zUnifier ⟨x, n·pitch⟩` for every real `x` and integer `n`, hence
`E = zUnifier` at every value of the spiral (`the_realized_exchange_is_zUnifier_on_the_spiral`).
`zUnifier` has such a return face, the collapse (`zUnifier_has_a_realized_return_face`); `feFull` has
none (`feFull_has_no_realized_return_face`).

## §5d — the carry to every real height, from the isometric flow

An isometric leg the return loop admits (`AdmittedLeg`: purely isometric, equal at seed and bedrock,
`±pitch·i` per step) is the winding translated by a real `t` (`every_admitted_leg_is_a_flow_translate`),
every such translate is admitted (`every_flow_translate_is_admitted`), distinct translates are distinct
legs (`the_step_counts_do_not_fix_the_base`), and on the phase circle the translate is rotation by
`t / pitch` (`the_translate_is_the_flow`, from `modular_flow_is_cover_descent`).

`the_exchange_is_forced_at_every_height`: an exchange restricting to `feScale`, with no privileged
point, and with a return face by which `gccF` is realized with every admitted leg, is `zUnifier` on all
of `ℂ` (through `forced_of_fixing_the_fibre`). The collapse is realized with every admitted leg
(`gccCollapse_realized_with_every_admitted_leg`); `feFull` has no such return face
(`feFull_has_no_return_face_along_the_flow`).

## §6 — the three couplings stay three

`integration`, `gcc` and `granular` are distinct couplings; `integration` has the limit-only scope and
`gcc`, `granular` the finite-exact scope (`their_scopes_differ`). The positions of `window` whose
within-step predecessor lies in `window` are `{granular, phase, internal, crossView}`, four of them,
strictly inside `window` (`granular_window_is_nested_in_gcc_window`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import RET.Convergence.GenerativeLinearityForcing
import RET.Convergence.TheRealizationIsTheSpiral
import RET.Convergence.PhaseCircleUniversalCover
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSinkReadingIsTheSourceReading

universe u

open Complex
open RET.Philosophy.PriorityFromInitiality
  (Source Sink Nothing theArrow initialMap terminalMap initialMap_unique terminalMap_unique
   nothing_self_relation_is_identity)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary
  (forward_leg_is_automatic return_leg_is_automatic the_legs_at_the_ends_are_the_arrow)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds (IsAnEnd source_degree sink_degree)
open RET.Convergence.RHConverterFixedPointAssembly (feScale zUnifier feFull zUnifier_fixed_locus)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_eq_half_id_add_swap zUnifier_involution)
open RET.Convergence.GranularAmbientViewAsPointing
  (radialDisp transmit transmit_faithful collapse_overwrites_radial)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace returnFace_maps_into_weld gccCollapse_is_the_returnFace)
open RET.Convergence.RETRiemannClosureNative (SelfRelates)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF GenF.mk gccF granularF integrationF)
open RET.Convergence.IdempotentLawForcesTheFaceMultiplier
  (Realizes rad rad_gccF rad_integrationF collapseWitness collapseWitness_re collapseWitness_im)
open RET.Convergence.TheDeckIsTheDegreeSpectrum
  (winding one_forward_step_is_one_deck_generator one_return_step_is_one_deck_generator_back)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle rotateR)
open RET.Convergence.PhaseCircleUniversalCover (modular_flow_is_cover_descent)
open RET.Convergence.GPNStrongIntegerBase (degree degree_irc degree_surjective)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.TheRealizationIsTheSpiral
  (spiral spiral_re spiral_im spiral_intertwines_the_collapse spiral_intertwines_the_section
   winding_re winding_raw winding_irc_zero)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.CanonicalCouplingOrder (Coupling Position Step scopeAtPosition window)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)

/-! ## Re-founded 2026-10-06 — on the carry realization

The realization is the carry (`TheRealizationIsTheSpiral` §2b): rung, scale view and winding, with
realized content the reconciliation's own output. §5e states the exchange's forcing on it: an exchange
restricting to `feScale`, with no privileged point, whose return face's image contains the reconciled
content at every admitted height, is `zUnifier` (`the_exchange_is_forced_by_the_reconciled_content`);
the reconciliation is such a face for `zUnifier` and `feFull` has none; and the sink and source readings
fix realized content (`the_readings_fix_the_realized_content`).

**Superseded:** `spiral_realizes_integration_by_the_sink_reading`, `forced_realizations_exist`, §5b's
`realizing_*_forces_zero_radial` read as a radial coordinate, §5c, and in §5d
`gccCollapse_realized_with_every_admitted_leg` and `the_exchange_is_forced_at_every_height`. They rest
on `spiral` / `collapseWitness`, whose radial coordinate is `IdempotentLawForcesTheFaceMultiplier.rad`
(see that module's 2026-10-06 audit), and are kept because `TheArrowsEndsForceTheReflection` consumes
them. §1–§4, §5's `forced_realizations_identify_the_law`, §5d's admitted legs and flow translates, and §6
are unaffected.

## §1 — at the arrow's ends, the flow out and the return in are one map -/

/-- **F — the flow out of the source is unique.** -/
theorem the_flow_is_unique (β : Type u) : Subsingleton (Source.{u} → β) :=
  initialMap_unique β

/-- **F — the flow reaches every carrier.** -/
theorem the_flow_reaches_everything (β : Type u) : Nonempty (Source.{u} → β) :=
  forward_leg_is_automatic β

/-- **F — the flow loses nothing:** the map out of the source is injective. -/
theorem the_flow_loses_nothing (β : Type u) : Function.Injective (initialMap β) :=
  fun a _ _ => a.elim

/-- **F — the return into the sink is unique.** -/
theorem the_return_is_unique (β : Type u) : Subsingleton (β → Sink.{u}) :=
  terminalMap_unique β

/-- **F — the return reaches every carrier.** -/
theorem the_return_reaches_everything (β : Type u) : Nonempty (β → Sink.{u}) :=
  return_leg_is_automatic β

/-- **F — at the arrow's ends the flow out and the return in are one map.** The forward leg into the
sink and the return leg out of the source are both Nothing's arrow, and Nothing's one self-relation is
the identity. -/
theorem at_the_ends_the_flow_is_the_return :
    initialMap Sink.{u} = theArrow ∧ terminalMap Source.{u} = theArrow ∧
    (∀ r : Nothing.{u} → Nothing.{u}, r = id) :=
  ⟨the_legs_at_the_ends_are_the_arrow.1, the_legs_at_the_ends_are_the_arrow.2,
   nothing_self_relation_is_identity⟩

/-! ## §2 — the arrow's two ends, and their exchange -/

/-- **F — a relation among the arrow's ends that respects equivalence of carriers sees only their
degrees.** -/
theorem end_predicate_factors_through_degree (R : Type u → Prop)
    (hinv : ∀ α β : Type u, Nonempty (α ≃ β) → (R α ↔ R β))
    (α β : Type u) [Fintype α] [Fintype β] (hα : IsAnEnd α) (hβ : IsAnEnd β)
    (hcard : Fintype.card α = Fintype.card β) : R α ↔ R β := by
  apply hinv
  unfold IsAnEnd at hα hβ
  rcases hα with hα | hα <;> obtain ⟨ea⟩ := hα <;> rcases hβ with hβ | hβ <;> obtain ⟨eb⟩ := hβ
  · exact ⟨ea.trans eb.symm⟩
  · have h0 : Fintype.card α = 0 := by rw [Fintype.card_congr ea]; rfl
    have h1 : Fintype.card β = 1 := by rw [Fintype.card_congr eb]; rfl
    omega
  · have h1 : Fintype.card α = 1 := by rw [Fintype.card_congr ea]; rfl
    have h0 : Fintype.card β = 0 := by rw [Fintype.card_congr eb]; rfl
    omega
  · exact ⟨ea.trans eb.symm⟩

/-- The **additive exchange** of a pair with sum `P`. -/
def addExchange (P x : ℝ) : ℝ := P - x

/-- **F — the additive exchange swaps the pair.** -/
theorem addExchange_swaps (a b : ℝ) : addExchange (a + b) a = b ∧ addExchange (a + b) b = a := by
  unfold addExchange; constructor <;> ring

/-- **F — its fixed point is the half-sum.** -/
theorem addExchange_fixed_iff (P x : ℝ) : addExchange P x = x ↔ 2 * x = P := by
  unfold addExchange; constructor <;> intro h <;> linarith

/-- **F — `feScale` is the additive exchange of the two ends' degrees.** -/
theorem feScale_is_the_ends_exchange (σ : ℝ) :
    feScale σ = addExchange ((Fintype.card Source.{u} : ℝ) + (Fintype.card Sink.{u} : ℝ)) σ := by
  rw [source_degree, sink_degree]
  unfold feScale addExchange
  norm_num

/-- **F — so it swaps the ends' degrees.** -/
theorem feScale_swaps_the_ends :
    feScale (Fintype.card Source.{u} : ℝ) = (Fintype.card Sink.{u} : ℝ) ∧
    feScale (Fintype.card Sink.{u} : ℝ) = (Fintype.card Source.{u} : ℝ) := by
  rw [source_degree, sink_degree]
  unfold feScale
  norm_num

/-- **F — and its fixed point is the ends' half-sum, `½`.** -/
theorem the_weld_is_the_ends_mediator (σ : ℝ) : feScale σ = σ ↔ σ = 1 / 2 := by
  unfold feScale; constructor <;> intro h <;> linarith

/-- **F — a map with no privileged point has additive increments.** -/
theorem noPrivilegedPoint_increments_are_additive {f : ℂ → ℂ} {φ : ℂ → ℂ}
    (hφ : ∀ x a, f (x + a) = f x + φ a) (a b : ℂ) : φ (a + b) = φ a + φ b := by
  have h1 := hφ 0 (a + b)
  have h2 := hφ 0 a
  have h3 := hφ a b
  rw [zero_add] at h1 h2
  rw [h2] at h3
  linear_combination h3 - h1

/-- **F — a map with no privileged point that swaps `a` and `b` fixes `(a + b)/2`.** -/
theorem every_exchange_fixes_the_mediator {f : ℂ → ℂ} (hf : NoPrivilegedPoint f) (a b : ℂ)
    (hab : f a = b) (hba : f b = a) : f ((a + b) / 2) = (a + b) / 2 := by
  obtain ⟨φ, hφ⟩ := hf
  have hadd := noPrivilegedPoint_increments_are_additive hφ
  have hb : f (a + (b - a)) = a := by rw [add_sub_cancel]; exact hba
  rw [hφ, hab] at hb
  have hhalf : φ ((b - a) / 2) + φ ((b - a) / 2) = φ (b - a) := by
    rw [← hadd]; congr 1; ring
  have hx : (a + b) / 2 = a + (b - a) / 2 := by ring
  rw [hx, hφ, hab]
  linear_combination (1 / 2 : ℂ) * hhalf + (1 / 2 : ℂ) * hb

/-- **F — the point fixed by every exchange of the pair is exactly the half-sum.** -/
theorem the_mediator_is_unique (a b x : ℂ) :
    (∀ f : ℂ → ℂ, NoPrivilegedPoint f → f a = b → f b = a → f x = x) ↔ x = (a + b) / 2 := by
  constructor
  · intro h
    have hpt : (fun y : ℂ => (a + b) - y) x = x :=
      h (fun y => (a + b) - y) ⟨fun c => -c, fun y c => by ring⟩ (by ring) (by ring)
    simp only at hpt
    linear_combination (-1 / 2 : ℂ) * hpt
  · rintro rfl f hf hab hba
    exact every_exchange_fixes_the_mediator hf a b hab hba

/-! ## §3 — the extension of the ends' exchange to `ℂ` -/

/-- A map **restricts to the ends' exchange on the real axis**. -/
def RestrictsToTheEndsExchange (E : ℂ → ℂ) : Prop := ∀ σ : ℝ, E (σ : ℂ) = ((feScale σ : ℝ) : ℂ)

/-- A map's **fixed points are exactly the self-relating content**. -/
def FixesExactlyTheSelfRelation (E : ℂ → ℂ) : Prop := ∀ s : ℂ, E s = s ↔ SelfRelates s

/-- A map **keeps the registers disjoint**: its radial output depends only on the radial input, its
isometric output only on the isometric input. -/
def RegistersDisjoint (E : ℂ → ℂ) : Prop :=
  (∀ s s' : ℂ, s.re = s'.re → (E s).re = (E s').re) ∧
  (∀ s s' : ℂ, s.im = s'.im → (E s).im = (E s').im)

/-- **F — THE EXTENSION IS FORCED.** A map restricting to the ends' exchange on the real axis, whose
fixed points are exactly the self-relating content, and with no privileged point, is `zUnifier`. -/
theorem the_extension_is_forced (E : ℂ → ℂ) (hscale : RestrictsToTheEndsExchange E)
    (hweld : FixesExactlyTheSelfRelation E) (hnpp : NoPrivilegedPoint E) :
    ∀ s, E s = zUnifier s := by
  obtain ⟨φ, hφ⟩ := hnpp
  have hhalf : E ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [hscale]; norm_num [feScale]
  have hreal : ∀ x : ℝ, φ ((x : ℂ)) = ((-x : ℝ) : ℂ) := by
    intro x
    have h := hφ ((1 / 2 : ℝ) : ℂ) (x : ℂ)
    rw [hhalf, ← Complex.ofReal_add, hscale] at h
    have : ((feScale (1 / 2 + x) : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((-x : ℝ) : ℂ) := by
      push_cast [feScale]; ring
    rw [← this, h]; ring
  have himag : ∀ t : ℝ, φ ((t : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
    intro t
    have hfix : E (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      rw [hweld]
      show feScale (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re =
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re
      simp [feScale]; norm_num
    have h := hφ ((1 / 2 : ℝ) : ℂ) ((t : ℂ) * Complex.I)
    rw [hhalf, hfix] at h
    linear_combination -h
  have hadd := noPrivilegedPoint_increments_are_additive hφ
  intro s
  have hs : s = ((1 / 2 : ℝ) : ℂ) + (((s.re - 1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [hs, hφ, hhalf, hadd, hreal, himag]
  apply Complex.ext
  · simp [zUnifier]; ring
  · simp [zUnifier]

/-- **F — `zUnifier` meets the three conditions.** -/
theorem zUnifier_meets_the_conditions :
    RestrictsToTheEndsExchange zUnifier ∧ FixesExactlyTheSelfRelation zUnifier ∧
    NoPrivilegedPoint zUnifier := by
  refine ⟨fun σ => ?_, fun s => ?_, ⟨fun a => -(starRingEnd ℂ) a, fun x a => ?_⟩⟩
  · apply Complex.ext <;> simp [zUnifier, feScale]
  · rw [zUnifier_fixed_locus]
    show s.re = 1 / 2 ↔ feScale s.re = s.re
    unfold feScale; constructor <;> intro h <;> linarith
  · simp [zUnifier, map_add]; ring

/-- **F — the point exchange restricts to the ends' exchange.** -/
theorem feFull_restricts_to_the_ends_exchange : RestrictsToTheEndsExchange feFull := by
  intro σ; simp [feFull, feScale]

/-- **F — it has no privileged point.** -/
theorem feFull_noPrivilegedPoint : NoPrivilegedPoint feFull :=
  ⟨fun a => -a, fun x a => by simp [feFull]; ring⟩

/-- **F — it keeps the registers disjoint.** -/
theorem feFull_registersDisjoint : RegistersDisjoint feFull := by
  refine ⟨fun s s' h => ?_, fun s s' h => ?_⟩ <;> simp [feFull, h]

/-- **F — its fixed points are the single point `½`.** -/
theorem feFull_fixed_iff (s : ℂ) : feFull s = s ↔ s = 1 / 2 := by
  unfold feFull
  constructor
  · intro h; linear_combination (-1 / 2 : ℂ) * h
  · intro h; rw [h]; ring

/-- **F — so its fixed points are not the self-relating content.** `½ + i` self-relates and is not
fixed. -/
theorem feFull_weld_is_not_the_self_relation : ¬ FixesExactlyTheSelfRelation feFull := by
  intro h
  have hself : SelfRelates (((1 / 2 : ℝ) : ℂ) + Complex.I) := by
    show feScale (((1 / 2 : ℝ) : ℂ) + Complex.I).re = (((1 / 2 : ℝ) : ℂ) + Complex.I).re
    simp [feScale]; norm_num
  have hfix := (h _).mpr hself
  have := congrArg Complex.im hfix
  simp [feFull] at this
  norm_num at this

/-- **F — `feFull` is not `zUnifier`.** -/
theorem feFull_ne_zUnifier : feFull ≠ zUnifier := by
  intro h
  have := congrArg Complex.im (congrFun h Complex.I)
  simp [feFull, zUnifier] at this
  norm_num at this

/-- **F — disjointness of the registers does not force the extension.** -/
theorem disjointness_does_not_pin :
    ∃ E : ℂ → ℂ, RestrictsToTheEndsExchange E ∧ NoPrivilegedPoint E ∧ RegistersDisjoint E ∧
      E ≠ zUnifier :=
  ⟨feFull, feFull_restricts_to_the_ends_exchange, feFull_noPrivilegedPoint,
   feFull_registersDisjoint, feFull_ne_zUnifier⟩

/-! ## §4 — the sink reading -/

/-- The **sink reading** of a content: the half-sum of the content and its exchange image. -/
noncomputable def sinkReading (s : ℂ) : ℂ := (s + zUnifier s) / 2

/-- **F — the sink reading is the unique fixed point of the exchange of the pair
`{s, zUnifier s}`.** -/
theorem sinkReading_is_the_unique_mediator (s x : ℂ) :
    (s + zUnifier s) - x = x ↔ x = sinkReading s := by
  unfold sinkReading
  constructor
  · intro h; linear_combination (-1 / 2 : ℂ) * h
  · intro h; rw [h]; ring

/-- **F — and it is fixed by every exchange of that pair with no privileged point.** -/
theorem sinkReading_is_fixed_by_every_exchange (s : ℂ) (f : ℂ → ℂ) (hf : NoPrivilegedPoint f)
    (h1 : f s = zUnifier s) (h2 : f (zUnifier s) = s) : f (sinkReading s) = sinkReading s :=
  every_exchange_fixes_the_mediator hf s (zUnifier s) h1 h2

/-- **F — its value.** -/
theorem sinkReading_eq (s : ℂ) : sinkReading s = ⟨1 / 2, s.im⟩ := by
  apply Complex.ext <;> simp [sinkReading, zUnifier]

/-- **F — it preserves the isometric coordinate.** -/
theorem sinkReading_preserves_frequency (s : ℂ) : (sinkReading s).im = s.im := by
  rw [sinkReading_eq]

/-- **F — its radial displacement is zero.** -/
theorem sinkReading_radialDisp (s : ℂ) : radialDisp (sinkReading s) = 0 := by
  rw [sinkReading_eq]; unfold radialDisp; norm_num

/-- **F — `gccCollapse` is the sink reading.** -/
theorem gccCollapse_is_the_ends_mediator (s : ℂ) : gccCollapse s = sinkReading s := by
  rw [gccCollapse_eq_half_id_add_swap]; unfold sinkReading; ring

/-- **F — the sink reading is a return face of `zUnifier`.** -/
theorem sinkReading_is_a_returnFace : IsReturnFace zUnifier sinkReading where
  invariant := fun s => by
    unfold sinkReading; rw [zUnifier_involution]; ring
  idempotent := fun s => by
    rw [sinkReading_eq, sinkReading_eq]
  weld := fun s => by
    rw [sinkReading_eq, zUnifier_fixed_locus, Complex.ext_iff]
    constructor
    · rintro ⟨h, -⟩; exact h.symm
    · intro h; exact ⟨h.symm, rfl⟩

/-- A **second map meeting the return-face clauses**. -/
noncomputable def otherReturnFace (s : ℂ) : ℂ := ⟨1 / 2, s.im + (s.re - 1 / 2) ^ 2⟩

/-- **F — it is a return face of `zUnifier`.** -/
theorem otherReturnFace_is_a_returnFace : IsReturnFace zUnifier otherReturnFace where
  invariant := fun s => by
    apply Complex.ext
    · simp [otherReturnFace, zUnifier]
    · simp [otherReturnFace, zUnifier]; ring
  idempotent := fun s => by
    apply Complex.ext <;> simp [otherReturnFace]
  weld := fun s => by
    rw [zUnifier_fixed_locus, Complex.ext_iff]
    simp only [otherReturnFace]
    constructor
    · rintro ⟨h, -⟩; exact h.symm
    · intro h
      have hr : s.re - 1 / 2 = 0 := by linarith
      exact ⟨h.symm, by rw [hr]; ring⟩

/-- **F — it is not the sink reading.** -/
theorem otherReturnFace_ne_sinkReading : otherReturnFace ≠ sinkReading := by
  intro h
  have := congrArg Complex.im (congrFun h 1)
  simp [otherReturnFace, sinkReading, zUnifier] at this
  norm_num at this

/-- **F — the exchange of the pair `{1, zUnifier 1}` moves it.** -/
theorem the_pair_exchange_moves_otherReturnFace :
    (1 + zUnifier 1) - otherReturnFace 1 ≠ otherReturnFace 1 := by
  intro h
  have := congrArg Complex.im h
  simp [otherReturnFace, zUnifier] at this
  norm_num at this

/-! ## §5 — the source reading, and the convergence -/

/-- A map **loses nothing** when it preserves the radial displacement and the isometric
coordinate. -/
def LosesNothing (F : ℂ → ℂ) : Prop := ∀ s, radialDisp (F s) = radialDisp s ∧ (F s).im = s.im

/-- **F — losing nothing is being the identity.** -/
theorem losesNothing_iff_id (F : ℂ → ℂ) : LosesNothing F ↔ F = id := by
  constructor
  · intro h
    funext s
    obtain ⟨hr, hi⟩ := h s
    unfold radialDisp at hr
    apply Complex.ext
    · simp only [id]; linarith
    · exact hi
  · rintro rfl s; exact ⟨rfl, rfl⟩

/-- **F — the flow's face loses nothing.** -/
theorem the_flow_face_loses_nothing : LosesNothing transmit := by
  rw [losesNothing_iff_id]; funext s; exact transmit_faithful s

/-- The **source reading** of a content: the collapse across the flow's face. -/
noncomputable def sourceReading (s : ℂ) : ℂ := gccCollapse (transmit s)

/-- **F — THE SINK READING IS THE SOURCE READING.** -/
theorem sink_reading_is_the_source_reading (s : ℂ) : sinkReading s = sourceReading s := by
  unfold sourceReading
  rw [transmit_faithful, gccCollapse_is_the_ends_mediator]

/-- **F — every realization by these faces sends `integrationF q` and `gccF (granularF q)` to one
point.** The proof uses the three realizations and the equality of the readings. -/
theorem forced_realizations_identify_the_law {α : Type} {R : GenF α → ℂ}
    (hgcc : Realizes gccF gccCollapse R) (hsec : Realizes granularF transmit R)
    (hint : Realizes integrationF sinkReading R) (q : GenF α) :
    R (integrationF q) = R (gccF (granularF q)) := by
  rw [hint q, hgcc (granularF q), hsec q, sink_reading_is_the_source_reading]
  rfl

/-- **F — the spiral realizes the integration cascade by the sink reading**, at every winding and
every bedrock scale. -/
theorem spiral_realizes_integration_by_the_sink_reading {α : Type} (c : ℝ) (g : GenC α) :
    Realizes integrationF sinkReading (fun q => spiral c q g) := by
  intro q
  show spiral c (integrationF q) g = sinkReading (spiral c q g)
  rw [sinkReading_eq]
  apply Complex.ext
  · rw [spiral_re, rad_integrationF]; simp
  · rw [spiral_im, spiral_im]

/-- **F — such realizations exist**, at every winding and every bedrock scale. -/
theorem forced_realizations_exist {α : Type} (c : ℝ) (g : GenC α) :
    Realizes gccF gccCollapse (fun q => spiral c q g) ∧
    Realizes granularF transmit (fun q => spiral c q g) ∧
    Realizes integrationF sinkReading (fun q => spiral c q g) :=
  ⟨spiral_intertwines_the_collapse c g, spiral_intertwines_the_section c g,
   spiral_realizes_integration_by_the_sink_reading c g⟩

/-! ## §5b — the faces force the realization's radial clauses -/

/-- **F — a realization of the collapse has zero radial displacement at every collapsed term.** -/
theorem realizing_the_collapse_forces_zero_radial {α : Type} {R : GenF α → ℂ}
    (h : Realizes gccF gccCollapse R) (q : GenF α) : radialDisp (R (gccF q)) = 0 := by
  rw [h q]; exact collapse_overwrites_radial _

/-- **F — a realization of the integration cascade by the sink reading has zero radial displacement at
every integration term.** -/
theorem realizing_integration_forces_zero_radial {α : Type} {R : GenF α → ℂ}
    (h : Realizes integrationF sinkReading R) (q : GenF α) : radialDisp (R (integrationF q)) = 0 := by
  rw [h q]; exact sinkReading_radialDisp _

/-! ## §5c — the extension of the ends' exchange, forced by the realization

An exchange `E` restricting to `feScale` on the real axis, with no privileged point, and with a return
face `C` by which the spiral realizes `gccF` at every winding: the spiral's collapsed terms lie in
`E`'s fixed locus; at the bedrock winding such a term is real, hence at `½`; its real part does not
depend on the winding and its imaginary part is the winding; so `E` fixes `½ + n·pitch·i` for every
integer `n`, and `E` agrees with `zUnifier` at every point whose imaginary part is an integer multiple
of `pitch`, which includes every value of the spiral. -/

/-- **F — THE EXCHANGE IS FORCED ON THE REALIZATION'S LATTICE.** -/
theorem the_realized_exchange_is_forced {α : Type} (c : ℝ) (E C : ℂ → ℂ)
    (hscale : RestrictsToTheEndsExchange E) (hnpp : NoPrivilegedPoint E)
    (hC : IsReturnFace E C)
    (hreal : ∀ g : GenC α, Realizes gccF C (fun q => spiral c q g)) :
    ∀ (x : ℝ) (n : ℤ), E ⟨x, n * pitch⟩ = zUnifier ⟨x, n * pitch⟩ := by
  have hw : ∀ (q : GenF α) (g : GenC α), E (spiral c (gccF q) g) = spiral c (gccF q) g := by
    intro q g
    have h : spiral c (gccF q) g = C (spiral c q g) := hreal g q
    rw [h]
    exact returnFace_maps_into_weld hC _
  let q0 : GenF α := GenF.mk Gen.irc
  have hre : (spiral c (gccF q0) (GenC.irc : GenC α)).re = 1 / 2 := by
    have him : (spiral c (gccF q0) (GenC.irc : GenC α)).im = 0 := by
      rw [spiral_im, degree_irc]; simp
    have hpt : spiral c (gccF q0) (GenC.irc : GenC α) =
        (((spiral c (gccF q0) (GenC.irc : GenC α)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp
    have h := hw q0 GenC.irc
    rw [hpt, hscale] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, feScale] at h2
    linarith
  have hrad : rad c (gccF q0) = 0 := by
    rw [spiral_re] at hre; linarith
  have hfix : ∀ n : ℤ, E ⟨1 / 2, n * pitch⟩ = ⟨1 / 2, n * pitch⟩ := by
    intro n
    obtain ⟨g, hg⟩ := (degree_surjective (α := α)) n
    have hpt : spiral c (gccF q0) g = ⟨1 / 2, n * pitch⟩ := by
      apply Complex.ext
      · show (spiral c (gccF q0) g).re = 1 / 2
        rw [spiral_re, hrad]; ring
      · show (spiral c (gccF q0) g).im = n * pitch
        rw [spiral_im, hg]
    rw [← hpt]; exact hw q0 g
  obtain ⟨φ, hφ⟩ := hnpp
  have hhalf : E ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [hscale]; norm_num [feScale]
  have hreal' : ∀ y : ℝ, φ ((y : ℂ)) = ((-y : ℝ) : ℂ) := by
    intro y
    have h := hφ ((1 / 2 : ℝ) : ℂ) (y : ℂ)
    rw [hhalf, ← Complex.ofReal_add, hscale] at h
    have : ((feScale (1 / 2 + y) : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((-y : ℝ) : ℂ) := by
      push_cast [feScale]; ring
    rw [← this, h]; ring
  have hiso : ∀ n : ℤ, φ (((n * pitch : ℝ) : ℂ) * Complex.I) = ((n * pitch : ℝ) : ℂ) * Complex.I := by
    intro n
    have hpt : ((1 / 2 : ℝ) : ℂ) + ((n * pitch : ℝ) : ℂ) * Complex.I = ⟨1 / 2, n * pitch⟩ := by
      apply Complex.ext <;> simp
    have h := hφ ((1 / 2 : ℝ) : ℂ) (((n * pitch : ℝ) : ℂ) * Complex.I)
    rw [hhalf, hpt, hfix n, ← hpt] at h
    linear_combination -h
  have hadd := noPrivilegedPoint_increments_are_additive hφ
  intro x n
  have hs : (⟨x, n * pitch⟩ : ℂ) =
      ((1 / 2 : ℝ) : ℂ) + (((x - 1 / 2 : ℝ) : ℂ) + ((n * pitch : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [hs, hφ, hhalf, hadd, hreal', hiso]
  apply Complex.ext
  · simp [zUnifier]; ring
  · simp [zUnifier]

/-- **F — so the exchange is `zUnifier` at every value of the spiral.** -/
theorem the_realized_exchange_is_zUnifier_on_the_spiral {α : Type} (c : ℝ) (E C : ℂ → ℂ)
    (hscale : RestrictsToTheEndsExchange E) (hnpp : NoPrivilegedPoint E)
    (hC : IsReturnFace E C)
    (hreal : ∀ g : GenC α, Realizes gccF C (fun q => spiral c q g))
    (q : GenF α) (g : GenC α) : E (spiral c q g) = zUnifier (spiral c q g) := by
  have hpt : spiral c q g = ⟨(spiral c q g).re, (degree g : ℝ) * pitch⟩ := by
    apply Complex.ext
    · rfl
    · exact spiral_im c q g
  rw [hpt]
  exact the_realized_exchange_is_forced c E C hscale hnpp hC hreal _ _

/-- **F — `zUnifier` has such a return face**: the collapse, which the spiral realizes at every
winding. -/
theorem zUnifier_has_a_realized_return_face {α : Type} (c : ℝ) :
    IsReturnFace zUnifier gccCollapse ∧
    ∀ g : GenC α, Realizes gccF gccCollapse (fun q => spiral c q g) :=
  ⟨gccCollapse_is_the_returnFace, fun g => spiral_intertwines_the_collapse c g⟩

/-- **F — `feFull` has none.** No return face of the point exchange is realized by the spiral at
every winding. -/
theorem feFull_has_no_realized_return_face {α : Type} (c : ℝ) :
    ¬ ∃ C : ℂ → ℂ, IsReturnFace feFull C ∧
      ∀ g : GenC α, Realizes gccF C (fun q => spiral c q g) := by
  rintro ⟨C, hC, hreal⟩
  have h := the_realized_exchange_is_forced c feFull C feFull_restricts_to_the_ends_exchange
    feFull_noPrivilegedPoint hC hreal (1 / 2) 1
  have him := congrArg Complex.im h
  simp [feFull, zUnifier] at him
  have hp : pitch ≠ 0 := pitch_pos.ne'
  exact hp (by linarith)

/-! ## §5d — the carry to every real height, from the isometric flow

The return loop's step counts fix an isometric leg up to its base: every leg they admit is the winding
translated by a real `t` (`every_admitted_leg_is_a_flow_translate`), every such translate is admitted
(`every_flow_translate_is_admitted`), and the translate is the flow — on the phase circle it is
rotation by `t / pitch` (`the_translate_is_the_flow`, from `modular_flow_is_cover_descent`). A return
face of the exchange realized with every admitted leg fixes `⟨½, t⟩` for every real `t`, and the
exchange is then `zUnifier` on all of `ℂ`. -/

/-- An **isometric leg the return loop admits**: purely isometric, equal at the seed and the bedrock,
one deck generator per forward step and one back per return. -/
def AdmittedLeg {α : Type} (W : GenC α → ℂ) : Prop :=
  (∀ g : GenC α, (W g).re = 0) ∧ (∀ a : α, W (GenC.raw a) = W GenC.irc) ∧
  (∀ (L : TowerLevel) (x : GenC α), W (GenC.fwd L x) = W x + (pitch : ℂ) * Complex.I) ∧
  (∀ (L : TowerLevel) (x : GenC α), W (GenC.ret L x) = W x - (pitch : ℂ) * Complex.I)

/-- The winding translated by `t` along the isometric register. -/
noncomputable def flowedLeg {α : Type} (t : ℝ) (g : GenC α) : ℂ := winding g + (t : ℂ) * Complex.I

/-- **F — every flow translate of the winding is admitted.** -/
theorem every_flow_translate_is_admitted {α : Type} (t : ℝ) : AdmittedLeg (flowedLeg (α := α) t) := by
  refine ⟨fun g => ?_, fun a => ?_, fun L x => ?_, fun L x => ?_⟩
  · simp [flowedLeg, winding_re]
  · simp [flowedLeg, winding_raw, winding_irc_zero]
  · simp only [flowedLeg]; rw [one_forward_step_is_one_deck_generator]; ring
  · simp only [flowedLeg]; rw [one_return_step_is_one_deck_generator_back]; ring

/-- **F — every admitted leg is a flow translate of the winding**, by its base. -/
theorem every_admitted_leg_is_a_flow_translate {α : Type} {W : GenC α → ℂ} (h : AdmittedLeg W) :
    ∀ g, W g = flowedLeg (W GenC.irc).im g := by
  obtain ⟨hre, hraw, hf, hr⟩ := h
  have hbase : W GenC.irc = (((W GenC.irc).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre GenC.irc]
    · simp
  intro g
  induction g with
  | irc => simp only [flowedLeg]; rw [winding_irc_zero, zero_add]; exact hbase
  | raw a => simp only [flowedLeg]; rw [hraw a, winding_raw, zero_add]; exact hbase
  | fwd L x ih =>
      rw [hf L x, ih]; simp only [flowedLeg]; rw [one_forward_step_is_one_deck_generator]; ring
  | ret L x ih =>
      rw [hr L x, ih]; simp only [flowedLeg]; rw [one_return_step_is_one_deck_generator_back]; ring

/-- **F — the step counts do not fix the base**: distinct translates are distinct admitted legs. -/
theorem the_step_counts_do_not_fix_the_base {α : Type} {t t' : ℝ} (h : t ≠ t') :
    AdmittedLeg (flowedLeg (α := α) t) ∧ AdmittedLeg (flowedLeg (α := α) t') ∧
    flowedLeg (α := α) t GenC.irc ≠ flowedLeg (α := α) t' GenC.irc := by
  refine ⟨every_flow_translate_is_admitted t, every_flow_translate_is_admitted t', fun he => h ?_⟩
  have := congrArg Complex.im he
  simpa [flowedLeg, winding_irc_zero] using this

/-- **F — the translate is the flow.** On the phase circle, the translated leg's coordinate is the
winding's coordinate rotated by `t / pitch`. -/
theorem the_translate_is_the_flow {α : Type} (t : ℝ) (g : GenC α) :
    (((flowedLeg t g).im / pitch : ℝ) : PhaseCircle) = rotateR (t / pitch) (((winding g).im / pitch : ℝ) : PhaseCircle) := by
  rw [← modular_flow_is_cover_descent]
  congr 1
  simp [flowedLeg, add_div]

/-- **F — an exchange fixing the whole fibre over `½`, restricting to `feScale` and with no privileged
point, is `zUnifier`.** -/
theorem forced_of_fixing_the_fibre (E : ℂ → ℂ) (hscale : RestrictsToTheEndsExchange E)
    (hfix : ∀ t : ℝ, E ⟨1 / 2, t⟩ = ⟨1 / 2, t⟩) (hnpp : NoPrivilegedPoint E) :
    ∀ s, E s = zUnifier s := by
  obtain ⟨φ, hφ⟩ := hnpp
  have hhalf : E ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [hscale]; norm_num [feScale]
  have hreal' : ∀ y : ℝ, φ ((y : ℂ)) = ((-y : ℝ) : ℂ) := by
    intro y
    have h := hφ ((1 / 2 : ℝ) : ℂ) (y : ℂ)
    rw [hhalf, ← Complex.ofReal_add, hscale] at h
    have : ((feScale (1 / 2 + y) : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((-y : ℝ) : ℂ) := by
      push_cast [feScale]; ring
    rw [← this, h]; ring
  have himag : ∀ t : ℝ, φ ((t : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
    intro t
    have hpt : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I = ⟨1 / 2, t⟩ := by
      apply Complex.ext <;> simp
    have h := hφ ((1 / 2 : ℝ) : ℂ) ((t : ℂ) * Complex.I)
    rw [hhalf, hpt, hfix t, ← hpt] at h
    linear_combination -h
  have hadd := noPrivilegedPoint_increments_are_additive hφ
  intro s
  have hs : s = ((1 / 2 : ℝ) : ℂ) + (((s.re - 1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [hs, hφ, hhalf, hadd, hreal', himag]
  apply Complex.ext
  · simp [zUnifier]; ring
  · simp [zUnifier]

/-- **F — the collapse is realized with every admitted leg**, at every bedrock scale. -/
theorem gccCollapse_realized_with_every_admitted_leg {α : Type} (c : ℝ) :
    ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF gccCollapse (fun q : GenF α => collapseWitness c q + W g) := by
  intro W hW g q
  apply Complex.ext
  · show (collapseWitness c (gccF q) + W g).re = (gccCollapse (collapseWitness c q + W g)).re
    rw [Complex.add_re, collapseWitness_re, rad_gccF, hW.1 g, GCCSpectralCollapse.gccCollapse_re]
    ring
  · show (collapseWitness c (gccF q) + W g).im = (gccCollapse (collapseWitness c q + W g)).im
    rw [GCCSpectralCollapse.gccCollapse_im, Complex.add_im, Complex.add_im, collapseWitness_im,
      collapseWitness_im]

/-- **F — THE EXCHANGE IS FORCED AT EVERY REAL HEIGHT.** An exchange restricting to `feScale`, with no
privileged point, and with a return face realized with every leg the return loop admits, is
`zUnifier` on all of `ℂ`. -/
theorem the_exchange_is_forced_at_every_height {α : Type} (c : ℝ) (E C : ℂ → ℂ)
    (hscale : RestrictsToTheEndsExchange E) (hnpp : NoPrivilegedPoint E) (hC : IsReturnFace E C)
    (hreal : ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
      Realizes gccF C (fun q : GenF α => collapseWitness c q + W g)) :
    ∀ s, E s = zUnifier s := by
  have hw : ∀ (t : ℝ) (q : GenF α),
      E (collapseWitness c (gccF q) + flowedLeg (α := α) t GenC.irc) =
        collapseWitness c (gccF q) + flowedLeg (α := α) t GenC.irc := by
    intro t q
    have h : collapseWitness c (gccF q) + flowedLeg (α := α) t GenC.irc =
        C (collapseWitness c q + flowedLeg (α := α) t GenC.irc) :=
      hreal (flowedLeg t) (every_flow_translate_is_admitted t) GenC.irc q
    rw [h]
    exact returnFace_maps_into_weld hC _
  let q0 : GenF α := GenF.mk Gen.irc
  have hrad : rad c (gccF q0) = 0 := by
    have h := hw 0 q0
    have hpt : collapseWitness c (gccF q0) + flowedLeg (α := α) 0 GenC.irc =
        (((1 / 2 + rad c (gccF q0)) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [flowedLeg, winding_irc_zero, collapseWitness_re]
      · simp [flowedLeg, winding_irc_zero, collapseWitness_im]
    rw [hpt, hscale] at h
    have h2 := congrArg Complex.re h
    simp only [Complex.ofReal_re, feScale] at h2
    linarith
  apply forced_of_fixing_the_fibre E hscale _ ⟨hnpp.choose, hnpp.choose_spec⟩
  intro t
  have hpt : collapseWitness c (gccF q0) + flowedLeg (α := α) t GenC.irc = ⟨1 / 2, t⟩ := by
    apply Complex.ext
    · simp [flowedLeg, winding_irc_zero, collapseWitness_re, hrad]
    · simp [flowedLeg, winding_irc_zero, collapseWitness_im]
  rw [← hpt]
  exact hw t q0

/-- **F — `feFull` has no return face realized with every admitted leg.** -/
theorem feFull_has_no_return_face_along_the_flow {α : Type} (c : ℝ) :
    ¬ ∃ C : ℂ → ℂ, IsReturnFace feFull C ∧
      ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α,
        Realizes gccF C (fun q : GenF α => collapseWitness c q + W g) := by
  rintro ⟨C, hC, hreal⟩
  have h := the_exchange_is_forced_at_every_height c feFull C feFull_restricts_to_the_ends_exchange
    feFull_noPrivilegedPoint hC hreal Complex.I
  exact feFull_ne_zUnifier (by
    have := congrArg Complex.im h
    simp [feFull, zUnifier] at this
    norm_num at this)

/-! ## §5e — the exchange, forced by the reconciled content

Realized content is the reconciliation's own output (`TheRealizationIsTheSpiral.carryPoint_is_reconciled`).
So the condition on a return face is that its image contains the realized content, at every height the
return loop admits — not that it intertwines a radial coordinate on the coupling quotient. Under that
condition the exchange is `zUnifier` on all of `ℂ`. -/

/-- **F — THE EXCHANGE IS FORCED BY THE RECONCILED CONTENT.** An exchange restricting to `feScale`, with
no privileged point, with a return face whose image contains the reconciled content of every admitted
leg, is `zUnifier`. -/
theorem the_exchange_is_forced_by_the_reconciled_content {α : Type} (E C : ℂ → ℂ)
    (hscale : RestrictsToTheEndsExchange E) (hnpp : NoPrivilegedPoint E) (hC : IsReturnFace E C)
    (himg : ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α, ∃ s, C s = gccCollapse (W g)) :
    ∀ s, E s = zUnifier s := by
  apply forced_of_fixing_the_fibre E hscale _ hnpp
  intro t
  obtain ⟨s, hs⟩ := himg (flowedLeg t) (every_flow_translate_is_admitted t) GenC.irc
  have hpt : gccCollapse (flowedLeg (α := α) t GenC.irc) = ⟨1 / 2, t⟩ := by
    apply Complex.ext <;> simp [flowedLeg, winding_irc_zero]
  rw [← hpt, ← hs]
  have h := returnFace_maps_into_weld hC s
  exact h

/-- **F — on realized content the sink reading and the source reading are the content itself.** It is
already the reconciliation's output. -/
theorem the_readings_fix_the_realized_content {α : Type} (n : ℕ) (g : GenC α) :
    sinkReading (RET.Convergence.TheRealizationIsTheSpiral.carryPoint n g).2 =
        (RET.Convergence.TheRealizationIsTheSpiral.carryPoint n g).2 ∧
    sourceReading (RET.Convergence.TheRealizationIsTheSpiral.carryPoint n g).2 =
        (RET.Convergence.TheRealizationIsTheSpiral.carryPoint n g).2 := by
  have h := (RET.Convergence.TheRealizationIsTheSpiral.carryPoint_is_reconciled n g).1
  refine ⟨by rw [← gccCollapse_is_the_ends_mediator]; exact h, ?_⟩
  rw [← sink_reading_is_the_source_reading, ← gccCollapse_is_the_ends_mediator]; exact h

/-- **F — `zUnifier` has such a return face: the reconciliation itself.** -/
theorem zUnifier_has_a_reconciling_return_face {α : Type} :
    IsReturnFace zUnifier gccCollapse ∧
    ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α, ∃ s, gccCollapse s = gccCollapse (W g) :=
  ⟨gccCollapse_is_the_returnFace, fun W _ g => ⟨W g, rfl⟩⟩

/-- **F — `feFull` has none.** -/
theorem feFull_has_no_reconciling_return_face {α : Type} :
    ¬ ∃ C : ℂ → ℂ, IsReturnFace feFull C ∧
      ∀ W : GenC α → ℂ, AdmittedLeg W → ∀ g : GenC α, ∃ s, C s = gccCollapse (W g) := by
  rintro ⟨C, hC, himg⟩
  exact feFull_ne_zUnifier (funext (the_exchange_is_forced_by_the_reconciled_content feFull C
    feFull_restricts_to_the_ends_exchange feFull_noPrivilegedPoint hC himg))

/-! ## §6 — the three couplings stay three -/

/-- **F — integration, GCC and granular are distinct couplings.** -/
theorem the_couplings_are_distinct :
    Coupling.integration ≠ Coupling.gcc ∧ Coupling.integration ≠ Coupling.granular ∧
    Coupling.gcc ≠ Coupling.granular := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **F — their scopes differ.** -/
theorem their_scopes_differ :
    scopeAtPosition Position.integration = Scope.limitOnly ∧
    scopeAtPosition Position.gcc = Scope.finiteExact ∧
    scopeAtPosition Position.granular = Scope.finiteExact := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The positions of `window` whose within-step predecessor lies in `window`. -/
def granularWindow : Finset Position :=
  window.filter (fun p => ∃ q ∈ window, Step q p)

/-- **F — granular's window is `{granular, phase, internal, crossView}`, four positions, strictly
inside `window`.** -/
theorem granular_window_is_nested_in_gcc_window :
    granularWindow = {Position.granular, Position.phase, Position.internal, Position.crossView} ∧
    granularWindow.card = 4 ∧ granularWindow ⊂ window := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## §7 — capstone -/

/-- **F (capstone) — the sink reading is the source reading.**

(i) At the arrow's ends the forward leg into the sink and the return leg out of the source are both
Nothing's arrow, and Nothing's one self-relation is the identity; the flow out of the source is
injective.
(ii) `feScale` is the additive exchange of the ends' degrees `0` and `1`, with fixed point `½`; the
point fixed by every exchange of a pair with no privileged point is the pair's half-sum.
(iii) A map restricting to `feScale` on the real axis, fixing exactly the self-relating content, and
with no privileged point, is `zUnifier`; `feFull` shows disjointness of the registers does not force
it.
(iv) The sink reading is the unique fixed point of the exchange of `{s, zUnifier s}`, equals
`⟨½, Im s⟩`, and is a return face of `zUnifier`; `otherReturnFace` meets the return-face clauses and is
moved by the pair's exchange.
(v) Losing nothing is being the identity; the sink reading equals the source reading; every
realization by these faces sends `integrationF q` and `gccF (granularF q)` to one point, and the spiral
is such a realization at every winding.
(vi) Integration, GCC and granular are distinct couplings with differing scopes, and granular's window
is four positions strictly inside GCC's. -/
theorem the_sink_reading_is_the_source_reading :
    (initialMap Sink.{0} = theArrow ∧ terminalMap Source.{0} = theArrow ∧
      ∀ r : Nothing.{0} → Nothing.{0}, r = id) ∧
    (∀ β : Type, Function.Injective (initialMap β)) ∧
    (∀ σ : ℝ, feScale σ = σ ↔ σ = 1 / 2) ∧
    (∀ a b x : ℂ,
      (∀ f : ℂ → ℂ, NoPrivilegedPoint f → f a = b → f b = a → f x = x) ↔ x = (a + b) / 2) ∧
    (∀ E : ℂ → ℂ, RestrictsToTheEndsExchange E → FixesExactlyTheSelfRelation E →
      NoPrivilegedPoint E → ∀ s, E s = zUnifier s) ∧
    (∃ E : ℂ → ℂ, RestrictsToTheEndsExchange E ∧ NoPrivilegedPoint E ∧ RegistersDisjoint E ∧
      E ≠ zUnifier) ∧
    (∀ s x : ℂ, (s + zUnifier s) - x = x ↔ x = sinkReading s) ∧
    IsReturnFace zUnifier sinkReading ∧
    (IsReturnFace zUnifier otherReturnFace ∧ otherReturnFace ≠ sinkReading) ∧
    (∀ F : ℂ → ℂ, LosesNothing F ↔ F = id) ∧
    (∀ s : ℂ, sinkReading s = sourceReading s) ∧
    (∀ {α : Type} {R : GenF α → ℂ}, Realizes gccF gccCollapse R → Realizes granularF transmit R →
      Realizes integrationF sinkReading R → ∀ q, R (integrationF q) = R (gccF (granularF q))) ∧
    (∀ {α : Type} (c : ℝ) (g : GenC α), Realizes integrationF sinkReading (fun q => spiral c q g)) ∧
    (scopeAtPosition Position.integration = Scope.limitOnly ∧
      scopeAtPosition Position.gcc = Scope.finiteExact ∧
      scopeAtPosition Position.granular = Scope.finiteExact) ∧
    (granularWindow.card = 4 ∧ granularWindow ⊂ window) :=
  ⟨at_the_ends_the_flow_is_the_return, the_flow_loses_nothing, the_weld_is_the_ends_mediator,
   the_mediator_is_unique, the_extension_is_forced, disjointness_does_not_pin,
   sinkReading_is_the_unique_mediator, sinkReading_is_a_returnFace,
   ⟨otherReturnFace_is_a_returnFace, otherReturnFace_ne_sinkReading⟩,
   losesNothing_iff_id, sink_reading_is_the_source_reading,
   fun hgcc hsec hint q => forced_realizations_identify_the_law hgcc hsec hint q,
   fun c g => spiral_realizes_integration_by_the_sink_reading c g,
   their_scopes_differ,
   ⟨granular_window_is_nested_in_gcc_window.2.1, granular_window_is_nested_in_gcc_window.2.2⟩⟩

/-! ## Axiom footprint -/

#print axioms the_flow_loses_nothing
#print axioms the_return_is_unique
#print axioms the_return_reaches_everything
#print axioms at_the_ends_the_flow_is_the_return
#print axioms end_predicate_factors_through_degree
#print axioms feScale_is_the_ends_exchange
#print axioms feScale_swaps_the_ends
#print axioms the_weld_is_the_ends_mediator
#print axioms every_exchange_fixes_the_mediator
#print axioms the_mediator_is_unique
#print axioms the_extension_is_forced
#print axioms zUnifier_meets_the_conditions
#print axioms feFull_weld_is_not_the_self_relation
#print axioms disjointness_does_not_pin
#print axioms sinkReading_is_the_unique_mediator
#print axioms sinkReading_is_fixed_by_every_exchange
#print axioms sinkReading_eq
#print axioms gccCollapse_is_the_ends_mediator
#print axioms sinkReading_is_a_returnFace
#print axioms otherReturnFace_is_a_returnFace
#print axioms otherReturnFace_ne_sinkReading
#print axioms the_pair_exchange_moves_otherReturnFace
#print axioms losesNothing_iff_id
#print axioms sink_reading_is_the_source_reading
#print axioms forced_realizations_identify_the_law
#print axioms spiral_realizes_integration_by_the_sink_reading
#print axioms forced_realizations_exist
#print axioms realizing_the_collapse_forces_zero_radial
#print axioms realizing_integration_forces_zero_radial
#print axioms the_realized_exchange_is_forced
#print axioms the_realized_exchange_is_zUnifier_on_the_spiral
#print axioms zUnifier_has_a_realized_return_face
#print axioms feFull_has_no_realized_return_face
#print axioms every_flow_translate_is_admitted
#print axioms every_admitted_leg_is_a_flow_translate
#print axioms the_step_counts_do_not_fix_the_base
#print axioms the_translate_is_the_flow
#print axioms forced_of_fixing_the_fibre
#print axioms gccCollapse_realized_with_every_admitted_leg
#print axioms the_exchange_is_forced_at_every_height
#print axioms feFull_has_no_return_face_along_the_flow
#print axioms the_readings_fix_the_realized_content
#print axioms the_exchange_is_forced_by_the_reconciled_content
#print axioms zUnifier_has_a_reconciling_return_face
#print axioms feFull_has_no_reconciling_return_face
#print axioms the_couplings_are_distinct
#print axioms their_scopes_differ
#print axioms granular_window_is_nested_in_gcc_window
#print axioms the_sink_reading_is_the_source_reading

end RET.Convergence.TheSinkReadingIsTheSourceReading
