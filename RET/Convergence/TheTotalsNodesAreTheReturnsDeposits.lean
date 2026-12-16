/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTotalsNodesAreTheReturnsDeposits — no finite family of channels has a node, so a node of the total
  is a whole-family deposit; the only limit-only coupling is the return; the return is realized by a
  unique return face, the projection onto the weld; and in a realization of the total
  that places each node at the content where the return deposits it, every node is on the weld

## §1 — a finite family of channels is nodeless

The reading of a finite family `F` of prime channels is `∏_{p ∈ F} (1 − p^{−s})⁻¹`
(`familyReading`). Wherever every factor is defined (`1 − p^{−s} ≠ 0`) it is not zero
(`a_finite_family_is_nodeless`).

## §2 — partial versus whole

So the value a node takes is the reading of no finite family where that family is defined
(`a_node_is_no_finite_familys_value`): a node is whole-family content. Among the seven couplings the
only one whose scope is limit-only is the integration cascade
(`the_only_limit_only_coupling_is_the_return`).

## §3 — the realization of the total

On the closure coordinate the ends' exchange is `zUnifier`. A return face of it with no privileged
point is the projection onto the weld
(`TheReturnIsRealizedOnTheCover.the_return_face_is_unique_on_the_cover`). A realization of the
total (`TotalRealization Node R`) realizes the free cascade on the cover: the collapse and the return each
by such a return face, the section by transmission, and every node of the total at the content where
the return deposits it (`deposits_are_placed`).

## §4 — the forcing

In every realization of the total, the return's output is the collapse of the section's output
(`the_generators_law_holds`). Every node is a deposit of the return, its content is fixed by the
return's face and lies in that face's image, and its depth is `½`
(`every_node_is_on_the_weld`, `every_node_is_a_resonance`). Its exponent `s/2` is a pure winding times the
exchange-neutral weight (`TheSpectralPoleReadsOnTheWeld.the_native_readings_are_the_weld`, assembled in
`the_nodes_exponents_are_native_readings`). The spectral pole's reading of the covers' trace is the
total's whole-family reading, and its nodes are `totalNode` (`the_totals_nodes_are_on_the_weld`).

## §5 — load-bearing checks

* A realization of the total exists exactly when every node of the total has depth `½`
  (`a_realization_exists_iff_the_nodes_are_on_the_weld`), and one exists for the golden channel's nodes
  (`a_realization_exists_for_the_golden_channel`).
* The identity is not a return face of the exchange (`the_identity_is_not_a_return_face`), and with the
  return realized by the identity an off-weld deposit is placed (`without_the_return_face_a_deposit_leaves_the_weld`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheSpectralPoleReadingIsUnique
import RET.Convergence.TheSpectralPoleReadsOnTheWeld
import RET.Convergence.TheGeneratorsLawIsForcedByTheReturn
import RET.Convergence.TheChannelsReadOneCoordinate
import RET.Convergence.TheReturnIsRealizedOnTheCover
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTotalsNodesAreTheReturnsDeposits

open Complex
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_re gccCollapse_im)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace returnFace_fixes_the_weld returnFace_maps_into_weld gccCollapse_is_the_returnFace Weld)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.CanonicalCouplingOrder (Coupling)
open RET.Convergence.TheReturnIsRealizedOnTheCover (the_return_face_is_unique_on_the_cover)
open RET.Convergence.RETRiemannClosureNative (SelfRelates selfRelates_iff_onWeld)

/-! ## §1 — a finite family of channels is nodeless -/

/-- The **reading of a finite family** of prime channels. -/
noncomputable def familyReading (F : Finset Nat.Primes) (s : ℂ) : ℂ :=
  ∏ p ∈ F, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹

/-- **F — A FINITE FAMILY IS NODELESS** wherever each of its factors is defined. -/
theorem a_finite_family_is_nodeless (F : Finset Nat.Primes) (s : ℂ)
    (hdef : ∀ p ∈ F, 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0) : familyReading F s ≠ 0 := by
  unfold familyReading
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact inv_ne_zero (hdef p hp)

/-! ## §2 — partial versus whole -/

/-- **F — A NODE'S VALUE IS NO FINITE FAMILY'S READING.** -/
theorem a_node_is_no_finite_familys_value {T : ℂ → ℂ} {s : ℂ} (hs : T s = 0)
    (F : Finset Nat.Primes) (hdef : ∀ p ∈ F, 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0) :
    familyReading F s ≠ T s := by
  rw [hs]
  exact a_finite_family_is_nodeless F s hdef

/-- **F — the only limit-only coupling is the return**: the integration cascade. -/
theorem the_only_limit_only_coupling_is_the_return (c : Coupling) :
    RET.Convergence.OnlyTheCascadeGenerates.LimitOnly c ↔ c = Coupling.integration := by
  revert c; decide

/-! ## §3 — the realization of the total -/

/-- **F — the projection onto the weld has no privileged point.** -/
theorem gccCollapse_has_no_privileged_point : NoPrivilegedPoint gccCollapse :=
  ⟨fun a => ((a.im : ℂ) * I), fun x a => by
    apply Complex.ext <;> simp [gccCollapse]⟩

/-- **A realization of the total**: the free cascade realized on the cover, with the collapse and the
return each realized by a return face of the ends' exchange with no privileged point, the section by
transmission, and every node of the total at the content where the return deposits it. -/
structure TotalRealization (Node : ℂ → Prop) (R : Gen ℂ → ℂ) : Prop where
  collapse_face : ∃ C : ℂ → ℂ, IsReturnFace zUnifier C ∧ NoPrivilegedPoint C ∧
    ∀ g, R (Gen.gcc g) = C (R g)
  return_face : ∃ C : ℂ → ℂ, IsReturnFace zUnifier C ∧ NoPrivilegedPoint C ∧
    ∀ g, R (Gen.integration g) = C (R g)
  section_transmits : ∀ g, R (Gen.granular g) = R g
  deposits_are_placed : ∀ s, Node s → ∃ g, R (Gen.integration g) = s

/-! ## §4 — the forcing -/

section
variable {Node : ℂ → Prop} {R : Gen ℂ → ℂ}

/-- **F — the return is realized by the projection onto the weld.** -/
theorem the_return_is_the_projection (h : TotalRealization Node R) (g : Gen ℂ) :
    R (Gen.integration g) = gccCollapse (R g) := by
  obtain ⟨C, hC, hn, hR⟩ := h.return_face
  rw [hR, the_return_face_is_unique_on_the_cover C hC hn]

/-- **F — the generator's law holds in every realization of the total.** -/
theorem the_generators_law_holds (h : TotalRealization Node R) (g : Gen ℂ) :
    R (Gen.integration g) = R (Gen.gcc (Gen.granular g)) := by
  obtain ⟨C, hC, hn, hR⟩ := h.collapse_face
  rw [the_return_is_the_projection h, hR, h.section_transmits,
    the_return_face_is_unique_on_the_cover C hC hn]

/-- **F — EVERY NODE IS ON THE WELD.** -/
theorem every_node_is_on_the_weld (h : TotalRealization Node R) {s : ℂ} (hs : Node s) :
    s.re = 1 / 2 := by
  obtain ⟨g, hg⟩ := h.deposits_are_placed s hs
  rw [← hg, the_return_is_the_projection h]
  rfl

/-- **F — every node is a resonance**: fixed by the return's face, in its image, and the
self-relation. -/
theorem every_node_is_a_resonance (h : TotalRealization Node R) {s : ℂ} (hs : Node s) :
    gccCollapse s = s ∧ s ∈ Weld zUnifier ∧ SelfRelates s := by
  have hre := every_node_is_on_the_weld h hs
  refine ⟨?_, (zUnifier_fixed_locus s).mpr hre, (selfRelates_iff_onWeld s).mpr hre⟩
  apply Complex.ext <;> simp [gccCollapse, hre]

/-- **F — every node's exponent `s/2` is a pure winding times the exchange-neutral weight.** -/
theorem the_nodes_exponents_are_native_readings (h : TotalRealization Node R) {s : ℂ}
    (hs : Node s) : ∃ t : ℝ, s / 2 = 1 / 4 + (t : ℂ) * I :=
  (RET.Convergence.TheSpectralPoleReadsOnTheWeld.the_native_readings_are_the_weld s).mpr
    (every_node_is_on_the_weld h hs)

end

/-- A **node of the total**: off the arrow's two ends, the spectral pole's reading of the covers' trace
vanishes there. -/
def totalNode (s : ℂ) : Prop :=
  s ≠ 0 ∧ s ≠ 1 ∧ RET.Convergence.TheSpectralPoleReadingIsUnique.spectralPoleReading s = 0

/-- **F — in every realization of the total, the total's nodes are on the weld.** -/
theorem the_totals_nodes_are_on_the_weld {R : Gen ℂ → ℂ} (h : TotalRealization totalNode R)
    {s : ℂ} (hs : totalNode s) : s.re = 1 / 2 ∧ SelfRelates s :=
  ⟨every_node_is_on_the_weld h hs, (every_node_is_a_resonance h hs).2.2⟩

/-! ## §5 — load-bearing checks -/

/-- The **canonical realization**: seeds at their own contents, the collapse and the return by the
projection onto the weld, every other coupling by transmission. -/
noncomputable def canonical : Gen ℂ → ℂ
  | .irc => 1 / 2
  | .raw a => a
  | .gcc g => gccCollapse (canonical g)
  | .internal g => canonical g
  | .crossView g => canonical g
  | .phase g => canonical g
  | .granular g => canonical g
  | .integration g => gccCollapse (canonical g)

/-- **F — A REALIZATION OF THE TOTAL EXISTS EXACTLY WHEN EVERY NODE HAS DEPTH `½`.** -/
theorem a_realization_exists_iff_the_nodes_are_on_the_weld (Node : ℂ → Prop) :
    (∃ R, TotalRealization Node R) ↔ ∀ s, Node s → s.re = 1 / 2 := by
  constructor
  · rintro ⟨R, hR⟩ s hs
    exact every_node_is_on_the_weld hR hs
  · intro hw
    refine ⟨canonical, ⟨gccCollapse, gccCollapse_is_the_returnFace,
      gccCollapse_has_no_privileged_point, fun g => rfl⟩,
      ⟨gccCollapse, gccCollapse_is_the_returnFace, gccCollapse_has_no_privileged_point,
        fun g => rfl⟩, fun g => rfl, fun s hs => ⟨Gen.raw s, ?_⟩⟩
    show gccCollapse s = s
    apply Complex.ext <;> simp [gccCollapse, hw s hs]

/-- **F — one exists for the golden channel's nodes**, which are inhabited. -/
theorem a_realization_exists_for_the_golden_channel :
    (∃ R, TotalRealization
      (fun s => RET.Convergence.TheChannelsReadOneCoordinate.channelNode
        RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole s = 0)
      R) ∧
    RET.Convergence.TheChannelsReadOneCoordinate.channelNode
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole
      (1 / 2) = 0 := by
  refine ⟨(a_realization_exists_iff_the_nodes_are_on_the_weld _).mpr fun s hs =>
    RET.Convergence.TheChannelsReadOneCoordinate.channelNode_zeros_on_the_weld _
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole_pos.ne'
      s hs, ?_⟩
  unfold RET.Convergence.TheChannelsReadOneCoordinate.channelNode
    RET.Convergence.TheChannelsReadOneCoordinate.channelRead
  simp

/-- **F — the identity is not a return face of the exchange.** -/
theorem the_identity_is_not_a_return_face : ¬ IsReturnFace zUnifier id := by
  intro h
  have := (h.weld 0).mp rfl
  rw [zUnifier_fixed_locus] at this
  norm_num at this

/-- The realization with the return by the identity: the collapse by the projection, every other
coupling by transmission. -/
noncomputable def identityReturn : Gen ℂ → ℂ
  | .irc => 1 / 2
  | .raw a => a
  | .gcc g => gccCollapse (identityReturn g)
  | .internal g => identityReturn g
  | .crossView g => identityReturn g
  | .phase g => identityReturn g
  | .granular g => identityReturn g
  | .integration g => identityReturn g

/-- **F — WITHOUT THE RETURN FACE A DEPOSIT LEAVES THE WELD.** With the collapse by its return face,
the section transmitting, and the return realized by the identity, a deposit is placed at `¼`. -/
theorem without_the_return_face_a_deposit_leaves_the_weld :
    (∀ g, identityReturn (Gen.gcc g) = gccCollapse (identityReturn g)) ∧
    (∀ g, identityReturn (Gen.granular g) = identityReturn g) ∧
    (∀ g, identityReturn (Gen.integration g) = id (identityReturn g)) ∧
    identityReturn (Gen.integration (Gen.raw (1 / 4))) = 1 / 4 ∧ ((1 / 4 : ℂ)).re ≠ 1 / 2 := by
  refine ⟨fun g => rfl, fun g => rfl, fun g => rfl, rfl, ?_⟩
  norm_num

/-! ## §6 — capstone -/

/-- **F (capstone) — the total's nodes are the return's deposits.**

(i) A finite family of channels is nodeless wherever it is defined, so a node's value is no finite
family's reading.
(ii) The only limit-only coupling is the return; in every realization of the total the return's output
is the collapse of the section's output.
(iii) A return face of the ends' exchange with no privileged point is the projection onto the weld.
(iv) In every realization of the total, every node is a deposit of the return, a resonance of its face,
on the weld, with exponent a pure winding times the exchange-neutral weight.
(v) A realization of the total exists exactly when every node has depth `½`; one exists for the golden
channel; the identity is not a return face, and with the return realized by it a deposit leaves the
weld. -/
theorem the_totals_nodes_are_the_returns_deposits :
    (∀ (F : Finset Nat.Primes) (s : ℂ), (∀ p ∈ F, 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0) →
      familyReading F s ≠ 0) ∧
    (∀ c : Coupling, RET.Convergence.OnlyTheCascadeGenerates.LimitOnly c ↔ c = Coupling.integration) ∧
    (∀ (Node : ℂ → Prop) (R : Gen ℂ → ℂ), TotalRealization Node R →
      ∀ g, R (Gen.integration g) = R (Gen.gcc (Gen.granular g))) ∧
    (∀ C : ℂ → ℂ, IsReturnFace zUnifier C → NoPrivilegedPoint C → C = gccCollapse) ∧
    (∀ (Node : ℂ → Prop) (R : Gen ℂ → ℂ), TotalRealization Node R → ∀ s, Node s →
      s.re = 1 / 2 ∧ gccCollapse s = s ∧ SelfRelates s ∧ ∃ t : ℝ, s / 2 = 1 / 4 + (t : ℂ) * I) ∧
    (∀ Node : ℂ → Prop, (∃ R, TotalRealization Node R) ↔ ∀ s, Node s → s.re = 1 / 2) ∧
    (¬ IsReturnFace zUnifier id) :=
  ⟨a_finite_family_is_nodeless,
   the_only_limit_only_coupling_is_the_return,
   fun _ _ h g => the_generators_law_holds h g,
   the_return_face_is_unique_on_the_cover,
   fun _ _ h s hs => ⟨every_node_is_on_the_weld h hs, (every_node_is_a_resonance h hs).1,
     (every_node_is_a_resonance h hs).2.2, the_nodes_exponents_are_native_readings h hs⟩,
   a_realization_exists_iff_the_nodes_are_on_the_weld,
   the_identity_is_not_a_return_face⟩

/-! ## Axiom footprint -/

#print axioms a_finite_family_is_nodeless
#print axioms a_node_is_no_finite_familys_value
#print axioms the_only_limit_only_coupling_is_the_return
#print axioms the_return_is_the_projection
#print axioms the_generators_law_holds
#print axioms every_node_is_on_the_weld
#print axioms every_node_is_a_resonance
#print axioms the_nodes_exponents_are_native_readings
#print axioms the_totals_nodes_are_on_the_weld
#print axioms a_realization_exists_iff_the_nodes_are_on_the_weld
#print axioms a_realization_exists_for_the_golden_channel
#print axioms the_identity_is_not_a_return_face
#print axioms without_the_return_face_a_deposit_leaves_the_weld
#print axioms the_totals_nodes_are_the_returns_deposits

end RET.Convergence.TheTotalsNodesAreTheReturnsDeposits
