/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheBinaryAtANodesDepthIsTheWeld — a leg bears the minimal binary as the half-turn, a value that closes
  on itself in two; a depth bears the binary when its circle reading is such a value, which is exactly
  when the legs produce it and exactly when the circle's reversal fixes it; a node lies strictly within
  the rung, so its depth bears the binary exactly at `½`, where its depth reading is the passage's
  deposit; and at every node the two legs' readings are a half-turn apart with one radial reading

## §1 — what bearing the binary is

The leg's phase step is forced to be the half-turn (`TheLandingsAreThePassageCount.the_legs_phase_step_is_forced`):
a non-zero value whose double closes. A depth **bears the binary** when its circle reading closes on itself
in two (`BearsTheBinary`). That is the same as being `0` or the half-turn (`bearsTheBinary_iff`), as being
fixed by the circle's reversal, which is the ends' exchange descended (`bearsTheBinary_iff_fixed`), and as
being a phase the traversal from the bedrock reaches (`bearsTheBinary_iff_produced`).

## §2 — within the rung

Strictly within the rung, a depth bears the binary exactly at `½` (`within_the_rung_bears_the_binary_iff`).

## §3 — the total's nodes

A node lies strictly within the rung (`a_node_is_within_the_rung`). So a node's depth bears the binary
exactly when the node is on the weld (`a_nodes_depth_bears_the_binary_iff`), exactly when its depth reading
(carried part, residue, circle reading) is a content at the passage's sink
(`a_nodes_depth_reading_is_sink_content_iff`). At every node the second leg's reading is the first's turned
by the half-turn, with the same radial reading (`at_a_node_the_legs_are_a_half_turn_apart`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheSinksDistinctionsAreTheGenerators
import RET.Convergence.TheTotalIsThePassage
import RET.Convergence.TheTotalsZeroIsTheClosure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheBinaryAtANodesDepthIsTheWeld

open Complex
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (half two_torsion)
open RET.Convergence.TheLandingsAreThePassageCount
  (phase phase_eq the_isometric_register_preserves_every_passage the_circles_reversal_fixes
   the_exchange_descends_to_the_circle the_legs_phase_step_is_forced)
open RET.Convergence.TheSinksDistinctionsAreTheGenerators (SinkContent sinkPoint sinkPoint_eq)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)
open RET.Convergence.TheTotalsZeroIsTheClosure (totalNode)
open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading_eq_completedRiemannZeta)
open RET.Convergence.TheTotalIsThePassage (legReading node_iff_the_legs_are_inverse)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)

/-! ## §1 — what bearing the binary is -/

/-- A depth **bears the binary**: read on the circle, it closes on itself in two. -/
def BearsTheBinary (σ : ℝ) : Prop := ((σ : ℝ) : PhaseCircle) + ((σ : ℝ) : PhaseCircle) = 0

/-- **F — bearing the binary is being `0` or the half-turn on the circle.** -/
theorem bearsTheBinary_iff (σ : ℝ) :
    BearsTheBinary σ ↔ (((σ : ℝ) : PhaseCircle) = 0 ∨ ((σ : ℝ) : PhaseCircle) = half) :=
  two_torsion _

/-- **F — bearing the binary is being fixed by the circle's reversal**, the ends' exchange descended. -/
theorem bearsTheBinary_iff_fixed (σ : ℝ) :
    BearsTheBinary σ ↔ ((feScale σ : ℝ) : PhaseCircle) = ((σ : ℝ) : PhaseCircle) := by
  rw [the_exchange_descends_to_the_circle, the_circles_reversal_fixes, bearsTheBinary_iff]

/-- **F — bearing the binary is being produced by the legs**: a phase the traversal from the bedrock
reaches. -/
theorem bearsTheBinary_iff_produced (σ : ℝ) :
    BearsTheBinary σ ↔ ∃ k : ℕ, ((σ : ℝ) : PhaseCircle) = phase k := by
  rw [bearsTheBinary_iff]
  constructor
  · rintro (h | h)
    · exact ⟨0, by rw [h, phase_eq, zero_smul]⟩
    · exact ⟨1, by rw [h, phase_eq, one_smul]⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · left; rw [hk, (the_isometric_register_preserves_every_passage m).1]
    · right; rw [hk, (the_isometric_register_preserves_every_passage m).2]

/-! ## §2 — within the rung -/

/-- **F — STRICTLY WITHIN THE RUNG, A DEPTH BEARS THE BINARY EXACTLY AT `½`.** -/
theorem within_the_rung_bears_the_binary_iff {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    BearsTheBinary σ ↔ σ = 1 / 2 := by
  rw [bearsTheBinary_iff]
  constructor
  · rintro (h | h)
    · exfalso
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
      simp only [zsmul_eq_mul, mul_one] at hn
      have a : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
      have b : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
      omega
    · have h' : ((σ - 1 / 2 : ℝ) : PhaseCircle) = 0 := by
        rw [AddCircle.coe_sub, h, RET.Convergence.PhaseCircleDoubleCoverSqrt.half, sub_self]
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h'
      simp only [zsmul_eq_mul, mul_one] at hn
      have a : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
      have b : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
      have hn0 : n = 0 := by omega
      rw [hn0] at hn
      push_cast at hn
      linarith
  · intro h; right; rw [h]; rfl

/-- Strictly within the rung the carry leaves the depth as its residue. -/
theorem the_carry_within_the_rung {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) :
    carried 1 σ = 0 ∧ residue 1 σ = σ := by
  have hf : ⌊σ / 1⌋ = 0 := by rw [div_one, Int.floor_eq_zero_iff]; exact ⟨h0, h1⟩
  refine ⟨hf, ?_⟩
  unfold residue; rw [hf]; simp

/-! ## §3 — the total's nodes -/

/-- **F — A NODE LIES STRICTLY WITHIN THE RUNG.** -/
theorem a_node_is_within_the_rung {s : ℂ} (hs : totalNode s) : 0 < s.re ∧ s.re < 1 := by
  obtain ⟨hs0, hs1, hz⟩ := hs
  rw [spectralPoleReading_eq_completedRiemannZeta hs0 hs1] at hz
  have hζ : ∀ w : ℂ, w ≠ 0 → completedRiemannZeta w = 0 → riemannZeta w = 0 := fun w hw hc => by
    rw [riemannZeta_def_of_ne_zero hw, hc, zero_div]
  constructor
  · by_contra hneg
    push Not at hneg
    have h1 : completedRiemannZeta (1 - s) = 0 := by rw [completedRiemannZeta_one_sub, hz]
    exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
      (hζ _ (sub_ne_zero.mpr (Ne.symm hs1)) h1)
  · by_contra hgt
    push Not at hgt
    exact riemannZeta_ne_zero_of_one_le_re hgt (hζ _ hs0 hz)

/-- **F — a node's depth bears the binary exactly when the node is on the weld.** -/
theorem a_nodes_depth_bears_the_binary_iff {s : ℂ} (hs : totalNode s) :
    BearsTheBinary s.re ↔ s.re = 1 / 2 :=
  within_the_rung_bears_the_binary_iff (a_node_is_within_the_rung hs).1 (a_node_is_within_the_rung hs).2

/-- The **depth reading** of a depth: its carried part, its within-rung residue, and its circle reading. -/
noncomputable def depthReading (σ : ℝ) : ℤ × ℝ × PhaseCircle :=
  (carried 1 σ, residue 1 σ, ((σ : ℝ) : PhaseCircle))

/-- **F — A NODE'S DEPTH READING IS A CONTENT AT THE PASSAGE'S SINK EXACTLY WHEN THE NODE IS ON THE
WELD**, and then it is the deposit of the first passage. -/
theorem a_nodes_depth_reading_is_sink_content_iff {s : ℂ} (hs : totalNode s) :
    (∃ x : SinkContent, x.val = depthReading s.re) ↔ s.re = 1 / 2 := by
  obtain ⟨h0, h1⟩ := a_node_is_within_the_rung hs
  obtain ⟨hc, hr⟩ := the_carry_within_the_rung h0.le h1
  constructor
  · rintro ⟨⟨p, n, hp⟩, hx⟩
    have hx' : p = depthReading s.re := hx
    rw [hp, sinkPoint_eq] at hx'
    have := congrArg (fun q : ℤ × ℝ × PhaseCircle => q.2.1) hx'
    simp only [depthReading, hr] at this
    linarith
  · intro h
    refine ⟨⟨sinkPoint 0, 0, rfl⟩, ?_⟩
    show sinkPoint 0 = depthReading s.re
    rw [sinkPoint_eq, depthReading, hc, hr, h]
    rfl

/-- **F — AT A NODE THE LEGS ARE A HALF-TURN APART.** The second leg's reading is the first's turned by
the half-turn, and the two have one radial reading. -/
theorem at_a_node_the_legs_are_a_half_turn_apart {s : ℂ} (hs : totalNode s) :
    legReading (1 / 2 - s / 2) = -legReading (s / 2) ∧
    ‖legReading (1 / 2 - s / 2)‖ = ‖legReading (s / 2)‖ := by
  obtain ⟨hs0, hs1, hz⟩ := hs
  have h := (node_iff_the_legs_are_inverse hs0 hs1).mp hz
  exact ⟨h, by rw [h, norm_neg]⟩

/-- **F — every node's depth bears the binary exactly when every node is on the weld, exactly when every
node's depth reading is a content at the passage's sink.** -/
theorem every_nodes_depth_bears_the_binary_iff :
    ((∀ s, totalNode s → BearsTheBinary s.re) ↔ ∀ s, totalNode s → s.re = 1 / 2) ∧
    ((∀ s, totalNode s → ∃ x : SinkContent, x.val = depthReading s.re) ↔
      ∀ s, totalNode s → s.re = 1 / 2) :=
  ⟨forall_congr' fun s => ⟨fun h hs => (a_nodes_depth_bears_the_binary_iff hs).mp (h hs),
      fun h hs => (a_nodes_depth_bears_the_binary_iff hs).mpr (h hs)⟩,
   forall_congr' fun s => ⟨fun h hs => (a_nodes_depth_reading_is_sink_content_iff hs).mp (h hs),
      fun h hs => (a_nodes_depth_reading_is_sink_content_iff hs).mpr (h hs)⟩⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the binary at a node's depth is the weld.**

(i) The leg's phase step is forced to be the half-turn.
(ii) A depth bears the binary exactly when its circle reading is `0` or the half-turn, exactly when the
circle's reversal fixes it, exactly when the traversal from the bedrock reaches it.
(iii) Strictly within the rung a depth bears the binary exactly at `½`.
(iv) A node lies strictly within the rung; its depth bears the binary exactly when it is on the weld,
exactly when its depth reading is a content at the passage's sink; and at every node the two legs'
readings are a half-turn apart with one radial reading. -/
theorem the_binary_at_a_nodes_depth_is_the_weld :
    (∀ z : PhaseCircle,
      (∀ k : ℕ, k • z = 0 ↔ RET.Convergence.TheLegsForceTheDoubling.legSwap^[k] Leg.forward =
        Leg.forward) ↔ z = half) ∧
    (∀ σ : ℝ, (BearsTheBinary σ ↔ (((σ : ℝ) : PhaseCircle) = 0 ∨ ((σ : ℝ) : PhaseCircle) = half)) ∧
      (BearsTheBinary σ ↔ ((feScale σ : ℝ) : PhaseCircle) = ((σ : ℝ) : PhaseCircle)) ∧
      (BearsTheBinary σ ↔ ∃ k : ℕ, ((σ : ℝ) : PhaseCircle) = phase k)) ∧
    (∀ σ : ℝ, 0 < σ → σ < 1 → (BearsTheBinary σ ↔ σ = 1 / 2)) ∧
    (∀ s : ℂ, totalNode s →
      (0 < s.re ∧ s.re < 1) ∧
      (BearsTheBinary s.re ↔ s.re = 1 / 2) ∧
      ((∃ x : SinkContent, x.val = depthReading s.re) ↔ s.re = 1 / 2) ∧
      (legReading (1 / 2 - s / 2) = -legReading (s / 2) ∧
        ‖legReading (1 / 2 - s / 2)‖ = ‖legReading (s / 2)‖)) :=
  ⟨the_legs_phase_step_is_forced,
   fun σ => ⟨bearsTheBinary_iff σ, bearsTheBinary_iff_fixed σ, bearsTheBinary_iff_produced σ⟩,
   fun σ h0 h1 => within_the_rung_bears_the_binary_iff h0 h1,
   fun s hs => ⟨a_node_is_within_the_rung hs, a_nodes_depth_bears_the_binary_iff hs,
     a_nodes_depth_reading_is_sink_content_iff hs, at_a_node_the_legs_are_a_half_turn_apart hs⟩⟩

/-! ## Axiom footprint -/

#print axioms bearsTheBinary_iff
#print axioms bearsTheBinary_iff_fixed
#print axioms bearsTheBinary_iff_produced
#print axioms within_the_rung_bears_the_binary_iff
#print axioms the_carry_within_the_rung
#print axioms a_node_is_within_the_rung
#print axioms a_nodes_depth_bears_the_binary_iff
#print axioms a_nodes_depth_reading_is_sink_content_iff
#print axioms at_a_node_the_legs_are_a_half_turn_apart
#print axioms every_nodes_depth_bears_the_binary_iff
#print axioms the_binary_at_a_nodes_depth_is_the_weld

end RET.Convergence.TheBinaryAtANodesDepthIsTheWeld
