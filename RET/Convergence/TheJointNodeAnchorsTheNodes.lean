/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheJointNodeAnchorsTheNodes — all channels close together at one point, the weld is that point
  carried along the flow, the composed total continues uniquely, and every node of the total is
  mediated by the joint node carried to its own height

## The joint node

Every channel reads the one closure coordinate by its own length (`TheChannelsReadOneCoordinate`). All
channels close together, read from the weld, at exactly one point: `s = ½`
(`joint_closure_iff_half`). The proof uses two channels, the double cover and the triple cover, and
the fact that their lengths are incommensurate: `a · log 3 = b · log 2` forces `a = b = 0`, since `3^a`
is odd and `2^b` is even (`log_three_log_two_incommensurate`). Every further channel closes there too.

The joint node is the ambient exchange's real fixed point and the collapse's bedrock image
(`jointNode_is_the_exchange_fixed_point`, `jointNode_is_the_collapse_of_the_bedrock`), and the weld is
exactly the joint node carried along the isometric flow (`weld_is_the_joint_node_carried_by_the_flow`)
— §13's mechanism, a fixed point at height zero transported to every height.

## The composed total, and its nodes

The composed total is the product over the indecomposable self-covers
(`TheLoopsSelfRelationsAreThePrimes`), defined where it converges, `Re s > 1`. It has exactly one
continuation to `ℂ ∖ {1}`: any function differentiable there that agrees with it on `Re s > 1` is `ζ`
(`the_composed_total_continues_uniquely`). The nodes of the composed total are therefore well defined
without choosing a continuation: they are the zeros of `ζ` in the strip `0 < Re s < 1` (`Node`).

The uniqueness also gives the reality of the total: `ζ(s̄) = conj ζ(s)` (`zeta_conj`). The total's
coefficients are the covers' weights, each real, and the unique continuation inherits it.

## Every node is mediated by the joint node carried to its height

* the exchange of source and sink sends nodes to nodes: `1 − ρ`, `ρ̄` and `zUnifier ρ = 1 − ρ̄` are
  nodes whenever `ρ` is (`node_one_sub`, `node_conj`, `node_zUnifier`);
* the midpoint of `ρ` and its exchange partner is the joint node carried to `ρ`'s height
  (`the_mediator_is_the_carried_joint_node`), and the midpoint of `ρ` and `1 − ρ` is the joint node
  itself (`the_reflection_pair_is_centred_on_the_joint_node`).

So every node of the composed total sits in an exchange pair whose mediator is a flow-translate of the
joint node. The node is itself that flow-translate exactly when it is its own exchange partner — when
the pair is at its weld (`node_is_the_carried_joint_node_iff`).

## The carried joint node

`EveryNodeIsACarriedJointNode` names the statement that each node is the joint node carried to its own
height; `everyNodeIsACarriedJointNode_iff` shows it is the statement that every node lies on the weld.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheChannelsReadOneCoordinate
import RET.Convergence.ComplementOfOneIsPreconnected
import Mathlib

namespace RET.Convergence.TheJointNodeAnchorsTheNodes

open Complex ComplexConjugate
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.SelfCoverPrimeIndecomposable (Indecomposable)
open RET.Convergence.TheLoopsSelfRelationsAreThePrimes (lengthOf)
open RET.Convergence.TheChannelsReadOneCoordinate (channelRead channelRead_eq_one_iff)

/-! ## §1 — the joint node: all channels close together only at `½` -/

/-- **F — the double and triple covers have incommensurate lengths.** -/
theorem log_three_log_two_incommensurate (a b : ℕ)
    (h : (a : ℝ) * Real.log 3 = (b : ℝ) * Real.log 2) : a = 0 ∧ b = 0 := by
  have hexp : (3 : ℝ) ^ a = (2 : ℝ) ^ b := by
    have := congrArg Real.exp h
    rwa [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)] at this
  have hnat : 3 ^ a = 2 ^ b := by exact_mod_cast hexp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    rw [pow_zero] at hnat
    rcases Nat.pow_eq_one.mp hnat with h3 | ha
    · omega
    · exact ⟨ha, rfl⟩
  · exfalso
    have h2 : 2 ∣ 3 ^ a := by rw [hnat]; exact dvd_pow_self 2 hb.ne'
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega

/-- The integer form: `k · log 3 = m · log 2` forces `k = m = 0`. -/
theorem log_three_log_two_incommensurate_int (k m : ℤ)
    (h : (k : ℝ) * Real.log 3 = (m : ℝ) * Real.log 2) : k = 0 ∧ m = 0 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rcases le_or_gt 0 k with hk | hk
  · have hm : 0 ≤ m := by
      by_contra hm; rw [not_le] at hm
      have : (m : ℝ) * Real.log 2 < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hm) hl2
      have : 0 ≤ (k : ℝ) * Real.log 3 := mul_nonneg (by exact_mod_cast hk) hl3.le
      linarith
    have := log_three_log_two_incommensurate k.toNat m.toNat (by
      rw [show ((k.toNat : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk,
        show ((m.toNat : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast Int.toNat_of_nonneg hm]
      exact h)
    omega
  · have hm : m < 0 := by
      by_contra hm; rw [not_lt] at hm
      have : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (by exact_mod_cast hm) hl2.le
      have : (k : ℝ) * Real.log 3 < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hk) hl3
      linarith
    have := log_three_log_two_incommensurate (-k).toNat (-m).toNat (by
      rw [show (((-k).toNat : ℕ) : ℝ) = ((-k : ℤ) : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -k),
        show (((-m).toNat : ℕ) : ℝ) = ((-m : ℤ) : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -m)]
      push_cast
      linarith)
    omega

/-- A channel of length `log n` **closes at `s`, read from the weld**. -/
def ClosesFromTheWeld (n : ℕ) (s : ℂ) : Prop := channelRead (Real.log n) (-(s - 1 / 2)) = 1

/-- **F — THE JOINT NODE.** Every channel `n ≥ 1` closes from the weld at `s` exactly when `s = ½`. -/
theorem joint_closure_iff_half (s : ℂ) : (∀ n : ℕ, 1 ≤ n → ClosesFromTheWeld n s) ↔ s = 1 / 2 := by
  constructor
  · intro h
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hl3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    obtain ⟨k, hk⟩ := (channelRead_eq_one_iff _ (by exact_mod_cast hl2) _).mp (h 2 (by norm_num))
    obtain ⟨m, hm⟩ := (channelRead_eq_one_iff _ (by exact_mod_cast hl3) _).mp (h 3 (by norm_num))
    push_cast at hk hm
    have hl2c : ((Real.log 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl2
    have hl3c : ((Real.log 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl3
    have hkm : (k : ℂ) * (Real.log 3 : ℂ) = (m : ℂ) * (Real.log 2 : ℂ) := by
      have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have e : (k : ℂ) * (2 * Real.pi * Complex.I / Real.log 2)
          = (m : ℂ) * (2 * Real.pi * Complex.I / Real.log 3) := by rw [← hk, ← hm]
      field_simp at e
      linear_combination e
    have hkmR : (k : ℝ) * Real.log 3 = (m : ℝ) * Real.log 2 := by exact_mod_cast hkm
    obtain ⟨hk0, -⟩ := log_three_log_two_incommensurate_int k m hkmR
    subst hk0
    push_cast at hk
    linear_combination -hk
  · rintro rfl n _
    unfold ClosesFromTheWeld channelRead
    simp

/-- The **joint node**. -/
noncomputable def jointNode : ℂ := 1 / 2

/-- **F — the joint node is the ambient exchange's fixed point.** -/
theorem jointNode_is_the_exchange_fixed_point : zUnifier jointNode = jointNode :=
  (zUnifier_fixed_locus _).mpr (by simp [jointNode])

/-- **F — the joint node is the collapse's image of the bedrock.** Source and sink are welded there. -/
theorem jointNode_is_the_collapse_of_the_bedrock :
    gccCollapse 0 = jointNode ∧ gccCollapse 1 = jointNode := by
  constructor <;> apply Complex.ext <;> simp [gccCollapse, jointNode]

/-- The joint node **carried along the isometric flow** to height `t`. -/
noncomputable def carried (t : ℝ) : ℂ := jointNode + (t : ℂ) * Complex.I

/-- **F — THE WELD IS THE JOINT NODE CARRIED BY THE FLOW.** -/
theorem weld_is_the_joint_node_carried_by_the_flow (s : ℂ) :
    s.re = 1 / 2 ↔ s = carried s.im := by
  constructor
  · intro h
    apply Complex.ext <;> simp [carried, jointNode, h]
  · intro h
    rw [h]
    simp [carried, jointNode]

/-- **F — the collapse sends every point to the joint node carried to its height.** -/
theorem gccCollapse_is_carried (s : ℂ) : gccCollapse s = carried s.im := by
  apply Complex.ext <;> simp [gccCollapse, carried, jointNode]

/-! ## §2 — the composed total continues uniquely -/

/-- Two functions differentiable on `ℂ ∖ {1}` that agree on `Re s > 1` agree on `ℂ ∖ {1}`. -/
theorem eq_of_eq_on_half_plane {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {1}ᶜ)
    (hg : DifferentiableOn ℂ g {1}ᶜ) (h : ∀ s : ℂ, 1 < s.re → f s = g s) :
    ∀ s : ℂ, s ≠ 1 → f s = g s := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    RET.Convergence.ComplementOfOneIsPreconnected.compl_one_isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hev : f =ᶠ[nhds (2 : ℂ)] g := by
    have hmem : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with s hs using h s hs
  intro s hs
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hconn h2
    hev hs

theorem zeta_differentiableOn : DifferentiableOn ℂ riemannZeta {1}ᶜ :=
  fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt

/-- **F — THE COMPOSED TOTAL CONTINUES UNIQUELY.** Any function differentiable on `ℂ ∖ {1}` that
agrees with the product over the indecomposable self-covers on `Re s > 1` is `ζ` there. -/
theorem the_composed_total_continues_uniquely (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g {1}ᶜ)
    (h : ∀ s : ℂ, 1 < s.re → g s = ∏' p : {n : ℕ // Indecomposable n},
        (1 - Complex.exp (-(s * (lengthOf ((p : ℕ) : ℝ) : ℂ))))⁻¹) :
    ∀ s : ℂ, s ≠ 1 → g s = riemannZeta s :=
  eq_of_eq_on_half_plane hg zeta_differentiableOn fun s hs => by
    rw [h s hs]
    exact RET.Convergence.TheLoopsSelfRelationsAreThePrimes.zeta_is_the_product_over_the_indecomposable_self_covers hs

/-- **F — THE TOTAL IS REAL.** `ζ(s̄) = conj ζ(s)` on `ℂ ∖ {1}`: the covers' weights are real, and the
unique continuation inherits it. -/
theorem zeta_conj (s : ℂ) (hs : s ≠ 1) : riemannZeta (conj s) = conj (riemannZeta s) := by
  have hg : DifferentiableOn ℂ (fun z => conj (riemannZeta (conj z))) {1}ᶜ := by
    intro z hz
    have hcz : conj z ≠ 1 := by
      intro h; apply hz; rw [← conj_conj z, h, map_one]; exact Set.mem_singleton 1
    have := (differentiableAt_riemannZeta hcz).conj_conj
    rw [conj_conj] at this
    exact this.differentiableWithinAt
  have hagree : ∀ z : ℂ, 1 < z.re → riemannZeta z = conj (riemannZeta (conj z)) := by
    intro z hz
    have hcz : 1 < (conj z).re := by simpa using hz
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz, zeta_eq_tsum_one_div_nat_add_one_cpow hcz,
      Complex.conj_tsum]
    congr 1
    funext n
    have harg : ((n : ℂ) + 1).arg ≠ Real.pi := by
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.arg_ofReal_of_nonneg (by positivity)]
      exact Real.pi_pos.ne
    have hc : conj ((n : ℂ) + 1) = (n : ℂ) + 1 := by
      rw [map_add, map_one, Complex.conj_natCast]
    rw [Complex.cpow_conj _ _ harg, hc, map_div₀, map_one, conj_conj]
  have := eq_of_eq_on_half_plane zeta_differentiableOn hg hagree (conj s) (by
    intro h; apply hs; rw [← conj_conj s, h, map_one])
  rw [this, conj_conj]

/-! ## §3 — the nodes of the composed total, and the exchange acting on them -/

/-- A **node of the composed total**: a zero of its unique continuation in the strip `0 < Re s < 1`. -/
def Node (ρ : ℂ) : Prop := 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0

theorem zeta_eq_zero_iff_completed {s : ℂ} (hs : 0 < s.re) :
    riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  have := Gammaℝ_ne_zero_of_re_pos hs
  tauto

/-- **F — the point reflection through the joint node sends nodes to nodes.** -/
theorem node_one_sub {ρ : ℂ} (h : Node ρ) : Node (1 - ρ) := by
  obtain ⟨h0, h1, hz⟩ := h
  have hre : (1 - ρ).re = 1 - ρ.re := by simp
  refine ⟨by rw [hre]; linarith, by rw [hre]; linarith, ?_⟩
  rw [zeta_eq_zero_iff_completed (by rw [hre]; linarith), completedRiemannZeta_one_sub]
  exact (zeta_eq_zero_iff_completed h0).mp hz

/-- **F — conjugation sends nodes to nodes.** -/
theorem node_conj {ρ : ℂ} (h : Node ρ) : Node (conj ρ) := by
  obtain ⟨h0, h1, hz⟩ := h
  have hρ1 : ρ ≠ 1 := by intro e; rw [e] at h1; simp at h1
  refine ⟨by simpa using h0, by simpa using h1, ?_⟩
  rw [zeta_conj ρ hρ1, hz, map_zero]

/-- **F — THE EXCHANGE SENDS NODES TO NODES.** `zUnifier ρ = 1 − ρ̄` is a node whenever `ρ` is. -/
theorem node_zUnifier {ρ : ℂ} (h : Node ρ) : Node (zUnifier ρ) := by
  show Node (1 - conj ρ)
  exact node_one_sub (node_conj h)

/-- **F — the reflection pair is centred on the joint node.** -/
theorem the_reflection_pair_is_centred_on_the_joint_node (ρ : ℂ) :
    (ρ + (1 - ρ)) / 2 = jointNode := by
  simp [jointNode]

/-- **F — THE MEDIATOR IS THE CARRIED JOINT NODE.** The midpoint of a point and its exchange partner is
the joint node carried to that point's height. -/
theorem the_mediator_is_the_carried_joint_node (ρ : ℂ) :
    (ρ + zUnifier ρ) / 2 = carried ρ.im := by
  apply Complex.ext <;> simp [zUnifier, carried, jointNode]

/-- **F — a node is the carried joint node exactly when it is its own exchange partner.** -/
theorem node_is_the_carried_joint_node_iff (ρ : ℂ) :
    ρ = carried ρ.im ↔ zUnifier ρ = ρ := by
  rw [← weld_is_the_joint_node_carried_by_the_flow, zUnifier_fixed_locus]

/-- The statement that **every node of the composed total is a flow-translate of the joint node**. -/
def EveryNodeIsACarriedJointNode : Prop := ∀ ρ : ℂ, Node ρ → ρ = carried ρ.im

/-- **F — that statement is every node being its own exchange partner, and every node lying on the
weld.** -/
theorem everyNodeIsACarriedJointNode_iff :
    EveryNodeIsACarriedJointNode ↔ ∀ ρ : ℂ, Node ρ → ρ.re = 1 / 2 := by
  unfold EveryNodeIsACarriedJointNode
  simp only [← weld_is_the_joint_node_carried_by_the_flow]

/-! ## §4 — capstone -/

/-- **F (capstone) — THE JOINT NODE ANCHORS THE NODES.**

(i) All channels close together from the weld exactly at the joint node `½`, which is the exchange's
fixed point.
(ii) The weld is the joint node carried along the flow.
(iii) The composed total has a unique continuation, `ζ`, and it is real.
(iv) The exchange sends nodes to nodes, and each node's mediator is the joint node carried to its
height.
(v) A node is the carried joint node exactly when it is its own exchange partner. -/
theorem the_joint_node_anchors_the_nodes :
    (∀ s : ℂ, (∀ n : ℕ, 1 ≤ n → ClosesFromTheWeld n s) ↔ s = 1 / 2) ∧
    zUnifier jointNode = jointNode ∧
    (∀ s : ℂ, s.re = 1 / 2 ↔ s = carried s.im) ∧
    (∀ g : ℂ → ℂ, DifferentiableOn ℂ g {1}ᶜ →
      (∀ s : ℂ, 1 < s.re → g s = ∏' p : {n : ℕ // Indecomposable n},
        (1 - Complex.exp (-(s * (lengthOf ((p : ℕ) : ℝ) : ℂ))))⁻¹) →
      ∀ s : ℂ, s ≠ 1 → g s = riemannZeta s) ∧
    (∀ s : ℂ, s ≠ 1 → riemannZeta (conj s) = conj (riemannZeta s)) ∧
    (∀ ρ : ℂ, Node ρ → Node (zUnifier ρ) ∧ (ρ + zUnifier ρ) / 2 = carried ρ.im) ∧
    (∀ ρ : ℂ, ρ = carried ρ.im ↔ zUnifier ρ = ρ) :=
  ⟨joint_closure_iff_half,
   jointNode_is_the_exchange_fixed_point,
   weld_is_the_joint_node_carried_by_the_flow,
   the_composed_total_continues_uniquely,
   zeta_conj,
   fun ρ h => ⟨node_zUnifier h, the_mediator_is_the_carried_joint_node ρ⟩,
   node_is_the_carried_joint_node_iff⟩

/-! ## Axiom footprint -/

#print axioms log_three_log_two_incommensurate
#print axioms log_three_log_two_incommensurate_int
#print axioms joint_closure_iff_half
#print axioms jointNode_is_the_exchange_fixed_point
#print axioms jointNode_is_the_collapse_of_the_bedrock
#print axioms weld_is_the_joint_node_carried_by_the_flow
#print axioms gccCollapse_is_carried
#print axioms eq_of_eq_on_half_plane
#print axioms the_composed_total_continues_uniquely
#print axioms zeta_conj
#print axioms node_one_sub
#print axioms node_conj
#print axioms node_zUnifier
#print axioms the_reflection_pair_is_centred_on_the_joint_node
#print axioms the_mediator_is_the_carried_joint_node
#print axioms node_is_the_carried_joint_node_iff
#print axioms everyNodeIsACarriedJointNode_iff
#print axioms the_joint_node_anchors_the_nodes

end RET.Convergence.TheJointNodeAnchorsTheNodes
