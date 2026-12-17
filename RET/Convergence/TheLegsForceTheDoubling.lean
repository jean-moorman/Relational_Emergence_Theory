/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLegsForceTheDoubling — the arrow's two legs are exchanged by reversing end and direction at once;
  that exchange is Move 5's swap; a traversal of the legs closes exactly at even length, so the minimal
  closing traversal is two legs, and its closing sign is the orientation character; on the depth ruler
  the ends' exchange carries one leg onto the other exactly when the carrier sits at `½`, so each leg is
  half the arrow and two legs are one rung, `φ²`

## §1 — the dual of the arrow's sites, and the swap it induces on the legs

Reversing both the end and the direction, `(e, d) ↦ (other e, other d)`, preserves automaticity
(`dual_preserves_automatic`). It carries the forward leg's site to the return leg's and back
(`legSwap_site`), so it induces `legSwap` on the legs: an involution (`legSwap_involutive`) with no fixed
point (`legSwap_no_fixed_point`), and the only fixed-point-free map on the legs
(`fixedPointFree_is_legSwap`). As a permutation it is not the identity (`legSwapPerm_ne_one`), the
legs' permutation group has two elements (`perm_leg_card`), and every isomorphism of that group onto
the minimal binary's permutation group sends it to Move 5's swap (`legSwap_is_move5s_swap`). It is the
kernel's reversal of end and direction (`legSwap_eq_reverse`, `legSwapPerm_eq_reversePerm`).

## §2 — no leg follows itself, so the successor is the swap

The forward leg lands in the carrier and departs from the source, so following it with itself needs a
map from the carrier into the source — impossible at an inhabited carrier
(`forward_cannot_follow_forward`). The return leg lands in the sink and departs from the carrier, so
following it with itself needs a map out of the sink — impossible into the source
(`back_cannot_follow_back`). Following itself at every carrier is exactly the non-automatic pair at the
leg's own far end (`selfContinues_everywhere_iff`), so no leg follows itself (`no_leg_follows_itself`)
and the successor in a traversal is `legSwap` (`successor_is_legSwap`).

A traversal of `k` legs from a leg `l` ends at `legSwap^[k] l`. It returns to `l` exactly when `k` is
even (`traversal_closes_iff_even`); the minimal positive closing length is `2`
(`minimal_closing_traversal`, `two_legs_close`). The two-leg traversal from the forward leg is
forward then return (`forward_then_return`), and those two legs compose to Nothing's arrow at every
carrier (`the_passage_is_the_arrow`).

## §3 — the closing sign is the orientation character

The traversal closes exactly when the return is orientation-preserving
(`traversal_closes_iff_reinforcing`). Every isomorphism of the legs' permutation group onto `ℤˣ` sends
the `k`-leg traversal to `orient k` (`iso_sends_traversal_to_orient`), and such an isomorphism exists
(`legs_iso_units`). So `minimal_closing_return` holds as a statement about the legs
(`minimal_closing_return_from_the_legs`).

## §4 — on the depth ruler: each leg is half the arrow, two legs one rung

The ruler's ends are the arrow's ends: the source's degree is `0`, the sink's `1`, and `σ ↦ 1 − σ`
exchanges them (`ruler_ends_are_the_arrows_ends`). A carrier at depth `p` splits the ruler `[0, 1]` into the forward leg's span `[0, p]` and the return
leg's span `[p, 1]`. The ends' exchange `σ ↦ 1 − σ` carries `[0, p]` onto `[1 − p, 1]`
(`exchange_image`), which is the return span exactly when `p = ½` (`exchange_carries_iff_half`), the
exchange's own fixed point (`half_is_the_exchanges_fixed_point`). At `p = ½` each leg reads
`scaleAddress ½ = φ`, and two legs read `scaleAddress 1 = φ²` (`two_legs_are_one_rung`).

On the radial register the completed passage advances the depth by one: the carried rung advances by
one and the residue returns to its value, so the new rung's bedrock reads `scaleAddress 0 = 1`
(`completion_carries_and_rebases`); rung `n` reads `(φ²)^n` (`rung_n`). On the phase register one leg
is the half-turn and two legs close: `half + half = 0`, so the half-turn is its own inverse
(`phase_return_is_its_own_inverse`).
-/

import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import RET.Philosophy.TheMinimalGroupLawIsTheReturn
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import RET.Convergence.OrientationBinaryAndSystoleDoubling
import RET.Convergence.MinimalBinaryIsTheOrientationCharacter
import RET.Convergence.RHConverterFixedPointAssembly
import RET.Convergence.PhaseCircleDoubleCoverSqrt
import RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
import RET.Neuro.WeldIsCarryNotErasure
import RET.Convergence.ScaleEndpointsAreGCCPriorPosterior
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheLegsForceTheDoubling

universe u

open RET.Philosophy.PriorityFromInitiality (Source Sink theArrow initialMap terminalMap sinkPoint)
open RET.Philosophy.TheTwoLegsAreTheMinimalBinary
  (End Dir Automatic automatic_iff Leg leg_card the_passage_is_the_arrow)
open RET.Philosophy.TheMinimalGroupLawIsTheReturn
  (swapPerm swapPerm_ne_one perm_card the_other_mode_is_unique any_two_order_two_groups_are_isomorphic)
open RET.Convergence.OrientationBinaryAndSystoleDoubling
  (orient orient_eq_neg_one_pow Reinforcing reinforcing_iff_even)
open RET.Convergence.RHConverterFixedPointAssembly (feScale dyad_balance_point balance)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress group_law)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (scaleAddress_zero' scaleAddress_half scaleAddress_one)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)

/-! ## §1 — the dual of the arrow's sites, and the swap it induces on the legs -/

/-- The other end of the arrow. -/
def otherEnd : End → End
  | .source => .sink
  | .sink => .source

/-- The other direction. -/
def otherDir : Dir → Dir
  | .out => .into
  | .into => .out

/-- **F — reversing end and direction at once preserves automaticity.** -/
theorem dual_preserves_automatic (e : End) (d : Dir) :
    Automatic.{u} e d ↔ Automatic.{u} (otherEnd e) (otherDir d) := by
  rw [automatic_iff, automatic_iff]
  cases e <;> cases d <;> simp [otherEnd, otherDir]

/-- The swap of the two legs. -/
def legSwap : Leg → Leg
  | .forward => .back
  | .back => .forward

/-- **F — the swap is the dual on sites.** -/
theorem legSwap_site (l : Leg) : (legSwap l).site = (otherEnd l.site.1, otherDir l.site.2) := by
  cases l <;> rfl

/-- **F — it is an involution.** -/
theorem legSwap_involutive : Function.Involutive legSwap := by
  intro l; cases l <;> rfl

/-- **F — with no fixed point.** -/
theorem legSwap_no_fixed_point (l : Leg) : legSwap l ≠ l := by
  cases l <;> decide

/-- **F — and it is the only fixed-point-free map on the legs.** -/
theorem fixedPointFree_is_legSwap (f : Leg → Leg) (hf : ∀ l, f l ≠ l) : f = legSwap := by
  funext l
  have h := hf l
  revert h
  cases l <;> generalize f _ = x <;> cases x <;> simp [legSwap]

/-- The swap as a permutation of the legs. -/
def legSwapPerm : Equiv.Perm Leg := ⟨legSwap, legSwap, legSwap_involutive, legSwap_involutive⟩

/-- **F — the legs' permutation group has two elements.** -/
theorem perm_leg_card : Fintype.card (Equiv.Perm Leg) = 2 := by
  rw [Fintype.card_perm, leg_card]; rfl

/-- **F — the swap is not the identity permutation.** -/
theorem legSwapPerm_ne_one : legSwapPerm ≠ 1 := by
  intro h
  have h1 : legSwapPerm Leg.forward = Leg.back := rfl
  have h2 : (1 : Equiv.Perm Leg) Leg.forward = Leg.forward := rfl
  rw [h, h2] at h1
  exact absurd h1 (by decide)

/-- **F — every isomorphism onto the minimal binary's permutation group sends the swap to Move 5's
swap.** -/
theorem legSwap_is_move5s_swap
    (e : Equiv.Perm Leg ≃* Equiv.Perm RET.Philosophy.Move5MinimalBinary.MinimalBinary) :
    e legSwapPerm = swapPerm := by
  have hne : e legSwapPerm ≠ 1 := fun h =>
    legSwapPerm_ne_one (e.injective (h.trans (map_one e).symm))
  exact the_other_mode_is_unique perm_card hne swapPerm_ne_one

/-- **F — and such an isomorphism exists.** -/
theorem legs_iso_minimal_binary :
    Nonempty (Equiv.Perm Leg ≃* Equiv.Perm RET.Philosophy.Move5MinimalBinary.MinimalBinary) :=
  any_two_order_two_groups_are_isomorphic perm_leg_card perm_card

/-- **F — the swap is the reversal of end and direction**
(`TheTwoLegsAreTheMinimalBinary.Leg.reverse`). -/
theorem legSwap_eq_reverse : legSwap = RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg.reverse := by
  funext l; cases l <;> rfl

/-- **F — so the swap permutation is the reversal permutation.** -/
theorem legSwapPerm_eq_reversePerm :
    legSwapPerm = RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg.reversePerm :=
  Equiv.ext fun l => congrFun legSwap_eq_reverse l

/-! ## §2 — no leg follows itself, so the successor is the swap; traversals close at even length -/

/-- What a leg following itself demands at a carrier `β`: the forward leg lands in `β`, and the
forward leg departs from the source, so following it with itself needs a map `β → Source`; the return
leg lands in the sink, and the return leg departs from the carrier, so following it with itself needs
a map `Sink → β`. -/
def SelfContinues : Leg → Type u → Prop
  | .forward, β => Nonempty (β → Source.{u})
  | .back, β => Nonempty (Sink.{u} → β)

/-- **F — the forward leg cannot follow itself at an inhabited carrier**: that needs a map into the
empty source. -/
theorem forward_cannot_follow_forward {β : Type u} (x : β) : ¬ SelfContinues Leg.forward β :=
  fun ⟨f⟩ => (f x).elim

/-- **F — the return leg cannot follow itself at the source**: that needs a map out of the inhabited
sink into the empty source. -/
theorem back_cannot_follow_back : ¬ SelfContinues.{u} Leg.back Source.{u} :=
  fun ⟨f⟩ => (f sinkPoint).elim

/-- **F — a leg following itself at every carrier is exactly the non-automatic pair at the leg's own
far end**: into the source for the forward leg, out of the sink for the return leg. -/
theorem selfContinues_everywhere_iff :
    ((∀ β : Type u, SelfContinues Leg.forward β) ↔ Automatic.{u} End.source Dir.into) ∧
    ((∀ β : Type u, SelfContinues Leg.back β) ↔ Automatic.{u} End.sink Dir.out) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- **F — NO LEG FOLLOWS ITSELF**, at every carrier: both pairs are non-automatic by `automatic_iff`. -/
theorem no_leg_follows_itself (l : Leg) : ¬ ∀ β : Type u, SelfContinues l β := by
  cases l
  · intro h; exact forward_cannot_follow_forward (sinkPoint : Sink.{u}) (h Sink.{u})
  · intro h; exact back_cannot_follow_back (h Source.{u})

/-- **F — so the successor in a traversal is the swap.** A successor map sending a leg to itself would
make that leg follow itself at every carrier, which `no_leg_follows_itself` excludes; the only
fixed-point-free map on the legs is `legSwap`. -/
theorem successor_is_legSwap (next : Leg → Leg)
    (h : ∀ l, next l = l → ∀ β : Type u, SelfContinues l β) : next = legSwap :=
  fixedPointFree_is_legSwap next (fun l hl => no_leg_follows_itself l (h l hl))

/-- **F — a traversal of `k` legs returns to its starting leg exactly when `k` is even.** -/
theorem traversal_closes_iff_even (k : ℕ) (l : Leg) : legSwap^[k] l = l ↔ Even k := by
  constructor
  · intro h
    rcases Nat.even_or_odd k with he | ho
    · exact he
    · rw [legSwap_involutive.iterate_odd ho] at h
      exact absurd h (legSwap_no_fixed_point l)
  · intro he
    rw [legSwap_involutive.iterate_even he]
    rfl

/-- **F — the minimal positive closing length is two.** -/
theorem minimal_closing_traversal (k : ℕ) (hk : 0 < k) (l : Leg) (h : legSwap^[k] l = l) :
    2 ≤ k := by
  obtain ⟨r, hr⟩ := (traversal_closes_iff_even k l).mp h
  omega

/-- **F — two legs close.** -/
theorem two_legs_close (l : Leg) : legSwap^[2] l = l :=
  (traversal_closes_iff_even 2 l).mpr (by decide)

/-- **F — the two-leg traversal from the forward leg is forward, then return.** -/
theorem forward_then_return : legSwap Leg.forward = Leg.back ∧ legSwap Leg.back = Leg.forward :=
  ⟨rfl, rfl⟩

/-- **F (re-exported) — and those two legs compose to Nothing's arrow at every carrier.** -/
theorem the_two_legs_are_the_passage (β : Type u) : terminalMap β ∘ initialMap β = theArrow :=
  the_passage_is_the_arrow β

/-! ## §3 — the closing sign is the orientation character -/

/-- **F — the traversal closes exactly when the return is orientation-preserving.** -/
theorem traversal_closes_iff_reinforcing (k : ℕ) (l : Leg) :
    legSwap^[k] l = l ↔ Reinforcing k := by
  rw [traversal_closes_iff_even, reinforcing_iff_even]

/-- **F — the `k`-leg traversal as a permutation is the identity exactly at even `k`.** -/
theorem legSwapPerm_pow_eq_one_iff (k : ℕ) : legSwapPerm ^ k = 1 ↔ Even k := by
  constructor
  · intro h
    have h1 : (legSwapPerm ^ k) Leg.forward = Leg.forward := by rw [h]; rfl
    rw [Equiv.Perm.coe_pow] at h1
    exact (traversal_closes_iff_even k Leg.forward).mp h1
  · intro he
    ext l
    rw [Equiv.Perm.coe_pow]
    exact (traversal_closes_iff_even k l).mpr he

/-- **F — every isomorphism onto `ℤˣ` sends the `k`-leg traversal to the orientation character.** -/
theorem iso_sends_traversal_to_orient (e : Equiv.Perm Leg ≃* ℤˣ) (k : ℕ) :
    ((e (legSwapPerm ^ k) : ℤˣ) : ℤ) = orient k := by
  have h1 : e legSwapPerm = -1 := by
    rcases Int.units_eq_one_or (e legSwapPerm) with h | h
    · exact absurd (e.injective (h.trans (map_one e).symm)) legSwapPerm_ne_one
    · exact h
  rw [map_pow, h1, orient_eq_neg_one_pow]
  push_cast
  ring

/-- **F — and such an isomorphism exists.** -/
theorem legs_iso_units : Nonempty (Equiv.Perm Leg ≃* ℤˣ) :=
  any_two_order_two_groups_are_isomorphic perm_leg_card
    RET.Convergence.MinimalBinaryIsTheOrientationCharacter.move5_forces_the_orientation_group.1

/-- **F — `minimal_closing_return`, from the legs.** -/
theorem minimal_closing_return_from_the_legs (k : ℕ) (hk : 0 < k) (h : Reinforcing k) : 2 ≤ k :=
  minimal_closing_traversal k hk Leg.forward ((traversal_closes_iff_reinforcing k Leg.forward).mpr h)

/-! ## §4 — on the depth ruler: each leg is half the arrow, two legs one rung -/

/-- **F — the ruler's ends are the arrow's ends.** The source's degree is the ruler's `0` and the
sink's degree its `1`, and `σ ↦ 1 − σ` exchanges them
(`ScaleEndpointsAreGCCPriorPosterior.feScale_identity_eq_empty`,
`ScaleEndpointsAreGCCPriorPosterior.feScale_empty_eq_identity`). -/
theorem ruler_ends_are_the_arrows_ends :
    ((Fintype.card Source.{u} : ℝ) = RET.Convergence.RHConverterFixedPointAssembly.empty) ∧
    ((Fintype.card Sink.{u} : ℝ) = RET.Convergence.RHConverterFixedPointAssembly.identity) ∧
    feScale RET.Convergence.RHConverterFixedPointAssembly.identity
      = RET.Convergence.RHConverterFixedPointAssembly.empty ∧
    feScale RET.Convergence.RHConverterFixedPointAssembly.empty
      = RET.Convergence.RHConverterFixedPointAssembly.identity := by
  have hs : (Fintype.card Source.{u} : ℝ) = RET.Convergence.RHConverterFixedPointAssembly.empty := by
    rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.source_degree]
    simp [RET.Convergence.RHConverterFixedPointAssembly.empty]
  have ht : (Fintype.card Sink.{u} : ℝ) = RET.Convergence.RHConverterFixedPointAssembly.identity := by
    rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.sink_degree]
    simp [RET.Convergence.RHConverterFixedPointAssembly.identity]
  exact ⟨hs, ht, RET.Convergence.ScaleEndpointsAreGCCPriorPosterior.feScale_identity_eq_empty,
    RET.Convergence.ScaleEndpointsAreGCCPriorPosterior.feScale_empty_eq_identity⟩

/-- The forward leg's span on the depth ruler, for a carrier at depth `p`. -/
def forwardSpan (p : ℝ) : Set ℝ := Set.Icc 0 p

/-- The return leg's span. -/
def returnSpan (p : ℝ) : Set ℝ := Set.Icc p 1

/-- **F — the ends' exchange carries the forward span onto `[1 − p, 1]`.** -/
theorem exchange_image (p : ℝ) : feScale '' forwardSpan p = Set.Icc (1 - p) 1 := by
  ext y
  simp only [forwardSpan, Set.mem_image, Set.mem_Icc, feScale]
  constructor
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩

/-- **F — it carries the forward span onto the return span exactly when the carrier is at `½`.** -/
theorem exchange_carries_iff_half (p : ℝ) (hp : 0 ≤ p) :
    feScale '' forwardSpan p = returnSpan p ↔ p = 1 / 2 := by
  rw [exchange_image, returnSpan, Set.Icc_eq_Icc_iff (by linarith)]
  constructor
  · rintro ⟨h, -⟩
    linarith
  · intro h
    exact ⟨by rw [h]; norm_num, rfl⟩

/-- **F (re-exported) — `½` is the exchange's own fixed point.** -/
theorem half_is_the_exchanges_fixed_point (σ : ℝ) : feScale σ = σ ↔ σ = balance :=
  dyad_balance_point σ

/-- **F — at `½` each leg reads `φ`, and two legs read one rung, `φ²`.** -/
theorem two_legs_are_one_rung :
    scaleAddress (1 / 2) = phi ∧
    scaleAddress (1 / 2 + 1 / 2) = scaleAddress (1 / 2) * scaleAddress (1 / 2) ∧
    scaleAddress (1 / 2 + 1 / 2) = phi ^ 2 := by
  refine ⟨scaleAddress_half, group_law _ _, ?_⟩
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, scaleAddress_one]

/-- **F — one rung up multiplies by `φ²`.** -/
theorem rung_step (d : ℝ) : scaleAddress (d + 1) = scaleAddress d * phi ^ 2 := by
  rw [group_law, scaleAddress_one]

/-- **F — rung `n` reads `(φ²)^n`.** -/
theorem rung_n (n : ℕ) : scaleAddress n = (phi ^ 2) ^ n := by
  induction n with
  | zero => simpa using scaleAddress_zero'
  | succ k ih => push_cast; rw [rung_step, ih]; exact (pow_succ (phi ^ 2) k).symm

/-- **F — the completed passage carries one rung and rebases.** Advancing the depth by one advances the
carried rung by one and returns the residue to its value; at the completed passage `d = 1` the residue
is `0`, which reads `scaleAddress 0 = 1`. -/
theorem completion_carries_and_rebases (d : ℝ) :
    carried 1 (d + 1) = carried 1 d + 1 ∧
    residue 1 (d + 1) = residue 1 d ∧
    residue 1 1 = 0 ∧ carried 1 1 = 1 ∧
    scaleAddress (residue 1 1) = 1 := by
  have hc : carried 1 (d + 1) = carried 1 d + 1 := by
    simp [carried, Int.floor_add_one]
  have hr1 : residue 1 1 = 0 := by simp [residue]
  refine ⟨hc, ?_, hr1, by simp [carried], by rw [hr1, scaleAddress_zero']⟩
  simp only [residue, div_one, one_mul, Int.floor_add_one]
  push_cast
  ring

/-- **F — on the phase register one leg is the half-turn, and two close: the half-turn is its own
inverse.** -/
theorem phase_return_is_its_own_inverse :
    RET.Convergence.PhaseCircleDoubleCoverSqrt.half + RET.Convergence.PhaseCircleDoubleCoverSqrt.half
        = 0 ∧
    - RET.Convergence.PhaseCircleDoubleCoverSqrt.half = RET.Convergence.PhaseCircleDoubleCoverSqrt.half :=
  ⟨RET.Convergence.PhaseCircleDoubleCoverSqrt.half_add_half,
   neg_eq_of_add_eq_zero_left RET.Convergence.PhaseCircleDoubleCoverSqrt.half_add_half⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the legs force the doubling.**

(i) Reversing end and direction preserves automaticity and induces on the legs a fixed-point-free
involution, the only one; every isomorphism onto the minimal binary's permutation group sends it to
Move 5's swap.
(ii) No leg follows itself — at every carrier that is a non-automatic pair at the leg's far end — so
the successor is the swap; a traversal closes exactly at even length; the minimal closing traversal is two legs, forward then
return, composing to Nothing's arrow.
(iii) The traversal closes exactly when the return is orientation-preserving, and every isomorphism onto
`ℤˣ` sends the `k`-leg traversal to `orient k`; so the minimal closing return is two.
(iv) The ruler's ends are the arrow's ends; on it the ends' exchange carries the forward span onto the return span exactly at
`p = ½`; each leg then reads `φ` and two legs read `φ²`; the completed passage carries one rung and the
residue rebases to `scaleAddress 0 = 1`; rung `n` reads `(φ²)^n`; on the phase register the half-turn
is its own inverse. -/
theorem the_legs_force_the_doubling :
    (∀ e d, Automatic.{u} e d ↔ Automatic.{u} (otherEnd e) (otherDir d)) ∧
    (∀ f : Leg → Leg, (∀ l, f l ≠ l) → f = legSwap) ∧
    (∀ l : Leg, ¬ ∀ β : Type u, SelfContinues l β) ∧
    (∀ e : Equiv.Perm Leg ≃* Equiv.Perm RET.Philosophy.Move5MinimalBinary.MinimalBinary,
      e legSwapPerm = swapPerm) ∧
    (∀ (k : ℕ) (l : Leg), legSwap^[k] l = l ↔ Even k) ∧
    (∀ (k : ℕ), 0 < k → ∀ l : Leg, legSwap^[k] l = l → 2 ≤ k) ∧
    (∀ β : Type u, terminalMap β ∘ initialMap β = theArrow) ∧
    (∀ (e : Equiv.Perm Leg ≃* ℤˣ) (k : ℕ), ((e (legSwapPerm ^ k) : ℤˣ) : ℤ) = orient k) ∧
    ((Fintype.card Source.{u} : ℝ) = RET.Convergence.RHConverterFixedPointAssembly.empty ∧
      (Fintype.card Sink.{u} : ℝ) = RET.Convergence.RHConverterFixedPointAssembly.identity) ∧
    (∀ p : ℝ, 0 ≤ p → (feScale '' forwardSpan p = returnSpan p ↔ p = 1 / 2)) ∧
    (scaleAddress (1 / 2) = phi ∧ scaleAddress (1 / 2 + 1 / 2) = phi ^ 2) ∧
    (residue 1 1 = 0 ∧ carried 1 1 = 1 ∧ scaleAddress (residue 1 1) = 1) ∧
    (∀ n : ℕ, scaleAddress n = (phi ^ 2) ^ n) ∧
    (- RET.Convergence.PhaseCircleDoubleCoverSqrt.half
        = RET.Convergence.PhaseCircleDoubleCoverSqrt.half) :=
  ⟨dual_preserves_automatic, fixedPointFree_is_legSwap, no_leg_follows_itself, legSwap_is_move5s_swap,
   traversal_closes_iff_even, minimal_closing_traversal, the_two_legs_are_the_passage,
   iso_sends_traversal_to_orient,
   ⟨ruler_ends_are_the_arrows_ends.1, ruler_ends_are_the_arrows_ends.2.1⟩, exchange_carries_iff_half,
   ⟨two_legs_are_one_rung.1, two_legs_are_one_rung.2.2⟩,
   (completion_carries_and_rebases 0).2.2,
   rung_n, phase_return_is_its_own_inverse.2⟩

/-! ## Axiom footprint -/

#print axioms dual_preserves_automatic
#print axioms legSwap_site
#print axioms fixedPointFree_is_legSwap
#print axioms perm_leg_card
#print axioms legSwapPerm_ne_one
#print axioms legSwap_is_move5s_swap
#print axioms legSwap_eq_reverse
#print axioms legSwapPerm_eq_reversePerm
#print axioms legs_iso_minimal_binary
#print axioms forward_cannot_follow_forward
#print axioms back_cannot_follow_back
#print axioms selfContinues_everywhere_iff
#print axioms no_leg_follows_itself
#print axioms successor_is_legSwap
#print axioms traversal_closes_iff_even
#print axioms minimal_closing_traversal
#print axioms traversal_closes_iff_reinforcing
#print axioms legSwapPerm_pow_eq_one_iff
#print axioms iso_sends_traversal_to_orient
#print axioms legs_iso_units
#print axioms minimal_closing_return_from_the_legs
#print axioms ruler_ends_are_the_arrows_ends
#print axioms exchange_image
#print axioms exchange_carries_iff_half
#print axioms two_legs_are_one_rung
#print axioms rung_n
#print axioms completion_carries_and_rebases
#print axioms phase_return_is_its_own_inverse
#print axioms the_legs_force_the_doubling

end RET.Convergence.TheLegsForceTheDoubling
