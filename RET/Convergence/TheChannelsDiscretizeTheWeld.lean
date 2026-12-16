/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheChannelsDiscretizeTheWeld — each channel reads the one closure coordinate and picks out a discrete
  set of contents: those on the weld whose height closes at the channel's modulus, a lattice with nothing
  in between; each such element is fixed by the leg switch; the golden channel's elements are the
  generated terms; and two distinct prime channels share only the bedrock

## §1 — a channel's discrete elements

A channel of length `ℓ` reads the closure coordinate (`TheChannelsReadOneCoordinate.channelRead`); its
**discrete elements** are the contents at which its reading, measured from the weld, closes on itself
(`channelNode ℓ s = 0`). They are exactly the contents on the weld whose height closes at the channel's
modulus `2π/ℓ` (`discrete_element_iff`), where closing is the carry's residue vanishing
(`HarmonicResonanceIsTheReturn.Closed`). Between two consecutive elements there is none
(`nothing_between_the_elements`).

## §2 — each discrete element is fixed by the leg switch

A discrete element's two leg presentations are one content: the leg switch fixes it
(`discrete_elements_are_fixed_by_the_switch`), which is `SelfRelates` (`discrete_elements_self_relate`).

## §3 — the golden channel's elements are the generated terms

Every generated term, read on the spiral at any winding and bedrock scale, is a discrete element of the
golden channel (`generated_terms_are_golden_elements`, re-exported).

## §4 — two distinct prime channels share only the bedrock

  > **`prime_channels_share_only_the_bedrock`** — if `p ≠ q` are primes, a content that is a discrete
  > element of both the `log p` channel and the `log q` channel is the bedrock of the weld, `s = ½`.

The heights would give `k · log q = m · log p`, so `q^|k| = p^|m|`, which unique factorization allows
only at `k = m = 0` (`integer_log_relation_is_trivial`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheChannelsReadOneCoordinate
import RET.Convergence.HarmonicResonanceIsTheReturn
import RET.Convergence.TheClosureCycleActsOnThePlane
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheChannelsDiscretizeTheWeld

open Complex
open RET.Convergence.TheChannelsReadOneCoordinate (channelRead channelNode channelNode_eq_zero_iff)
open RET.Convergence.HarmonicResonanceIsTheReturn (Closed closed_iff_lattice nothing_between)
open RET.Convergence.TheClosureCycleActsOnThePlane
  (SamePresented planeLegSwitch switch_fixes_the_content_iff switch_fixes_the_content_iff_selfRelates)
open RET.Convergence.RETRiemannClosureNative (SelfRelates)

/-! ## §1 — a channel's discrete elements -/

/-- A channel's **modulus** on the height: one closing winding. -/
noncomputable def modulus (ℓ : ℝ) : ℝ := 2 * Real.pi / ℓ

theorem modulus_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < modulus ℓ := by
  unfold modulus; positivity

theorem lattice_point_eq (ℓ : ℝ) (k : ℤ) :
    (k : ℂ) * (2 * Real.pi * Complex.I / ℓ) = ((k * modulus ℓ : ℝ) : ℂ) * Complex.I := by
  unfold modulus; push_cast; ring

/-- **F — A CONTENT IS A CHANNEL'S DISCRETE ELEMENT EXACTLY WHEN IT IS ON THE WELD AND ITS HEIGHT
CLOSES AT THE CHANNEL'S MODULUS.** -/
theorem discrete_element_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℂ) :
    channelNode ℓ s = 0 ↔ s.re = 1 / 2 ∧ Closed (modulus ℓ) s.im := by
  rw [channelNode_eq_zero_iff ℓ hℓ.ne', closed_iff_lattice (modulus_pos hℓ).ne']
  constructor
  · rintro ⟨k, rfl⟩
    rw [lattice_point_eq]
    refine ⟨by simp, k, by simp⟩
  · rintro ⟨hre, k, hk⟩
    refine ⟨k, ?_⟩
    rw [lattice_point_eq]
    apply Complex.ext
    · simp [hre]
    · simp [hk]

/-- **F — between two consecutive elements there is none.** Strictly inside a modulus the height does
not close. -/
theorem nothing_between_the_elements {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℂ) (h0 : 0 < s.im)
    (h1 : s.im < modulus ℓ) : channelNode ℓ s ≠ 0 := by
  intro h
  exact nothing_between (modulus_pos hℓ) h0 h1 ((discrete_element_iff hℓ s).mp h).2

/-! ## §2 — each discrete element is fixed by the leg switch -/

/-- **F — A DISCRETE ELEMENT IS FIXED BY THE LEG SWITCH**: its two leg presentations are one content. -/
theorem discrete_elements_are_fixed_by_the_switch {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℂ)
    (h : channelNode ℓ s = 0) : SamePresented s (planeLegSwitch s) :=
  (switch_fixes_the_content_iff s).mpr ((discrete_element_iff hℓ s).mp h).1

/-- **F — and it self-relates.** -/
theorem discrete_elements_self_relate {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℂ) (h : channelNode ℓ s = 0) :
    SelfRelates s :=
  (switch_fixes_the_content_iff_selfRelates s).mp (discrete_elements_are_fixed_by_the_switch hℓ s h)

/-! ## §3 — the golden channel's elements are the generated terms -/

/-- **F (re-exported) — every generated term is a discrete element of the golden channel.** -/
theorem generated_terms_are_golden_elements {α : Type} (c : ℝ)
    {q : RET.Convergence.GPNStrongFullCouplingLaws.GenF α}
    (h : RET.Convergence.GeneratedTermsAreRealizedOnTheWeld.GeneratedTerm q)
    (g : RET.Convergence.GPNStrongReturnFlow.GenC α) :
    channelNode RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.systole
      (RET.Convergence.TheRealizationIsTheSpiral.spiral c q g) = 0 :=
  RET.Convergence.TheChannelsReadOneCoordinate.generated_terms_are_golden_nodes c h g

/-! ## §4 — two distinct prime channels share only the bedrock -/

/-- **F — an integer relation between the logs of two distinct primes is trivial.** -/
theorem integer_log_relation_is_trivial {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {k m : ℤ} (h : (k : ℝ) * Real.log q = (m : ℝ) * Real.log p) : k = 0 ∧ m = 0 := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  -- pass to absolute values
  have habs : ((k.natAbs : ℕ) : ℝ) * Real.log q = ((m.natAbs : ℕ) : ℝ) * Real.log p := by
    have := congrArg abs h
    rw [abs_mul, abs_mul, abs_of_pos hlq, abs_of_pos hlp] at this
    rw [Nat.cast_natAbs, Nat.cast_natAbs]
    push_cast
    exact this
  have hpow : (q : ℝ) ^ k.natAbs = (p : ℝ) ^ m.natAbs := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hq0 _)) (Set.mem_Ioi.mpr (pow_pos hp0 _))
    rw [Real.log_pow, Real.log_pow]
    exact habs
  have hnat : q ^ k.natAbs = p ^ m.natAbs := by exact_mod_cast hpow
  have hk : k.natAbs = 0 := by
    by_contra hk
    have hdvd : q ∣ p ^ m.natAbs := by
      rw [← hnat]; exact dvd_pow_self q hk
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
    exact hpq this.symm
  have hk0 : k = 0 := Int.natAbs_eq_zero.mp hk
  refine ⟨hk0, ?_⟩
  rw [hk0, Int.cast_zero, zero_mul] at h
  have : (m : ℝ) = 0 := by
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact h1
    · exact absurd h1 hlp.ne'
  exact_mod_cast this

/-- **F — TWO DISTINCT PRIME CHANNELS SHARE ONLY THE BEDROCK.** -/
theorem prime_channels_share_only_the_bedrock {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (s : ℂ) (h1 : channelNode (Real.log p) s = 0) (h2 : channelNode (Real.log q) s = 0) :
    s = 1 / 2 := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hre, k, hk⟩ := (discrete_element_iff hlp s).mp h1 |>.imp id
    (fun hc => (closed_iff_lattice (modulus_pos hlp).ne' _).mp hc)
  obtain ⟨-, m, hm⟩ := (discrete_element_iff hlq s).mp h2 |>.imp id
    (fun hc => (closed_iff_lattice (modulus_pos hlq).ne' _).mp hc)
  have hrel : (k : ℝ) * Real.log q = (m : ℝ) * Real.log p := by
    have e : (k : ℝ) * modulus (Real.log p) = (m : ℝ) * modulus (Real.log q) := by rw [← hk, ← hm]
    unfold modulus at e
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    field_simp at e
    nlinarith [e, hpi]
  obtain ⟨hk0, -⟩ := integer_log_relation_is_trivial hp hq hpq hrel
  apply Complex.ext
  · simp [hre]
  · rw [hk, hk0]; simp

/-! ## §5 — capstone -/

/-- **F (capstone) — the channels discretize the weld.**

(i) A content is a discrete element of the channel of length `ℓ` exactly when it is on the weld and its
height closes at the modulus `2π/ℓ`, with none strictly between consecutive elements.
(ii) Each discrete element is fixed by the leg switch and self-relates.
(iii) The generated terms are the golden channel's discrete elements.
(iv) Two distinct prime channels share only the bedrock of the weld. -/
theorem the_channels_discretize_the_weld :
    (∀ ℓ : ℝ, 0 < ℓ → ∀ s : ℂ, channelNode ℓ s = 0 ↔ s.re = 1 / 2 ∧ Closed (modulus ℓ) s.im) ∧
    (∀ ℓ : ℝ, 0 < ℓ → ∀ s : ℂ, 0 < s.im → s.im < modulus ℓ → channelNode ℓ s ≠ 0) ∧
    (∀ ℓ : ℝ, 0 < ℓ → ∀ s : ℂ, channelNode ℓ s = 0 → SamePresented s (planeLegSwitch s)) ∧
    (∀ ℓ : ℝ, 0 < ℓ → ∀ s : ℂ, channelNode ℓ s = 0 → SelfRelates s) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ s : ℂ,
      channelNode (Real.log p) s = 0 → channelNode (Real.log q) s = 0 → s = 1 / 2) :=
  ⟨fun _ hℓ s => discrete_element_iff hℓ s,
   fun _ hℓ s h0 h1 => nothing_between_the_elements hℓ s h0 h1,
   fun _ hℓ s h => discrete_elements_are_fixed_by_the_switch hℓ s h,
   fun _ hℓ s h => discrete_elements_self_relate hℓ s h,
   fun _ _ hp hq hpq s h1 h2 => prime_channels_share_only_the_bedrock hp hq hpq s h1 h2⟩

/-! ## Axiom footprint -/

#print axioms discrete_element_iff
#print axioms nothing_between_the_elements
#print axioms discrete_elements_are_fixed_by_the_switch
#print axioms discrete_elements_self_relate
#print axioms generated_terms_are_golden_elements
#print axioms integer_log_relation_is_trivial
#print axioms prime_channels_share_only_the_bedrock
#print axioms the_channels_discretize_the_weld

end RET.Convergence.TheChannelsDiscretizeTheWeld
