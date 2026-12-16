/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheWholeFamilyCarryRealization — the carry realization for the whole family of channels: a content
  is a rung and a height, the reconciliation places it on the weld, two prime channels' phases fix its
  height, and on it the total's two leg readings are one reading and its exchange; so the total reads
  a content as twice its forward leg's real part, and a content is a node exactly when its forward leg
  reads purely on the isometric register

## §1 — the realization

A content of the whole family is a rung `n` and a height `t` (`WholeContent`). The reconciliation places
it: `realize (n, t) = (n, gccCollapse (t·i))`, the point `½ + i t` (`realize_point`). It is the
reconciliation's own output and self-relates (`realize_is_reconciled`). The carry realization of one
return loop is the case of heights in the pitch lattice: `carryPoint n g = realize (n, degree g · pitch)`
(`the_loops_carry_points_are_whole_contents`).

## §2 — two channels fix a height

Channel `ℓ` reads the height `t` as `channelRead ℓ (t·i)`. If two distinct prime channels read `t` and
`t'` alike, then `t = t'` (`two_prime_channels_fix_the_height`), from
`TheChannelsDiscretizeTheWeld.integer_log_relation_is_trivial`.

## §3 — the total's two leg readings on a content

At a point `s` the total reads one leg at the exponent `s/2` and the same leg at the exchanged exponent
`½ − s/2` (`TheTotalIsThePassage.the_total_is_the_passage`). The leg reading carries conjugation through
(`legReading_conj`). The exchanged exponent is the conjugate of the first exactly when `Re s = ½`
(`the_exchanged_exponent_is_the_conjugate_iff`). So at a realized content the return leg's reading is
the forward leg's reading conjugated (`at_a_content_the_return_reading_is_the_forward_conjugated`), and
the total reads the content as `2 · Re` of the forward reading
(`at_a_content_the_total_is_twice_the_forward_real_part`).

## §4 — node contents

A content is a node exactly when its forward leg's reading has no real part
(`a_content_is_a_node_iff`), and then its realized point is a node of the total
(`a_node_content_is_a_node_of_the_total`). A node of the total at which the exchanged exponent is the
conjugate of the first is a realized node content (`a_node_with_conjugate_legs_is_a_content`), and every
node of the total has this property exactly when every node has depth `½`
(`every_node_has_conjugate_legs_iff`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheTotalIsThePassage
import RET.Convergence.TheRealizationIsTheSpiral
import RET.Convergence.TheChannelsDiscretizeTheWeld
import RET.Convergence.TheNodesFormTheKleinOrbits
import RET.Convergence.TheTotalsZeroIsTheClosure
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheWholeFamilyCarryRealization

open Complex MeasureTheory Set ComplexConjugate
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_re gccCollapse_im gccCollapse_idempotent)
open RET.Convergence.RETRiemannClosureNative (SelfRelates selfRelates_iff_onWeld)
open RET.Convergence.TheChannelsReadOneCoordinate (channelRead)
open RET.Convergence.TheTotalIsThePassage (legReading the_total_is_the_passage)
open RET.Convergence.TheFoldAtTheJointNode (omega)
open RET.Convergence.TheTotalsZeroIsTheClosure (totalNode)
open RET.Convergence.TheSpectralPoleReadingIsUnique (spectralPoleReading)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongIntegerBase (degree)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch)

/-! ## §1 — the realization -/

/-- A **content of the whole family**: a rung and a height. -/
abbrev WholeContent : Type := ℕ × ℝ

/-- The **realization** of a content: its rung, and its height as the reconciliation places it. -/
noncomputable def realize (c : WholeContent) : ℤ × ℂ := ((c.1 : ℤ), gccCollapse ((c.2 : ℂ) * I))

/-- **F — the realized point is `½ + i t`.** -/
theorem realize_point (c : WholeContent) : (realize c).2 = 1 / 2 + (c.2 : ℂ) * I := by
  apply Complex.ext <;> simp [realize, gccCollapse]

theorem realize_re (c : WholeContent) : (realize c).2.re = 1 / 2 := gccCollapse_re _

theorem realize_im (c : WholeContent) : (realize c).2.im = c.2 := by
  rw [realize_point]; simp

/-- **F — the realized point is the reconciliation's own output, and it self-relates.** -/
theorem realize_is_reconciled (c : WholeContent) :
    gccCollapse (realize c).2 = (realize c).2 ∧ SelfRelates (realize c).2 :=
  ⟨gccCollapse_idempotent _, (selfRelates_iff_onWeld _).mpr (realize_re c)⟩

/-- **F — THE LOOP'S CARRY POINTS ARE WHOLE CONTENTS**, at the heights of the pitch lattice. -/
theorem the_loops_carry_points_are_whole_contents {α : Type} (n : ℕ) (g : GenC α) :
    RET.Convergence.TheRealizationIsTheSpiral.carryPoint n g =
      realize (n, (degree g : ℝ) * pitch) := by
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · rw [RET.Convergence.TheRealizationIsTheSpiral.carryPoint_re, realize_re]
  · rw [RET.Convergence.TheRealizationIsTheSpiral.carryPoint_im, realize_im]

/-! ## §2 — two channels fix a height -/

/-- **F — TWO PRIME CHANNELS FIX THE HEIGHT.** If two distinct prime channels each read the heights `t`
and `t'` alike, then `t = t'`. -/
theorem two_prime_channels_fix_the_height {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t t' : ℝ}
    (h1 : channelRead (Real.log p) ((t : ℂ) * I) = channelRead (Real.log p) ((t' : ℂ) * I))
    (h2 : channelRead (Real.log q) ((t : ℂ) * I) = channelRead (Real.log q) ((t' : ℂ) * I)) :
    t = t' := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have key : ∀ ℓ : ℝ, channelRead ℓ ((t : ℂ) * I) = channelRead ℓ ((t' : ℂ) * I) →
      ∃ k : ℤ, ℓ * (t - t') = k * (2 * Real.pi) := by
    intro ℓ h
    unfold channelRead at h
    have h' : Complex.exp ((ℓ : ℂ) * ((t : ℂ) * I) - (ℓ : ℂ) * ((t' : ℂ) * I)) = 1 := by
      rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h'
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  obtain ⟨k, hk⟩ := key _ h1
  obtain ⟨m, hm⟩ := key _ h2
  have hrel : (k : ℝ) * Real.log q = (m : ℝ) * Real.log p := by
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have e : (k * (2 * Real.pi)) * Real.log q = (m * (2 * Real.pi)) * Real.log p := by
      rw [← hk, ← hm]; ring
    have e2 : (2 * Real.pi) * ((k : ℝ) * Real.log q - (m : ℝ) * Real.log p) = 0 := by linarith
    rcases mul_eq_zero.mp e2 with h | h
    · linarith
    · linarith
  obtain ⟨hk0, -⟩ :=
    RET.Convergence.TheChannelsDiscretizeTheWeld.integer_log_relation_is_trivial hp hq hpq hrel
  rw [hk0] at hk
  push_cast at hk
  have : Real.log p * (t - t') = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-! ## §3 — the total's two leg readings on a content -/

/-- **F — the leg reading carries conjugation through.** -/
theorem legReading_conj (w : ℂ) : legReading (conj w) = conj (legReading w) := by
  unfold legReading
  rw [map_sub]
  congr 1
  · have h := integral_conj (𝕜 := ℂ) (μ := volume.restrict (Ioi (1 : ℝ)))
      (f := fun x : ℝ => (omega x : ℂ) * (x : ℂ) ^ (w - 1))
    refine Eq.trans ?_ h
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one hx
    simp only [map_mul, Complex.conj_ofReal]
    rw [RET.Convergence.TheNodesFormTheKleinOrbits.cpow_conj_of_pos hx0, map_sub, map_one]
  · simp [map_div₀, map_mul, map_ofNat]

/-- **F — THE EXCHANGED EXPONENT IS THE CONJUGATE OF THE FIRST EXACTLY ON THE WELD.** -/
theorem the_exchanged_exponent_is_the_conjugate_iff (s : ℂ) :
    1 / 2 - s / 2 = conj (s / 2) ↔ s.re = 1 / 2 := by
  simp only [map_div₀, map_ofNat]
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h] <;> ring

/-- The **forward exponent** of a content: half its realized point. -/
noncomputable def forwardExponent (c : WholeContent) : ℂ := (realize c).2 / 2

theorem realize_ne_zero (c : WholeContent) : (realize c).2 ≠ 0 := by
  intro h; have := congrArg Complex.re h; rw [realize_re] at this; norm_num at this

theorem realize_ne_one (c : WholeContent) : (realize c).2 ≠ 1 := by
  intro h; have := congrArg Complex.re h; rw [realize_re] at this; norm_num at this

/-- **F — AT A CONTENT THE RETURN LEG'S READING IS THE FORWARD LEG'S, CONJUGATED.** -/
theorem at_a_content_the_return_reading_is_the_forward_conjugated (c : WholeContent) :
    legReading (1 / 2 - forwardExponent c) = conj (legReading (forwardExponent c)) := by
  unfold forwardExponent
  rw [(the_exchanged_exponent_is_the_conjugate_iff _).mpr (realize_re c), legReading_conj]

/-- **F — AT A CONTENT THE TOTAL IS TWICE THE FORWARD LEG'S REAL PART.** -/
theorem at_a_content_the_total_is_twice_the_forward_real_part (c : WholeContent) :
    spectralPoleReading (realize c).2 = ((2 * (legReading (forwardExponent c)).re : ℝ) : ℂ) := by
  rw [the_total_is_the_passage (realize_ne_zero c) (realize_ne_one c)]
  have h := at_a_content_the_return_reading_is_the_forward_conjugated c
  unfold forwardExponent at h ⊢
  rw [h, Complex.add_conj]

/-! ## §4 — node contents -/

/-- A content is a **node content** when the total reads Nothing at it. -/
def NodeContent (c : WholeContent) : Prop := spectralPoleReading (realize c).2 = 0

/-- **F — A CONTENT IS A NODE EXACTLY WHEN ITS FORWARD LEG READS PURELY ON THE ISOMETRIC REGISTER.** -/
theorem a_content_is_a_node_iff (c : WholeContent) :
    NodeContent c ↔ (legReading (forwardExponent c)).re = 0 := by
  unfold NodeContent
  rw [at_a_content_the_total_is_twice_the_forward_real_part]
  constructor
  · intro h
    have : (2 * (legReading (forwardExponent c)).re : ℝ) = 0 := by exact_mod_cast h
    linarith
  · intro h; rw [h]; simp

/-- **F — a node content's realized point is a node of the total.** -/
theorem a_node_content_is_a_node_of_the_total (c : WholeContent) (h : NodeContent c) :
    totalNode (realize c).2 :=
  ⟨realize_ne_zero c, realize_ne_one c, h⟩

/-- **F — A NODE OF THE TOTAL WHOSE EXCHANGED EXPONENT IS THE CONJUGATE OF ITS FIRST IS A REALIZED NODE
CONTENT**, at its own height. -/
theorem a_node_with_conjugate_legs_is_a_content {s : ℂ} (hs : totalNode s)
    (hc : 1 / 2 - s / 2 = conj (s / 2)) (n : ℕ) :
    (realize (n, s.im)).2 = s ∧ NodeContent (n, s.im) := by
  have hre := (the_exchanged_exponent_is_the_conjugate_iff s).mp hc
  have hpt : (realize (n, s.im)).2 = s := by
    apply Complex.ext
    · rw [realize_re, hre]
    · rw [realize_im]
  exact ⟨hpt, by unfold NodeContent; rw [hpt]; exact hs.2.2⟩

/-- **F — every node of the total has conjugate legs exactly when every node has depth `½`.** -/
theorem every_node_has_conjugate_legs_iff :
    (∀ s, totalNode s → 1 / 2 - s / 2 = conj (s / 2)) ↔ ∀ s, totalNode s → s.re = 1 / 2 :=
  forall_congr' fun s => imp_congr_right fun _ => the_exchanged_exponent_is_the_conjugate_iff s

/-! ## §5 — capstone -/

/-- **F (capstone) — the whole family's carry realization.**

(i) A content is a rung and a height; the reconciliation places it at `½ + i t`, its own output,
self-relating; the loop's carry points are the contents at the pitch lattice's heights.
(ii) Two distinct prime channels reading two heights alike fix them equal.
(iii) The leg reading carries conjugation through; the exchanged exponent is the conjugate of the first
exactly on the weld; so at a content the return leg's reading is the forward leg's conjugated, and the
total reads the content as twice the forward leg's real part.
(iv) A content is a node exactly when its forward leg's reading has no real part, and then its point is a
node of the total; a node of the total with conjugate legs is a realized node content; and every node
has conjugate legs exactly when every node has depth `½`. -/
theorem the_whole_family_carry_realization :
    (∀ c : WholeContent, (realize c).2 = 1 / 2 + (c.2 : ℂ) * I ∧
      gccCollapse (realize c).2 = (realize c).2 ∧ SelfRelates (realize c).2) ∧
    (∀ {α : Type} (n : ℕ) (g : GenC α),
      RET.Convergence.TheRealizationIsTheSpiral.carryPoint n g =
        realize (n, (degree g : ℝ) * pitch)) ∧
    (∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → ∀ {t t' : ℝ},
      channelRead (Real.log p) ((t : ℂ) * I) = channelRead (Real.log p) ((t' : ℂ) * I) →
      channelRead (Real.log q) ((t : ℂ) * I) = channelRead (Real.log q) ((t' : ℂ) * I) → t = t') ∧
    (∀ w : ℂ, legReading (conj w) = conj (legReading w)) ∧
    (∀ s : ℂ, 1 / 2 - s / 2 = conj (s / 2) ↔ s.re = 1 / 2) ∧
    (∀ c : WholeContent,
      legReading (1 / 2 - forwardExponent c) = conj (legReading (forwardExponent c)) ∧
      spectralPoleReading (realize c).2 = ((2 * (legReading (forwardExponent c)).re : ℝ) : ℂ)) ∧
    (∀ c : WholeContent, (NodeContent c ↔ (legReading (forwardExponent c)).re = 0) ∧
      (NodeContent c → totalNode (realize c).2)) ∧
    (∀ s : ℂ, totalNode s → 1 / 2 - s / 2 = conj (s / 2) → ∀ n : ℕ,
      (realize (n, s.im)).2 = s ∧ NodeContent (n, s.im)) ∧
    ((∀ s, totalNode s → 1 / 2 - s / 2 = conj (s / 2)) ↔ ∀ s, totalNode s → s.re = 1 / 2) :=
  ⟨fun c => ⟨realize_point c, (realize_is_reconciled c).1, (realize_is_reconciled c).2⟩,
   fun n g => the_loops_carry_points_are_whole_contents n g,
   fun hp hq hpq _ _ h1 h2 => two_prime_channels_fix_the_height hp hq hpq h1 h2,
   legReading_conj,
   the_exchanged_exponent_is_the_conjugate_iff,
   fun c => ⟨at_a_content_the_return_reading_is_the_forward_conjugated c,
     at_a_content_the_total_is_twice_the_forward_real_part c⟩,
   fun c => ⟨a_content_is_a_node_iff c, a_node_content_is_a_node_of_the_total c⟩,
   fun s hs hc n => a_node_with_conjugate_legs_is_a_content hs hc n,
   every_node_has_conjugate_legs_iff⟩

/-! ## Axiom footprint -/

#print axioms realize_point
#print axioms realize_is_reconciled
#print axioms the_loops_carry_points_are_whole_contents
#print axioms two_prime_channels_fix_the_height
#print axioms legReading_conj
#print axioms the_exchanged_exponent_is_the_conjugate_iff
#print axioms at_a_content_the_return_reading_is_the_forward_conjugated
#print axioms at_a_content_the_total_is_twice_the_forward_real_part
#print axioms a_content_is_a_node_iff
#print axioms a_node_content_is_a_node_of_the_total
#print axioms a_node_with_conjugate_legs_is_a_content
#print axioms every_node_has_conjugate_legs_iff
#print axioms the_whole_family_carry_realization

end RET.Convergence.TheWholeFamilyCarryRealization
