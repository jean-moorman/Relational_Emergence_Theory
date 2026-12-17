/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheEndsExchangeIsForcedOnTheRuler — an exchange of the arrow's two ends that privileges no depth
  and reverses the passage's order is `σ ↦ 1 − σ` at every real depth; its one fixed depth is `½`;
  on the carry's two outputs it reflects the position within the rung and returns the rung count;
  no continuity, no dyadic restriction and no reversal of translations is assumed

## The three hypotheses

An exchange `e` of the depth ruler is a `RulerEndsExchange` when

  * **it exchanges the arrow's two ends**: `e (card Source) = card Sink` and
    `e (card Sink) = card Source`, the ends' degrees being `0` and `1`
    (`MinimalityIsTheArrowsTwoEnds.source_degree`, `sink_degree`);
  * **it privileges no depth**: `GenerativeLinearityForcing.NoPrivilegedPoint e`, over every depth;
  * **it reverses the passage's direction**: a forward advance goes to a return
    (`ForwardAdvance x y → ForwardAdvance (e y) (e x)`), with no amount carried.

A forward advance is a step of the passage toward the sink, `y = x + t` with `t ≥ 0`. The ruler's
order is exactly that relation (`the_order_is_the_forward_advance`), and reversing the direction is
exactly reversing the order (`reverses_the_direction_iff_antitone`). At the ends the direction agrees
with priority: the source is prior to the sink, the sink is not prior to the source, and the ruler
reads `0 < 1`
(`the_ruler_order_is_priority_at_the_ends`). The exchange swaps the ends, so it carries that order to
its reverse there (`the_exchange_reverses_priority_at_the_ends`).

## Where a depth lives

A depth is the carry's two outputs, a position within the rung and a rung count
(`TheThreeLivesWithinTheRung.the_two_outputs_of_the_rung_carry`), and the return loop's degree takes
every integer (`GPNStrongIntegerBase.degree_surjective`). On those outputs the forced exchange reflects
the position, `r ↦ 1 − r`, and returns the count, `n ↦ −n`, wherever the position is not the bedrock
(`the_exchange_on_the_carry`).

## The forcing

`g x := e x − e 0` is additive (`increment_is_additive`, from
`GenerativeLinearityForcing.homogeneous_fixing_origin_is_additive`). Reversing the direction bounds `g` on
`[−1, 1]` by its values at `±1` (`increment_is_bounded`), so `g` is continuous
(`AddMonoidHom.continuous_of_isBounded_nhds_zero`) and hence `ℝ`-linear (`map_real_smul`). The end
swap gives `g 1 = −1`. So

  > **`the_exchange_is_forced`** — `e x = 1 − x` at every real depth `x`.

## The weld

`e x = x ↔ x = ½` (`the_weld_is_forced`).

## Each hypothesis is load-bearing

  * **without no-privileged-depth**: `x ↦ 1 − x³` swaps the ends and reverses the direction, privileges
    a depth, and does not fix `½` (`ends_swap_and_order_do_not_force`);
  * **without the second end**: `x ↦ 1 − x/2` privileges no depth, reverses the direction and carries
    the source to the sink, but sends the sink to `½` and fixes `⅔` (`one_end_does_not_force`).

## Relation to the shipped premises

The exchange keeps the arrow's span `[0, 1]` (`keeps_the_rung_is_a_consequence`), reverses every
real translation (`reverses_is_a_consequence`), so it is the shipped `EndsExchange` (`the_shipped_premise_is_a_consequence`), it is `feScale` (`agrees_with_feScale`), and
it is a `DyadicEndsExchange` (`the_dyadic_premise_is_a_consequence`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheEndsExchangeIsForcedOnTheDyadicRuler
import RET.Convergence.GenerativeLinearityForcing
import RET.Convergence.TheThreeLivesWithinTheRung
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheEndsExchangeIsForcedOnTheRuler

open RET.Philosophy.PriorityFromInitiality (Source Sink Nothing theArrow initialMap terminalMap sinkPoint)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds (source_degree sink_degree)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint homogeneous_fixing_origin_is_additive)

/-! ## §1 — the ends, and the ruler's order -/

theorem card_source_real : (Fintype.card Source.{0} : ℝ) = 0 := by
  rw [source_degree]; norm_num

theorem card_sink_real : (Fintype.card Sink.{0} : ℝ) = 1 := by
  rw [sink_degree]; norm_num

/-- **F — the ruler's order is priority at the ends.** The source is prior to the sink, the sink is
not prior to the source, and the ruler reads the source below the sink. -/
theorem the_ruler_order_is_priority_at_the_ends :
    RET.Philosophy.PriorityFromInitiality.Prior Source.{0} Sink.{0} ∧
    ¬ RET.Philosophy.PriorityFromInitiality.Prior Sink.{0} Source.{0} ∧
    (Fintype.card Source.{0} : ℝ) < (Fintype.card Sink.{0} : ℝ) := by
  have h := RET.Philosophy.PriorityFromInitiality.source_prior_of_inhabited
    (sinkPoint : Sink.{0})
  refine ⟨h, RET.Philosophy.PriorityFromInitiality.prior_asymm h, ?_⟩
  rw [card_source_real, card_sink_real]; norm_num

/-- A **forward advance** of the passage: a step toward the sink. -/
def ForwardAdvance (x y : ℝ) : Prop := ∃ t : ℝ, 0 ≤ t ∧ y = x + t

/-- **F — the ruler's order is the forward advance.** -/
theorem the_order_is_the_forward_advance (x y : ℝ) : x ≤ y ↔ ForwardAdvance x y :=
  ⟨fun h => ⟨y - x, by linarith, by ring⟩, fun ⟨t, ht, hy⟩ => by linarith⟩

/-- **F — the source-to-sink step is a forward advance.** -/
theorem source_to_sink_is_forward :
    ForwardAdvance (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) :=
  (the_order_is_the_forward_advance _ _).mp (le_of_lt the_ruler_order_is_priority_at_the_ends.2.2)

/-- **F — reversing the passage's direction is reversing the ruler's order.** -/
theorem reverses_the_direction_iff_antitone (e : ℝ → ℝ) :
    (∀ x y, ForwardAdvance x y → ForwardAdvance (e y) (e x)) ↔ Antitone e := by
  constructor
  · intro h x y hxy
    exact (the_order_is_the_forward_advance _ _).mpr
      (h x y ((the_order_is_the_forward_advance _ _).mp hxy))
  · intro h x y hxy
    exact (the_order_is_the_forward_advance _ _).mp
      (h ((the_order_is_the_forward_advance _ _).mpr hxy))

/-! ## §2 — the exchange of the ends on the ruler -/

/-- **An exchange of the arrow's ends on the ruler**: it swaps the ends, privileges no depth, and
reverses the passage's direction. -/
structure RulerEndsExchange (e : ℝ → ℝ) : Prop where
  source_to_sink : e (Fintype.card Source.{0} : ℝ) = (Fintype.card Sink.{0} : ℝ)
  sink_to_source : e (Fintype.card Sink.{0} : ℝ) = (Fintype.card Source.{0} : ℝ)
  no_privileged_point : NoPrivilegedPoint e
  reverses_the_direction : ∀ x y : ℝ, ForwardAdvance x y → ForwardAdvance (e y) (e x)

/-- **F — the end values.** -/
theorem end_values {e : ℝ → ℝ} (h : RulerEndsExchange e) : e 0 = 1 ∧ e 1 = 0 := by
  have h1 := h.source_to_sink
  have h2 := h.sink_to_source
  rw [card_source_real, card_sink_real] at h1 h2
  exact ⟨h1, h2⟩

/-- **F — the exchange reverses priority at the ends.** It reads the sink's image below the
source's. -/
theorem the_exchange_reverses_priority_at_the_ends {e : ℝ → ℝ} (h : RulerEndsExchange e) :
    e (Fintype.card Sink.{0} : ℝ) < e (Fintype.card Source.{0} : ℝ) := by
  rw [h.sink_to_source, h.source_to_sink]
  exact the_ruler_order_is_priority_at_the_ends.2.2

/-! ## §3 — the forcing -/

/-- The increment from the source end. -/
def g (e : ℝ → ℝ) (x : ℝ) : ℝ := e x - e 0

/-- **F — the increment is additive.** -/
theorem increment_is_additive {e : ℝ → ℝ} (h : RulerEndsExchange e) (x y : ℝ) :
    g e (x + y) = g e x + g e y := by
  obtain ⟨φ, hφ⟩ := h.no_privileged_point
  have hnpp : NoPrivilegedPoint (g e) := ⟨φ, fun x a => by unfold g; rw [hφ x a]; ring⟩
  exact homogeneous_fixing_origin_is_additive (g e) hnpp (by unfold g; ring) x y

/-- The increment as an additive map. -/
def gHom {e : ℝ → ℝ} (h : RulerEndsExchange e) : ℝ →+ ℝ where
  toFun := g e
  map_zero' := by unfold g; ring
  map_add' := increment_is_additive h

/-- **F — the exchange reverses the ruler's order.** -/
theorem antitone_of {e : ℝ → ℝ} (h : RulerEndsExchange e) : Antitone e :=
  (reverses_the_direction_iff_antitone e).mp h.reverses_the_direction

/-- **F — reversing the direction bounds the increment on `[−1, 1]`** by its values at `±1`. -/
theorem increment_is_bounded {e : ℝ → ℝ} (h : RulerEndsExchange e) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |g e x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := end_values h
  have hm1 : g e (-1) = 1 := by
    have := increment_is_additive h 1 (-1)
    rw [add_neg_cancel, show g e 0 = 0 by unfold g; ring] at this
    have hg1 : g e 1 = -1 := by unfold g; rw [h0, h1]; norm_num
    linarith
  have hlo : e 1 ≤ e x := antitone_of h hx.2
  have hhi : e x ≤ e (-1) := antitone_of h hx.1
  have hm1' : e (-1) = 2 := by unfold g at hm1; linarith
  unfold g
  rw [h0, abs_le]
  constructor <;> linarith

/-- **F — so the increment is continuous.** -/
theorem increment_is_continuous {e : ℝ → ℝ} (h : RulerEndsExchange e) : Continuous (g e) := by
  have hs : Set.Icc (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hb : Bornology.IsBounded ((gHom h) '' Set.Icc (-1 : ℝ) 1) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact increment_is_bounded h hx
  exact (gHom h).continuous_of_isBounded_nhds_zero hs hb

/-- **F — the unit step is reversed.** -/
theorem the_unit_step_reverses {e : ℝ → ℝ} (h : RulerEndsExchange e) : g e 1 = -1 := by
  obtain ⟨h0, h1⟩ := end_values h
  unfold g; rw [h0, h1]; norm_num

/-- **F — THE EXCHANGE IS FORCED.** At every real depth, `e x = 1 − x`. -/
theorem the_exchange_is_forced {e : ℝ → ℝ} (h : RulerEndsExchange e) (x : ℝ) : e x = 1 - x := by
  have hlin := map_real_smul (gHom h) (increment_is_continuous h) x 1
  simp only [smul_eq_mul, mul_one] at hlin
  have hg : (gHom h) x = g e x := rfl
  have hg1 : (gHom h) 1 = g e 1 := rfl
  rw [hg, hg1, the_unit_step_reverses h] at hlin
  have h0 := (end_values h).1
  unfold g at hlin
  linarith

/-- **F — so it is `feScale`.** -/
theorem agrees_with_feScale {e : ℝ → ℝ} (h : RulerEndsExchange e) (x : ℝ) : e x = feScale x := by
  rw [the_exchange_is_forced h]; rfl

/-! ## §4 — the weld -/

/-- **F — THE WELD IS FORCED.** The exchange fixes exactly `½`. -/
theorem the_weld_is_forced {e : ℝ → ℝ} (h : RulerEndsExchange e) (x : ℝ) :
    e x = x ↔ x = 1 / 2 := by
  rw [the_exchange_is_forced h]
  constructor <;> intro hh <;> linarith

/-- **F — and `feScale` is such an exchange**, so the characterization is inhabited. -/
theorem feScale_is_a_ruler_ends_exchange : RulerEndsExchange feScale where
  source_to_sink := by rw [card_source_real, card_sink_real]; unfold feScale; norm_num
  sink_to_source := by rw [card_source_real, card_sink_real]; unfold feScale; norm_num
  no_privileged_point := ⟨fun a => -a, fun x a => by unfold feScale; ring⟩
  reverses_the_direction := (reverses_the_direction_iff_antitone _).mpr
    (fun x y hxy => by unfold feScale; linarith)

/-! ## §5 — each hypothesis is load-bearing -/

/-- **F — without no-privileged-depth.** `x ↦ 1 − x³` swaps the ends and reverses the order, its
increment depends on the base point, and it does not fix `½`. -/
theorem ends_swap_and_order_do_not_force :
    ((1 : ℝ) - 0 ^ 3 = 1) ∧ ((1 : ℝ) - 1 ^ 3 = 0) ∧
    Antitone (fun x : ℝ => 1 - x ^ 3) ∧
    ¬ NoPrivilegedPoint (fun x : ℝ => 1 - x ^ 3) ∧
    ((1 : ℝ) - (1 / 2) ^ 3 ≠ 1 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · intro x y hxy
    have : x ^ 3 ≤ y ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hxy
    simp only; linarith
  · rintro ⟨φ, hφ⟩
    have h1 := hφ 0 1
    have h2 := hφ 1 1
    norm_num at h1 h2
    linarith

/-- **F — without the second end.** `x ↦ 1 − x/2` privileges no depth, reverses the order and
carries the source to the sink, but sends the sink to `½` and fixes `⅔`. -/
theorem one_end_does_not_force :
    NoPrivilegedPoint (fun x : ℝ => 1 - x / 2) ∧
    ((1 : ℝ) - 0 / 2 = 1) ∧ ((1 : ℝ) - 1 / 2 = 1 / 2) ∧
    Antitone (fun x : ℝ => 1 - x / 2) ∧
    ((1 : ℝ) - (2 / 3) / 2 = 2 / 3) :=
  ⟨⟨fun a => -(a / 2), fun x a => by ring⟩, by norm_num, by norm_num,
   fun x y hxy => by simp only; linarith, by norm_num⟩

/-! ## §6 — the shipped premises are consequences -/

open RET.Convergence.TheArrowsEndsForceTheReflection (Reverses EndsExchange)
open RET.Convergence.TheEndsExchangeIsForcedOnTheDyadicRuler (DyadicEndsExchange)

/-- **F — it keeps the arrow's span.** -/
theorem keeps_the_rung_is_a_consequence {e : ℝ → ℝ} (h : RulerEndsExchange e) (x : ℝ)
    (hx : x ∈ Set.Icc (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ)) :
    e x ∈ Set.Icc (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) := by
  rw [card_source_real, card_sink_real] at hx ⊢
  rw [the_exchange_is_forced h]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- **F — ON THE CARRY'S TWO OUTPUTS: the exchange reflects the position within the rung and returns
the rung count.** Off the bedrock, the position `r` goes to `1 − r` and the count `n` to `−n`. -/
theorem the_exchange_on_the_carry {e : ℝ → ℝ} (h : RulerEndsExchange e) (x : ℝ)
    (hr : Int.fract x ≠ 0) :
    Int.fract (e x) = 1 - Int.fract x ∧ ⌊e x⌋ = -⌊x⌋ := by
  rw [the_exchange_is_forced h]
  have hf : Int.fract (1 - x) = 1 - Int.fract x := by
    rw [show (1 : ℝ) - x = -x + 1 by ring, Int.fract_add_one, Int.fract_neg hr]
  refine ⟨hf, ?_⟩
  have h1 : ((⌊1 - x⌋ : ℤ) : ℝ) = (1 - x) - Int.fract (1 - x) := by
    rw [Int.fract]; ring
  have h2 : ((⌊x⌋ : ℤ) : ℝ) = x - Int.fract x := by rw [Int.fract]; ring
  have h3 : ((⌊1 - x⌋ : ℤ) : ℝ) = ((-⌊x⌋ : ℤ) : ℝ) := by
    rw [h1, hf]; push_cast; rw [h2]; ring
  exact_mod_cast h3

/-- **F (re-exported) — a depth is a position within the rung plus a rung count**, and the return
loop's degree takes every integer. -/
theorem a_depth_is_position_and_count :
    (∀ d : ℝ, RET.Neuro.WeldIsCarryNotErasure.residue 1 d +
        (RET.Neuro.WeldIsCarryNotErasure.carried 1 d : ℝ) = d ∧
      0 ≤ RET.Neuro.WeldIsCarryNotErasure.residue 1 d ∧
      RET.Neuro.WeldIsCarryNotErasure.residue 1 d < 1) ∧
    Function.Surjective
      (RET.Convergence.GPNStrongIntegerBase.degree :
        RET.Convergence.GPNStrongReturnFlow.GenC Empty → ℤ) :=
  ⟨RET.Convergence.TheThreeLivesWithinTheRung.the_two_outputs_of_the_rung_carry,
   RET.Convergence.GPNStrongIntegerBase.degree_surjective⟩

/-- **F — it reverses every real translation.** -/
theorem reverses_is_a_consequence {e : ℝ → ℝ} (h : RulerEndsExchange e) : Reverses e := by
  intro x t
  rw [the_exchange_is_forced h, the_exchange_is_forced h]; ring

/-- **F — so the shipped `EndsExchange` is a consequence.** -/
theorem the_shipped_premise_is_a_consequence {e : ℝ → ℝ} (h : RulerEndsExchange e) :
    EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e :=
  ⟨h.source_to_sink, reverses_is_a_consequence h⟩

/-- **F — and so is the dyadic one.** -/
theorem the_dyadic_premise_is_a_consequence {e : ℝ → ℝ} (h : RulerEndsExchange e) :
    DyadicEndsExchange e :=
  ⟨h.source_to_sink, h.sink_to_source,
   ⟨fun a => -a, fun x a _ _ => by rw [the_exchange_is_forced h, the_exchange_is_forced h]; ring⟩⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the ends' exchange is forced on the ruler.**

(i) The ruler's order is the passage's forward advance, and reversing the direction is reversing the
order; at the ends it is priority: the source is prior to the sink and not conversely, and the ruler
reads `0 < 1`.
(ii) An exchange that swaps the arrow's ends, privileges no depth and reverses the passage's
direction (a forward advance goes to a return) is
`σ ↦ 1 − σ` at every real depth, and `feScale` is one.
(iii) Its only fixed depth is `½`.
(iv) On the carry's two outputs it reflects the position within the rung and returns the rung count.
(v) Without no-privileged-depth `1 − x³` remains; without the second end `1 − x/2` remains.
(vi) Keeping the arrow's span, the reversal of every real translation, the shipped `EndsExchange` and
the dyadic exchange are consequences. -/
theorem the_ends_exchange_is_forced_on_the_ruler :
    (∀ x y : ℝ, x ≤ y ↔ ForwardAdvance x y) ∧
    (∀ e : ℝ → ℝ, (∀ x y, ForwardAdvance x y → ForwardAdvance (e y) (e x)) ↔ Antitone e) ∧
    (RET.Philosophy.PriorityFromInitiality.Prior Source.{0} Sink.{0} ∧
      ¬ RET.Philosophy.PriorityFromInitiality.Prior Sink.{0} Source.{0} ∧
      (Fintype.card Source.{0} : ℝ) < (Fintype.card Sink.{0} : ℝ)) ∧
    (∀ e : ℝ → ℝ, RulerEndsExchange e → ∀ x, e x = 1 - x) ∧
    RulerEndsExchange feScale ∧
    (∀ e : ℝ → ℝ, RulerEndsExchange e → ∀ x, (e x = x ↔ x = 1 / 2)) ∧
    (∀ e : ℝ → ℝ, RulerEndsExchange e → ∀ x, Int.fract x ≠ 0 →
      Int.fract (e x) = 1 - Int.fract x ∧ ⌊e x⌋ = -⌊x⌋) ∧
    (Antitone (fun x : ℝ => 1 - x ^ 3) ∧ ¬ NoPrivilegedPoint (fun x : ℝ => 1 - x ^ 3)) ∧
    (∀ e : ℝ → ℝ, RulerEndsExchange e →
      (∀ x ∈ Set.Icc (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ),
        e x ∈ Set.Icc (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ)) ∧
      Reverses e ∧ EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e ∧
      DyadicEndsExchange e) :=
  ⟨the_order_is_the_forward_advance, reverses_the_direction_iff_antitone,
   the_ruler_order_is_priority_at_the_ends,
   fun _ h x => the_exchange_is_forced h x,
   feScale_is_a_ruler_ends_exchange,
   fun _ h x => the_weld_is_forced h x,
   fun _ h x hr => the_exchange_on_the_carry h x hr,
   ⟨ends_swap_and_order_do_not_force.2.2.1, ends_swap_and_order_do_not_force.2.2.2.1⟩,
   fun _ h => ⟨keeps_the_rung_is_a_consequence h, reverses_is_a_consequence h,
     the_shipped_premise_is_a_consequence h, the_dyadic_premise_is_a_consequence h⟩⟩

/-! ## Axiom footprint -/

#print axioms increment_is_additive
#print axioms increment_is_bounded
#print axioms increment_is_continuous
#print axioms the_exchange_is_forced
#print axioms agrees_with_feScale
#print axioms the_weld_is_forced
#print axioms feScale_is_a_ruler_ends_exchange
#print axioms ends_swap_and_order_do_not_force
#print axioms the_ruler_order_is_priority_at_the_ends
#print axioms the_order_is_the_forward_advance
#print axioms source_to_sink_is_forward
#print axioms reverses_the_direction_iff_antitone
#print axioms antitone_of
#print axioms the_exchange_reverses_priority_at_the_ends
#print axioms keeps_the_rung_is_a_consequence
#print axioms the_exchange_on_the_carry
#print axioms a_depth_is_position_and_count
#print axioms one_end_does_not_force
#print axioms reverses_is_a_consequence
#print axioms the_shipped_premise_is_a_consequence
#print axioms the_dyadic_premise_is_a_consequence
#print axioms the_ends_exchange_is_forced_on_the_ruler

end RET.Convergence.TheEndsExchangeIsForcedOnTheRuler
