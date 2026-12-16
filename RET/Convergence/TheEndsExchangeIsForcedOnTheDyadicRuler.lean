/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheEndsExchangeIsForcedOnTheDyadicRuler — an exchange of the arrow's two ends with no privileged
  point is `σ ↦ 1 − σ` at every depth the doubling addresses, and its one fixed depth is `½`; no
  continuum and no reversal of real translations is assumed

## The two hypotheses

An exchange `e` of the depth ruler is a `DyadicEndsExchange` when

  * **it exchanges the arrow's two ends**: `e (card Source) = card Sink` and
    `e (card Sink) = card Source`, the ends' degrees being `0` and `1`
    (`MinimalityIsTheArrowsTwoEnds.source_degree`, `sink_degree`);
  * **it privileges no depth**: on the dyadic depths its increment does not depend on the base point,
    `e (x + a) = e x + φ a` for one map `φ`. This is `GenerativeLinearityForcing.NoPrivilegedPoint`
    restricted to the depths the doubling addresses.

The **dyadic depths** `m / 2ⁿ` are the depths reached by halving: a rung is two legs
(`TheLegsForceTheDoubling.minimal_closing_traversal`), and each further doubling halves again. Only
their closure under addition, negation and halving is used (`isDyadic_add`, `isDyadic_neg`,
`isDyadic_half`).

## The forcing

`g x := e x − e 0` is additive on the dyadic depths (`increment_is_additive`). The end swap gives
`g 1 = −1` (`the_unit_step_reverses`). Halving divides by two (`halving_halves`), and integer
multiples multiply (`zsmul_scales`). So

  > **`the_exchange_is_forced`** — `e x = 1 − x` at every dyadic depth `x`.

No continuity, monotonicity or measurability enters: additivity on a group closed under halving,
plus one value, already pins the map.

## The weld

`½` is a dyadic depth, `e ½ = ½`, and it is the only dyadic fixed point (`the_weld_is_forced`). On
the integer depths alone the exchange fixes nothing (`no_integer_weld`): the weld appears with the
first halving.

## Each hypothesis is load-bearing

  * **without no-privileged-point**: an exchange swapping the ends and fixing `¼`
    (`ends_swap_alone_does_not_force`). The shipped `σ ↦ 1 − σ + sin 4πσ`
    (`TheArrowsEndsForceTheReflection.legs_alone_do_not_force`) fails this hypothesis too
    (`the_shipped_glide_privileges_a_depth`);
  * **without the second end**: `x ↦ 1 − 2x` has no privileged point and carries the source to the
    sink, but sends the sink to `−1` and fixes `⅓`, which is not a dyadic depth
    (`one_end_alone_does_not_force`).

## Relation to the shipped premise

The shipped `EndsExchange (card Source) (card Sink) e`, whose `reverses` field is
`∀ x t : ℝ, e (x + t) = e x − t`, implies `DyadicEndsExchange e` (`shipped_premise_implies_dyadic`).
The converse fails: a map that is `1 − x` on the dyadic depths and `0` elsewhere is a
`DyadicEndsExchange` and does not reverse real translations (`dyadic_is_strictly_weaker`). So every
weld-at-`½` conclusion read on the depths the doubling addresses holds from the two native
hypotheses alone, and it agrees there with `feScale` (`agrees_with_feScale`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheArrowsEndsForceTheReflection
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheEndsExchangeIsForcedOnTheDyadicRuler

open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds (source_degree sink_degree)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)

/-! ## §1 — the dyadic depths -/

/-- A **dyadic depth**: `m / 2ⁿ`, a depth reached by halving the rung `n` times. -/
def IsDyadic (x : ℝ) : Prop := ∃ (m : ℤ) (n : ℕ), x = (m : ℝ) / 2 ^ n

theorem isDyadic_zero : IsDyadic 0 := ⟨0, 0, by simp⟩

theorem isDyadic_one : IsDyadic 1 := ⟨1, 0, by simp⟩

theorem isDyadic_int (m : ℤ) : IsDyadic (m : ℝ) := ⟨m, 0, by simp⟩

/-- **F — the half is a dyadic depth.** -/
theorem isDyadic_half : IsDyadic (1 / 2) := ⟨1, 1, by norm_num⟩

theorem isDyadic_neg {x : ℝ} (h : IsDyadic x) : IsDyadic (-x) := by
  obtain ⟨m, n, rfl⟩ := h
  exact ⟨-m, n, by push_cast; ring⟩

theorem isDyadic_add {x y : ℝ} (hx : IsDyadic x) (hy : IsDyadic y) : IsDyadic (x + y) := by
  obtain ⟨m, n, rfl⟩ := hx
  obtain ⟨k, l, rfl⟩ := hy
  refine ⟨m * 2 ^ l + k * 2 ^ n, n + l, ?_⟩
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2l : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  rw [pow_add]
  field_simp

/-- **F — halving a dyadic depth gives a dyadic depth.** -/
theorem isDyadic_halve {x : ℝ} (h : IsDyadic x) : IsDyadic (x / 2) := by
  obtain ⟨m, n, rfl⟩ := h
  exact ⟨m, n + 1, by rw [pow_succ]; field_simp⟩

theorem isDyadic_unit (n : ℕ) : IsDyadic (1 / 2 ^ n) := ⟨1, n, by simp⟩

/-! ## §2 — the dyadic exchange of the ends -/

/-- An **exchange of the arrow's ends with no privileged depth**, on the dyadic ruler. -/
structure DyadicEndsExchange (e : ℝ → ℝ) : Prop where
  /-- it carries the source end to the sink end -/
  source_to_sink : e (Fintype.card Source.{0} : ℝ) = (Fintype.card Sink.{0} : ℝ)
  /-- and the sink end to the source end -/
  sink_to_source : e (Fintype.card Sink.{0} : ℝ) = (Fintype.card Source.{0} : ℝ)
  /-- its increment on the dyadic depths does not depend on the base point -/
  no_privileged_point :
    ∃ φ : ℝ → ℝ, ∀ x a : ℝ, IsDyadic x → IsDyadic a → e (x + a) = e x + φ a

theorem card_source_real : (Fintype.card Source.{0} : ℝ) = 0 := by
  rw [source_degree]; norm_num

theorem card_sink_real : (Fintype.card Sink.{0} : ℝ) = 1 := by
  rw [sink_degree]; norm_num

/-- **F — the end values.** -/
theorem end_values {e : ℝ → ℝ} (h : DyadicEndsExchange e) : e 0 = 1 ∧ e 1 = 0 := by
  have h1 := h.source_to_sink
  have h2 := h.sink_to_source
  rw [card_source_real, card_sink_real] at h1 h2
  exact ⟨h1, h2⟩

/-! ## §3 — the forcing -/

/-- The increment from the source end. -/
def g (e : ℝ → ℝ) (x : ℝ) : ℝ := e x - e 0

/-- **F — the increment is additive on the dyadic depths.** -/
theorem increment_is_additive {e : ℝ → ℝ} (h : DyadicEndsExchange e) {x a : ℝ}
    (hx : IsDyadic x) (ha : IsDyadic a) : g e (x + a) = g e x + g e a := by
  obtain ⟨φ, hφ⟩ := h.no_privileged_point
  have h0 : e (0 + a) = e 0 + φ a := hφ 0 a isDyadic_zero ha
  rw [zero_add] at h0
  unfold g
  rw [hφ x a hx ha, h0]
  ring

/-- **F — the unit step is reversed**: `g 1 = −1`. -/
theorem the_unit_step_reverses {e : ℝ → ℝ} (h : DyadicEndsExchange e) : g e 1 = -1 := by
  obtain ⟨h0, h1⟩ := end_values h
  unfold g; rw [h0, h1]; norm_num

/-- **F — halving halves.** -/
theorem halving_halves {e : ℝ → ℝ} (h : DyadicEndsExchange e) {y : ℝ} (hy : IsDyadic y) :
    g e (y / 2) = g e y / 2 := by
  have hh := isDyadic_halve hy
  have := increment_is_additive h hh hh
  rw [add_halves] at this
  linarith

/-- **F — the unit at depth `n` is reversed**: `g (1/2ⁿ) = −1/2ⁿ`. -/
theorem unit_at_depth {e : ℝ → ℝ} (h : DyadicEndsExchange e) (n : ℕ) :
    g e (1 / 2 ^ n) = -(1 / 2 ^ n) := by
  induction n with
  | zero => simpa using the_unit_step_reverses h
  | succ k ih =>
      have hk := halving_halves h (isDyadic_unit k)
      have e1 : (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by rw [pow_succ]; field_simp
      rw [e1, hk, ih]; ring

theorem g_zero (e : ℝ → ℝ) : g e 0 = 0 := by unfold g; ring

/-- **F — natural multiples scale.** -/
theorem nsmul_scales {e : ℝ → ℝ} (h : DyadicEndsExchange e) {y : ℝ} (hy : IsDyadic y) (k : ℕ) :
    g e (k * y) = k * g e y := by
  induction k with
  | zero => simp [g_zero]
  | succ j ih =>
      have hj : IsDyadic ((j : ℝ) * y) := by
        obtain ⟨m, n, rfl⟩ := hy
        exact ⟨j * m, n, by push_cast; ring⟩
      have := increment_is_additive h hj hy
      push_cast
      rw [add_mul, one_mul, this, ih]; ring

/-- **F — negation reverses.** -/
theorem neg_reverses {e : ℝ → ℝ} (h : DyadicEndsExchange e) {y : ℝ} (hy : IsDyadic y) :
    g e (-y) = -g e y := by
  have := increment_is_additive h hy (isDyadic_neg hy)
  rw [add_neg_cancel, g_zero] at this
  linarith

/-- **F — integer multiples scale.** -/
theorem zsmul_scales {e : ℝ → ℝ} (h : DyadicEndsExchange e) {y : ℝ} (hy : IsDyadic y) (m : ℤ) :
    g e (m * y) = m * g e y := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · push_cast; exact nsmul_scales h hy k
  · have hk : IsDyadic ((k : ℝ) * y) := by
      obtain ⟨m', n, rfl⟩ := hy
      exact ⟨k * m', n, by push_cast; ring⟩
    push_cast
    rw [neg_mul, neg_reverses h hk, nsmul_scales h hy k]; ring

/-- **F — THE EXCHANGE IS FORCED.** At every dyadic depth, `e x = 1 − x`. -/
theorem the_exchange_is_forced {e : ℝ → ℝ} (h : DyadicEndsExchange e) {x : ℝ}
    (hx : IsDyadic x) : e x = 1 - x := by
  obtain ⟨m, n, rfl⟩ := hx
  have hsplit : (m : ℝ) / 2 ^ n = m * (1 / 2 ^ n) := by ring
  have hg := zsmul_scales h (isDyadic_unit n) m
  rw [unit_at_depth h n, ← hsplit] at hg
  have h0 := (end_values h).1
  unfold g at hg
  rw [h0] at hg
  linarith

/-- **F — so it is `feScale` on the dyadic depths.** -/
theorem agrees_with_feScale {e : ℝ → ℝ} (h : DyadicEndsExchange e) {x : ℝ} (hx : IsDyadic x) :
    e x = feScale x := by
  rw [the_exchange_is_forced h hx]; rfl

/-- **F — it is an involution on the dyadic depths.** -/
theorem the_exchange_is_an_involution {e : ℝ → ℝ} (h : DyadicEndsExchange e) {x : ℝ}
    (hx : IsDyadic x) : e (e x) = x := by
  have hex : IsDyadic (e x) := by
    rw [the_exchange_is_forced h hx, sub_eq_add_neg]
    exact isDyadic_add isDyadic_one (isDyadic_neg hx)
  rw [the_exchange_is_forced h hex, the_exchange_is_forced h hx]; ring

/-- **F — it carries the forward leg's dyadic depths onto the return leg's.** -/
theorem the_forward_leg_goes_to_the_return_leg {e : ℝ → ℝ} (h : DyadicEndsExchange e) {x : ℝ}
    (hx : IsDyadic x) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 1 / 2 ≤ e x ∧ e x ≤ 1 := by
  rw [the_exchange_is_forced h hx]
  constructor <;> linarith

/-! ## §4 — the weld -/

/-- **F — THE WELD IS FORCED.** `½` is a dyadic depth, the exchange fixes it, and it is the only
dyadic depth the exchange fixes. -/
theorem the_weld_is_forced {e : ℝ → ℝ} (h : DyadicEndsExchange e) :
    IsDyadic (1 / 2) ∧ e (1 / 2) = 1 / 2 ∧
    ∀ x : ℝ, IsDyadic x → (e x = x ↔ x = 1 / 2) := by
  refine ⟨isDyadic_half, ?_, fun x hx => ?_⟩
  · rw [the_exchange_is_forced h isDyadic_half]; norm_num
  · rw [the_exchange_is_forced h hx]
    constructor <;> intro hh <;> linarith

/-- **F — on the integer depths alone there is no weld.** The fixed point appears with the first
halving. -/
theorem no_integer_weld {e : ℝ → ℝ} (h : DyadicEndsExchange e) (n : ℤ) : e n ≠ n := by
  rw [the_exchange_is_forced h (isDyadic_int n)]
  intro hn
  have h2 : (2 * n : ℝ) = 1 := by linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-! ## §5 — each hypothesis is load-bearing -/

open Classical in
/-- **F — the ends' swap alone does not force the exchange.** A map swapping `0` and `1` and fixing
every other depth fixes `¼`. -/
theorem ends_swap_alone_does_not_force :
    ∃ e : ℝ → ℝ, e 0 = 1 ∧ e 1 = 0 ∧ e (1 / 4) = 1 / 4 ∧ IsDyadic (1 / 4) := by
  refine ⟨fun x => if x = 0 then 1 else if x = 1 then 0 else x, by simp, by simp, ?_,
    ⟨1, 2, by norm_num⟩⟩
  simp only
  rw [if_neg (by norm_num), if_neg (by norm_num)]

/-- **F — the shipped glide privileges a depth.** `σ ↦ 1 − σ + sin 4πσ`, which reverses every
advance on the legs' lattice, does not have a base-point-independent increment on the dyadic depths:
the increment by `⅛` differs at `0` and at `⅛`. -/
theorem the_shipped_glide_privileges_a_depth :
    ¬ ∃ φ : ℝ → ℝ, ∀ x a : ℝ, IsDyadic x → IsDyadic a →
      (1 - (x + a) + Real.sin (4 * Real.pi * (x + a)))
        = (1 - x + Real.sin (4 * Real.pi * x)) + φ a := by
  rintro ⟨φ, hφ⟩
  have d8 : IsDyadic (1 / 8) := ⟨1, 3, by norm_num⟩
  have h1 := hφ 0 (1 / 8) isDyadic_zero d8
  have h2 := hφ (1 / 8) (1 / 8) d8 d8
  have s1 : Real.sin (4 * Real.pi * (0 + 1 / 8)) = 1 := by
    rw [show 4 * Real.pi * (0 + 1 / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have s2 : Real.sin (4 * Real.pi * (1 / 8 + 1 / 8)) = 0 := by
    rw [show 4 * Real.pi * (1 / 8 + 1 / 8) = Real.pi by ring, Real.sin_pi]
  have s3 : Real.sin (4 * Real.pi * (1 / 8)) = 1 := by
    rw [show 4 * Real.pi * (1 / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [s1, mul_zero, Real.sin_zero] at h1
  rw [s2, s3] at h2
  linarith

/-- **F — one end alone does not force it either.** `x ↦ 1 − 2x` privileges no depth and carries the
source to the sink, but sends the sink to `−1` and fixes `⅓`, which is not on the ruler. -/
theorem one_end_alone_does_not_force :
    (∀ x a : ℝ, (1 - 2 * (x + a)) = (1 - 2 * x) + (-2 * a)) ∧
    ((1 : ℝ) - 2 * 0 = 1) ∧ ((1 : ℝ) - 2 * 1 = -1) ∧
    (∀ x : ℝ, 1 - 2 * x = x ↔ x = 1 / 3) ∧ ¬ IsDyadic (1 / 3) := by
  refine ⟨fun x a => by ring, by norm_num, by norm_num, fun x => ⟨fun h => by linarith,
    fun h => by rw [h]; norm_num⟩, ?_⟩
  rintro ⟨m, n, hmn⟩
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : (2 : ℝ) ^ n = 3 * m := by
    field_simp at hmn; linarith
  have h4 : ((2 ^ n : ℕ) : ℤ) = 3 * m := by exact_mod_cast h3
  have h5 : (3 : ℤ) ∣ ((2 ^ n : ℕ) : ℤ) := ⟨m, h4⟩
  have h6 : (3 : ℕ) ∣ 2 ^ n := by exact_mod_cast h5
  have h7 : (3 : ℕ) ∣ 2 := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h6)
  omega

/-! ## §6 — relation to the shipped premise -/

open RET.Convergence.TheArrowsEndsForceTheReflection (EndsExchange)

/-- **F — the shipped premise implies the dyadic one.** -/
theorem shipped_premise_implies_dyadic {e : ℝ → ℝ}
    (h : EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e) :
    DyadicEndsExchange e where
  source_to_sink := h.swaps
  sink_to_source := by
    have := h.reverses (Fintype.card Source.{0} : ℝ) 1
    rw [card_source_real, zero_add] at this
    rw [card_sink_real, card_source_real, this]
    have hs := h.swaps
    rw [card_source_real, card_sink_real] at hs
    rw [hs]; ring
  no_privileged_point := ⟨fun a => -a, fun x a _ _ => by rw [h.reverses x a]; ring⟩

open Classical in
/-- **F — and it is strictly weaker.** A map that is `1 − x` on the dyadic depths and `0` elsewhere
is a dyadic exchange of the ends, and does not reverse real translations. -/
theorem dyadic_is_strictly_weaker :
    ∃ e : ℝ → ℝ, DyadicEndsExchange e ∧
      ¬ RET.Convergence.TheArrowsEndsForceTheReflection.Reverses e := by
  let e : ℝ → ℝ := fun x => if IsDyadic x then 1 - x else 0
  have he : ∀ x, IsDyadic x → e x = 1 - x := fun x hx => if_pos hx
  refine ⟨e, ⟨?_, ?_, ⟨fun a => -a, fun x a hx ha => ?_⟩⟩, ?_⟩
  · rw [card_source_real, card_sink_real, he 0 isDyadic_zero]; norm_num
  · rw [card_source_real, card_sink_real, he 1 isDyadic_one]; norm_num
  · rw [he _ (isDyadic_add hx ha), he x hx]; ring
  · intro hr
    have hnd : ¬ IsDyadic (1 / 3) := (one_end_alone_does_not_force).2.2.2.2
    have h1 := hr 0 (1 / 3)
    rw [zero_add, he 0 isDyadic_zero] at h1
    have h2 : e (1 / 3) = 0 := if_neg hnd
    rw [h2] at h1
    norm_num at h1

/-! ## §7 — capstone -/

/-- **F (capstone) — the ends' exchange is forced on the dyadic ruler.**

(i) An exchange that swaps the arrow's two ends and privileges no dyadic depth is `σ ↦ 1 − σ` at
every dyadic depth: `feScale` there, an involution, carrying the forward leg onto the return leg.
(ii) `½` is a dyadic depth, it is fixed, and it is the only dyadic depth fixed; on the integers
alone nothing is fixed.
(iii) Each hypothesis is load-bearing: the end swap alone admits a map fixing `¼`; the
shipped glide privileges a depth; one end alone admits `1 − 2x`, whose fixed point `⅓` is off the
ruler.
(iv) The shipped premise (reversal of every real translation) implies these hypotheses, and is
strictly stronger. -/
theorem the_ends_exchange_is_forced_on_the_dyadic_ruler :
    (∀ e : ℝ → ℝ, DyadicEndsExchange e → ∀ x : ℝ, IsDyadic x → e x = 1 - x) ∧
    (∀ e : ℝ → ℝ, DyadicEndsExchange e → ∀ x : ℝ, IsDyadic x → e x = feScale x) ∧
    (∀ e : ℝ → ℝ, DyadicEndsExchange e →
      IsDyadic (1 / 2) ∧ e (1 / 2) = 1 / 2 ∧ ∀ x : ℝ, IsDyadic x → (e x = x ↔ x = 1 / 2)) ∧
    (∀ e : ℝ → ℝ, DyadicEndsExchange e → ∀ n : ℤ, e n ≠ n) ∧
    (∃ e : ℝ → ℝ, e 0 = 1 ∧ e 1 = 0 ∧ e (1 / 4) = 1 / 4 ∧ IsDyadic (1 / 4)) ∧
    (∀ e : ℝ → ℝ,
      EndsExchange (Fintype.card Source.{0} : ℝ) (Fintype.card Sink.{0} : ℝ) e →
      DyadicEndsExchange e) ∧
    (∃ e : ℝ → ℝ, DyadicEndsExchange e ∧
      ¬ RET.Convergence.TheArrowsEndsForceTheReflection.Reverses e) :=
  ⟨fun _ h _ hx => the_exchange_is_forced h hx,
   fun _ h _ hx => agrees_with_feScale h hx,
   fun _ h => the_weld_is_forced h,
   fun _ h n => no_integer_weld h n,
   ends_swap_alone_does_not_force,
   fun _ h => shipped_premise_implies_dyadic h,
   dyadic_is_strictly_weaker⟩

/-! ## Axiom footprint -/

#print axioms increment_is_additive
#print axioms the_unit_step_reverses
#print axioms halving_halves
#print axioms unit_at_depth
#print axioms zsmul_scales
#print axioms the_exchange_is_forced
#print axioms agrees_with_feScale
#print axioms the_exchange_is_an_involution
#print axioms the_weld_is_forced
#print axioms no_integer_weld
#print axioms ends_swap_alone_does_not_force
#print axioms the_shipped_glide_privileges_a_depth
#print axioms one_end_alone_does_not_force
#print axioms shipped_premise_implies_dyadic
#print axioms dyadic_is_strictly_weaker
#print axioms the_ends_exchange_is_forced_on_the_dyadic_ruler

end RET.Convergence.TheEndsExchangeIsForcedOnTheDyadicRuler
