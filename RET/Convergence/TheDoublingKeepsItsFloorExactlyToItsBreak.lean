/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheDoublingKeepsItsFloorExactlyToItsBreak — `rung n`, the integral seed doubled `n` times, keeps the
  pairwise floor (`KeepsFloor`) and has no zero divisor (`KeepsDivision`) exactly at `n ≤ 3`, hosts an
  element squaring to minus its unit (`HostsTheQuarterTurn`) exactly at `n ≠ 0`; so `DoublingLevel`,
  the depths with both, has three elements; the `n`-bit addresses number `2 ^ n`

**Depth count used throughout: code-depth.** `rung 0` is the seed `ℤ` (ι), `rung 1` the first
doubling (η), `rung 2` the second (ν), `rung 3` the third (σ); ν is the third level counted from ι and
has code-depth `2`. Every numeral `n` below is a code-depth.

## §0–§2 — the doubling at every depth

`rung n` is `ℤ` doubled `n` times by `CD` (the unit laws and the old half proved in §0), with the unit `⟨one, 0⟩` at each doubling; `rung 3` is
`OO` and `rung 4` is `CD OO`, as carriers, by `rfl`. Each rung sits in the next as its old half
`a ↦ ⟨a, 0⟩`, injective and multiplicative (`embed_injective`, `embed_mul`).

## §3–§5 — the floor, the division property and associativity at every depth

`KeepsFloor n` (left alternativity of every pair), `KeepsDivision n` (no zero divisor) and
`Associates n` each descend through the old half. With the shipped facts at code-depths two, three and
four: `keepsFloor_iff : KeepsFloor n ↔ n ≤ 3`, `keepsDivision_iff : KeepsDivision n ↔ n ≤ 3`,
`associates_iff : Associates n ↔ n ≤ 2`; the two caps agree (`the_two_caps_agree`), and the one depth
bounding the floor depths is the first that does not associate (`the_cap_is_unique`).

## §6 — the products that meet the doubling's demands

That no product meeting the doubling's demands keeps both floors past code-depth `3`, and that none meets
the norm demands at code-depth `4`, is in `TheDoublingsDemandsCannotKeepTheFloorPastTheCap`, which
imports this module; this module's imports carry no `import Mathlib`.

## §7 — the floor depths and their stems

`FloorDepth := {n // KeepsFloor n}` has four elements (`card_floorDepth`); `hopfStem` on it has image
`{0, 1, 3, 7}` (`floor_stems`), is strictly increasing (`hopfStem_strictMono`), and each of those
stems is carried by exactly one floor depth (`card_stemFiber`); the floor depths other than the seed
are three (`card_nonseed_floorDepth`).

## §8 — the lower end: the quarter-turn

`rung (n + 1)` hosts the quarter-turn — its new unit `⟨0, one⟩` squares to minus its unit
(`hosts_the_quarter_turn_succ`) — and the seed hosts none, no integer squaring to `−1`
(`seed_hosts_no_quarter_turn`); so `hostsTheQuarterTurn_iff : HostsTheQuarterTurn n ↔ n ≠ 0`.

## §9 — the levels

`DoublingLevel := {n // HostsTheQuarterTurn n ∧ KeepsFloor n}`: its depths are `1, 2, 3`
(`isLevel_iff`), it has three elements (`card_doublingLevel`), and it is the non-seed floor depths
(`isLevel_iff_nonseed`).

## §10 — addresses

The `n`-bit addresses (`Fin n → Bool`) number `doublingDim n = 2 ^ n` (`card_addresses`), the non-null
ones `hopfStem n = 2 ^ n − 1` (`card_nonnull_addresses`); at a level `doublingDim` is at most `8`
(`level_addresses_le_eight`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.CayleyDicksonZeroDivisorCap
import RET.Convergence.HopfStemFromDoublingDepth
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables false

namespace RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (StarConj conj CD CC HH OO e1 e2 eL associator_e1_e2_eL_ne_zero re_mul im_mul)
open RET.Convergence.HopfStemFromDoublingDepth (hopfStem doublingDim)

/-! ## §0 — the doubling's unit and old half -/

section CDLaws
variable {A : Type} [NonUnitalNonAssocRing A] [StarConj A]

theorem cd_unit_left (one : A) (h1 : ∀ a : A, one * a = a) (h2 : ∀ a : A, a * one = a)
    (x : CD A) : (⟨one, 0⟩ : CD A) * x = x := by
  ext <;> simp [h1, h2]

theorem cd_unit_right (one : A) (h2 : ∀ a : A, a * one = a) (h3 : conj one = one)
    (x : CD A) : x * (⟨one, 0⟩ : CD A) = x := by
  ext <;> simp [h2, h3, StarConj.conj_zero]

theorem cd_old_half (a c : A) : (⟨a, 0⟩ : CD A) * ⟨c, 0⟩ = ⟨a * c, 0⟩ := by
  ext <;> simp [StarConj.conj_zero]

end CDLaws

/-! ## §1 — the doubling at every depth -/

/-- A rung of the doubling: a carrier with the doubling's ring structure, its reversal, and a unit
the reversal fixes. -/
structure Rung where
  carrier : Type
  [ring : NonUnitalNonAssocRing carrier]
  [star : StarConj carrier]
  one : carrier
  one_mul : ∀ a : carrier, one * a = a
  mul_one : ∀ a : carrier, a * one = a
  conj_one : conj one = one

attribute [instance] Rung.ring Rung.star

/-- The doubled rung: the carrier `CD A`, its unit `⟨one, 0⟩`. -/
def Rung.double (R : Rung) : Rung where
  carrier := CD R.carrier
  one := ⟨R.one, 0⟩
  one_mul := cd_unit_left R.one R.one_mul R.mul_one
  mul_one := cd_unit_right R.one R.mul_one R.conj_one
  conj_one := by
    show (⟨conj R.one, -0⟩ : CD R.carrier) = ⟨R.one, 0⟩
    rw [R.conj_one, neg_zero]

/-- The integral seed. -/
def seed : Rung where
  carrier := ℤ
  one := 1
  one_mul := one_mul
  mul_one := mul_one
  conj_one := rfl

/-- **The doubling at depth `n`**: the seed doubled `n` times. -/
def rung : ℕ → Rung
  | 0 => seed
  | n + 1 => (rung n).double

/-- **F — depth three is the octonion rung**, as carriers. -/
theorem rung_three : (rung 3).carrier = OO := rfl

/-- **F — depth four is the next doubling.** -/
theorem rung_four : (rung 4).carrier = CD OO := rfl

/-! ## §2 — each rung sits in the next as its old half -/

/-- The old half: `a ↦ ⟨a, 0⟩`. -/
def embed (n : ℕ) (a : (rung n).carrier) : (rung (n + 1)).carrier := (⟨a, 0⟩ : CD (rung n).carrier)

theorem embed_injective (n : ℕ) : Function.Injective (embed n) := by
  intro a b h
  have := congrArg CD.re h
  exact this

theorem embed_mul (n : ℕ) (a c : (rung n).carrier) :
    embed n a * embed n c = embed n (a * c) :=
  cd_old_half (A := (rung n).carrier) a c

theorem embed_zero (n : ℕ) : embed n 0 = 0 := rfl

/-! ## §3 — the three properties, at every depth -/

/-- The doubling's product at depth `n` **keeps the pairwise floor**. -/
def KeepsFloor (n : ℕ) : Prop := ∀ x y : (rung n).carrier, (x * x) * y = x * (x * y)

/-- The doubling's product at depth `n` **has no zero divisor**. -/
def KeepsDivision (n : ℕ) : Prop :=
  ∀ x y : (rung n).carrier, x * y = 0 → x = 0 ∨ y = 0

/-- The doubling's product at depth `n` **associates**. -/
def Associates (n : ℕ) : Prop := ∀ x y z : (rung n).carrier, (x * y) * z = x * (y * z)

/-- **F — each property descends from a rung to the one below**, through the old half. -/
theorem keepsFloor_of_succ {n : ℕ} (h : KeepsFloor (n + 1)) : KeepsFloor n := by
  intro x y
  apply embed_injective n
  have := h (embed n x) (embed n y)
  rwa [embed_mul, embed_mul, embed_mul, embed_mul] at this

theorem keepsDivision_of_succ {n : ℕ} (h : KeepsDivision (n + 1)) : KeepsDivision n := by
  intro x y hxy
  have h2 : embed n x * embed n y = 0 := by rw [embed_mul, hxy]; rfl
  rcases h _ _ h2 with hx | hy
  · exact Or.inl (embed_injective n (hx.trans (embed_zero n).symm))
  · exact Or.inr (embed_injective n (hy.trans (embed_zero n).symm))

theorem associates_of_succ {n : ℕ} (h : Associates (n + 1)) : Associates n := by
  intro x y z
  apply embed_injective n
  have := h (embed n x) (embed n y) (embed n z)
  rwa [embed_mul, embed_mul, embed_mul, embed_mul] at this

/-- **F — so each holds at every depth below one where it holds.** -/
theorem of_le {P : ℕ → Prop} (hP : ∀ n, P (n + 1) → P n) {m n : ℕ} (hmn : m ≤ n) (h : P n) :
    P m := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih (hP _ h)

/-- **F — and fails at every depth above one where it fails.** -/
theorem not_of_le {P : ℕ → Prop} (hP : ∀ n, P (n + 1) → P n) {m n : ℕ} (hmn : m ≤ n)
    (h : ¬ P m) : ¬ P n :=
  fun hn => h (of_le hP hmn hn)

/-! ## §4 — the shipped facts at depths two, three and four -/

theorem keepsFloor_three : KeepsFloor 3 :=
  RET.Convergence.TheGluingFloorHoldsForEveryPair.left_alternative

/-- The doubled rung's product is the doubling product on its carrier. -/
theorem double_mul (R : Rung) (x y : R.double.carrier) :
    x * y = (⟨x.re * y.re - conj y.im * x.im, y.im * x.re + x.im * conj y.re⟩ : CD R.carrier) :=
  rfl

set_option maxHeartbeats 2000000 in
theorem not_keepsFloor_four : ¬ KeepsFloor 4 := by
  intro h
  apply RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.the_break_makes_the_sedenions_non_alternative
  intro x y
  exact h x y

theorem keepsDivision_three : KeepsDivision 3 :=
  RET.Convergence.CayleyDicksonZeroDivisorCap.octonion_has_no_zero_divisor

theorem not_keepsDivision_four : ¬ KeepsDivision 4 := by
  intro h
  obtain ⟨x, y, hx, hy, hxy⟩ := RET.Convergence.CayleyDicksonZeroDivisorCap.sedenion_not_division_algebra
  rcases h x y hxy with h' | h'
  · exact hx h'
  · exact hy h'

theorem associates_two : Associates 2 :=
  RET.Convergence.TheBreakIsWhatTheNextDoublingLoses.quaternions_associate

theorem not_associates_three : ¬ Associates 3 := by
  intro h
  apply associator_e1_e2_eL_ne_zero
  exact sub_eq_zero.mpr (h e1 e2 eL)

/-! ## §5 — at every depth -/

/-- **F — THE DOUBLING KEEPS ITS FLOOR EXACTLY AT THE DEPTHS UP TO THREE.** -/
theorem keepsFloor_iff (n : ℕ) : KeepsFloor n ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra hn
    exact not_of_le (fun _ => keepsFloor_of_succ) (show 4 ≤ n by omega) not_keepsFloor_four h
  · intro hn
    exact of_le (fun _ => keepsFloor_of_succ) hn keepsFloor_three

/-- **F — IT HAS NO ZERO DIVISOR EXACTLY AT THE SAME DEPTHS.** -/
theorem keepsDivision_iff (n : ℕ) : KeepsDivision n ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra hn
    exact not_of_le (fun _ => keepsDivision_of_succ) (show 4 ≤ n by omega) not_keepsDivision_four h
  · intro hn
    exact of_le (fun _ => keepsDivision_of_succ) hn keepsDivision_three

/-- **F — IT ASSOCIATES EXACTLY AT THE DEPTHS BELOW THREE.** -/
theorem associates_iff (n : ℕ) : Associates n ↔ n ≤ 2 := by
  constructor
  · intro h
    by_contra hn
    exact not_of_le (fun _ => associates_of_succ) (show 3 ≤ n by omega) not_associates_three h
  · intro hn
    exact of_le (fun _ => associates_of_succ) hn associates_two

/-- **F — THE TWO OBSTRUCTIONS ARE ONE CAP.** Losing the floor and acquiring a zero divisor happen at
the same depth, at every depth. -/
theorem the_two_caps_agree (n : ℕ) : KeepsFloor n ↔ KeepsDivision n := by
  rw [keepsFloor_iff, keepsDivision_iff]

/-- **F — THE NEXT DOUBLING KEEPS THE FLOOR EXACTLY WHEN THIS ONE ASSOCIATES**, at every depth. -/
theorem the_next_keeps_the_floor_iff_this_associates (n : ℕ) :
    KeepsFloor (n + 1) ↔ Associates n := by
  rw [keepsFloor_iff, associates_iff]; omega

/-- **F — the last depth keeping the floor is the first that does not associate.** -/
theorem the_cap_is_the_break :
    KeepsFloor 3 ∧ ¬ Associates 3 ∧ ¬ KeepsFloor 4 ∧ Associates 2 :=
  ⟨keepsFloor_three, not_associates_three, not_keepsFloor_four, associates_two⟩

/-- **F — the cap is unique**: exactly one depth bounds the depths keeping the floor, and it is the
first depth that does not associate. -/
theorem the_cap_is_unique :
    ∃! c : ℕ, (∀ n, KeepsFloor n ↔ n ≤ c) ∧ ¬ Associates c ∧ ∀ m < c, Associates m := by
  refine ⟨3, ⟨keepsFloor_iff, not_associates_three, fun m hm => (associates_iff m).mpr (by omega)⟩,
    ?_⟩
  rintro c ⟨hc, -, -⟩
  have h3 := (hc 3).mp keepsFloor_three
  have h4 : ¬ 4 ≤ c := fun h => not_keepsFloor_four ((hc 4).mpr h)
  omega

/-! ## §7 — the depths keeping the floor, and their stems -/

/-- **The depths at which the doubling keeps its floor**, as a subtype of the depths. -/
abbrev FloorDepth : Type := {n : ℕ // KeepsFloor n}

/-- **F — they are the depths up to the cap.** -/
def floorDepthEquiv : FloorDepth ≃ Fin 4 where
  toFun d := ⟨d.1, by have := (keepsFloor_iff d.1).mp d.2; omega⟩
  invFun i := ⟨i.1, (keepsFloor_iff i.1).mpr (by omega)⟩
  left_inv d := rfl
  right_inv i := rfl

instance : Fintype FloorDepth := Fintype.ofEquiv _ floorDepthEquiv.symm

/-- **F — there are four of them.** -/
theorem card_floorDepth : Fintype.card FloorDepth = 4 := by
  rw [Fintype.card_congr floorDepthEquiv, Fintype.card_fin]

/-- **F — THE STEMS READ ON THE FLOOR DEPTHS ARE `0, 1, 3, 7`.** -/
theorem floor_stems :
    hopfStem '' {n | KeepsFloor n} = ({0, 1, 3, 7} : Set ℕ) := by
  ext s
  simp only [Set.mem_image, Set.mem_setOf_eq, keepsFloor_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    interval_cases n <;> decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩

/-- **F — distinct floor depths have distinct stems.** -/
theorem hopfStem_injective : Function.Injective hopfStem := by
  intro a b h
  unfold hopfStem at h
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have : 2 ^ a = 2 ^ b := by omega
  exact Nat.pow_right_injective (le_refl 2) this

/-- **F — the one depth whose stem is `0` is the seed's.** -/
theorem hopfStem_eq_zero_iff (n : ℕ) : hopfStem n = 0 ↔ n = 0 := by
  constructor
  · intro h
    exact hopfStem_injective (h.trans rfl)
  · rintro rfl; rfl

/-- **F — the floor depths other than the seed are three.** -/
theorem card_nonseed_floorDepth :
    Fintype.card {d : FloorDepth // d.1 ≠ 0} = 3 := by
  rw [Fintype.card_subtype_compl, card_floorDepth]
  · rfl

/-- **F — every floor depth's stem is at most the stem at depth three.** -/
theorem stem_bounded_by_the_cap (d : FloorDepth) : hopfStem d.1 ≤ hopfStem 3 := by
  have := (keepsFloor_iff d.1).mp d.2
  unfold hopfStem
  have : 2 ^ d.1 ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) this
  omega


/-- **F — the stem strictly increases with the depth.** -/
theorem hopfStem_strictMono : StrictMono hopfStem := by
  intro a b h
  unfold hopfStem
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) h
  omega

/-- The floor depths whose stem is `s`. -/
abbrev stemFiber (s : ℕ) : Type := {d : FloorDepth // hopfStem d.1 = s}

/-- **F — at most one floor depth has a given stem.** -/
instance (s : ℕ) : Subsingleton (stemFiber s) :=
  ⟨fun a b => Subtype.ext (Subtype.ext (hopfStem_injective (a.2.trans b.2.symm)))⟩

/-- **F — a stem is carried by a floor depth exactly when it is `0, 1, 3` or `7`.** -/
theorem stemFiber_nonempty_iff (s : ℕ) :
    Nonempty (stemFiber s) ↔ s ∈ ({0, 1, 3, 7} : Set ℕ) := by
  rw [← floor_stems]
  constructor
  · rintro ⟨⟨d, hd⟩⟩
    exact ⟨d.1, d.2, hd⟩
  · rintro ⟨n, hn, hs⟩
    exact ⟨⟨⟨n, hn⟩, hs⟩⟩

/-- **F — and then by exactly one.** -/
theorem card_stemFiber (s : ℕ) (hs : s ∈ ({0, 1, 3, 7} : Set ℕ)) :
    Fintype.card (stemFiber s) = 1 := by
  obtain ⟨x⟩ := (stemFiber_nonempty_iff s).mpr hs
  exact Fintype.card_eq_one_iff.mpr ⟨x, fun y => Subsingleton.elim y x⟩

/-! ## §8 — the lower end: the quarter-turn -/

/-- A depth **hosts the quarter-turn** when some element squares to minus its unit. -/
def HostsTheQuarterTurn (n : ℕ) : Prop := ∃ x : (rung n).carrier, x * x = -(rung n).one

/-- **F — every doubled depth hosts it**: the new unit `⟨0, one⟩` squares to minus the unit. -/
theorem hosts_the_quarter_turn_succ (n : ℕ) : HostsTheQuarterTurn (n + 1) := by
  refine ⟨(⟨0, (rung n).one⟩ : CD (rung n).carrier), ?_⟩
  show (⟨0, (rung n).one⟩ : CD (rung n).carrier) * ⟨0, (rung n).one⟩
    = -(⟨(rung n).one, 0⟩ : CD (rung n).carrier)
  ext
  · simp [(rung n).conj_one, (rung n).one_mul]
  · simp [StarConj.conj_zero]

/-- **F — the seed hosts none**: no integer squares to `−1`. -/
theorem seed_hosts_no_quarter_turn : ¬ HostsTheQuarterTurn 0 := by
  rintro ⟨x, hx⟩
  have key : ∀ y : ℤ, y * y ≠ -1 := fun y h => by nlinarith [mul_self_nonneg y]
  exact key x hx

/-- **F — A DEPTH HOSTS THE QUARTER-TURN EXACTLY WHEN IT IS DOUBLED.** -/
theorem hostsTheQuarterTurn_iff (n : ℕ) : HostsTheQuarterTurn n ↔ n ≠ 0 := by
  constructor
  · rintro h rfl; exact seed_hosts_no_quarter_turn h
  · intro hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact hosts_the_quarter_turn_succ m

/-! ## §9 — the levels: the doubled depths keeping the floor -/

/-- A depth is a **level** when it hosts the quarter-turn and keeps the floor. -/
def IsLevel (n : ℕ) : Prop := HostsTheQuarterTurn n ∧ KeepsFloor n

/-- **F — the levels are the code-depths `1, 2, 3`.** -/
theorem isLevel_iff (n : ℕ) : IsLevel n ↔ n ∈ ({1, 2, 3} : Finset ℕ) := by
  rw [IsLevel, hostsTheQuarterTurn_iff, keepsFloor_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- **F — the levels are the floor depths other than the seed.** -/
theorem isLevel_iff_nonseed (n : ℕ) : IsLevel n ↔ KeepsFloor n ∧ n ≠ 0 := by
  rw [IsLevel, hostsTheQuarterTurn_iff, and_comm]

/-- **F — the same levels by the division property.** -/
theorem isLevel_iff_division (n : ℕ) : IsLevel n ↔ HostsTheQuarterTurn n ∧ KeepsDivision n := by
  rw [IsLevel, the_two_caps_agree]

/-- **The doubling levels.** -/
abbrev DoublingLevel : Type := {n : ℕ // IsLevel n}

instance : Fintype DoublingLevel :=
  Fintype.subtype {1, 2, 3} (fun n => (isLevel_iff n).symm)

/-- **F — THERE ARE EXACTLY THREE LEVELS.** -/
theorem card_doublingLevel : Fintype.card DoublingLevel = 3 := by
  rw [Fintype.card_of_subtype ({1, 2, 3} : Finset ℕ) (fun n => (isLevel_iff n).symm)]
  rfl

/-- The level at code-depth `1`. -/
def level1 : DoublingLevel := ⟨1, (isLevel_iff 1).2 (by decide)⟩
/-- The level at code-depth `2`. -/
def level2 : DoublingLevel := ⟨2, (isLevel_iff 2).2 (by decide)⟩
/-- The level at code-depth `3`. -/
def level3 : DoublingLevel := ⟨3, (isLevel_iff 3).2 (by decide)⟩

/-- **F — every level is one of the three.** -/
theorem level_cases (L : DoublingLevel) : L = level1 ∨ L = level2 ∨ L = level3 := by
  obtain ⟨n, hn⟩ := L
  have h := (isLevel_iff n).1 hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- **F — a level's code-depth is between `1` and `3`.** -/
theorem level_depth_bounds (L : DoublingLevel) : 1 ≤ L.val ∧ L.val ≤ 3 := by
  have h := (isLevel_iff L.val).1 L.property
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

/-! ## §10 — the `n`-bit addresses: one bit per doubling -/

/-- **F — the addresses number `doublingDim n`.** -/
theorem card_addresses (n : ℕ) : Fintype.card (Fin n → Bool) = doublingDim n := by
  simp [doublingDim]

/-- **F — the non-null addresses number `hopfStem n`.** -/
theorem card_nonnull_addresses (n : ℕ) :
    Fintype.card {a : Fin n → Bool // a ≠ fun _ => false} = hopfStem n := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  rfl

/-- **F — at a level the address count is at most `8`**, by the cap. -/
theorem level_addresses_le_eight (L : DoublingLevel) : doublingDim L.val ≤ 8 := by
  have := (level_depth_bounds L).2
  unfold doublingDim
  calc 2 ^ L.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) this
    _ = 8 := by norm_num

/-- **F — and the non-null address count at most `7`.** -/
theorem level_stem_le_seven (L : DoublingLevel) : hopfStem L.val ≤ 7 := by
  have := level_addresses_le_eight L
  unfold doublingDim at this
  unfold hopfStem
  omega

/-! ## §11 — capstone -/

/-- **F (capstone) — the doubled depths keeping the floor are three.** (i) The floor and the division
property hold exactly at code-depths `≤ 3`. (ii) The quarter-turn is hosted exactly at code-depths `≠ 0`. (iii) So the levels are
the code-depths `1, 2, 3`, three of them, the non-seed floor depths. (iv) The `n`-bit addresses number
`2 ^ n`, the non-null ones `2 ^ n − 1`, and `doublingDim` is at most `8` at a level. -/
theorem the_doubled_depths_keeping_the_floor_are_three :
    (∀ n, KeepsFloor n ↔ n ≤ 3) ∧
    (∀ n, KeepsDivision n ↔ n ≤ 3) ∧
    (∀ n, HostsTheQuarterTurn n ↔ n ≠ 0) ∧
    (∀ n, IsLevel n ↔ n ∈ ({1, 2, 3} : Finset ℕ)) ∧
    Fintype.card DoublingLevel = 3 ∧
    (∀ n, Fintype.card (Fin n → Bool) = doublingDim n) ∧
    (∀ n, Fintype.card {a : Fin n → Bool // a ≠ fun _ => false} = hopfStem n) ∧
    (∀ L : DoublingLevel, doublingDim L.val ≤ 8) :=
  ⟨keepsFloor_iff, keepsDivision_iff, hostsTheQuarterTurn_iff, isLevel_iff, card_doublingLevel, card_addresses,
   card_nonnull_addresses, level_addresses_le_eight⟩

#print axioms keepsFloor_iff
#print axioms keepsDivision_iff
#print axioms associates_iff
#print axioms the_cap_is_unique
#print axioms card_floorDepth
#print axioms card_nonseed_floorDepth
#print axioms hopfStem_strictMono
#print axioms card_stemFiber
#print axioms hostsTheQuarterTurn_iff
#print axioms isLevel_iff
#print axioms isLevel_iff_nonseed
#print axioms card_doublingLevel
#print axioms level_cases
#print axioms card_nonnull_addresses
#print axioms level_addresses_le_eight
#print axioms the_doubled_depths_keeping_the_floor_are_three

end RET.Convergence.TheDoublingKeepsItsFloorExactlyToItsBreak
