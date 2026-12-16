/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheClosedTowerIsTheLine — the line is the placed positions no finite reading separates: the closed
  rung has a countable dense set, two placed positions are indistinct exactly when they are carry
  partners in one rung or a rung's sink end and the next rung's bedrock, and the line so built is
  linear, dense, separable, without ends, and complete

## §1 — the closed rung is separable

A position **reached at a finite depth** is a stream that is the bedrock past some depth
(`finiteStream`); there are countably many (`finiteStreams_countable`). Between any two points of the
closed rung lies one of them (`the_rung_is_separable`): where two positions first part, the bedrock of
the upper half lies above the lower one and at or below the upper one (`upperBedrock_between`).

## §2 — the line is what no reading separates

The rung count is the return loop's degree, which reaches every integer
(`GPNStrongIntegerBase.degree_surjective`, re-exported as `rung_counts_are_degrees`). A **placed
position** is a rung count with a stream. The passage's advance is forced to carry
(`TheCarryAndTheGluingAreForced.the_sink_end_passes_to_the_next_bedrock`), so two placed positions are
**indistinct** when no finite reading separates them (`TheCarryAndTheGluingAreForced.Indistinct`), and

  > **`indistinct_iff_joined`** — two placed positions are indistinct exactly when they are carry
  > partners in one rung, or one rung's sink end and the next rung's bedrock (`Joined`).

The **line** `Line` is the placed positions up to indistinctness. `Joined` is the theorem describing
its classes; on the line a rung's sink end is the next rung's bedrock
(`the_sink_end_is_the_next_bedrock`), as a consequence.

## §3 — normal forms

Each point of the line has a **normal form**: a rung count and a position of that rung short of its sink
end (`NormalForm`). `glue` sends a placed position to its normal form, a sink end going to the next
rung's bedrock; it identifies exactly the pairs `Glued` (`glue_eq_iff`), which are exactly the joined
ones (`joined_iff_glue_eq`), and it reaches every normal form (`glue_surjective`). So the line and its
normal forms correspond one to one (`nfEquiv`).

## §4–§5 — the line's order

Ordered by rung count and then by position (`LLt` on normal forms, `LineLt` on the line), the line is

* strictly and linearly ordered (`lineLt_irrefl`, `lineLt_trans`, `lineLt_total`);
* **dense** (`the_line_is_dense`);
* **without ends** (`the_line_has_no_ends`);
* **separable** (`the_line_is_separable`);
* **complete**: every nonempty set with an upper bound has a least one (`the_line_is_complete`).

These are the properties that characterize the continuum's order. That this line is the shadow `ℝ`
is a statement for a separate module, reading the native line against Mathlib's.

No domain term occurs in any statement, and no definition or theorem uses `ℝ`. 0-sorry, no
`native_decide`.
-/

import RET.Convergence.TheCarryClosesTheDoublingTower
import RET.Convergence.TheCarryAndTheGluingAreForced
import RET.Convergence.GPNStrongIntegerBase
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheClosedTowerIsTheLine

open RET.Convergence.TheCarryAndTheGluingAreForced
open RET.Convergence.TheCarryClosesTheDoublingTower

/-! ## §0 — the closed rung's order, collected -/

/-- The rung's bedrock, as a point. -/
abbrev botP : Point := pt bedrockBits

/-- The rung's sink end, as a point. -/
abbrev topP : Point := pt sinkBits

theorem lt_asymm' {p q : Point} (h : Lt p q) : ¬ Lt q p := fun h' => lt_irrefl' p (lt_trans' h h')

theorem ne_top_of_lt {p q : Point} (h : Lt p q) : p ≠ topP := by
  rintro rfl
  rcases le_top q with rfl | h'
  · exact lt_irrefl' _ h
  · exact lt_asymm' h h'

theorem lt_top_of_ne {p : Point} (h : p ≠ topP) : Lt p topP := (le_top p).resolve_left h

theorem bot_ne_top : botP ≠ topP := ne_top_of_lt bot_lt_top

/-! ## §1 — the closed rung is separable -/

/-- A position **reached at depth `N`**: its first `N` halves, then the bedrock. -/
def finiteStream (N : ℕ) (f : Fin N → Bool) : Bits := fun i => if h : i < N then f ⟨i, h⟩ else false

/-- The positions reached at some finite depth. -/
def finiteStreams : Set Bits := ⋃ N, Set.range (finiteStream N)

/-- **F — there are countably many.** -/
theorem finiteStreams_countable : finiteStreams.Countable :=
  Set.countable_iUnion fun N => Set.countable_range _

/-- **F — the bedrock of an upper half is reached at a finite depth.** -/
theorem upperBedrock_mem (x : Bits) (n : ℕ) : upperBedrock x n ∈ finiteStreams := by
  refine Set.mem_iUnion.mpr ⟨n + 1, fun i => upperBedrock x n i, ?_⟩
  funext i
  unfold finiteStream
  split
  · rfl
  · next h => simp [upperBedrock, show ¬ i < n by omega, show i ≠ n by omega]

/-- **F — where two positions first part, the bedrock of the upper half lies above the lower one and
at or below the upper one.** -/
theorem upperBedrock_between {x y : Bits} {n : ℕ} (hn : ∀ i < n, x i = y i) (hx : x n = false)
    (hy : y n = true) :
    Below x (upperBedrock x n) ∧ (upperBedrock x n = y ∨ Below (upperBedrock x n) y) := by
  refine ⟨⟨n, fun i hi => by simp [upperBedrock, hi], hx, by simp [upperBedrock]⟩, ?_⟩
  by_cases h : upperBedrock x n = y
  · exact Or.inl h
  · rcases below_total h with h' | ⟨m, hm, hym, hdm⟩
    · exact Or.inr h'
    · exfalso
      rcases lt_trichotomy m n with hmn | rfl | hmn
      · have h1 : upperBedrock x n m = x m := by simp [upperBedrock, hmn]
        rw [h1, hn m hmn, hym] at hdm
        exact absurd hdm (by decide)
      · rw [hy] at hym
        exact absurd hym (by decide)
      · have h1 : upperBedrock x n m = false := by
          simp [upperBedrock, show ¬ m < n by omega, show m ≠ n by omega]
        rw [h1] at hdm
        exact absurd hdm (by decide)

/-- **F — THE CLOSED RUNG IS SEPARABLE.** Between any two of its points lies a position reached at a
finite depth. -/
theorem the_rung_is_separable :
    ∃ D : Set Point, D.Countable ∧ ∀ p q, Lt p q → ∃ d ∈ D, Lt p d ∧ Lt d q := by
  refine ⟨pt '' finiteStreams, finiteStreams_countable.image _, ?_⟩
  intro p q h
  obtain ⟨a, rfl⟩ := pt_surjective p
  obtain ⟨b, rfl⟩ := pt_surjective q
  obtain ⟨hab, hs⟩ := lt_reps h
  obtain ⟨c₁, h1, h2, h3, h4⟩ := exists_strict_mid hab hs
  obtain ⟨c₂, h5, h6, h7, h8⟩ := exists_strict_mid h2 h4
  obtain ⟨n, hn, hx, hy⟩ := h5
  obtain ⟨hd1, hd2⟩ := upperBedrock_between hn hx hy
  refine ⟨pt (upperBedrock c₁ n), ⟨_, upperBedrock_mem c₁ n, rfl⟩, ?_, ?_⟩
  · exact lt_pt (below_trans h1 hd1) (not_same_of_between h1 hd1)
  · rcases hd2 with heq | hlt
    · rw [heq]; exact lt_pt h6 h8
    · exact lt_pt (below_trans hlt h6) (not_same_of_between hlt h6)

/-! ## §2 — the line is what no reading separates -/

/-- **F (re-exported) — the rung counts are the return loop's degrees**, which reach every integer. -/
theorem rung_counts_are_degrees (n : ℤ) :
    ∃ g : RET.Convergence.GPNStrongReturnFlow.GenC Empty,
      RET.Convergence.GPNStrongIntegerBase.degree g = n :=
  RET.Convergence.GPNStrongIntegerBase.degree_surjective n

/-- **Joined** placed positions: carry partners in one rung, or one rung's sink end and the next
rung's bedrock. -/
def Joined (x y : ℤ × Bits) : Prop :=
  (x.1 = y.1 ∧ Same x.2 y.2) ∨
  (y.1 = x.1 + 1 ∧ x.2 = sinkBits ∧ y.2 = bedrockBits) ∨
  (x.1 = y.1 + 1 ∧ y.2 = sinkBits ∧ x.2 = bedrockBits)

/-- **F — INDISTINCT IS JOINED.** Two placed positions are separated by no finite reading exactly
when they are carry partners in one rung, or a rung's sink end and the next rung's
bedrock. -/
theorem indistinct_iff_joined (x y : ℤ × Bits) : Indistinct x y ↔ Joined x y := by
  obtain ⟨n, a⟩ := x
  obtain ⟨m, b⟩ := y
  rw [indistinct_iff]
  dsimp only
  unfold Joined
  simp only
  have hA : ∀ k, (cellIndex a k : ℤ) + 1 ≤ 2 ^ k := fun k => by
    have := cellIndex_lt a k; exact_mod_cast this
  have hB : ∀ k, (cellIndex b k : ℤ) + 1 ≤ 2 ^ k := fun k => by
    have := cellIndex_lt b k; exact_mod_cast this
  constructor
  · intro h
    have h0 := h 0
    simp [cellIndex] at h0
    rcases (show n = m ∨ m = n + 1 ∨ n = m + 1 by omega) with e | e | e
    · subst e
      left
      refine ⟨rfl, (same_iff_cells_near a b).mpr fun k => ?_⟩
      obtain ⟨h1, h2⟩ := h k
      constructor <;> linarith
    · right; left
      have hcells : ∀ k, cellIndex a k + 1 = 2 ^ k ∧ cellIndex b k = 0 := by
        intro k
        obtain ⟨h1, h2⟩ := h k
        rw [e, add_mul, one_mul] at h1 h2
        have hb0 : (0 : ℤ) ≤ cellIndex b k := by positivity
        have ha1 : (cellIndex a k : ℤ) + 1 = 2 ^ k := by linarith [hA k]
        have hb1 : (cellIndex b k : ℤ) = 0 := by linarith [hA k]
        exact ⟨by exact_mod_cast ha1, by exact_mod_cast hb1⟩
      exact ⟨e, eq_sink_of_cells fun k => (hcells k).1, eq_bedrock_of_cells fun k => (hcells k).2⟩
    · right; right
      have hcells : ∀ k, cellIndex b k + 1 = 2 ^ k ∧ cellIndex a k = 0 := by
        intro k
        obtain ⟨h1, h2⟩ := h k
        rw [e, add_mul, one_mul] at h1 h2
        have ha0 : (0 : ℤ) ≤ cellIndex a k := by positivity
        have hb1 : (cellIndex b k : ℤ) + 1 = 2 ^ k := by linarith [hB k]
        have ha1 : (cellIndex a k : ℤ) = 0 := by linarith [hB k]
        exact ⟨by exact_mod_cast hb1, by exact_mod_cast ha1⟩
      exact ⟨e, eq_sink_of_cells fun k => (hcells k).1, eq_bedrock_of_cells fun k => (hcells k).2⟩
  · rintro (⟨e, hs⟩ | ⟨e, ha, hb⟩ | ⟨e, hb, ha⟩) k
    · subst e
      obtain ⟨h1, h2⟩ := (same_iff_cells_near a b).mp hs k
      constructor <;> linarith
    · subst ha; subst hb; subst e
      have h1 : (cellIndex sinkBits k : ℤ) + 1 = 2 ^ k := by exact_mod_cast cellIndex_sink k
      rw [cellIndex_bedrock, add_mul, one_mul]
      push_cast
      constructor <;> linarith
    · subst ha; subst hb; subst e
      have h1 : (cellIndex sinkBits k : ℤ) + 1 = 2 ^ k := by exact_mod_cast cellIndex_sink k
      rw [cellIndex_bedrock, add_mul, one_mul]
      push_cast
      constructor <;> linarith

theorem same_sink_iff (a : Bits) : Same a sinkBits ↔ a = sinkBits := by
  constructor
  · rintro (h | ⟨n, -, -, -, -, hbf⟩ | ⟨n, -, ha, -, -, -⟩)
    · exact h
    · have := hbf (n + 1) (by omega); simp [sinkBits] at this
    · simp [sinkBits] at ha
  · rintro rfl; exact Or.inl rfl

theorem same_bedrock_iff (b : Bits) : Same b bedrockBits ↔ b = bedrockBits := by
  constructor
  · rintro (h | ⟨n, -, -, hb, -, -⟩ | ⟨n, -, -, -, hat, -⟩)
    · exact h
    · simp [bedrockBits] at hb
    · have := hat (n + 1) (by omega); simp [bedrockBits] at this
  · rintro rfl; exact Or.inl rfl

/-! ## §3 — normal forms -/

/-- A rung without its sink end. -/
abbrev Open : Type := {p : Point // p ≠ topP}

/-- The **normal form** of a point of the line: a rung count, and a position of that rung short of its
sink end. -/
abbrev NormalForm : Type := ℤ × Open

/-- **Glued** placed positions: equal, or a rung's sink end and the next rung's bedrock. -/
def Glued (x y : ℤ × Point) : Prop :=
  x = y ∨ (x.2 = topP ∧ y = (x.1 + 1, botP)) ∨ (y.2 = topP ∧ x = (y.1 + 1, botP))

/-- A placed position's normal form: a sink end goes to the next rung's bedrock. -/
noncomputable def glue (x : ℤ × Point) : NormalForm :=
  open Classical in if h : x.2 = topP then (x.1 + 1, ⟨botP, bot_ne_top⟩) else (x.1, ⟨x.2, h⟩)

theorem glue_of_top (n : ℤ) : glue (n, topP) = (n + 1, ⟨botP, bot_ne_top⟩) := by
  unfold glue; simp

theorem glue_of_ne {n : ℤ} {p : Point} (h : p ≠ topP) : glue (n, p) = (n, ⟨p, h⟩) := by
  unfold glue; simp [h]

/-- **F — THE GLUING IDENTIFIES EXACTLY THE GLUED PAIRS.** -/
theorem glue_eq_iff (x y : ℤ × Point) : glue x = glue y ↔ Glued x y := by
  obtain ⟨n, p⟩ := x
  obtain ⟨m, q⟩ := y
  have hbt := bot_ne_top
  unfold Glued
  by_cases hp : p = topP <;> by_cases hq : q = topP
  · subst hp; subst hq
    rw [glue_of_top, glue_of_top]
    simp only [Prod.mk.injEq, add_left_inj, and_true, true_and]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
      · exact h
      · exact (hbt h.symm).elim
      · exact (hbt h.symm).elim
  · subst hp
    rw [glue_of_top, glue_of_ne hq]
    simp only [Prod.mk.injEq, Subtype.mk.injEq, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
    · rintro (⟨-, h⟩ | ⟨h1, h2⟩ | ⟨h, -⟩)
      · exact (hq h.symm).elim
      · exact ⟨h1.symm, h2.symm⟩
      · exact (hq h).elim
  · subst hq
    rw [glue_of_ne hp, glue_of_top]
    simp only [Prod.mk.injEq, Subtype.mk.injEq, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h1, h2⟩)
      · exact (hp h).elim
      · exact (hp h).elim
      · exact ⟨h1, h2⟩
  · rw [glue_of_ne hp, glue_of_ne hq]
    simp only [Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact (hp h).elim
      · exact (hq h).elim

/-- **F — a rung's sink end lands on the next rung's bedrock.** -/
theorem glue_sink_end (n : ℤ) : glue (n, topP) = glue (n + 1, botP) :=
  (glue_eq_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- **F — every normal form is reached.** -/
theorem glue_surjective (y : NormalForm) : ∃ x, glue x = y :=
  ⟨(y.1, y.2.1), by rw [glue_of_ne y.2.2]⟩

/-- **F — joined is having one normal form.** -/
theorem joined_iff_glue_eq (x y : ℤ × Bits) :
    Joined x y ↔ glue (x.1, pt x.2) = glue (y.1, pt y.2) := by
  obtain ⟨n, a⟩ := x
  obtain ⟨m, b⟩ := y
  rw [glue_eq_iff]
  unfold Joined Glued
  simp only [Prod.mk.injEq, topP, botP, pt_eq_iff, same_sink_iff, same_bedrock_iff]
  constructor
  · rintro (⟨e, hs⟩ | ⟨e, ha, hb⟩ | ⟨e, hb, ha⟩)
    · exact Or.inl ⟨e, hs⟩
    · exact Or.inr (Or.inl ⟨ha, e, hb⟩)
    · exact Or.inr (Or.inr ⟨hb, e, ha⟩)
  · rintro (⟨e, hs⟩ | ⟨ha, e, hb⟩ | ⟨hb, e, ha⟩)
    · exact Or.inl ⟨e, hs⟩
    · exact Or.inr (Or.inl ⟨e, ha, hb⟩)
    · exact Or.inr (Or.inr ⟨e, hb, ha⟩)

/-- **The line**: the placed positions, up to what no finite reading separates. -/
noncomputable def normalize (x : ℤ × Bits) : NormalForm := glue (x.1, pt x.2)

/-- **F — indistinct is having one normal form.** -/
theorem indistinct_iff_normalize_eq (x y : ℤ × Bits) :
    Indistinct x y ↔ normalize x = normalize y :=
  (indistinct_iff_joined x y).trans (joined_iff_glue_eq x y)

theorem indistinct_equivalence : Equivalence Indistinct :=
  ⟨fun x => (indistinct_iff_normalize_eq x x).mpr rfl,
   fun h => (indistinct_iff_normalize_eq _ _).mpr ((indistinct_iff_normalize_eq _ _).mp h).symm,
   fun h1 h2 => (indistinct_iff_normalize_eq _ _).mpr
     (((indistinct_iff_normalize_eq _ _).mp h1).trans ((indistinct_iff_normalize_eq _ _).mp h2))⟩

instance placedSetoid : Setoid (ℤ × Bits) := ⟨Indistinct, indistinct_equivalence⟩

/-- The **line**: placed positions no finite reading separates. -/
def Line : Type := Quotient placedSetoid

/-- The point of the line a placed position lands on. -/
def lpt (x : ℤ × Bits) : Line := Quotient.mk placedSetoid x

theorem lpt_eq_iff (x y : ℤ × Bits) : lpt x = lpt y ↔ Joined x y :=
  ⟨fun h => (indistinct_iff_joined x y).mp (Quotient.exact h),
   fun h => Quotient.sound ((indistinct_iff_joined x y).mpr h)⟩

/-- **F — ON THE LINE A RUNG'S SINK END IS THE NEXT RUNG'S BEDROCK**, as a consequence of what no reading
separates. -/
theorem the_sink_end_is_the_next_bedrock (n : ℤ) : lpt (n, sinkBits) = lpt (n + 1, bedrockBits) :=
  (lpt_eq_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

/-- A point's **normal form**. -/
noncomputable def NF : Line → NormalForm :=
  Quotient.lift normalize (fun x y h => (indistinct_iff_normalize_eq x y).mp h)

theorem NF_lpt (x : ℤ × Bits) : NF (lpt x) = normalize x := rfl

theorem NF_injective : Function.Injective NF := by
  intro p q h
  obtain ⟨x, rfl⟩ := Quotient.exists_rep p
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  exact Quotient.sound ((indistinct_iff_normalize_eq x y).mpr h)

theorem NF_surjective : Function.Surjective NF := by
  rintro ⟨n, ⟨p, hp⟩⟩
  obtain ⟨a, rfl⟩ := pt_surjective p
  exact ⟨lpt (n, a), by rw [NF_lpt]; exact glue_of_ne hp⟩

/-- **F — the line and its normal forms correspond one to one.** -/
noncomputable def nfEquiv : Line ≃ NormalForm := Equiv.ofBijective NF ⟨NF_injective, NF_surjective⟩

theorem NF_symm (z : NormalForm) : NF (nfEquiv.symm z) = z := nfEquiv.apply_symm_apply z

/-! ## §4 — the order, on normal forms -/

/-- The **order** on normal forms: by rung count, then by position within the rung. -/
def LLt (x y : NormalForm) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ Lt x.2.1 y.2.1)

def LLe (x y : NormalForm) : Prop := x = y ∨ LLt x y

theorem llt_irrefl (x : NormalForm) : ¬ LLt x x := by
  rintro (h | ⟨-, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl' _ h

theorem llt_trans {x y z : NormalForm} (h1 : LLt x y) (h2 : LLt y z) : LLt x z := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, lt_trans' h1' h2'⟩

theorem llt_total {x y : NormalForm} (h : x ≠ y) : LLt x y ∨ LLt y x := by
  rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · have h2 : x.2.1 ≠ y.2.1 := fun h2 => h (Prod.ext h1 (Subtype.ext h2))
    rcases lt_total' h2 with h3 | h3
    · exact Or.inl (Or.inr ⟨h1, h3⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h3⟩)
  · exact Or.inr (Or.inl h1)

/-- **F — dense, on normal forms.** -/
theorem nf_is_dense {x y : NormalForm} (h : LLt x y) : ∃ z, LLt x z ∧ LLt z y := by
  rcases h with h | ⟨h, h'⟩
  · obtain ⟨r, hr1, hr2⟩ := the_closed_tower_is_dense (lt_top_of_ne x.2.2)
    exact ⟨(x.1, ⟨r, ne_top_of_lt hr2⟩), Or.inr ⟨rfl, hr1⟩, Or.inl h⟩
  · obtain ⟨r, hr1, hr2⟩ := the_closed_tower_is_dense h'
    exact ⟨(x.1, ⟨r, ne_top_of_lt hr2⟩), Or.inr ⟨rfl, hr1⟩, Or.inr ⟨h, hr2⟩⟩

/-- **F — without ends, on normal forms.** -/
theorem nf_has_no_ends (x : NormalForm) :
    LLt x (x.1 + 1, ⟨botP, bot_ne_top⟩) ∧ LLt (x.1 - 1, ⟨botP, bot_ne_top⟩) x :=
  ⟨Or.inl (by simp), Or.inl (by simp)⟩

/-- **F — separable, on normal forms.** -/
theorem nf_is_separable :
    ∃ D : Set NormalForm, D.Countable ∧ ∀ x y, LLt x y → ∃ d ∈ D, LLt x d ∧ LLt d y := by
  obtain ⟨Dr, hDr, hden⟩ := the_rung_is_separable
  refine ⟨(Set.univ : Set ℤ) ×ˢ (Subtype.val ⁻¹' Dr),
    Set.countable_univ.prod (hDr.preimage Subtype.val_injective), ?_⟩
  intro x y h
  rcases h with h | ⟨h, h'⟩
  · obtain ⟨d, hd, h1, h2⟩ := hden _ _ (lt_top_of_ne x.2.2)
    exact ⟨(x.1, ⟨d, ne_top_of_lt h2⟩), ⟨Set.mem_univ _, hd⟩, Or.inr ⟨rfl, h1⟩, Or.inl h⟩
  · obtain ⟨d, hd, h1, h2⟩ := hden _ _ h'
    exact ⟨(x.1, ⟨d, ne_top_of_lt h2⟩), ⟨Set.mem_univ _, hd⟩, Or.inr ⟨rfl, h1⟩, Or.inr ⟨h, h2⟩⟩

/-- **F — complete, on normal forms.** -/
theorem nf_is_complete (S : Set NormalForm) (hS : S.Nonempty) (hb : ∃ y, ∀ x ∈ S, LLe x y) :
    ∃ s : NormalForm, (∀ x ∈ S, LLe x s) ∧ ∀ y, (∀ x ∈ S, LLe x y) → LLe s y := by
  classical
  obtain ⟨y0, hy0⟩ := hb
  have rung_le : ∀ {x y : NormalForm}, LLe x y → x.1 ≤ y.1 := by
    rintro x y (h | h | ⟨h, -⟩)
    · exact le_of_eq (congrArg Prod.fst h)
    · exact le_of_lt h
    · exact le_of_eq h
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨N, ⟨p₀, hp₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ p, ((z, p) : NormalForm) ∈ S)
    ⟨y0.1, fun z ⟨p, hp⟩ => rung_le (hy0 _ hp)⟩ ⟨x₀.1, x₀.2, hx₀⟩
  set P : Set Point := {p | ∃ h : p ≠ topP, ((N, ⟨p, h⟩) : NormalForm) ∈ S}
  obtain ⟨s, hsub, hsleast⟩ := the_closed_tower_is_complete P ⟨p₀.1, p₀.2, hp₀⟩
  -- an upper bound sitting on rung `N` bounds `P`
  have bound_of_upper : ∀ y : NormalForm, (∀ x ∈ S, LLe x y) → y.1 = N → ∀ p ∈ P, Le p y.2.1 := by
    rintro y hy hyN p ⟨hp, hpS⟩
    rcases hy _ hpS with h | h | ⟨-, h⟩
    · exact Or.inl (congrArg (fun z : NormalForm => z.2.1) h)
    · exact absurd h (by rw [hyN]; exact lt_irrefl N)
    · exact Or.inr h
  have hNy : ∀ y : NormalForm, (∀ x ∈ S, LLe x y) → N ≤ y.1 := fun y hy => rung_le (hy _ hp₀)
  by_cases hs : s = topP
  · refine ⟨(N + 1, ⟨botP, bot_ne_top⟩), ?_, ?_⟩
    · intro x hx
      have := hmax x.1 ⟨x.2, hx⟩
      exact Or.inr (Or.inl (by simp; omega))
    · intro y hy
      have hN := hNy y hy
      rcases lt_trichotomy y.1 (N + 1) with h | h | h
      · exfalso
        have hyN : y.1 = N := by omega
        rcases hsleast y.2.1 (bound_of_upper y hy hyN) with h' | h'
        · exact y.2.2 (h'.symm.trans hs)
        · rw [hs] at h'; exact lt_asymm' h' (lt_top_of_ne y.2.2)
      · rcases bot_le y.2.1 with h' | h'
        · exact Or.inl (Prod.ext h.symm (Subtype.ext h'))
        · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
      · exact Or.inr (Or.inl h)
  · refine ⟨(N, ⟨s, hs⟩), ?_, ?_⟩
    · intro x hx
      have hxN := hmax x.1 ⟨x.2, hx⟩
      rcases lt_or_eq_of_le hxN with h | h
      · exact Or.inr (Or.inl h)
      · have hxP : x.2.1 ∈ P := ⟨x.2.2, by rw [← h]; exact hx⟩
        rcases hsub _ hxP with h' | h'
        · exact Or.inl (Prod.ext h (Subtype.ext h'))
        · exact Or.inr (Or.inr ⟨h, h'⟩)
    · intro y hy
      rcases lt_or_eq_of_le (hNy y hy) with h | h
      · exact Or.inr (Or.inl h)
      · rcases hsleast y.2.1 (bound_of_upper y hy h.symm) with h' | h'
        · exact Or.inl (Prod.ext h (Subtype.ext h'))
        · exact Or.inr (Or.inr ⟨h, h'⟩)

/-! ## §5 — the line's order -/

/-- The line's **order**: by its points' normal forms. -/
def LineLt (x y : Line) : Prop := LLt (NF x) (NF y)

def LineLe (x y : Line) : Prop := x = y ∨ LineLt x y

theorem lineLe_iff (x y : Line) : LineLe x y ↔ LLe (NF x) (NF y) :=
  ⟨fun h => h.imp (congrArg NF) id, fun h => h.imp (fun e => NF_injective e) id⟩

theorem lineLt_irrefl (x : Line) : ¬ LineLt x x := llt_irrefl (NF x)

theorem lineLt_trans {x y z : Line} (h1 : LineLt x y) (h2 : LineLt y z) : LineLt x z :=
  llt_trans h1 h2

theorem lineLt_total {x y : Line} (h : x ≠ y) : LineLt x y ∨ LineLt y x :=
  llt_total (fun e => h (NF_injective e))

/-- **F — THE LINE IS DENSE.** -/
theorem the_line_is_dense {x y : Line} (h : LineLt x y) : ∃ z, LineLt x z ∧ LineLt z y := by
  obtain ⟨z, h1, h2⟩ := nf_is_dense h
  exact ⟨nfEquiv.symm z, by unfold LineLt; rw [NF_symm]; exact h1,
    by unfold LineLt; rw [NF_symm]; exact h2⟩

/-- **F — THE LINE HAS NO ENDS.** -/
theorem the_line_has_no_ends (x : Line) : (∃ y, LineLt x y) ∧ (∃ y, LineLt y x) :=
  ⟨⟨nfEquiv.symm _, by unfold LineLt; rw [NF_symm]; exact (nf_has_no_ends (NF x)).1⟩,
   ⟨nfEquiv.symm _, by unfold LineLt; rw [NF_symm]; exact (nf_has_no_ends (NF x)).2⟩⟩

/-- **F — THE LINE IS SEPARABLE.** -/
theorem the_line_is_separable :
    ∃ D : Set Line, D.Countable ∧ ∀ x y, LineLt x y → ∃ d ∈ D, LineLt x d ∧ LineLt d y := by
  obtain ⟨D, hD, hden⟩ := nf_is_separable
  refine ⟨NF ⁻¹' D, hD.preimage NF_injective, fun x y h => ?_⟩
  obtain ⟨d, hd, h1, h2⟩ := hden _ _ h
  refine ⟨nfEquiv.symm d, ?_, ?_, ?_⟩
  · show NF (nfEquiv.symm d) ∈ D; rw [NF_symm]; exact hd
  · unfold LineLt; rw [NF_symm]; exact h1
  · unfold LineLt; rw [NF_symm]; exact h2

/-- **F — THE LINE IS COMPLETE.** Every nonempty set with an upper bound has a least one. -/
theorem the_line_is_complete (S : Set Line) (hS : S.Nonempty) (hb : ∃ y, ∀ x ∈ S, LineLe x y) :
    ∃ s : Line, (∀ x ∈ S, LineLe x s) ∧ ∀ y, (∀ x ∈ S, LineLe x y) → LineLe s y := by
  obtain ⟨y₀, hy₀⟩ := hb
  obtain ⟨s', hub, hleast⟩ := nf_is_complete (NF '' S) (hS.image NF)
    ⟨NF y₀, by rintro _ ⟨x, hx, rfl⟩; exact (lineLe_iff _ _).mp (hy₀ x hx)⟩
  refine ⟨nfEquiv.symm s', fun x hx => ?_, fun y hy => ?_⟩
  · rw [lineLe_iff, NF_symm]; exact hub _ ⟨x, hx, rfl⟩
  · rw [lineLe_iff, NF_symm]
    exact hleast _ (by rintro _ ⟨x, hx, rfl⟩; exact (lineLe_iff _ _).mp (hy x hx))

/-! ## §6 — capstone -/

/-- **F (capstone) — the closed tower is the line.**

(i) The closed rung is separable: a countable set of positions reached at a finite depth lies between
any two of its points.
(ii) The rung counts are the return loop's degrees. Two placed positions are indistinct — separated by
no finite reading — exactly when they are carry partners in one rung or a rung's sink end and the next
rung's bedrock; the line is the placed positions up to indistinctness, and on it a rung's sink end is
the next rung's bedrock. Its points correspond one to one with their normal forms.
(iii) The line's order is strict and linear, dense, without ends, separable, and complete. -/
theorem the_closed_tower_is_the_line :
    (∃ D : Set Point, D.Countable ∧ ∀ p q, Lt p q → ∃ d ∈ D, Lt p d ∧ Lt d q) ∧
    (∀ n : ℤ, ∃ g : RET.Convergence.GPNStrongReturnFlow.GenC Empty,
      RET.Convergence.GPNStrongIntegerBase.degree g = n) ∧
    (∀ x y : ℤ × Bits, Indistinct x y ↔ Joined x y) ∧
    (∀ n : ℤ, lpt (n, sinkBits) = lpt (n + 1, bedrockBits)) ∧
    Function.Bijective NF ∧
    (∀ x : Line, ¬ LineLt x x) ∧
    (∀ x y z : Line, LineLt x y → LineLt y z → LineLt x z) ∧
    (∀ x y : Line, x ≠ y → LineLt x y ∨ LineLt y x) ∧
    (∀ x y : Line, LineLt x y → ∃ z, LineLt x z ∧ LineLt z y) ∧
    (∀ x : Line, (∃ y, LineLt x y) ∧ (∃ y, LineLt y x)) ∧
    (∃ D : Set Line, D.Countable ∧ ∀ x y, LineLt x y → ∃ d ∈ D, LineLt x d ∧ LineLt d y) ∧
    (∀ S : Set Line, S.Nonempty → (∃ y, ∀ x ∈ S, LineLe x y) →
      ∃ s : Line, (∀ x ∈ S, LineLe x s) ∧ ∀ y, (∀ x ∈ S, LineLe x y) → LineLe s y) :=
  ⟨the_rung_is_separable, rung_counts_are_degrees, indistinct_iff_joined,
   the_sink_end_is_the_next_bedrock, ⟨NF_injective, NF_surjective⟩, lineLt_irrefl,
   fun _ _ _ => lineLt_trans, fun _ _ h => lineLt_total h, fun _ _ h => the_line_is_dense h,
   the_line_has_no_ends, the_line_is_separable, the_line_is_complete⟩

/-! ## Axiom footprint -/

#print axioms the_rung_is_separable
#print axioms indistinct_iff_joined
#print axioms joined_iff_glue_eq
#print axioms the_sink_end_is_the_next_bedrock
#print axioms the_line_is_dense
#print axioms the_line_is_separable
#print axioms the_line_is_complete
#print axioms the_closed_tower_is_the_line

end RET.Convergence.TheClosedTowerIsTheLine
