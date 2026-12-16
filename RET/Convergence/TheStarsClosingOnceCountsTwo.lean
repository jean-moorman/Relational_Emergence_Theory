/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheStarsClosingOnceCountsTwo — a crossing counts `+1` at its flag and `−1` at its crossing back; the
  steps that identify loops change a loop's count only by an edge cycle's count; the edge cycles' counts
  sum to nothing, so they span at most one fewer than their number; the counts with no net arrival at
  any corner are spanned by loops and number at least the face pairs less the corners plus one; so a
  star that closes once has its corners less its crossings plus its passages exactly two

## §1 — signed counts

A crossing `q` counts `+1` at `q` and `−1` at its crossing back `σ q` (`vec`); a word counts the sum of
its crossings (`wordVec`). A crossing and its crossing back count oppositely (`vec_sigma`), and all the
crossings together count nothing (`sum_vec`).

## §2 — paths between corners

A **path** from one corner to another is a list of crossings, each starting at the corner the previous
one's crossing back sits at (`Path`). Paths compose (`path_append`), and read back through the crossings
back they reverse (`path_rev`), counting oppositely (`wordVec_rev`).

## §3 — an orbit's word counts its orbit

The passage once round from a flag lists its orbit once each, so its count is the orbit's
(`wordVec_orbit`). The orbits' counts sum to nothing (`orbit_sums_vanish`), so a family of them spans at
most one fewer than their number (`finrank_le_of_sum_zero`).

## §4 — counts with no net arrival

The counts that reverse under the crossing back (`antiSym`) and those that keep (`sym`) meet only in
nothing and together are every count, and the keeping ones are fixed by their sums over the face pairs,
so the reversing ones number at least the face pairs (`finrank_antiSym_ge`). Summing over the flags at
each corner is linear (`bd`); its values sum to the total count, which vanishes on reversing counts, so
the reversing counts with no net arrival at any corner (`Zsp`) number at least the face pairs less the
corners plus one (`cycle_dim`).

## §5 — they are spanned by loops

With a path from a base corner to every corner, each crossing closes a loop: to its corner, across, and
back from the corner across (`loopOf`). Every reversing count with no net arrival is spanned by those loops
(`Zsp_le_loops`): weighting each loop by the count at its crossing gives twice the count.

## §6 — at an interior vertex that closes once

Each step identifying loops changes a loop's count by an edge cycle's count (`step_diff_mem`), so at a
star that closes once every loop's count is spanned by the edge cycles' counts (`loop_count_mem`). The
corners' paths come from the turn and the crossing back connecting the vertex (`path_to_every_corner`),
and paths from a corner to itself are loops (`isLoop_of_path`). So, with `C`, `F`, `E` the orbits of the
turn, the crossing back and the passage:

  > **`closes_once_counts_two`** — if the star closes once, `C − F + E = 2`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheStarsLoopsReturnIntoTheAmbient
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheStarsClosingOnceCountsTwo

open Equiv Equiv.Perm Module Submodule
open RET.Convergence.TheExchangesThatConnectMustReturn
  (part parts cyc mem_part part_eq_iff sameCycle_equivalence sameCycle_of_pow pow_succ_apply)

/-! ## §1 — signed counts -/

section generic

variable {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X)

/-- A crossing's **count**: `+1` at the flag, `−1` at its crossing back. -/
def vec (q : X) : X → ℚ := Pi.single q 1 - Pi.single (σ q) 1

/-- A word's count: the sum of its crossings'. -/
def wordVec (w : List X) : X → ℚ := (w.map (vec σ)).sum

theorem wordVec_nil : wordVec σ [] = 0 := rfl

theorem wordVec_cons (q : X) (w : List X) : wordVec σ (q :: w) = vec σ q + wordVec σ w := by
  simp [wordVec]

theorem wordVec_append (u w : List X) : wordVec σ (u ++ w) = wordVec σ u + wordVec σ w := by
  simp [wordVec]

variable {σ}

/-- **F — a crossing and its crossing back count oppositely.** -/
theorem vec_sigma (hσ2 : ∀ q, σ (σ q) = q) (q : X) : vec σ (σ q) = -vec σ q := by
  rw [vec, vec, hσ2]; abel

variable (σ)

/-- **F — all the crossings together count nothing.** -/
theorem sum_vec : ∑ q, vec σ q = 0 := by
  simp only [vec, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun q => (Pi.single q (1 : ℚ) : X → ℚ))]
  exact sub_self _

/-! ## §2 — paths between corners -/

/-- A **path** from one corner to another: crossings, each starting where the previous one's crossing
back sits. -/
inductive Path {κ : Type*} (cor : X → κ) : κ → κ → List X → Prop
  | nil (K : κ) : Path cor K K []
  | cons (q : X) {K : κ} {w : List X} : Path cor (cor (σ q)) K w → Path cor (cor q) K (q :: w)

variable {σ} {κ : Type*} {cor : X → κ}

/-- **F — paths compose.** -/
theorem path_append {K K' K'' : κ} {u w : List X} (hu : Path σ cor K K' u) (hw : Path σ cor K' K'' w) :
    Path σ cor K K'' (u ++ w) := by
  induction hu with
  | nil K => exact hw
  | cons q h ih => exact Path.cons q (ih hw)

/-- A word read back through the crossings back. -/
def revW (σ : Perm X) (w : List X) : List X := (w.map σ).reverse

theorem revW_cons (q : X) (w : List X) : revW σ (q :: w) = revW σ w ++ [σ q] := by
  simp [revW]

/-- **F — a path read back is a path the other way.** -/
theorem path_rev (hσ2 : ∀ q, σ (σ q) = q) {K K' : κ} {w : List X} (h : Path σ cor K K' w) :
    Path σ cor K' K (revW σ w) := by
  induction h with
  | nil K => exact Path.nil K
  | cons q h ih =>
      rw [revW_cons]
      have hb : Path σ cor (cor (σ (σ q))) (cor q) [] := by rw [hσ2]; exact Path.nil _
      exact path_append ih (Path.cons (σ q) hb)

/-- **F — and it counts oppositely.** -/
theorem wordVec_rev (hσ2 : ∀ q, σ (σ q) = q) (w : List X) : wordVec σ (revW σ w) = -wordVec σ w := by
  induction w with
  | nil => simp [revW, wordVec]
  | cons q w ih =>
      rw [revW_cons, wordVec_append, ih, wordVec_cons, wordVec_cons, wordVec_nil, vec_sigma hσ2]
      abel

/-- **F — a path determines its ends and links its crossings.** -/
theorem path_chain {K K' : κ} {w : List X} (h : Path σ cor K K' w) :
    w.IsChain (fun q r => cor (σ q) = cor r) ∧ (∀ a ∈ w.head?, cor a = K) ∧
      (∀ b ∈ w.getLast?, cor (σ b) = K') ∧ (w = [] → K = K') := by
  induction h with
  | nil K => exact ⟨List.isChain_nil, by simp, by simp, fun _ => rfl⟩
  | cons q h ih =>
      obtain ⟨c, hd, hl, he⟩ := ih
      refine ⟨?_, by simp, ?_, by simp⟩
      · rw [List.isChain_cons]
        exact ⟨fun y hy => (hd y hy).symm, c⟩
      · rename_i K w
        cases w with
        | nil => intro b hb; simp at hb; subst hb; exact he rfl
        | cons r w' => intro b hb; rw [List.getLast?_cons_cons] at hb; exact hl b hb

/-! ## §3 — an orbit's word counts its orbit -/

variable (σ)

/-- The count of a set of crossings. -/
def orbitSum (P : Finset X) : X → ℚ := ∑ r ∈ P, vec σ r

/-- **F — the passage once round from a flag counts its orbit.** -/
theorem wordVec_orbit (π : Perm X) (q : X) :
    wordVec σ ((List.range (Function.minimalPeriod π q)).map fun i => (π : X → X)^[i] q) =
      orbitSum σ (part (SameCycle π) q) := by
  have hpos : 0 < Function.minimalPeriod π q := by
    apply Function.minimalPeriod_pos_of_mem_periodicPts
    refine ⟨orderOf π, orderOf_pos π, ?_⟩
    show (π : X → X)^[orderOf π] q = q
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  set L := (List.range (Function.minimalPeriod π q)).map fun i => (π : X → X)^[i] q
  have hnd : L.Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj hij
    exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.mp hi) (List.mem_range.mp hj) hij
  have hset : L.toFinset = part (SameCycle π) q := by
    ext r
    rw [List.mem_toFinset, mem_part]
    simp only [L, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩
      exact sameCycle_of_pow i (by rw [Equiv.Perm.coe_pow])
    · intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      refine ⟨n % Function.minimalPeriod π q, Nat.mod_lt _ hpos, ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
      exact hn
  rw [orbitSum, ← hset, wordVec, List.sum_toFinset _ hnd]

/-- **F — the orbits' counts sum to nothing.** -/
theorem orbit_sums_vanish (π : Perm X) :
    ∑ P ∈ Finset.univ.image (part (SameCycle π)), orbitSum σ P = 0 := by
  have hr := sameCycle_equivalence π
  have hU : (Finset.univ.image (part (SameCycle π))).biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Finset.mem_biUnion]
    exact ⟨part _ x, Finset.mem_image_of_mem _ (Finset.mem_univ x), mem_part.mpr (hr.refl x)⟩
  have hd : ((Finset.univ.image (part (SameCycle π)) : Finset (Finset X)) :
      Set (Finset X)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hQ
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro w hw hw'
    exact hPQ ((part_eq_iff hr y z).mpr (hr.trans (mem_part.mp hw) (hr.symm (mem_part.mp hw'))))
  simp only [orbitSum]
  calc ∑ P ∈ Finset.univ.image (part (SameCycle π)), ∑ r ∈ P, vec σ r
      = ∑ x ∈ (Finset.univ.image (part (SameCycle π))).biUnion id, vec σ x :=
        (Finset.sum_biUnion hd).symm
    _ = 0 := by rw [hU]; exact sum_vec σ

/-- **F — a family whose counts sum to nothing spans at most one fewer than its number.** -/
theorem finrank_le_of_sum_zero {ι : Type*} [DecidableEq ι] (O : Finset ι) (g : ι → X → ℚ)
    (hO : O.Nonempty) (hs : ∑ i ∈ O, g i = 0) :
    finrank ℚ (span ℚ (↑(O.image g) : Set (X → ℚ))) ≤ O.card - 1 := by
  obtain ⟨i₀, hi₀⟩ := hO
  have hle : span ℚ (↑(O.image g) : Set (X → ℚ)) ≤ span ℚ (↑((O.erase i₀).image g) : Set (X → ℚ)) := by
    rw [span_le]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    by_cases h : i = i₀
    · subst h
      have he := Finset.sum_erase_add O g hi
      rw [hs] at he
      have : g i = -∑ j ∈ O.erase i, g j := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact he
      rw [this]
      exact neg_mem (sum_mem fun j hj => subset_span (Finset.mem_image_of_mem g hj))
    · exact subset_span (Finset.mem_image_of_mem g (Finset.mem_erase.mpr ⟨h, hi⟩))
  calc finrank ℚ (span ℚ (↑(O.image g) : Set (X → ℚ)))
      ≤ finrank ℚ (span ℚ (↑((O.erase i₀).image g) : Set (X → ℚ))) := Submodule.finrank_mono hle
    _ ≤ ((O.erase i₀).image g).card := finrank_span_finset_le_card _
    _ ≤ (O.erase i₀).card := Finset.card_image_le
    _ = O.card - 1 := Finset.card_erase_of_mem hi₀

/-! ## §4 — counts with no net arrival -/

/-- The counts that reverse under the crossing back. -/
def antiSym : Submodule ℚ (X → ℚ) where
  carrier := {x | ∀ q, x (σ q) = -x q}
  add_mem' := by intro a b ha hb q; simp only [Set.mem_setOf_eq] at *; simp [ha q, hb q]; abel
  zero_mem' := by intro q; simp
  smul_mem' := by intro c a ha q; simp only [Set.mem_setOf_eq] at *; simp [ha q]

/-- The counts that keep under the crossing back. -/
def sym : Submodule ℚ (X → ℚ) where
  carrier := {x | ∀ q, x (σ q) = x q}
  add_mem' := by intro a b ha hb q; simp only [Set.mem_setOf_eq] at *; simp [ha q, hb q]
  zero_mem' := by intro q; simp
  smul_mem' := by intro c a ha q; simp only [Set.mem_setOf_eq] at *; simp [ha q]

variable {σ}

theorem antiSym_inf_sym : antiSym σ ⊓ sym σ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨ha, hs⟩ := Submodule.mem_inf.mp hx
  rw [Submodule.mem_bot]
  funext q
  have h1 : x (σ q) = -x q := ha q
  have h2 : x (σ q) = x q := hs q
  simp only [Pi.zero_apply]
  linarith

theorem antiSym_sup_sym (hσ2 : ∀ q, σ (σ q) = q) : antiSym σ ⊔ sym σ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (1 / 2 : ℚ) • (x - fun q => x (σ q)) + (1 / 2 : ℚ) • (x + fun q => x (σ q)) := by
    funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hx]
  refine Submodule.add_mem_sup (smul_mem _ _ ?_) (smul_mem _ _ ?_)
  · intro q; simp only [Pi.sub_apply, hσ2]; ring
  · intro q; simp only [Pi.add_apply, hσ2]; ring

/-- The part of a flag under the crossing back is the flag and its crossing back. -/
theorem part_sigma (hσ2 : ∀ q, σ (σ q) = q) (r : X) : part (SameCycle σ) r = {r, σ r} := by
  have hmem : ∀ n : ℕ, (σ ^ n) r = r ∨ (σ ^ n) r = σ r := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
        rw [pow_succ_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl (hσ2 r)
  ext y
  rw [mem_part]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact hmem n
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · exact sameCycle_of_pow 1 (by rw [pow_one])

/-- Summing over each face pair. -/
def pairSum (σ : Perm X) :
    (X → ℚ) →ₗ[ℚ] (↥(Finset.univ.image (part (SameCycle σ))) → ℚ) where
  toFun f P := ∑ q ∈ P.1, f q
  map_add' f g := by funext P; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext P; simp [Finset.mul_sum]

/-- **F — a keeping count is fixed by its sums over the face pairs.** -/
theorem pairSum_injective_on_sym (hσ2 : ∀ q, σ (σ q) = q) (hσ1 : ∀ q, σ q ≠ q) :
    Function.Injective ((pairSum σ).domRestrict (sym σ)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  apply Subtype.ext
  funext r
  have h0 := congrFun (LinearMap.mem_ker.mp hf)
    ⟨part (SameCycle σ) r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
  simp only [LinearMap.domRestrict_apply, pairSum, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.zero_apply] at h0
  have h1 : ∑ q ∈ part (SameCycle σ) r, (f : X → ℚ) q = 0 := h0
  rw [part_sigma hσ2, Finset.sum_pair (fun h => hσ1 r h.symm), f.2 r] at h1
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
  linarith [h1]

/-- **F — the reversing counts number at least the face pairs**, beside all the flags. -/
theorem finrank_antiSym_ge (hσ2 : ∀ q, σ (σ q) = q) (hσ1 : ∀ q, σ q ≠ q) :
    Fintype.card X ≤ finrank ℚ (antiSym σ) + cyc σ := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (antiSym σ) (sym σ)
  rw [antiSym_sup_sym hσ2, antiSym_inf_sym, finrank_top, finrank_bot,
    Module.finrank_fintype_fun_eq_card, add_zero] at hsum
  have hsym : finrank ℚ (sym σ) ≤ cyc σ := by
    have := LinearMap.finrank_le_finrank_of_injective (pairSum_injective_on_sym hσ2 hσ1)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    exact this
  omega

variable (σ cor) [DecidableEq κ]

/-- Summing over the flags at each corner. -/
def bd : (X → ℚ) →ₗ[ℚ] (↥(Finset.univ.image cor) → ℚ) where
  toFun x K := ∑ q ∈ Finset.univ.filter (fun q => cor q = K.1), x q
  map_add' f g := by funext K; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext K; simp [Finset.mul_sum]

/-- The sum over the corners. -/
def cornerTotal : (↥(Finset.univ.image cor) → ℚ) →ₗ[ℚ] ℚ where
  toFun g := ∑ K, g K
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

/-- **F — the corners' sums add up to the total count.** -/
theorem cornerTotal_bd (x : X → ℚ) : cornerTotal cor (bd cor x) = ∑ q, x q := by
  simp only [cornerTotal, bd, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_coe_sort (Finset.univ.image cor)
    (fun K => ∑ q ∈ Finset.univ.filter (fun q => cor q = K), x q)]
  exact Finset.sum_fiberwise_of_maps_to (fun q _ => Finset.mem_image_of_mem cor (Finset.mem_univ q)) x

variable {σ cor}

/-- **F — a reversing count totals nothing.** -/
theorem antiSym_total (x : X → ℚ) (hx : x ∈ antiSym σ) : ∑ q, x q = 0 := by
  have h : ∑ q, x q = ∑ q, x (σ q) := (Equiv.sum_comp σ x).symm
  have h2 : ∑ q, x (σ q) = -∑ q, x q := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun q _ => hx q)
  linarith

variable (σ cor)

/-- The reversing counts with no net arrival at any corner. -/
def Zsp : Submodule ℚ (X → ℚ) :=
  (LinearMap.ker ((bd cor).domRestrict (antiSym σ))).map (antiSym σ).subtype

variable {σ cor}

/-- **F — the reversing counts with no net arrival number at least the face pairs less the corners plus
one**, stated beside the reversing counts. -/
theorem cycle_dim [Nonempty X] :
    finrank ℚ (antiSym σ) + 1 ≤ finrank ℚ (Zsp σ cor) + (Finset.univ.image cor).card := by
  have hrn := LinearMap.finrank_range_add_finrank_ker ((bd cor).domRestrict (antiSym σ))
  have hZ : finrank ℚ (Zsp σ cor) =
      finrank ℚ (LinearMap.ker ((bd cor).domRestrict (antiSym σ))) :=
    (Submodule.equivMapOfInjective (antiSym σ).subtype Subtype.val_injective _).finrank_eq.symm
  have hrange : LinearMap.range ((bd cor).domRestrict (antiSym σ)) ≤ LinearMap.ker (cornerTotal cor) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, cornerTotal_bd]
    exact antiSym_total x.1 x.2
  have hne : (Finset.univ.image cor).Nonempty := Finset.univ_nonempty.image cor
  obtain ⟨K₀, hK₀⟩ := hne
  have hsurj : LinearMap.range (cornerTotal cor) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨Pi.single ⟨K₀, hK₀⟩ c, ?_⟩
    simp [cornerTotal, Finset.sum_pi_single']
  have hker := LinearMap.finrank_range_add_finrank_ker (cornerTotal cor)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hker
  have hle := Submodule.finrank_mono hrange
  omega

/-! ## §5 — they are spanned by loops -/

/-- A path from a base corner to a corner, where there is one. -/
noncomputable def pathTo (σ : Perm X) (cor : X → κ) (K₀ K : κ) : List X := by
  classical
  exact if h : ∃ w, Path σ cor K₀ K w then h.choose else []

theorem pathTo_spec (σ : Perm X) (cor : X → κ) {K₀ K : κ} (h : ∃ w, Path σ cor K₀ K w) :
    Path σ cor K₀ K (pathTo σ cor K₀ K) := by
  unfold pathTo; rw [dif_pos h]; exact h.choose_spec

/-- The **loop** a crossing closes: to its corner, across, and back from the corner across. -/
noncomputable def loopOf (σ : Perm X) (cor : X → κ) (K₀ : κ) (q : X) : List X :=
  pathTo σ cor K₀ (cor q) ++ q :: revW σ (pathTo σ cor K₀ (cor (σ q)))



/-- **F — it is a path from the base corner to itself.** -/
theorem loopOf_path (hσ2 : ∀ q, σ (σ q) = q) (K₀ : κ) (hconn : ∀ q, ∃ w, Path σ cor K₀ (cor q) w)
    (q : X) : Path σ cor K₀ K₀ (loopOf σ cor K₀ q) :=
  path_append (pathTo_spec σ cor (hconn q))
    (Path.cons q (path_rev hσ2 (pathTo_spec σ cor (hconn (σ q)))))

/-- **F — weighting each loop by the count at its crossing gives twice a reversing count with no net
arrival.** -/
theorem weighted_loops (hσ2 : ∀ q, σ (σ q) = q) (K₀ : κ) (z : X → ℚ) (hz : z ∈ antiSym σ)
    (hbd : ∀ K ∈ Finset.univ.image cor, ∑ q ∈ Finset.univ.filter (fun q => cor q = K), z q = 0) :
    ∑ q, z q • wordVec σ (loopOf σ cor K₀ q) = (2 : ℚ) • z := by
  set A : κ → X → ℚ := fun K => wordVec σ (pathTo σ cor K₀ K)
  have hloop : ∀ q, wordVec σ (loopOf σ cor K₀ q) = A (cor q) + vec σ q - A (cor (σ q)) := by
    intro q
    simp only [loopOf, A, wordVec_append, wordVec_cons, wordVec_rev hσ2]
    abel
  simp only [hloop, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA0 : ∑ q, z q • A (cor q) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cor) (t := Finset.univ.image cor)
      (fun q _ => Finset.mem_image_of_mem cor (Finset.mem_univ q))]
    apply Finset.sum_eq_zero
    intro K hK
    have : ∑ q ∈ Finset.univ.filter (fun q => cor q = K), z q • A (cor q) =
        ∑ q ∈ Finset.univ.filter (fun q => cor q = K), z q • A K :=
      Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2])
    rw [this, ← Finset.sum_smul, hbd K hK, zero_smul]
  have hAσ : ∑ q, z q • A (cor (σ q)) = -∑ q, z q • A (cor q) := by
    rw [← Equiv.sum_comp σ (fun q => z q • A (cor (σ q))), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    show z (σ q) • A (cor (σ (σ q))) = -(z q • A (cor q))
    rw [hσ2, hz q, neg_smul]
  have hvec : ∑ q, z q • vec σ q = (2 : ℚ) • z := by
    have h1 : ∑ q, z q • (Pi.single q (1 : ℚ) : X → ℚ) = z := by
      funext y
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 : ∑ q, z q • (Pi.single (σ q) (1 : ℚ) : X → ℚ) = -z := by
      rw [← Equiv.sum_comp σ (fun q => z q • (Pi.single (σ q) (1 : ℚ) : X → ℚ))]
      have : ∀ q, z (σ q) • (Pi.single (σ (σ q)) (1 : ℚ) : X → ℚ) =
          -(z q • (Pi.single q (1 : ℚ) : X → ℚ)) := by
        intro q; rw [hσ2, hz q, neg_smul]
      simp only [this, Finset.sum_neg_distrib, h1]
    simp only [vec, smul_sub, Finset.sum_sub_distrib, h1, h2]
    rw [two_smul]; abel
  rw [hA0, hAσ, hvec, hA0]
  simp

/-- **F — THE REVERSING COUNTS WITH NO NET ARRIVAL ARE SPANNED BY LOOPS.** -/
theorem Zsp_le_loops (hσ2 : ∀ q, σ (σ q) = q) (K₀ : κ) :
    Zsp σ cor ≤ span ℚ (Set.range fun q => wordVec σ (loopOf σ cor K₀ q)) := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
  have hbd : ∀ K ∈ Finset.univ.image cor,
      ∑ q ∈ Finset.univ.filter (fun q => cor q = K), (w : X → ℚ) q = 0 := by
    intro K hK
    have := congrFun (LinearMap.mem_ker.mp hw) ⟨K, hK⟩
    simpa [LinearMap.domRestrict_apply, bd] using this
  have hsum := weighted_loops hσ2 K₀ (w : X → ℚ) w.2 hbd
  have hz' : ((antiSym σ).subtype w : X → ℚ) =
      (1 / 2 : ℚ) • ∑ q, (w : X → ℚ) q • wordVec σ (loopOf σ cor K₀ q) := by
    rw [hsum, smul_smul]; norm_num
  rw [hz']
  exact smul_mem _ _ (sum_mem fun q _ => smul_mem _ _ (subset_span ⟨q, rfl⟩))

end generic

/-! ## §6 — at an interior vertex that closes once -/

open RET.Convergence.TheClosingFigureAndItsMirrorAreTheDoublingsHalves (Sub)
open RET.Convergence.TheEdgeCyclesCloseOrEndOnTheBoundary (MeshGluing)
open RET.Convergence.TheStarsCornersLessItsCrossingsPlusItsPassagesIsAtMostTwo
  (StarFlag Interior rho sigma passS sigma_sigma sigma_ne connected star_nonempty the_star_count)
open RET.Convergence.TheStarsLoopsReturnIntoTheAmbient
  (cornerOf IsLoop faceWord Step Gen ClosesOnce)

variable {M : Type} [Fintype M] [DecidableEq M] {G : MeshGluing M} {v : M × Sub}

/-- The edge cycles' counts span. -/
noncomputable def faceSpan (hI : Interior G v) : Submodule ℚ (StarFlag G v → ℚ) :=
  span ℚ (Set.range fun q => wordVec (sigma hI) (faceWord hI q))

/-- **F — each step identifying loops changes a loop's count by an edge cycle's count.** -/
theorem step_diff_mem (hI : Interior G v) {a b : List (StarFlag G v)} (h : Step hI a b) :
    wordVec (sigma hI) a - wordVec (sigma hI) b ∈ faceSpan hI := by
  cases h with
  | cancel l₁ l₂ q =>
      have : wordVec (sigma hI) (l₁ ++ q :: sigma hI q :: l₂) - wordVec (sigma hI) (l₁ ++ l₂) = 0 := by
        rw [wordVec_append, wordVec_append, wordVec_cons, wordVec_cons,
          vec_sigma (sigma_sigma hI)]
        abel
      rw [this]; exact zero_mem _
  | face l₁ l₂ q =>
      have : wordVec (sigma hI) (l₁ ++ faceWord hI q ++ l₂) - wordVec (sigma hI) (l₁ ++ l₂) =
          wordVec (sigma hI) (faceWord hI q) := by
        rw [wordVec_append, wordVec_append, wordVec_append]; abel
      rw [this]; exact subset_span ⟨q, rfl⟩
  | rotate a l =>
      have : wordVec (sigma hI) (a :: l) - wordVec (sigma hI) (l ++ [a]) = 0 := by
        rw [wordVec_cons, wordVec_append, wordVec_cons, wordVec_nil]; abel
      rw [this]; exact zero_mem _

/-- **F — so do the identifications they generate.** -/
theorem gen_diff_mem (hI : Interior G v) {a b : List (StarFlag G v)} (h : Gen hI a b) :
    wordVec (sigma hI) a - wordVec (sigma hI) b ∈ faceSpan hI := by
  induction h with
  | rel a b h => exact step_diff_mem hI h
  | refl a => rw [sub_self]; exact zero_mem _
  | symm a b _ ih => rw [← neg_sub]; exact neg_mem ih
  | trans a b c _ _ ih1 ih2 =>
      have : wordVec (sigma hI) a - wordVec (sigma hI) c =
          (wordVec (sigma hI) a - wordVec (sigma hI) b) +
            (wordVec (sigma hI) b - wordVec (sigma hI) c) := by abel
      rw [this]; exact add_mem ih1 ih2

/-- **F — at a star that closes once, every loop's count is spanned by the edge cycles' counts.** -/
theorem loop_count_mem (hI : Interior G v) (hc : ClosesOnce hI) (w : List (StarFlag G v))
    (hw : IsLoop hI w) : wordVec (sigma hI) w ∈ faceSpan hI := by
  have := gen_diff_mem hI (hc w hw)
  rwa [wordVec_nil, sub_zero] at this

/-- **F — the edge cycles' counts span at most one fewer than the passage's orbits.** -/
theorem faceSpan_finrank (hI : Interior G v) : finrank ℚ (faceSpan hI) ≤ cyc (passS hI) - 1 := by
  haveI := star_nonempty (G := G) (v := v)
  have hle : faceSpan hI ≤ span ℚ (↑((Finset.univ.image (part (SameCycle (passS hI)))).image
      (orbitSum (sigma hI))) : Set (StarFlag G v → ℚ)) := by
    rw [faceSpan, span_le]
    rintro _ ⟨q, rfl⟩
    apply subset_span
    rw [Finset.coe_image]
    refine ⟨part (SameCycle (passS hI)) q, Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    exact (wordVec_orbit (sigma hI) (passS hI) q).symm
  have hb := finrank_le_of_sum_zero (Finset.univ.image (part (SameCycle (passS hI))))
    (orbitSum (sigma hI)) (Finset.univ_nonempty.image _) (orbit_sums_vanish (sigma hI) (passS hI))
  exact (Submodule.finrank_mono hle).trans hb

/-- The corner of a flag, as the turn's orbit through it. -/
noncomputable def cor (v : M × Sub) : StarFlag G v → Finset (StarFlag G v) :=
  part (SameCycle (rho (G := G) v))

/-- **F — flags in one orbit of the turn sit at one corner.** -/
theorem cornerOf_eq_of_cor_eq {a b : StarFlag G v} (h : cor v a = cor v b) :
    cornerOf a = cornerOf b := by
  have hs := (part_eq_iff (sameCycle_equivalence (rho (G := G) v)) a b).mp h
  have keep : ∀ n : ℕ, cornerOf (((rho (G := G) v) ^ n) a) = cornerOf a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ_apply]; exact ih
  obtain ⟨n, rfl⟩ := hs.exists_nat_pow_eq
  exact (keep n).symm

/-- **F — a path from a corner to itself is a loop.** -/
theorem isLoop_of_path (hI : Interior G v) {K : Finset (StarFlag G v)} {w : List (StarFlag G v)}
    (h : Path (sigma hI) (cor v) K K w) : IsLoop hI w := by
  obtain ⟨c, hd, hl, -⟩ := path_chain h
  refine ⟨c.imp fun q r h => cornerOf_eq_of_cor_eq h, fun a b ha hb => ?_⟩
  exact cornerOf_eq_of_cor_eq ((hl b hb).trans (hd a ha).symm)

/-- **F — the turn and the crossing back give a path from any corner to any other.** -/
theorem path_to_every_corner (hI : Interior G v) (x₀ : StarFlag G v) (q : StarFlag G v) :
    ∃ w, Path (sigma hI) (cor v) (cor v x₀) (cor v q) w := by
  have key : ∀ a b, Relation.EqvGen (fun u w => w = (rho (G := G) v)⁻¹ u ∨ w = sigma hI u) a b →
      ∃ w, Path (sigma hI) (cor v) (cor v a) (cor v b) w := by
    intro a b hab
    induction hab with
    | rel u w h =>
        rcases h with rfl | rfl
        · refine ⟨[], ?_⟩
          have : cor v ((rho (G := G) v)⁻¹ u) = cor v u :=
            (part_eq_iff (sameCycle_equivalence _) _ _).mpr ⟨1, by simp⟩
          rw [this]; exact Path.nil _
        · exact ⟨[u], Path.cons u (Path.nil _)⟩
    | refl a => exact ⟨[], Path.nil _⟩
    | symm a b _ ih =>
        obtain ⟨w, hw⟩ := ih
        exact ⟨_, path_rev (sigma_sigma hI) hw⟩
    | trans a b c _ _ ih1 ih2 =>
        obtain ⟨u, hu⟩ := ih1
        obtain ⟨w, hw⟩ := ih2
        exact ⟨_, path_append hu hw⟩
  exact key x₀ q (connected hI x₀ q)

/-- **F — CLOSING ONCE COUNTS TWO.** At an interior vertex that closes once, the turn's orbits less the
crossing back's plus the passage's are exactly two. -/
theorem closes_once_counts_two (hI : Interior G v) (hc : ClosesOnce hI) :
    (cyc (rho (G := G) v) : ℤ) - cyc (sigma hI) + cyc (passS hI) = 2 := by
  haveI := star_nonempty (G := G) (v := v)
  obtain ⟨x₀⟩ := ‹Nonempty (StarFlag G v)›
  obtain ⟨-, hN, hle2⟩ := the_star_count hI
  have hσ2 := sigma_sigma hI
  have hanti := finrank_antiSym_ge hσ2 (sigma_ne hI)
  have hcyc := cycle_dim (σ := sigma hI) (cor := cor v)
  have hZ : Zsp (sigma hI) (cor v) ≤ faceSpan hI := by
    refine (Zsp_le_loops hσ2 (cor v x₀)).trans ?_
    rw [span_le]
    rintro _ ⟨q, rfl⟩
    exact loop_count_mem hI hc _
      (isLoop_of_path hI (loopOf_path hσ2 (cor v x₀) (path_to_every_corner hI x₀) q))
  have hZB := Submodule.finrank_mono hZ
  have hB := faceSpan_finrank hI
  have hC : (Finset.univ.image (cor v)).card = cyc (rho (G := G) v) := rfl
  have hE : 1 ≤ cyc (passS hI) := by
    unfold cyc parts
    exact Finset.card_pos.mpr (Finset.univ_nonempty.image _)
  rw [hC] at hcyc
  omega

/-! ## §7 — capstone -/

/-- **F (capstone) — the star's closing once counts two.**

(i) A crossing and its crossing back count oppositely, and all crossings together count nothing.
(ii) Each step identifying loops changes a loop's count by an edge cycle's count; at a star that closes
once every loop's count is spanned by the edge cycles' counts, which span at most one fewer than the
passage's orbits.
(iii) The reversing counts with no net arrival at any corner are spanned by loops, and number at least the
face pairs less the corners plus one.
(iv) Hence, at an interior vertex that closes once, `C − F + E = 2`. -/
theorem the_stars_closing_once_counts_two :
    (∀ (N : Type) [Fintype N] [DecidableEq N] (G : MeshGluing N) (w : N × Sub) (hI : Interior G w),
      (∀ q, vec (sigma hI) (sigma hI q) = -vec (sigma hI) q) ∧
      (∀ a b, Gen hI a b → wordVec (sigma hI) a - wordVec (sigma hI) b ∈ faceSpan hI) ∧
      finrank ℚ (faceSpan hI) ≤ cyc (passS hI) - 1 ∧
      (ClosesOnce hI → (cyc (rho (G := G) w) : ℤ) - cyc (sigma hI) + cyc (passS hI) = 2)) :=
  fun N _ _ G w hI => ⟨vec_sigma (sigma_sigma hI), fun a b h => gen_diff_mem hI h,
    faceSpan_finrank hI, closes_once_counts_two hI⟩

/-! ## Axiom footprint -/

#print axioms vec_sigma
#print axioms wordVec_orbit
#print axioms orbit_sums_vanish
#print axioms finrank_le_of_sum_zero
#print axioms finrank_antiSym_ge
#print axioms cycle_dim
#print axioms weighted_loops
#print axioms Zsp_le_loops
#print axioms gen_diff_mem
#print axioms faceSpan_finrank
#print axioms path_to_every_corner
#print axioms closes_once_counts_two
#print axioms the_stars_closing_once_counts_two

end RET.Convergence.TheStarsClosingOnceCountsTwo
