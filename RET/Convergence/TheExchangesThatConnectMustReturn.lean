/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheExchangesThatConnectMustReturn — an exchange of two points merges the two closed orbits it joins
  or splits the one it lies in; an exchange joining two points not yet connected can only merge; so
  a product of exchanges that connects a finite carrier closes into at most its length less twice the
  connections; and three closures on one carrier, two of them connecting it and the third their
  composite, number at most the carrier's size plus two

## §1 — the parts of a relation

The **part** of a point under a relation is everything it relates (`part`); `parts r` counts the
distinct parts. For an equivalence two parts coincide exactly when their points are related
(`part_eq_iff`). If two equivalences agree off the parts of two points `a`, `b`, and every point in
those parts is related under the second to `a` or to `b`, their counts differ only in those parts
(`parts_exchange`): each has one part there or two, one exactly when it relates `a` and `b`.

## §2 — one exchange acting on closed orbits

`q w = swap a b (p w)`. Off the orbits of `a` and `b` under `p`, `q` repeats `p`, so the orbits there
are the same (`orbit_unchanged`); every point of those two orbits lies, under `q`, in the orbit of
`a` or of `b` (`orbit_covered`). If `a` and `b` lie in different orbits of `p`, they lie in one orbit
of `q` (`exchange_joins`): the exchange merges, and the count drops by one (`merge`). In every case
the count rises by at most one (`at_most_one_more`). Exchanging a point with its own image splits
its orbit, and the count rises by exactly one (`split_at_the_image`).

## §3 — every closure is a product of exchanges

Every permutation is the product of a list of exchanges whose length is at most the carrier's size
less its number of orbits (`decompose`).

## §4 — the connections of a list of exchanges

`Conn l` relates what the exchanges of `l` connect. Adding an exchange relates exactly what was
connected, or connected to one of its points and from the other (`conn_cons_iff`); it leaves the
number of connected parts unchanged when its points were connected, and lowers it by one otherwise
(`comps_cons`). A product of exchanges keeps every point connected to its image
(`prodX_connected`), so its orbits lie within the connected parts (`sameCycle_connected`).

## §5 — the bound

For every list of exchanges, the orbits of its product, plus twice the carrier's size, are at most
the carrier's size plus the list's length plus twice its connected parts (`the_bound`): each
exchange that connects two parts merges two orbits, and every other exchange adds at most one.

## §6 — three closures on one carrier

If `ρ` and `σ` connect a nonempty finite carrier, the orbits of `ρ`, of `σ` and of `ρ * σ` together
number at most the carrier's size plus two (`three_closures_bound`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.Fintype.Card

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheExchangesThatConnectMustReturn

open Equiv Equiv.Perm

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## §1 — the parts of a relation -/

/-- The **part** of a point: everything it relates. -/
def part (r : X → X → Prop) [DecidableRel r] (x : X) : Finset X := Finset.univ.filter (r x)

/-- The number of distinct parts. -/
def parts (r : X → X → Prop) [DecidableRel r] : ℕ := (Finset.univ.image (part r)).card

theorem mem_part {r : X → X → Prop} [DecidableRel r] {x y : X} : y ∈ part r x ↔ r x y := by
  simp [part]

/-- **F — for an equivalence, two parts coincide exactly when their points are related.** -/
theorem part_eq_iff {r : X → X → Prop} [DecidableRel r] (hr : Equivalence r) (x y : X) :
    part r x = part r y ↔ r x y := by
  constructor
  · intro h
    have : y ∈ part r x := by rw [h]; exact mem_part.mpr (hr.refl y)
    exact mem_part.mp this
  · intro h
    ext z
    rw [mem_part, mem_part]
    exact ⟨fun hz => hr.trans (hr.symm h) hz, fun hz => hr.trans h hz⟩

theorem card_pair_eq {A B : Finset X} : ({A, B} : Finset (Finset X)).card = if A = B then 1 else 2 := by
  split_ifs with h
  · rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self B), Finset.card_singleton]
  · exact Finset.card_pair h

/-- **F — THE EXCHANGE OF PARTS.** Two equivalences agreeing off the parts of `a` and `b`, the second
relating every point of those parts to `a` or `b`, differ in count only there. -/
theorem parts_exchange {r r' : X → X → Prop} [DecidableRel r] [DecidableRel r']
    (hr : Equivalence r) (hr' : Equivalence r') (a b : X)
    (h1 : ∀ x, ¬ (r x a ∨ r x b) → ∀ y, r' x y ↔ r x y)
    (h2 : ∀ u, (r u a ∨ r u b) → r' u a ∨ r' u b) :
    parts r' + (if r a b then 1 else 2) = parts r + (if r' a b then 1 else 2) := by
  set W := Finset.univ.filter (fun x => ¬ (r x a ∨ r x b))
  set V := Finset.univ.filter (fun x => r x a ∨ r x b)
  have huniv : (Finset.univ : Finset X) = V ∪ W := by
    ext x; simp [V, W]; tauto
  have hV : V.image (part r) = {part r a, part r b} := by
    ext P
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl ((part_eq_iff hr x a).mpr hx)
      · exact Or.inr ((part_eq_iff hr x b).mpr hx)
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl (hr.refl a), rfl⟩
      · exact ⟨b, Or.inr (hr.refl b), rfl⟩
  have hV' : V.image (part r') = {part r' a, part r' b} := by
    ext P
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, V, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases h2 x hx with h | h
      · exact Or.inl ((part_eq_iff hr' x a).mpr h)
      · exact Or.inr ((part_eq_iff hr' x b).mpr h)
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl (hr.refl a), rfl⟩
      · exact ⟨b, Or.inr (hr.refl b), rfl⟩
  have hW : W.image (part r') = W.image (part r) := by
    apply Finset.image_congr
    intro x hx
    have hx' : ¬ (r x a ∨ r x b) := (Finset.mem_filter.mp hx).2
    ext y; rw [mem_part, mem_part]; exact h1 x hx' y
  have hdisj : Disjoint (W.image (part r)) {part r a, part r b} := by
    rw [Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
    have hw' : ¬ (r w a ∨ r w b) := (Finset.mem_filter.mp hw).2
    rcases Finset.mem_insert.mp hP' with h | h
    · exact hw' (Or.inl ((part_eq_iff hr w a).mp h))
    · exact hw' (Or.inr ((part_eq_iff hr w b).mp (Finset.mem_singleton.mp h)))
  have hdisj' : Disjoint (W.image (part r)) {part r' a, part r' b} := by
    rw [Finset.disjoint_left]
    intro P hP hP'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hP
    have hw' : ¬ (r w a ∨ r w b) := (Finset.mem_filter.mp hw).2
    rcases Finset.mem_insert.mp hP' with h | h
    · have : a ∈ part r w := by rw [h]; exact mem_part.mpr (hr'.refl a)
      exact hw' (Or.inl (mem_part.mp this))
    · have : b ∈ part r w := by rw [Finset.mem_singleton.mp h]; exact mem_part.mpr (hr'.refl b)
      exact hw' (Or.inr (mem_part.mp this))
  have e1 : parts r = (W.image (part r)).card + ({part r a, part r b} : Finset (Finset X)).card := by
    unfold parts
    rw [huniv, Finset.image_union, hV, Finset.union_comm, Finset.card_union_of_disjoint hdisj]
  have e2 : parts r' =
      (W.image (part r)).card + ({part r' a, part r' b} : Finset (Finset X)).card := by
    unfold parts
    rw [huniv, Finset.image_union, hV', hW, Finset.union_comm, Finset.card_union_of_disjoint hdisj']
  rw [e1, e2, card_pair_eq, card_pair_eq]
  simp only [part_eq_iff hr, part_eq_iff hr']
  omega

/-! ## §2 — one exchange acting on closed orbits -/

/-- The number of closed orbits of a permutation. -/
def cyc (f : Perm X) : ℕ := parts (SameCycle f)

theorem sameCycle_equivalence (f : Perm X) : Equivalence (SameCycle f) :=
  ⟨SameCycle.refl f, SameCycle.symm, SameCycle.trans⟩

theorem sameCycle_of_pow {f : Perm X} {x y : X} (n : ℕ) (h : (f ^ n) x = y) : SameCycle f x y :=
  ⟨(n : ℤ), by rw [zpow_natCast]; exact h⟩

theorem pow_succ_apply (f : Perm X) (n : ℕ) (x : X) : (f ^ (n + 1)) x = f ((f ^ n) x) := by
  rw [pow_succ', Perm.mul_apply]

section exchange

variable {p q : Perm X} {a b : X} (hq : ∀ w, q w = swap a b (p w))
include hq

/-- **F — off the orbits of the exchanged points, the exchange repeats the permutation.** -/
theorem iterate_unchanged {x : X} (ha : ¬ SameCycle p x a) (hb : ¬ SameCycle p x b) :
    ∀ n : ℕ, (q ^ n) x = (p ^ n) x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ_apply, pow_succ_apply, ih, hq]
      apply swap_apply_of_ne_of_ne
      · intro h; exact ha (sameCycle_of_pow (n + 1) (by rw [pow_succ_apply]; exact h))
      · intro h; exact hb (sameCycle_of_pow (n + 1) (by rw [pow_succ_apply]; exact h))

/-- **F — so the orbits there are the same.** -/
theorem orbit_unchanged {x : X} (ha : ¬ SameCycle p x a) (hb : ¬ SameCycle p x b) (y : X) :
    SameCycle q x y ↔ SameCycle p x y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [iterate_unchanged hq ha hb n] at hn
    exact sameCycle_of_pow n hn
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← iterate_unchanged hq ha hb n] at hn
    exact sameCycle_of_pow n hn

/-- **F — AN EXCHANGE ACROSS TWO ORBITS JOINS THEM.** If `a` and `b` lie in different orbits of `p`,
they lie in one orbit of `q`. -/
theorem exchange_joins (h : ¬ SameCycle p a b) : SameCycle q a b := by
  set z := p.symm a with hz
  have hpz : p z = a := by rw [hz]; exact p.apply_symm_apply a
  have hex : ∃ i : ℕ, (p ^ i) a = z :=
    SameCycle.exists_nat_pow_eq ⟨-1, by rw [hz, zpow_neg_one]; rfl⟩
  classical
  set i := Nat.find hex
  have hi : (p ^ i) a = z := Nat.find_spec hex
  have hmin : ∀ k < i, (p ^ k) a ≠ z := fun k hk => Nat.find_min hex hk
  have agree : ∀ k ≤ i, (q ^ k) a = (p ^ k) a := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        rw [pow_succ_apply, pow_succ_apply, ih (by omega), hq]
        apply swap_apply_of_ne_of_ne
        · intro he
          apply hmin k (by omega)
          exact p.injective (he.trans hpz.symm)
        · intro he
          exact h (sameCycle_of_pow (k + 1) (by rw [pow_succ_apply]; exact he))
  refine sameCycle_of_pow (i + 1) ?_
  rw [pow_succ_apply, agree i le_rfl, hi, hq, hpz, swap_apply_left]

/-- The permutation is the exchange applied to the exchanged one. -/
theorem back_of (w : X) : p w = swap a b (q w) := by rw [hq, swap_apply_self]

/-- **F — every point of the two orbits lies, after the exchange, in the orbit of `a` or of `b`.** -/
theorem orbit_covered (u : X) (hu : SameCycle p u a ∨ SameCycle p u b) :
    SameCycle q u a ∨ SameCycle q u b := by
  by_contra hn
  push Not at hn
  have hback : ∀ w, p w = swap a b (q w) := back_of hq
  have := orbit_unchanged (p := q) (q := p) hback hn.1 hn.2
  rcases hu with h | h
  · exact hn.1 ((this a).mp h)
  · exact hn.2 ((this b).mp h)

/-- **F — THE COUNT OF ONE EXCHANGE.** -/
theorem exchange_count :
    cyc q + (if SameCycle p a b then 1 else 2) = cyc p + (if SameCycle q a b then 1 else 2) :=
  parts_exchange (sameCycle_equivalence p) (sameCycle_equivalence q) a b
    (fun x hx y => orbit_unchanged hq (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h)) y)
    (fun u hu => orbit_covered hq u hu)

/-- **F — AN EXCHANGE ACROSS TWO ORBITS MERGES THEM.** -/
theorem merge (h : ¬ SameCycle p a b) : cyc q + 1 = cyc p := by
  have e := exchange_count hq
  rw [if_neg h, if_pos (exchange_joins hq h)] at e
  omega

/-- **F — in every case the count rises by at most one.** -/
theorem at_most_one_more : cyc q ≤ cyc p + 1 := by
  have e := exchange_count hq
  split_ifs at e <;> omega

end exchange

/-- **F — EXCHANGING A POINT WITH ITS OWN IMAGE SPLITS ITS ORBIT**, and the count rises by one. -/
theorem split_at_the_image (p : Perm X) (a : X) (ha : p a ≠ a) :
    cyc (swap a (p a) * p) = cyc p + 1 := by
  have hq : ∀ w, (swap a (p a) * p) w = swap a (p a) (p w) := fun w => rfl
  have e := exchange_count hq
  have hs : SameCycle p a (p a) := sameCycle_of_pow 1 (by rw [pow_one])
  have hfix : (swap a (p a) * p) a = a := by rw [hq, swap_apply_right]
  have hns : ¬ SameCycle (swap a (p a) * p) a (p a) := by
    rintro ⟨i, hi⟩
    rw [zpow_apply_eq_self_of_apply_eq_self hfix i] at hi
    exact ha hi.symm
  rw [if_pos hs, if_neg hns] at e
  omega

/-! ## §3 — every closure is a product of exchanges -/

/-- The product of a list of exchanges, the first applied last. -/
def prodX (l : List (X × X)) : Perm X := l.foldr (fun s P => swap s.1 s.2 * P) 1

theorem prodX_cons (s : X × X) (l : List (X × X)) : prodX (s :: l) = swap s.1 s.2 * prodX l := rfl

theorem prodX_append (l₁ l₂ : List (X × X)) : prodX (l₁ ++ l₂) = prodX l₁ * prodX l₂ := by
  induction l₁ with
  | nil => simp [prodX]
  | cons s l ih => rw [List.cons_append, prodX_cons, prodX_cons, ih, mul_assoc]

/-- **F — a relation that is equality has as many parts as points.** -/
theorem parts_of_eq {r : X → X → Prop} [DecidableRel r] (h : ∀ x y, r x y ↔ x = y) :
    parts r = Fintype.card X := by
  unfold parts
  have hp : ∀ x, part r x = {x} := by
    intro x; ext y; rw [mem_part, h, Finset.mem_singleton, eq_comm]
  rw [Finset.card_image_of_injective _ (fun x y hxy => by
    rw [hp, hp] at hxy; exact Finset.singleton_injective hxy), Finset.card_univ]

theorem cyc_one : cyc (1 : Perm X) = Fintype.card X :=
  parts_of_eq (fun x y => by rw [sameCycle_one])

theorem cyc_le (f : Perm X) : cyc f ≤ Fintype.card X := by
  unfold cyc parts
  exact (Finset.card_image_le).trans (le_of_eq Finset.card_univ)

/-- **F — EVERY PERMUTATION IS A PRODUCT OF EXCHANGES**, at most the carrier's size less its orbits in
number. -/
theorem decompose (f : Perm X) :
    ∃ l : List (X × X), prodX l = f ∧ l.length + cyc f ≤ Fintype.card X := by
  suffices h : ∀ n, ∀ f : Perm X, Fintype.card X - cyc f = n →
      ∃ l : List (X × X), prodX l = f ∧ l.length + cyc f ≤ Fintype.card X from h _ f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hn
    by_cases h1 : f = 1
    · subst h1; exact ⟨[], rfl, by rw [cyc_one]; simp⟩
    · obtain ⟨a, ha⟩ : ∃ a, f a ≠ a := by
        by_contra hc; push Not at hc; exact h1 (Equiv.ext hc)
      set g := swap a (f a) * f
      have hg : cyc g = cyc f + 1 := split_at_the_image f a ha
      have hle := cyc_le g
      obtain ⟨l, hl, hlen⟩ := ih (Fintype.card X - cyc g) (by omega) g rfl
      refine ⟨(a, f a) :: l, ?_, ?_⟩
      · rw [prodX_cons, hl]; exact swap_mul_self_mul a (f a) f
      · simp only [List.length_cons]; omega

/-! ## §4 — the connections of a list of exchanges -/

/-- What the exchanges of a list connect. -/
def Conn (l : List (X × X)) : X → X → Prop := Relation.EqvGen (fun x y => (x, y) ∈ l)

noncomputable instance (l : List (X × X)) : DecidableRel (Conn l) := Classical.decRel _

/-- The number of connected parts. -/
noncomputable def comps (l : List (X × X)) : ℕ := parts (Conn l)

theorem conn_equivalence (l : List (X × X)) : Equivalence (Conn l) :=
  Relation.EqvGen.is_equivalence _

theorem conn_mono {l l' : List (X × X)} (h : ∀ s ∈ l, s ∈ l') {x y : X} (hc : Conn l x y) :
    Conn l' x y :=
  Relation.EqvGen.mono (fun u v huv => h _ huv) hc

/-- **F — ADDING AN EXCHANGE.** It relates exactly what was connected, or connected to one of its
points and from the other. -/
theorem conn_cons_iff (a b : X) (l : List (X × X)) (x y : X) :
    Conn ((a, b) :: l) x y ↔
      Conn l x y ∨ (Conn l x a ∧ Conn l b y) ∨ (Conn l x b ∧ Conn l a y) := by
  have E := conn_equivalence l
  have E' := conn_equivalence ((a, b) :: l)
  have sub : ∀ {u v}, Conn l u v → Conn ((a, b) :: l) u v :=
    fun h => conn_mono (fun s hs => List.mem_cons_of_mem _ hs) h
  have eab : Conn ((a, b) :: l) a b := Relation.EqvGen.rel _ _ List.mem_cons_self
  constructor
  · intro h
    induction h with
    | rel u v huv =>
        rcases List.mem_cons.mp huv with he | he
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          exact Or.inr (Or.inl ⟨E.refl _, E.refl _⟩)
        · exact Or.inl (Relation.EqvGen.rel _ _ he)
    | refl u => exact Or.inl (E.refl u)
    | symm u v _ ih =>
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (E.symm h)
        · exact Or.inr (Or.inr ⟨E.symm h2, E.symm h1⟩)
        · exact Or.inr (Or.inl ⟨E.symm h2, E.symm h1⟩)
    | trans u v w _ _ ih1 ih2 =>
        rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact Or.inl (E.trans h k)
        · exact Or.inr (Or.inl ⟨E.trans h k1, k2⟩)
        · exact Or.inr (Or.inr ⟨E.trans h k1, k2⟩)
        · exact Or.inr (Or.inl ⟨h1, E.trans h2 k⟩)
        · exact Or.inr (Or.inl ⟨h1, k2⟩)
        · exact Or.inl (E.trans h1 k2)
        · exact Or.inr (Or.inr ⟨h1, E.trans h2 k⟩)
        · exact Or.inl (E.trans h1 k2)
        · exact Or.inr (Or.inr ⟨h1, k2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact sub h
    · exact E'.trans (sub h1) (E'.trans eab (sub h2))
    · exact E'.trans (sub h1) (E'.trans (E'.symm eab) (sub h2))

/-- **F — THE COUNT OF CONNECTED PARTS.** Adding an exchange leaves it unchanged when its points were
connected, and lowers it by one otherwise. -/
theorem comps_cons (a b : X) (l : List (X × X)) :
    comps ((a, b) :: l) + (if Conn l a b then 1 else 2) = comps l + 1 := by
  have e := parts_exchange (conn_equivalence l) (conn_equivalence ((a, b) :: l)) a b
    (fun x hx y => by
      rw [conn_cons_iff]
      constructor
      · rintro (h | ⟨h1, -⟩ | ⟨h1, -⟩)
        · exact h
        · exact absurd (Or.inl h1) hx
        · exact absurd (Or.inr h1) hx
      · exact fun h => Or.inl h)
    (fun u hu => by
      rcases hu with h | h
      · exact Or.inl ((conn_cons_iff a b l u a).mpr (Or.inl h))
      · exact Or.inr ((conn_cons_iff a b l u b).mpr (Or.inl h)))
  have hab : Conn ((a, b) :: l) a b := Relation.EqvGen.rel _ _ List.mem_cons_self
  rw [if_pos hab] at e
  exact e

/-- **F — a product of exchanges keeps every point connected to its image.** -/
theorem prodX_connected (l : List (X × X)) (x : X) : Conn l x (prodX l x) := by
  induction l with
  | nil => exact Relation.EqvGen.refl x
  | cons s l ih =>
      obtain ⟨a, b⟩ := s
      have E' := conn_equivalence ((a, b) :: l)
      have h1 : Conn ((a, b) :: l) x (prodX l x) :=
        conn_mono (fun t ht => List.mem_cons_of_mem _ ht) ih
      rw [prodX_cons, Perm.mul_apply]
      refine E'.trans h1 ?_
      set y := prodX l x
      have eab : Conn ((a, b) :: l) a b := Relation.EqvGen.rel _ _ List.mem_cons_self
      rw [swap_apply_def]
      split_ifs with ha hb
      · rw [ha]; exact eab
      · rw [hb]; exact E'.symm eab
      · exact E'.refl y

/-- **F — so its orbits lie within the connected parts.** -/
theorem sameCycle_connected (l : List (X × X)) {x y : X} (h : SameCycle (prodX l) x y) :
    Conn l x y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  have E := conn_equivalence l
  have key : ∀ m : ℕ, Conn l x ((prodX l ^ m) x) := by
    intro m
    induction m with
    | zero => exact E.refl x
    | succ m ih => rw [pow_succ_apply]; exact E.trans ih (prodX_connected l _)
  exact key n

/-! ## §5 — the bound -/

/-- **F — THE BOUND.** The orbits of a product of exchanges, plus twice the carrier's size, are at most
the carrier's size plus the number of exchanges plus twice the connected parts. -/
theorem the_bound (l : List (X × X)) :
    cyc (prodX l) + 2 * Fintype.card X ≤ Fintype.card X + l.length + 2 * comps l := by
  induction l with
  | nil =>
      have hc : comps ([] : List (X × X)) = Fintype.card X := by
        unfold comps
        apply parts_of_eq
        intro x y
        constructor
        · intro h
          induction h with
          | rel u v huv => exact absurd huv List.not_mem_nil
          | refl => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        · rintro rfl; exact Relation.EqvGen.refl x
      have h1 : prodX ([] : List (X × X)) = 1 := rfl
      rw [hc, h1, cyc_one]; simp
  | cons s l ih =>
      obtain ⟨a, b⟩ := s
      have hq : ∀ w, (swap a b * prodX l) w = swap a b (prodX l w) := fun w => rfl
      have hcomp := comps_cons a b l
      rw [prodX_cons]
      simp only [List.length_cons]
      by_cases hc : Conn l a b
      · rw [if_pos hc] at hcomp
        have := at_most_one_more hq
        omega
      · rw [if_neg hc] at hcomp
        have hns : ¬ SameCycle (prodX l) a b := fun h => hc (sameCycle_connected l h)
        have := merge hq hns
        omega

/-! ## §6 — three closures on one carrier -/

/-- **F — a relation relating everything, on a nonempty carrier, has one part.** -/
theorem parts_of_total [Nonempty X] {r : X → X → Prop} [DecidableRel r] (h : ∀ x y, r x y) :
    parts r = 1 := by
  unfold parts
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hp : ∀ x, part r x = Finset.univ := by
    intro x; ext y; simp [mem_part, h x y]
  rw [Finset.card_eq_one]
  refine ⟨Finset.univ, ?_⟩
  ext P
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl⟩; exact hp x
  · rintro rfl; exact ⟨x₀, hp x₀⟩

/-- **F — THREE CLOSURES ON ONE CARRIER.** If `ρ` and `σ` connect a nonempty finite carrier, the orbits
of `ρ`, of `σ` and of `ρ * σ` together number at most the carrier's size plus two. -/
theorem three_closures_bound [Nonempty X] (ρ σ : Perm X)
    (hconn : ∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y) :
    cyc ρ + cyc σ + cyc (ρ * σ) ≤ Fintype.card X + 2 := by
  obtain ⟨l₁, h₁, n₁⟩ := decompose ρ
  obtain ⟨l₂, h₂, n₂⟩ := decompose σ
  have hall : ∀ x y, Conn (l₁ ++ l₂) x y := by
    intro x y
    have E := conn_equivalence (l₁ ++ l₂)
    have key : ∀ u v, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) u v → Conn (l₁ ++ l₂) u v := by
      intro u v huv
      induction huv with
      | rel u v h =>
          rcases h with rfl | rfl
          · rw [← h₁]
            exact conn_mono (fun s hs => List.mem_append_left _ hs) (prodX_connected l₁ u)
          · rw [← h₂]
            exact conn_mono (fun s hs => List.mem_append_right _ hs) (prodX_connected l₂ u)
      | refl u => exact E.refl u
      | symm _ _ _ ih => exact E.symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact E.trans ih1 ih2
    exact key x y (hconn x y)
  have hc : comps (l₁ ++ l₂) = 1 := parts_of_total hall
  have hb := the_bound (l₁ ++ l₂)
  rw [prodX_append, h₁, h₂, hc, List.length_append] at hb
  omega

/-! ## §7 — capstone -/

/-- **F (capstone) — the exchanges that connect must return.**

(i) An exchange across two orbits merges them; in every case the count of orbits rises by at most one;
exchanging a point with its own image splits its orbit.
(ii) Every permutation is a product of at most the carrier's size less its orbits in exchanges.
(iii) Adding an exchange leaves the connected parts unchanged when its points were connected and lowers
them by one otherwise; a product's orbits lie within its connected parts.
(iv) For every list of exchanges, the orbits of the product plus twice the carrier's size are at most the
carrier's size plus the number of exchanges plus twice the connected parts.
(v) If two permutations connect a nonempty finite carrier, their orbits and those of their composite
number at most the carrier's size plus two. -/
theorem the_exchanges_that_connect_must_return :
    (∀ (p : Perm X) (a b : X), ¬ SameCycle p a b → cyc (swap a b * p) + 1 = cyc p) ∧
    (∀ (p : Perm X) (a b : X), cyc (swap a b * p) ≤ cyc p + 1) ∧
    (∀ (p : Perm X) (a : X), p a ≠ a → cyc (swap a (p a) * p) = cyc p + 1) ∧
    (∀ f : Perm X, ∃ l : List (X × X), prodX l = f ∧ l.length + cyc f ≤ Fintype.card X) ∧
    (∀ l : List (X × X),
      cyc (prodX l) + 2 * Fintype.card X ≤ Fintype.card X + l.length + 2 * comps l) ∧
    (∀ [Nonempty X] (ρ σ : Perm X),
      (∀ x y, Relation.EqvGen (fun u v => v = ρ u ∨ v = σ u) x y) →
      cyc ρ + cyc σ + cyc (ρ * σ) ≤ Fintype.card X + 2) :=
  ⟨fun p a b h => merge (fun w => rfl) h,
   fun p a b => at_most_one_more (fun w => rfl),
   split_at_the_image, decompose, the_bound,
   fun ρ σ h => three_closures_bound ρ σ h⟩

/-! ## Axiom footprint -/

#print axioms parts_exchange
#print axioms exchange_joins
#print axioms exchange_count
#print axioms merge
#print axioms at_most_one_more
#print axioms split_at_the_image
#print axioms decompose
#print axioms conn_cons_iff
#print axioms comps_cons
#print axioms sameCycle_connected
#print axioms the_bound
#print axioms three_closures_bound
#print axioms the_exchanges_that_connect_must_return

end RET.Convergence.TheExchangesThatConnectMustReturn
