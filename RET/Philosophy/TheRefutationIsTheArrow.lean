/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheRefutationIsTheArrow — Q1's refutation, made an object, is Nothing's arrow: the refuted
  privative conception and the surviving positive one are each forced up to equivalence, the passage
  from the first to the second is unique and cannot be reversed, and a pair of ends carries the two
  legs exactly when it is Q1's pair

Q1 sets two conceptions of Nothing against each other. The privative one says Nothing lacks every
feature; predicating that of Nothing is itself a predication, so it has no subject to be true of
(`Q1ImpossibilityOfAbsencePositive.privation_iff_empty`, whose forward direction is the typed `Q1`).
The positive one says Nothing is a subject that bears no distinguishing structure
(`PositiveNothing`). This module makes the refutation itself an object and reads off what it forces.

## §1 — the refutation as an object

`Refutation` holds a privative conception `Priv`, a positive conception `Pos`, and the two Q1 facts
about them. Its **passage** `Priv → Pos` is the refutation's direction: from the conception refuted
to the one that survives. It is not a field: it exists because the privative conception has no
subject (`Refutation.passage`), it is unique (`passage_unique`), and nothing runs back
(`no_way_back`), because the positive conception has a subject and the privative one has nowhere to
put it.

## §2 — the two self-relations

The two conceptions are the two ways self-application can come out (`self_relation_readings`). On
the privative carrier there is nothing for `x(x)` to act on. On the positive carrier every
self-relation is the identity: `x(x) = x`. The passage runs from the first to the second.

## §3 — one primitive: the surviving conception is the refuted one relating to itself

The positive conception is not a second primitive. A privative `S` relating to itself, `S → S`, has
exactly one relation, the empty one, which is its identity, and every type has exactly one map into
it: the endomorphisms of the initial object form the terminal object (`endo_of_privative_is_positive`,
`endo_of_privative_is_terminal`). So every privative conception generates its own refutation
(`Refutation.ofPrivative`), and in any refutation the surviving conception is the refuted one's
self-relation, up to equivalence (`positive_is_the_self_relation`).

## §4 — forcing

The privative conception is the empty type, and the surviving one is therefore its self-relation, each
up to equivalence (`privative_forced`, `positive_forced`), so any two refutations agree, passage
included (`refutations_agree`). `canonical` is generated from the empty type alone; by forcing,
choosing it chooses nothing.

## §5 — what one primitive and self-relation generate

Make the construction itself an object: codes built from `zero` (the privative conception) by `arr`
(relating one to another), read as types by `El`. Every generated type is privative or positive
Nothing, nothing else (`generated_dichotomy`): self-relation, starting from absence, produces exactly
Q1's two conceptions. Which one is computed by implication on the codes (`inhabited_iff_val`):
`0 → 0` and `1 → 1` and `0 → 1` are inhabited, `1 → 0` is not. The privative conception relating to
itself, `arr zero zero`, is the least code that is inhabited (`self_is_least_inhabited`); it is the
least, not the only one (`another_inhabited_code`).

## §6 — the legs exist exactly at Q1's pair

At a pair of ends `(S, K)`, the **two legs** are: maps out of `S` exist at every carrier, maps into
`K` exist at every carrier, and neither of the other two directions does (`CarriesTheLegs`). Maps out
of `E` exist everywhere exactly when `E` is privative (`out_everywhere_iff_privative`), and maps into
`E` exist everywhere exactly when `E` is positively characterized (`into_everywhere_iff_positive`).
So a pair of ends carries the two legs exactly when its first end is Q1's refuted conception and its
second is positively characterized (`carries_the_legs_iff`). Drop either Q1 fact and the legs are
gone. Every refutation carries them (`refutation_carries_the_legs`).

The positive conception's second clause, no distinguishing structure, is not needed for the legs. It
is what makes the passage unique and the positive end terminal.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Philosophy.Q1ImpossibilityOfAbsencePositive
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.IsEmpty.Basic

namespace RET.Philosophy.TheRefutationIsTheArrow

universe u v

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (Privation Predication Q1)
open RET.Philosophy.Q1ImpossibilityOfAbsencePositive
  (PositivelyCharacterized PositiveNothing privation_iff_empty positivelyCharacterized_iff_nonempty
   positiveNothing_iff positive_nothing_is_inhabited positive_nothing_is_undifferentiated
   positive_nothing_self_relation_is_identity positive_nothing_equiv_punit)

/-! ## §1 — the refutation as an object -/

/-- **Q1's refutation**: a privative conception, refuted, and a positive conception, surviving. -/
structure Refutation : Type (u + 1) where
  /-- The privative conception: Nothing as lacking every feature. -/
  Priv : Type u
  /-- The positive conception: Nothing as a subject bearing no distinguishing structure. -/
  Pos : Type u
  /-- The privative thesis holds of it. -/
  priv : Privation Priv
  /-- It is positive Nothing. -/
  pos : PositiveNothing Pos

/-! ### the privative conception relating to itself -/

section
variable {S : Type u} (h : Privation S)
include h

/-- **F — a privative conception relating to itself has exactly one relation**, the identity. -/
theorem endo_of_privative_unique : ∀ f : S → S, f = id :=
  fun _ => funext fun x => ((privation_iff_empty S).mp h x).elim

/-- **F — THE PRIVATIVE CONCEPTION RELATING TO ITSELF IS POSITIVE NOTHING**: inhabited by its one
self-relation, and undifferentiated. -/
theorem endo_of_privative_is_positive : PositiveNothing (S → S) :=
  (positiveNothing_iff _).mpr
    ⟨⟨id⟩, ⟨fun f g => (endo_of_privative_unique h f).trans (endo_of_privative_unique h g).symm⟩⟩

/-- **F — THE ENDOMORPHISMS OF THE INITIAL OBJECT FORM THE TERMINAL OBJECT**: every type has exactly
one map into them. -/
theorem endo_of_privative_is_terminal (β : Type v) :
    ∃ g : β → (S → S), ∀ k : β → (S → S), k = g :=
  ⟨fun _ => id, fun k => funext fun b => endo_of_privative_unique h (k b)⟩

end

/-- **The refutation a privative conception generates**: it is refuted, and its own self-relation
survives. -/
abbrev Refutation.ofPrivative (S : Type u) (h : Privation S) : Refutation.{u} :=
  { Priv := S, Pos := S → S, priv := h, pos := endo_of_privative_is_positive h }

namespace Refutation

variable (R : Refutation.{u})

/-- **F — the privative conception has no subject.** This is the typed `Q1`, through
`privation_iff_empty`. -/
theorem priv_isEmpty : IsEmpty R.Priv :=
  ⟨(privation_iff_empty R.Priv).mp R.priv⟩

/-- **F — the positive conception has a subject.** -/
theorem pos_nonempty : Nonempty R.Pos :=
  positive_nothing_is_inhabited R.pos

/-- **F — and all its subjects are one.** -/
theorem pos_subsingleton : Subsingleton R.Pos :=
  positive_nothing_is_undifferentiated R.pos

/-- **The passage**: from the refuted conception to the surviving one. It exists because the refuted
conception has no subject. -/
def passage : R.Priv → R.Pos := fun x => (R.priv_isEmpty.false x).elim

/-- **F — the passage is unique.** -/
theorem passage_unique (f : R.Priv → R.Pos) : f = R.passage :=
  funext fun x => (R.priv_isEmpty.false x).elim

/-- **F — there is no way back**: the surviving conception has a subject, and the refuted one has
nowhere to put it. -/
theorem no_way_back : IsEmpty (R.Pos → R.Priv) :=
  ⟨fun g => R.pos_nonempty.elim fun y => R.priv_isEmpty.false (g y)⟩

/-- **F — the refutation runs one way**: a passage exists, and none runs back. -/
theorem one_way : Nonempty (R.Priv → R.Pos) ∧ IsEmpty (R.Pos → R.Priv) :=
  ⟨⟨R.passage⟩, R.no_way_back⟩

/-! ## §2 — the two self-relations -/

/-- **F — THE TWO CONCEPTIONS ARE THE TWO OUTCOMES OF SELF-APPLICATION.** On the privative carrier
there is no `x` for `x(x)` to act on; on the positive carrier there is one, and every self-relation is
the identity, `x(x) = x`. -/
theorem self_relation_readings :
    (IsEmpty R.Priv ∧ ∀ f : R.Priv → R.Priv, f = id) ∧
    (Nonempty R.Pos ∧ ∀ f : R.Pos → R.Pos, f = id) :=
  ⟨⟨R.priv_isEmpty, fun _ => funext fun x => (R.priv_isEmpty.false x).elim⟩,
   ⟨R.pos_nonempty, positive_nothing_self_relation_is_identity R.pos⟩⟩

/-! ## §4 — forcing -/

/-- **F — the privative conception is the empty type**, up to equivalence. -/
theorem privative_forced : Nonempty (R.Priv ≃ PEmpty.{u + 1}) := by
  haveI := R.priv_isEmpty
  exact ⟨Equiv.equivPEmpty _⟩

/-- **F — the positive conception is the one-element type**, up to equivalence. -/
theorem positive_forced : Nonempty (R.Pos ≃ PUnit.{u + 1}) :=
  positive_nothing_equiv_punit R.pos

/-- **F — THE SURVIVING CONCEPTION IS THE REFUTED ONE'S SELF-RELATION**, up to equivalence. -/
theorem positive_is_the_self_relation : Nonempty (R.Pos ≃ (R.Priv → R.Priv)) := by
  haveI := R.priv_isEmpty
  obtain ⟨y⟩ := R.pos_nonempty
  haveI := R.pos_subsingleton
  exact ⟨{ toFun := fun _ => id
           invFun := fun _ => y
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun f => funext fun x => (R.priv_isEmpty.false x).elim }⟩

/-- **F — ANY TWO REFUTATIONS AGREE**: their refuted conceptions, their surviving conceptions, and
their passages, each up to equivalence. -/
theorem refutations_agree (R' : Refutation.{u}) :
    Nonempty (R.Priv ≃ R'.Priv) ∧ Nonempty (R.Pos ≃ R'.Pos) ∧
      Nonempty ((R.Priv → R.Pos) ≃ (R'.Priv → R'.Pos)) := by
  obtain ⟨a⟩ := R.privative_forced
  obtain ⟨a'⟩ := R'.privative_forced
  obtain ⟨b⟩ := R.positive_forced
  obtain ⟨b'⟩ := R'.positive_forced
  exact ⟨⟨a.trans a'.symm⟩, ⟨b.trans b'.symm⟩, ⟨Equiv.arrowCongr (a.trans a'.symm) (b.trans b'.symm)⟩⟩

end Refutation

/-- **F — the privative conception holds of the empty type.** -/
theorem pempty_is_privative : Privation PEmpty.{u + 1} :=
  (privation_iff_empty _).mpr fun e => e.elim

/-- **The canonical refutation**: the empty type refuted, and its own self-relation surviving. One
primitive. By `refutations_agree` every refutation is this one up to equivalence. -/
abbrev Refutation.canonical : Refutation.{u} :=
  Refutation.ofPrivative PEmpty.{u + 1} pempty_is_privative

/-- **F — a refutation exists.** -/
theorem a_refutation_exists : Nonempty Refutation.{u} := ⟨Refutation.canonical⟩

/-! ## §5 — what one primitive and self-relation generate -/

/-- **Codes**: built from the privative conception by relating one code to another. -/
inductive Code
  | zero
  | arr (a b : Code)
  deriving DecidableEq

namespace Code

/-- What a code is: `zero` the empty type, `arr a b` the relations from `a` to `b`. -/
def El : Code → Type u
  | zero => PEmpty.{u + 1}
  | arr a b => El a → El b

/-- The size of a code: how many times it uses the primitive or the relating. -/
def size : Code → ℕ
  | zero => 1
  | arr a b => a.size + b.size + 1

/-- The privative conception relating to itself. -/
def self : Code := arr zero zero

/-- Whether a code is inhabited, computed: `zero` is not, and `arr` is implication. -/
def val : Code → Bool
  | zero => false
  | arr a b => !a.val || b.val

/-- **F — EVERY GENERATED TYPE IS ONE OF Q1'S TWO CONCEPTIONS**: empty, or inhabited with all its
inhabitants one. -/
theorem generated_dichotomy :
    ∀ c : Code, IsEmpty (El.{u} c) ∨ (Nonempty (El.{u} c) ∧ Subsingleton (El.{u} c))
  | zero => Or.inl (inferInstanceAs (IsEmpty PEmpty))
  | arr a b => by
    rcases generated_dichotomy a with ha | ⟨⟨x⟩, -⟩
    · exact Or.inr ⟨⟨fun y => (ha.false y).elim⟩, ⟨fun f g => funext fun y => (ha.false y).elim⟩⟩
    · rcases generated_dichotomy b with hb | ⟨⟨z⟩, hbs⟩
      · exact Or.inl ⟨fun f => hb.false (f x)⟩
      · exact Or.inr ⟨⟨fun _ => z⟩, ⟨fun f g => funext fun _ => hbs.elim _ _⟩⟩

/-- **F — inhabitation is implication on the codes.** -/
theorem inhabited_iff_val : ∀ c : Code, Nonempty (El.{u} c) ↔ c.val = true
  | zero => ⟨fun ⟨e⟩ => e.elim, fun h => by simp [val] at h⟩
  | arr a b => by
    have ha := inhabited_iff_val a
    have hb := inhabited_iff_val b
    show Nonempty (El.{u} a → El.{u} b) ↔ (!a.val || b.val) = true
    cases hav : a.val <;> cases hbv : b.val
    · have hae : IsEmpty (El.{u} a) := ⟨fun x => by simpa [hav] using ha.mp ⟨x⟩⟩
      exact ⟨fun _ => rfl, fun _ => ⟨fun x => (hae.false x).elim⟩⟩
    · obtain ⟨z⟩ := hb.mpr hbv
      exact ⟨fun _ => rfl, fun _ => ⟨fun _ => z⟩⟩
    · obtain ⟨x⟩ := ha.mpr hav
      refine ⟨fun ⟨f⟩ => ?_, fun h => by simp at h⟩
      simpa [hbv] using hb.mp ⟨f x⟩
    · obtain ⟨z⟩ := hb.mpr hbv
      exact ⟨fun _ => rfl, fun _ => ⟨fun _ => z⟩⟩

/-- **F — the generated types are exactly the two conceptions**: an uninhabited code is privative, an
inhabited one is positive Nothing. -/
theorem generated_are_the_two_conceptions (c : Code) :
    (¬ Nonempty (El.{u} c) → Privation (El.{u} c)) ∧
      (Nonempty (El.{u} c) → PositiveNothing (El.{u} c)) := by
  refine ⟨fun h => (privation_iff_empty _).mpr fun x => h ⟨x⟩, fun h => ?_⟩
  rcases generated_dichotomy.{u} c with he | ⟨hn, hs⟩
  · exact absurd h (fun ⟨x⟩ => he.false x)
  · exact (positiveNothing_iff _).mpr ⟨hn, hs⟩

/-- **F — THE PRIVATIVE CONCEPTION RELATING TO ITSELF IS THE LEAST INHABITED CODE.** -/
theorem self_is_least_inhabited :
    Nonempty (El.{u} self) ∧ ∀ c : Code, Nonempty (El.{u} c) → self.size ≤ c.size := by
  refine ⟨⟨fun x => x⟩, fun c hc => ?_⟩
  cases c with
  | zero => exact absurd hc (fun ⟨e⟩ => PEmpty.elim e)
  | arr a b =>
    have ha : 1 ≤ a.size := by cases a <;> simp [size]
    have hb : 1 ≤ b.size := by cases b <;> simp [size]
    simp only [self, size]
    omega

/-- **F — it is the least, not the only one**: relating the privative conception to its own
self-relation is inhabited too. -/
theorem another_inhabited_code :
    Nonempty (El.{u} (arr zero self)) ∧ arr zero self ≠ self ∧ self.size < (arr zero self).size :=
  ⟨⟨fun e => PEmpty.elim e⟩, by decide, by decide⟩

end Code

/-! ## §6 — the legs exist exactly at Q1's pair -/

/-- **F — maps out of `E` exist at every carrier exactly when `E` is privative.** -/
theorem out_everywhere_iff_privative (E : Type u) :
    (∀ β : Type u, Nonempty (E → β)) ↔ Privation E := by
  rw [privation_iff_empty]
  constructor
  · intro h x
    obtain ⟨f⟩ := h PEmpty.{u + 1}
    exact (f x).elim
  · intro h β
    exact ⟨fun x => (h x).elim⟩

/-- **F — maps into `E` exist at every carrier exactly when `E` is positively characterized.** -/
theorem into_everywhere_iff_positive (E : Type u) :
    (∀ β : Type u, Nonempty (β → E)) ↔ PositivelyCharacterized E := by
  rw [positivelyCharacterized_iff_nonempty]
  constructor
  · intro h
    obtain ⟨f⟩ := h PUnit.{u + 1}
    exact ⟨f PUnit.unit⟩
  · rintro ⟨e⟩ β
    exact ⟨fun _ => e⟩

/-- **The two legs at a pair of ends**: out of the first end and into the second at every carrier,
and neither of the other two directions. -/
def CarriesTheLegs (S K : Type u) : Prop :=
  (∀ β : Type u, Nonempty (S → β)) ∧ (∀ β : Type u, Nonempty (β → K)) ∧
    ¬ (∀ β : Type u, Nonempty (β → S)) ∧ ¬ (∀ β : Type u, Nonempty (K → β))

/-- **F — A PAIR OF ENDS CARRIES THE TWO LEGS EXACTLY WHEN IT IS Q1'S PAIR**: its first end the
refuted privative conception, its second positively characterized. -/
theorem carries_the_legs_iff (S K : Type u) :
    CarriesTheLegs S K ↔ Privation S ∧ PositivelyCharacterized K := by
  constructor
  · rintro ⟨hout, hin, -, -⟩
    exact ⟨(out_everywhere_iff_privative S).mp hout, (into_everywhere_iff_positive K).mp hin⟩
  · rintro ⟨hS, hK⟩
    have hS' : S → False := (privation_iff_empty S).mp hS
    obtain ⟨k⟩ := (positivelyCharacterized_iff_nonempty K).mp hK
    refine ⟨(out_everywhere_iff_privative S).mpr hS, (into_everywhere_iff_positive K).mpr hK, ?_, ?_⟩
    · intro h
      obtain ⟨f⟩ := h PUnit.{u + 1}
      exact hS' (f PUnit.unit)
    · intro h
      obtain ⟨f⟩ := h PEmpty.{u + 1}
      exact (f k).elim

/-- **F — every refutation carries the two legs.** -/
theorem refutation_carries_the_legs (R : Refutation.{u}) : CarriesTheLegs R.Priv R.Pos :=
  (carries_the_legs_iff _ _).mpr ⟨R.priv, R.pos.positive⟩

/-- **F — without the privative end, no legs.** -/
theorem no_legs_without_privation {S K : Type u} (h : ¬ Privation S) : ¬ CarriesTheLegs S K :=
  fun hc => h ((carries_the_legs_iff S K).mp hc).1

/-- **F — without a positive end, no legs.** -/
theorem no_legs_without_positivity {S K : Type u} (h : ¬ PositivelyCharacterized K) :
    ¬ CarriesTheLegs S K :=
  fun hc => h ((carries_the_legs_iff S K).mp hc).2

/-! ## §7 — capstone -/

/-- **F (capstone) — THE REFUTATION IS THE ARROW.**

(i) Every refutation runs one way, from the refuted conception to the surviving one, by a unique
passage.
(ii) Its two conceptions are the two outcomes of self-application: nothing to act on, and `x(x) = x`.
(iii) The refuted conception is the empty type, the surviving one is its self-relation, and that is
the terminal object, up to equivalence; so any two refutations agree, and one exists, generated from
the empty type alone.
(iv) Built from the empty type by relating alone, every type is one of the two conceptions, decided by
implication, and the empty type relating to itself is the least inhabited one.
(v) A pair of ends carries the two legs exactly when it is Q1's pair, and every refutation does. -/
theorem the_refutation_is_the_arrow :
    (∀ R : Refutation.{u}, (∀ f : R.Priv → R.Pos, f = R.passage) ∧ IsEmpty (R.Pos → R.Priv)) ∧
    (∀ R : Refutation.{u}, (IsEmpty R.Priv ∧ ∀ f : R.Priv → R.Priv, f = id) ∧
      (Nonempty R.Pos ∧ ∀ f : R.Pos → R.Pos, f = id)) ∧
    (∀ R : Refutation.{u}, Nonempty (R.Priv ≃ PEmpty.{u + 1}) ∧
      Nonempty (R.Pos ≃ (R.Priv → R.Priv)) ∧ Nonempty (R.Pos ≃ PUnit.{u + 1})) ∧
    (∀ R R' : Refutation.{u}, Nonempty ((R.Priv → R.Pos) ≃ (R'.Priv → R'.Pos))) ∧
    Nonempty Refutation.{u} ∧
    (∀ c : Code, IsEmpty (Code.El.{u} c) ∨
      (Nonempty (Code.El.{u} c) ∧ Subsingleton (Code.El.{u} c))) ∧
    (∀ c : Code, Nonempty (Code.El.{u} c) ↔ c.val = true) ∧
    (Nonempty (Code.El.{u} Code.self) ∧
      ∀ c : Code, Nonempty (Code.El.{u} c) → Code.self.size ≤ c.size) ∧
    (∀ S K : Type u, CarriesTheLegs S K ↔ Privation S ∧ PositivelyCharacterized K) ∧
    (∀ R : Refutation.{u}, CarriesTheLegs R.Priv R.Pos) :=
  ⟨fun R => ⟨R.passage_unique, R.no_way_back⟩, fun R => R.self_relation_readings,
   fun R => ⟨R.privative_forced, R.positive_is_the_self_relation, R.positive_forced⟩,
   fun R R' => (R.refutations_agree R').2.2, a_refutation_exists, Code.generated_dichotomy,
   Code.inhabited_iff_val, Code.self_is_least_inhabited, carries_the_legs_iff,
   refutation_carries_the_legs⟩

/-! ## Axiom footprint -/

#print axioms Refutation.priv_isEmpty
#print axioms Refutation.no_way_back
#print axioms Refutation.refutations_agree
#print axioms carries_the_legs_iff
#print axioms endo_of_privative_is_positive
#print axioms endo_of_privative_is_terminal
#print axioms Code.generated_dichotomy
#print axioms Code.inhabited_iff_val
#print axioms Code.self_is_least_inhabited
#print axioms the_refutation_is_the_arrow

end RET.Philosophy.TheRefutationIsTheArrow
