/-
Copyright (c) 2026 RET program. GPL-3.0.

# ReturnFaceIsTheSymmetrization — the return face of an involution is the σ-invariant idempotent
  retraction onto its weld; on the scale axis that retraction IS the symmetrization `½(id+σ)`; and
  the closure cycle's register half-turn admits NO such face, because its weld is empty

## The derivation

A **weld is a fixed locus** — the place where a bridged pair collapses into one role. A **return
face** is what carries a coupling's two roles onto that one role. `MirrorFaceReconciliation`
constructs it for the functional-equation reflection as the symmetrization `reconcile σ = ½(id+σ)`
and shows it is `gccCollapse`. But `½` presupposes an additive ambient, and the closure cycle's
corners have none, so the construction cannot be transported there by its formula. This module
transports it by its **content** instead.

**What the symmetrization certifies, stripped of its arithmetic.** Three properties, none of which
mentions addition:

  * it is **σ-invariant** — `C ∘ σ = C`: the two roles are carried to the same place, which is what
    "identify prior and posterior" says;
  * it is **idempotent** — `C ∘ C = C`: an identification, not a permutation. *A swap only permutes;
    it does not weld* (`GCCSpectralCollapse`);
  * its **fixed locus is exactly σ's** — `C x = x ↔ σ x = x`: it retracts onto the weld and moves
    nothing that is already welded.

That is `IsReturnFace`, and it is stateable over any type. The `½` is the ℚ-module *realization* of
a retraction onto the weld, not the thing itself — the same reframe the program runs on every
imported apparatus.

**The obstruction, and it is one line.** An idempotent on an inhabited type always has a fixed
point: its own image is fixed (`returnFace_maps_into_weld`). So an involution whose weld is **empty**
admits no return face at all (`no_returnFace_of_fixedPointFree`). Whether a coupling can host its own
return is therefore decided by a single question — *does its involution fix anything?*

**The two instances answer that question oppositely, and both answers are shipped content.**

  * **The FE reflection**: `zUnifier`'s weld is inhabited — the self-dual line `Re = ½`
    (`zUnifier_fixed_locus`). So the return face exists, and it **is** the symmetrization:
    `gccCollapse = sym zUnifier` is a return face of `zUnifier`
    (`gccCollapse_is_the_returnFace`, `returnFace_of_FE_is_the_symmetrization`). The identification
    `MirrorFaceReconciliation` makes is thereby *derived* rather than exhibited.
  * **The closure cycle**: `dualOp`'s weld is **empty** — no corner is self-dual
    (`JitterbugHalfSystolePassage.ops_fixed_point_free`). So the cycle admits **no** return face
    (`corner_cycle_has_no_returnFace`), and neither do its other two half-turns
    (`no_half_turn_of_the_cycle_has_a_returnFace`). The weld must lie outside the cycle — and it
    does, uniquely, as the self-dual body (`unique_selfDual`).

So the shipped observation `no_corner_selfDual` / `weld_outside_the_cycle` is upgraded here from a
decided fact about four triples of numbers to a **consequence of what a return face is**
(`selfDual_iff_dualOp_fixed`, `weld_outside_the_cycle_derived`). The cycle's weld is outside the
cycle for the same reason no register mediates its own binary
(`MutualForcingNoSelfMediation.no_radial_self_weld`): the exchange's fixed point is not hosted where
the exchange acts.

## Honest scope

F (0-sorry, this module): the definition of a return face over an arbitrary type; that it lands in
its own weld and fixes it pointwise; the fixed-point-free obstruction; the symmetrization's
invariance and weld-characterisation on `ℂ` (neither needs linearity); that `gccCollapse` is the
FE reflection's return face and equals its symmetrization; that the cycle's three half-turns admit
none; and the derivation of `no_corner_selfDual` from fixed-point-freeness via injectivity of the
corner counts.

NOT claimed: that a return face, where it exists, is **unique**. The retraction direction is free in
general; uniqueness needs structure this module does not assume (and `zUnifier` is not linear, so the
usual eigenspace argument does not apply to it). What is proved is that any two return faces of the
same involution agree on the weld and land in it (`returnFace_agree_on_weld`).

Axioms: `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Convergence.MirrorFaceReconciliation
import RET.Convergence.JitterbugHalfSystolePassage
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ReturnFaceIsTheSymmetrization

open RET.Convergence.GCCSpectralCollapse
  (gccCollapse gccCollapse_idempotent gccCollapse_fixed_iff_onLine gccCollapse_eq_half_id_add_swap)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)

/-! ## §1 — the return face, over an arbitrary type: no additive structure assumed -/

variable {X : Type*}

/-- An **involution**: the exchange of a pair, the coupling's own ℤ/2. -/
def IsInvolution (σ : X → X) : Prop := ∀ x, σ (σ x) = x

/-- The **weld** of an involution: its fixed locus — where the exchanged pair collapses to one
role. -/
def Weld (σ : X → X) : Set X := {x | σ x = x}

theorem mem_weld_iff (σ : X → X) (x : X) : x ∈ Weld σ ↔ σ x = x := Iff.rfl

/-- **The return face of an involution `σ`**: a map carrying the two exchanged roles onto one, which
is an identification rather than a permutation, and which retracts onto the weld.

These are exactly the three properties of `½(id + σ)` that do not mention addition. -/
structure IsReturnFace (σ : X → X) (C : X → X) : Prop where
  /-- the two roles are carried to the same place -/
  invariant : ∀ x, C (σ x) = C x
  /-- an identification, not a permutation: `C² = C` -/
  idempotent : ∀ x, C (C x) = C x
  /-- its fixed locus is exactly the weld -/
  weld : ∀ x, C x = x ↔ σ x = x

/-- **F — a return face lands in its own weld.** Idempotence says `C x` is fixed by `C`; the weld
clause converts that into being fixed by `σ`. This is the whole engine of the module. -/
theorem returnFace_maps_into_weld {σ C : X → X} (h : IsReturnFace σ C) (x : X) :
    C x ∈ Weld σ :=
  (h.weld (C x)).mp (h.idempotent x)

/-- **F — and it moves nothing that is already welded.** -/
theorem returnFace_fixes_the_weld {σ C : X → X} (h : IsReturnFace σ C) {x : X}
    (hx : x ∈ Weld σ) : C x = x :=
  (h.weld x).mpr hx

/-- **F — any two return faces of one involution agree on the weld, and both land in it.** The
retraction direction is free; the weld is not. -/
theorem returnFace_agree_on_weld {σ C D : X → X}
    (hC : IsReturnFace σ C) (hD : IsReturnFace σ D) :
    (∀ x ∈ Weld σ, C x = D x) ∧ (∀ x, C x ∈ Weld σ ∧ D x ∈ Weld σ) :=
  ⟨fun x hx => (returnFace_fixes_the_weld hC hx).trans (returnFace_fixes_the_weld hD hx).symm,
   fun x => ⟨returnFace_maps_into_weld hC x, returnFace_maps_into_weld hD x⟩⟩

/-! ## §2 — THE OBSTRUCTION: an empty weld admits no return face -/

/-- **F — an involution with no fixed point admits NO return face**, on any inhabited type.

A return face is idempotent, so its image is fixed by it, hence (by the weld clause) fixed by `σ`.
If `σ` fixes nothing and the type is inhabited, that image cannot exist. So a coupling whose
exchange fixes nothing provably cannot host its own return: the weld lies outside. -/
theorem no_returnFace_of_fixedPointFree [Nonempty X] {σ : X → X}
    (hfree : ∀ x, σ x ≠ x) (C : X → X) : ¬ IsReturnFace σ C := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  exact hfree (C x) (returnFace_maps_into_weld h x)

/-- **F — equivalently: if a return face exists, the weld is inhabited.** The existence of the
return and the existence of the weld are the same fact. -/
theorem weld_nonempty_of_returnFace [Nonempty X] {σ C : X → X} (h : IsReturnFace σ C) :
    ∃ x, x ∈ Weld σ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨C x, returnFace_maps_into_weld h x⟩

/-! ## §3 — on the scale axis the return face IS the symmetrization -/

/-- The **symmetrization** of an involution on `ℂ`: `½(id + σ)`, the shipped `reconcile`. -/
noncomputable def sym (σ : ℂ → ℂ) (s : ℂ) : ℂ := (1 / 2 : ℂ) * (s + σ s)

/-- **F — the symmetrization is σ-invariant**, for every involution. No linearity used. -/
theorem sym_invariant {σ : ℂ → ℂ} (hσ : IsInvolution σ) (s : ℂ) : sym σ (σ s) = sym σ s := by
  unfold sym
  rw [hσ s]
  ring

/-- **F — and its fixed locus is exactly the involution's**, for every `σ` whatever. This is the
weld clause, and it needs neither linearity nor involutivity: `½(x + σx) = x ⟺ σx = x`. -/
theorem sym_weld_iff (σ : ℂ → ℂ) (s : ℂ) : sym σ s = s ↔ σ s = s := by
  unfold sym
  constructor
  · intro h; linear_combination 2 * h
  · intro h; rw [h]; ring

/-- **F — the FE reflection is an involution.** -/
theorem zUnifier_involution : IsInvolution zUnifier :=
  RET.Convergence.GCCSpectralCollapse.zUnifier_involution

/-- **F — its symmetrization is the shipped collapse.** -/
theorem sym_zUnifier_eq_gccCollapse (s : ℂ) : sym zUnifier s = gccCollapse s :=
  (gccCollapse_eq_half_id_add_swap s).symm

/-- **F — the collapse is σ-invariant.** The FE reflection preserves the spectral coordinate, and
the collapse is a function of that coordinate alone. -/
theorem gccCollapse_invariant (s : ℂ) : gccCollapse (zUnifier s) = gccCollapse s := by
  apply Complex.ext
  · rfl
  · show (zUnifier s).im = s.im
    unfold zUnifier
    simp

/-- **F — THE POSITIVE CASE: `gccCollapse` IS the FE reflection's return face.** All three clauses
hold, each from shipped content: invariance above, idempotence from `GCCSpectralCollapse`, and the
weld clause because both fixed loci are the self-dual line. -/
theorem gccCollapse_is_the_returnFace : IsReturnFace zUnifier gccCollapse where
  invariant := gccCollapse_invariant
  idempotent := gccCollapse_idempotent
  weld := fun s => (gccCollapse_fixed_iff_onLine s).trans (zUnifier_fixed_locus s).symm

/-- **F — so the return face of the FE reflection is its own symmetrization.** This is the statement
`MirrorFaceReconciliation` exhibits; here it is derived from what a return face is, rather than read
off the formula. -/
theorem returnFace_of_FE_is_the_symmetrization : IsReturnFace zUnifier (sym zUnifier) := by
  have h : sym zUnifier = gccCollapse := funext sym_zUnifier_eq_gccCollapse
  rw [h]
  exact gccCollapse_is_the_returnFace

/-- **F — and it exists because its weld is inhabited.** The self-dual line is nonempty; `§2` says
that is exactly what a return face needs. -/
theorem FE_weld_is_inhabited : ∃ s : ℂ, s ∈ Weld zUnifier :=
  weld_nonempty_of_returnFace gccCollapse_is_the_returnFace

/-! ## §4 — the closure cycle: its half-turns fix nothing, so they host no return face -/

open RET.Convergence.JitterbugHalfSystolePassage

instance : Nonempty Corner := ⟨Corner.equilibriumPrimal⟩

/-- **F — the cycle's three half-turns are involutions.** -/
theorem cycle_half_turns_are_involutions :
    IsInvolution flexOp ∧ IsInvolution dualOp ∧ IsInvolution twistOp :=
  ⟨fun c => (ops_involutive c).1, fun c => (ops_involutive c).2, twist_involutive⟩

/-- **F — and each fixes nothing.** -/
theorem cycle_half_turns_are_fixedPointFree :
    (∀ c : Corner, flexOp c ≠ c) ∧ (∀ c : Corner, dualOp c ≠ c) ∧ (∀ c : Corner, twistOp c ≠ c) :=
  ⟨fun c => (ops_fixed_point_free c).1, fun c => (ops_fixed_point_free c).2.1,
   fun c => (ops_fixed_point_free c).2.2⟩

/-- **F — so every one of their welds is empty.** -/
theorem cycle_welds_are_empty :
    Weld flexOp = (∅ : Set Corner) ∧ Weld dualOp = (∅ : Set Corner) ∧
      Weld twistOp = (∅ : Set Corner) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext c
    simp only [Weld, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    first
      | exact (ops_fixed_point_free c).1
      | exact (ops_fixed_point_free c).2.1
      | exact (ops_fixed_point_free c).2.2

/-- **F — THE NEGATIVE CASE: the closure cycle's register half-turn admits NO return face.** The
cycle cannot host its own return, and the reason is not a missing construction — it is that `dualOp`
fixes no corner. -/
theorem corner_cycle_has_no_returnFace (C : Corner → Corner) : ¬ IsReturnFace dualOp C :=
  no_returnFace_of_fixedPointFree (fun c => (ops_fixed_point_free c).2.1) C

/-- **F — and neither does the radial half-turn nor the diagonal.** No move of the cycle hosts its
own return. -/
theorem no_half_turn_of_the_cycle_has_a_returnFace (C : Corner → Corner) :
    ¬ IsReturnFace flexOp C ∧ ¬ IsReturnFace dualOp C ∧ ¬ IsReturnFace twistOp C :=
  ⟨no_returnFace_of_fixedPointFree (fun c => (ops_fixed_point_free c).1) C,
   no_returnFace_of_fixedPointFree (fun c => (ops_fixed_point_free c).2.1) C,
   no_returnFace_of_fixedPointFree (fun c => (ops_fixed_point_free c).2.2) C⟩

/-! ## §5 — this DERIVES the shipped observation `no_corner_selfDual` -/

/-- **F — the corners are distinguished by their counts.** -/
theorem count_injective : Function.Injective Corner.count := by decide

/-- **F — so self-duality of a corner's counts IS fixedness under the register half-turn.** The
combinatorial statement and the group-theoretic one are one statement, via `count_dualOp`. -/
theorem selfDual_iff_dualOp_fixed (c : Corner) : SelfDual c.count ↔ dualOp c = c := by
  unfold SelfDual
  rw [← count_dualOp c]
  exact ⟨fun h => count_injective h, fun h => congrArg Corner.count h⟩

/-- **F — hence no corner is self-dual, derived.** Not decided over four triples of numbers: it
follows from `dualOp` fixing nothing, which is what `§4` says makes the return face unavailable. -/
theorem no_corner_selfDual_derived (c : Corner) : ¬ SelfDual c.count := by
  rw [selfDual_iff_dualOp_fixed]
  exact (ops_fixed_point_free c).2.1

/-- **F — the weld lies outside the cycle, with the reason attached.** No corner is welded because
the cycle's own exchange fixes nothing; the weld nevertheless exists, uniquely, one level out — the
self-dual body. -/
theorem weld_outside_the_cycle_derived :
    (∀ C : Corner → Corner, ¬ IsReturnFace dualOp C) ∧
    (Weld dualOp = (∅ : Set Corner)) ∧
    (∀ c : Corner, ¬ SelfDual c.count) ∧
    SelfDual Platonic.tetra.count ∧
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) :=
  ⟨corner_cycle_has_no_returnFace, cycle_welds_are_empty.2.1, no_corner_selfDual_derived,
   tetra_selfDual, unique_selfDual⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the return face is the retraction onto the weld; on the scale axis it is the
symmetrization; the closure cycle has none.**

(i) A return face of an involution is a σ-invariant idempotent whose fixed locus is the weld — three
properties, none mentioning addition, so the notion transports to any type.
(ii) It lands in its own weld and fixes the weld pointwise; any two agree there.
(iii) **An involution that fixes nothing admits no return face**, on any inhabited type — the
existence of the return and the inhabitedness of the weld are one fact.
(iv) The FE reflection's weld is inhabited (the self-dual line), so its return face exists and **is**
its symmetrization `½(id + σ) = gccCollapse`.
(v) The closure cycle's three half-turns fix nothing, so their welds are empty and **none of them
hosts a return face** — which derives `no_corner_selfDual` rather than deciding it, and places the
cycle's weld outside the cycle, where it exists uniquely as the self-dual body. -/
theorem return_face_is_the_symmetrization :
    (∀ {Y : Type} [Nonempty Y] (σ : Y → Y), (∀ y, σ y ≠ y) →
      ∀ C : Y → Y, ¬ IsReturnFace σ C) ∧
    (∀ σ : ℂ → ℂ, ∀ s : ℂ, sym σ s = s ↔ σ s = s) ∧
    IsReturnFace zUnifier (sym zUnifier) ∧
    (∀ s : ℂ, sym zUnifier s = gccCollapse s) ∧
    (∀ C : Corner → Corner, ¬ IsReturnFace dualOp C) ∧
    (Weld dualOp = (∅ : Set Corner)) ∧
    (∀ c : Corner, ¬ SelfDual c.count) ∧
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) :=
  ⟨fun {Y} [Nonempty Y] σ hfree C => no_returnFace_of_fixedPointFree hfree C,
   sym_weld_iff,
   returnFace_of_FE_is_the_symmetrization,
   sym_zUnifier_eq_gccCollapse,
   corner_cycle_has_no_returnFace,
   cycle_welds_are_empty.2.1,
   no_corner_selfDual_derived,
   unique_selfDual⟩

/-! ## Axiom footprint -/

#print axioms returnFace_maps_into_weld
#print axioms returnFace_fixes_the_weld
#print axioms returnFace_agree_on_weld
#print axioms no_returnFace_of_fixedPointFree
#print axioms weld_nonempty_of_returnFace
#print axioms sym_invariant
#print axioms sym_weld_iff
#print axioms sym_zUnifier_eq_gccCollapse
#print axioms gccCollapse_invariant
#print axioms gccCollapse_is_the_returnFace
#print axioms returnFace_of_FE_is_the_symmetrization
#print axioms FE_weld_is_inhabited
#print axioms cycle_half_turns_are_involutions
#print axioms cycle_welds_are_empty
#print axioms corner_cycle_has_no_returnFace
#print axioms no_half_turn_of_the_cycle_has_a_returnFace
#print axioms count_injective
#print axioms selfDual_iff_dualOp_fixed
#print axioms no_corner_selfDual_derived
#print axioms weld_outside_the_cycle_derived
#print axioms return_face_is_the_symmetrization

end RET.Convergence.ReturnFaceIsTheSymmetrization
