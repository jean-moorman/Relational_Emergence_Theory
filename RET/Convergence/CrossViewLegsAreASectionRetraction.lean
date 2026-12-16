/-
Copyright (c) 2026 RET program. GPL-3.0.

# CrossViewLegsAreASectionRetraction — the cross-view coupling's two legs, typed between two
  registers: one leg is a retraction and the other a section, and their source-side composite IS the
  welding object

`GPNStrongReturnFlow` ships the closure law `fwd L (ret L x) = x` for every coupling in the tower,
but models `fwd`/`ret` as *unary* radial actions on one carrier — its own scope note defers "the
couplings' full (binary cross-view) structure" to their dedicated modules. So the law's asymmetry is
visible there while the two *vertices* it runs between are not, and "the return leg of `X_DB` is the
`B → D` leg" has been a reading rather than a statement.

This module supplies the binary typing and shows the asymmetry is not a convention.

**The two legs are a section and a retraction, and that is forced by the one-sided law.** Typed
between two registers, `fwd : Src →ₗ Tgt` and `ret : Tgt →ₗ Src` with `fwd ∘ ret = id` give
`ret_injective` and `fwd_surjective` immediately. The *other* order is not the identity —
`roundTrip_eq_id_iff_fwd_injective` — so the two composites are genuinely different objects, and
they live at different vertices: `fwd ∘ ret` at the target, `ret ∘ fwd` at the source.

**And the source-side composite is a welding object.** `roundTrip_idempotent` makes `ret ∘ fwd` a
projection; `reflect` recovers the involution it determines (`reflect_involutive`); and
`weld_reflect_eq_roundTrip` identifies the round trip with that involution's symmetrization. By
`ReturnIsTheUniqueWeld.weld_unique` it is then the *unique* welding object of that involution
(`roundTrip_is_the_unique_weld`). The converse holds too (`legsOfIdempotent`,
`roundTrip_legsOfIdempotent`): every projection arises as such a pair. So "section/retraction pair"
and "welding object" are two presentations of one thing, in both directions — the return leg is not
a backward message that happens to sit beside a weld, it is what the weld is made of.

**A naming warning, because two conventions cross here.** This structure's fields are named for
`GPNStrongReturnFlow`'s `fwd`/`ret`, where `fwd` is whatever undoes the other — so **`Legs.fwd` is the
retraction and `Legs.ret` is the section**. That is *not* aligned with the CA-0 edge orientation:
`TrinaryRegistersAndTheCrossViewLegs` constructs the pair on the shipped scope theorems and the
retraction comes out as the residue, running `B → D`, i.e. along the coupling's **mirror** face. So a
coupling's `Legs` is typed at `mirrorEndpoints e`, with the section running along `endpoints e` — the
coupling's forward face identifies nothing and its return face is where the identification happens,
which is what `outward_nonidempotent`, `idempotent_is_downward` and `gccCollapse`'s non-injectivity
say elsewhere.

**At the edge, the typing is then not a choice.** `mirrorEndpoints = Prod.swap ∘ endpoints`, so once
the retraction is placed the section's source and target are *definitionally* the forward edge's
(`section_type_is_the_forward_edge`). What is not definitional, and what the counts decide, is which
vertices each face reaches:

  * on the **forward** face the discrete pole's only non-self inputs are the two ambient edges
    (`discrete_in_edges_forward`, the shipped `source_receives_nothing_from_within`);
  * on the **mirror** face it has exactly two as well, and they are `B` and `S`
    (`discrete_receives_from_bridge_and_spectral_on_the_mirror_face`).

Same count, disjoint sources. So the bridge does reach the discrete pole — on the face the forward
edge-list cannot show — and reading "receives nothing from within" as an architectural fact rather
than a face-relative one is what hides it.

**The order reverses, it does not merely reflect.** On the mirror face the spectral pole receives
nothing from within at all (`spectral_receives_nothing_from_within_on_the_mirror_face` — and strictly
more than the forward statement about `D`, since not even the ambient reaches it), while the discrete
pole's only mirror-face outputs are into the ambient. So the trinary's linear order runs `S → B → D`
on the mirror face against `D → B → S` on the forward one, with source and sink exchanged.

## Scope

0-sorry, no `native_decide`. §1–§2 are general algebra over any field in which `2` is invertible; no
domain term occurs in them, and no vertex or edge either. §3 is the edge-level attachment, decided
over the shipped multigraph. What is derived: the section/retraction consequences, the round trip's
idempotence, its identification with the unique welding object and the converse construction, and
the face-relative in-edge counts. What is cited: `endpoints` / `mirrorEndpoints`
(`CA0Geom.MultiGraph`, `CA0MirrorGraph`), `weld` and `weld_unique` (`ReturnIsTheUniqueWeld`), and the
uniform closure law (`GPNStrongReturnFlow`, at `TowerLevel.crossView`), which this module types
binary rather than re-proves.
-/

import RET.Convergence.ReturnIsTheUniqueWeld
import RET.Convergence.CA0MirrorGraph
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.CrossViewLegsAreASectionRetraction

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (EdgeLabel Vertex endpoints)
open RET.Convergence.CA0MirrorGraph (mirrorEndpoints)
open RET.Convergence.ReturnIsTheUniqueWeld (weld weld_apply weld_unique)

/-! ## §1 — a coupling's two legs, typed between two registers -/

variable {𝕜 Src Tgt : Type*} [Field 𝕜]
  [AddCommGroup Src] [Module 𝕜 Src] [AddCommGroup Tgt] [Module 𝕜 Tgt]

/-- A coupling's **two legs**, typed between the two registers it runs between: a forward leg out,
a return leg back, and the shipped closure law relating them. This is `GPNStrongReturnFlow`'s
`fwd L (ret L x) = x` with the two carriers kept apart instead of identified. -/
structure Legs (𝕜 Src Tgt : Type*) [Field 𝕜]
    [AddCommGroup Src] [Module 𝕜 Src] [AddCommGroup Tgt] [Module 𝕜 Tgt] where
  fwd : Src →ₗ[𝕜] Tgt
  ret : Tgt →ₗ[𝕜] Src
  closes : ∀ y, fwd (ret y) = y

/-- **The return leg is a section — it is injective.** Nothing is identified on the way back. -/
theorem ret_injective (L : Legs 𝕜 Src Tgt) : Function.Injective L.ret := by
  intro a b h
  rw [← L.closes a, ← L.closes b, h]

/-- **The forward leg is a retraction — it is surjective.** Everything at the target is reached. -/
theorem fwd_surjective (L : Legs 𝕜 Src Tgt) : Function.Surjective L.fwd :=
  fun y => ⟨L.ret y, L.closes y⟩

/-- The **round trip at the source**: out and back. -/
noncomputable def roundTrip (L : Legs 𝕜 Src Tgt) : Src →ₗ[𝕜] Src := L.ret ∘ₗ L.fwd

theorem roundTrip_apply (L : Legs 𝕜 Src Tgt) (x : Src) : roundTrip L x = L.ret (L.fwd x) := rfl

/-- **The round trip at the target is the identity** — the composite in the *other* order. The two
orders are different maps at different vertices, which is the whole asymmetry. -/
theorem target_roundTrip_is_id (L : Legs 𝕜 Src Tgt) (y : Tgt) : L.fwd (L.ret y) = y := L.closes y

/-- **The round trip at the source is idempotent** — a projection, delivered by the one-sided law
and not assumed. -/
theorem roundTrip_idempotent (L : Legs 𝕜 Src Tgt) (x : Src) :
    roundTrip L (roundTrip L x) = roundTrip L x := by
  rw [roundTrip_apply, roundTrip_apply, L.closes]

/-- **The two orders agree exactly when nothing is identified.** So the return's failure to be a
two-sided inverse is precisely the coupling's non-injectivity — the asymmetry is the content, not an
artifact of how the law was stated. -/
theorem roundTrip_eq_id_iff_fwd_injective (L : Legs 𝕜 Src Tgt) :
    (∀ x, roundTrip L x = x) ↔ Function.Injective L.fwd := by
  constructor
  · intro h a b hab
    rw [← h a, ← h b, roundTrip_apply, roundTrip_apply, hab]
  · intro h x
    exact h (by rw [roundTrip_apply, L.closes])

/-! ## §2 — the round trip IS the welding object -/

/-- The **involution the round trip determines**: the reflection with the same fixed content. -/
noncomputable def reflect (L : Legs 𝕜 Src Tgt) : Src →ₗ[𝕜] Src :=
  (2 : 𝕜) • roundTrip L - LinearMap.id

theorem reflect_apply (L : Legs 𝕜 Src Tgt) (x : Src) :
    reflect L x = (2 : 𝕜) • roundTrip L x - x := rfl

/-- **It is an involution.** -/
theorem reflect_involutive (L : Legs 𝕜 Src Tgt) (x : Src) : reflect L (reflect L x) = x := by
  simp only [reflect_apply, map_sub, map_smul, roundTrip_idempotent]
  module

/-- **Its self-dual locus is the round trip's fixed locus** — what the reflection cannot tell apart
is exactly what the return brings back unchanged. -/
theorem reflect_fixed_iff (h2 : (2 : 𝕜) ≠ 0) (L : Legs 𝕜 Src Tgt) (x : Src) :
    reflect L x = x ↔ roundTrip L x = x := by
  rw [reflect_apply, sub_eq_iff_eq_add, ← two_smul 𝕜 x]
  exact ⟨fun h => smul_right_injective _ h2 h, fun h => by rw [h]⟩

/-- **The round trip is the welding object of the involution it determines.** -/
theorem weld_reflect_eq_roundTrip (h2 : (2 : 𝕜) ≠ 0) (L : Legs 𝕜 Src Tgt) :
    weld (reflect L) = roundTrip L := by
  ext x
  rw [weld_apply, reflect_apply]
  have hx : x + ((2 : 𝕜) • roundTrip L x - x) = (2 : 𝕜) • roundTrip L x := by abel
  rw [hx, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- **And therefore the unique one.** A section/retraction pair does not merely sit beside a weld —
its source-side composite is the one map that welds the involution it determines. -/
theorem roundTrip_is_the_unique_weld (h2 : (2 : 𝕜) ≠ 0) (L : Legs 𝕜 Src Tgt)
    (P : Src →ₗ[𝕜] Src) (hPσ : ∀ x, P (reflect L x) = P x)
    (hPfix : ∀ x, reflect L x = x → P x = x) :
    P = roundTrip L := by
  rw [weld_unique h2 (reflect_involutive L) P hPσ hPfix, weld_reflect_eq_roundTrip h2]

/-- The converse construction: **every projection is a section/retraction pair**, with the target
register its own image. -/
noncomputable def legsOfIdempotent (P : Src →ₗ[𝕜] Src) (hP : ∀ x, P (P x) = P x) :
    Legs 𝕜 Src (LinearMap.range P) where
  fwd := LinearMap.codRestrict (LinearMap.range P) P (fun x => LinearMap.mem_range_self P x)
  ret := (LinearMap.range P).subtype
  closes := by
    rintro ⟨y, x, rfl⟩
    apply Subtype.ext
    simpa using hP x

/-- **And its round trip is the projection it came from.** With
`weld_reflect_eq_roundTrip` this makes "welding object" and "section/retraction pair" two
presentations of one object, in both directions. -/
theorem roundTrip_legsOfIdempotent (P : Src →ₗ[𝕜] Src) (hP : ∀ x, P (P x) = P x) (x : Src) :
    roundTrip (legsOfIdempotent P hP) x = P x := rfl

/-! ## §3 — the attachment at the edge: the return leg runs along the mirror edge -/

variable (R : Vertex → Type*) [∀ v, AddCommGroup (R v)] [∀ v, Module 𝕜 (R v)]

/-- A coupling **carried by an edge**. `Legs.fwd` is the retraction, and the retraction is the
identifying leg, so it is carried by the coupling's mirror face — the construction in
`TrinaryRegistersAndTheCrossViewLegs` puts the residue there. Hence the typing at
`mirrorEndpoints e`. -/
abbrev EdgeLegs (e : EdgeLabel) := Legs 𝕜 (R (mirrorEndpoints e).1) (R (mirrorEndpoints e).2)

/-- **The section's typing is then the forward edge's, definitionally.** Because
`mirrorEndpoints = Prod.swap ∘ endpoints`, once the retraction is placed on the mirror face the
section's source and target are the forward edge's, with nothing left to assign. -/
theorem section_type_is_the_forward_edge (e : EdgeLabel) :
    (R (mirrorEndpoints e).2 →ₗ[𝕜] R (mirrorEndpoints e).1)
      = (R (endpoints e).1 →ₗ[𝕜] R (endpoints e).2) := rfl

/-- **The cross-view coupling's return leg runs from the bridge to the discrete pole**, and it is
not the forward leg: `X_DB` is not a self-loop, so the two legs have genuinely different endpoints
(`CA0MirrorGraph.self_mirror_iff_loop` puts it among the nine reversed edges). -/
theorem crossView_legs_are_genuinely_reversed :
    endpoints .X_DB = (Vertex.D, Vertex.B) ∧
    mirrorEndpoints .X_DB = (Vertex.B, Vertex.D) ∧
    mirrorEndpoints .X_DB ≠ endpoints .X_DB ∧
    endpoints .X_BS = (Vertex.B, Vertex.S) ∧
    mirrorEndpoints .X_BS = (Vertex.S, Vertex.B) := by
  refine ⟨rfl, rfl, by decide, rfl, rfl⟩

/-- **On the forward face the discrete pole's only non-self inputs are the two ambient edges.** -/
theorem discrete_in_edges_forward :
    (Finset.univ.filter fun e : EdgeLabel =>
      (endpoints e).2 = Vertex.D ∧ (endpoints e).1 ≠ Vertex.D).card = 2 ∧
    (∀ e : EdgeLabel, (endpoints e).2 = Vertex.D → (endpoints e).1 ≠ Vertex.D →
      (endpoints e).1 = Vertex.A) := by
  constructor <;> decide

/-- **On the mirror face it has two as well — and they are the bridge and the spectral pole.**
Same count, disjoint sources. This is the face on which the bridge reaches the discrete pole, and it
is why "the discrete pole receives nothing from within" is a statement about one face and not about
the architecture. -/
theorem discrete_receives_from_bridge_and_spectral_on_the_mirror_face :
    (Finset.univ.filter fun e : EdgeLabel =>
      (mirrorEndpoints e).2 = Vertex.D ∧ (mirrorEndpoints e).1 ≠ Vertex.D).card = 2 ∧
    (mirrorEndpoints .X_DB).1 = Vertex.B ∧ (mirrorEndpoints .X_DB).2 = Vertex.D ∧
    (mirrorEndpoints .phi).1 = Vertex.S ∧ (mirrorEndpoints .phi).2 = Vertex.D ∧
    (∀ e : EdgeLabel, (mirrorEndpoints e).2 = Vertex.D → (mirrorEndpoints e).1 ≠ Vertex.D →
      (mirrorEndpoints e).1 = Vertex.B ∨ (mirrorEndpoints e).1 = Vertex.S) := by
  refine ⟨by decide, rfl, rfl, rfl, rfl, by decide⟩

/-- **On the mirror face the spectral pole receives nothing from within — and not from the ambient
either.** Strictly stronger than the forward statement about the discrete pole, which admits the
two ambient edges. So the mirror face's source is `S`. -/
theorem spectral_receives_nothing_from_within_on_the_mirror_face :
    ∀ e : EdgeLabel, (mirrorEndpoints e).2 = Vertex.S → (mirrorEndpoints e).1 = Vertex.S := by
  decide

/-- **And on the mirror face the discrete pole emits only into the ambient**, so it is the mirror
face's sink within the trinary. With the previous theorem: the trinary's linear order runs
`S → B → D` on the mirror face against `D → B → S` on the forward face, source and sink exchanged.
This is what `outward ∘ outward = downward` looks like at the level of the edge data — the return is
not the forward face traversed backwards, it is the same order read from the other end. -/
theorem discrete_emits_only_into_the_ambient_on_the_mirror_face :
    ∀ e : EdgeLabel, (mirrorEndpoints e).1 = Vertex.D → (mirrorEndpoints e).2 ≠ Vertex.D →
      (mirrorEndpoints e).2 = Vertex.A := by
  decide

/-! ## §3½ — the false variants, refuted

Each face-relative statement above is *false* on the other face. Without these the `decide`s would
be consistent with the two faces carrying the same in-edge structure, which is exactly the reading
this module corrects. -/

/-- **The forward-face statement about the discrete pole is FALSE on the mirror face.** This is the
refutation of reading `source_receives_nothing_from_within` as architectural: on the mirror face the
discrete pole has an input that is neither the ambient nor itself. -/
theorem forward_statement_fails_on_the_mirror_face :
    ¬ (∀ e : EdgeLabel, (mirrorEndpoints e).2 = Vertex.D →
        (mirrorEndpoints e).1 = Vertex.A ∨ (mirrorEndpoints e).1 = Vertex.D) := by decide

/-- **And the discrete pole is not a mirror-face source**, unlike the spectral pole. So the two poles
genuinely differ on the mirror face rather than both being isolated there. -/
theorem discrete_is_not_a_mirror_face_source :
    ¬ (∀ e : EdgeLabel, (mirrorEndpoints e).2 = Vertex.D → (mirrorEndpoints e).1 = Vertex.D) := by
  decide

/-- **The spectral pole is not a mirror-face sink**, unlike the discrete pole: it emits within the
trinary and not only into the ambient. So `discrete_emits_only_into_the_ambient_on_the_mirror_face`
is a fact about `D` and not a general one. -/
theorem spectral_does_not_emit_only_into_the_ambient_on_the_mirror_face :
    ¬ (∀ e : EdgeLabel, (mirrorEndpoints e).1 = Vertex.S → (mirrorEndpoints e).2 ≠ Vertex.S →
        (mirrorEndpoints e).2 = Vertex.A) := by decide

/-- **The mirror-face sources at the discrete pole are not its forward-face sources.** The two
in-edge sets have the same cardinality and disjoint sources, so the counts alone could not have
distinguished them. -/
theorem forward_sources_are_not_the_mirror_sources :
    ¬ (∀ e : EdgeLabel, (endpoints e).2 = Vertex.D → (endpoints e).1 ≠ Vertex.D →
        (endpoints e).1 = Vertex.B ∨ (endpoints e).1 = Vertex.S) := by decide

/-! ## §4 — capstone -/

/-- **The cross-view coupling's legs are a section and a retraction, their source-side composite is
the unique welding object, and the return leg runs from the bridge to the discrete pole.**

(i) The one-sided closure law makes the return leg injective and the forward leg surjective, and the
two composites agree only when nothing is identified.
(ii) The source-side composite is idempotent, and it is the unique welding object of the involution
it determines; conversely every projection arises as such a pair.
(iii) `X_DB`'s mirror face runs `B → D` and carries the retraction, its forward face carries the
section, and since `X_DB` is not a self-loop the two are genuinely different legs.
(iv) The discrete pole has two non-self inputs on each face, from the ambient on the forward face
and from the bridge and the spectral pole on the mirror face. -/
theorem crossView_legs_capstone (h2 : (2 : 𝕜) ≠ 0) (L : Legs 𝕜 Src Tgt) :
    Function.Injective L.ret ∧
    Function.Surjective L.fwd ∧
    (∀ x, roundTrip L (roundTrip L x) = roundTrip L x) ∧
    ((∀ x, roundTrip L x = x) ↔ Function.Injective L.fwd) ∧
    weld (reflect L) = roundTrip L ∧
    mirrorEndpoints .X_DB = (Vertex.B, Vertex.D) ∧
    mirrorEndpoints .X_DB ≠ endpoints .X_DB ∧
    (∀ e : EdgeLabel, (endpoints e).2 = Vertex.D → (endpoints e).1 ≠ Vertex.D →
      (endpoints e).1 = Vertex.A) ∧
    (∀ e : EdgeLabel, (mirrorEndpoints e).2 = Vertex.D → (mirrorEndpoints e).1 ≠ Vertex.D →
      (mirrorEndpoints e).1 = Vertex.B ∨ (mirrorEndpoints e).1 = Vertex.S) :=
  ⟨ret_injective L, fwd_surjective L, roundTrip_idempotent L,
   roundTrip_eq_id_iff_fwd_injective L, weld_reflect_eq_roundTrip h2 L,
   rfl, by decide, discrete_in_edges_forward.2,
   discrete_receives_from_bridge_and_spectral_on_the_mirror_face.2.2.2.2.2⟩

/-! ## Axiom footprint -/

#print axioms ret_injective
#print axioms fwd_surjective
#print axioms roundTrip_idempotent
#print axioms roundTrip_eq_id_iff_fwd_injective
#print axioms reflect_involutive
#print axioms reflect_fixed_iff
#print axioms weld_reflect_eq_roundTrip
#print axioms roundTrip_is_the_unique_weld
#print axioms roundTrip_legsOfIdempotent
#print axioms crossView_legs_are_genuinely_reversed
#print axioms discrete_in_edges_forward
#print axioms discrete_receives_from_bridge_and_spectral_on_the_mirror_face
#print axioms spectral_receives_nothing_from_within_on_the_mirror_face
#print axioms discrete_emits_only_into_the_ambient_on_the_mirror_face
#print axioms forward_statement_fails_on_the_mirror_face
#print axioms discrete_is_not_a_mirror_face_source
#print axioms spectral_does_not_emit_only_into_the_ambient_on_the_mirror_face
#print axioms forward_sources_are_not_the_mirror_sources
#print axioms crossView_legs_capstone

end RET.Convergence.CrossViewLegsAreASectionRetraction
