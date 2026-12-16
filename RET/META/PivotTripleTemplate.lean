/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.META.PivotTripleTemplate — one attestation structure that a downstream module consumes

This module holds `DDualityWitness` and nothing else. Its five fields are all `Unit`, so a value
of it asserts nothing, and it is kept for one reason only: `RET.META.DDualityTemplate` takes it as
the `pivotDDuality` field of `DDualitySpecification`. Read it as the compatibility surface it is,
not as content.

Its three pairings — macro, micro, signature — do not currently have a native counterpart to point
at. The discrete↔spectral *exchange* is computed in `Neuro.DualScopeIsTheRegisterExchange`
(`dualScope_is_induced_by_the_mirror`), but an exchange is not the three component-wise pairings,
and the η-twist ↔ i-twist signature pairing is carried in
`Correspondences.TwentyThirdGelfandEtaIWick` as three declared three-element enumerations with
equal cardinality, which is not the pairing either. Deleting the shell would relocate that gap
rather than close it; substituting `dualScope` for it would over-claim.

## The pivot template is NOT here — and the ones that used to be were vacuous

This module previously also carried a second copy of the trinary-leg enumeration (`TrinaryLeg`,
`trinaryLeg_card`), the pivot-triple form itself (`LegPivot` with three `Type` slots and a `Unit`
attestation), the three per-leg pivots, a 𝒟-duality theorem, and a template marker. Every slot of
every pivot was `Unit` — the promised "concrete realizations supplied per-leg" never arrived — the
𝒟-duality theorem was `w.macroPairing = ()` by `rfl`, which holds of any `Unit` and therefore
constrains nothing, and none of them was referenced anywhere in the tree. They were attestations,
not content, and they are removed. **The load-bearing content is:**

| was | is |
|---|---|
| `TrinaryLeg`, `trinaryLeg_card` — a duplicate three-constructor enumeration | `Correspondences.A164PivotSymmetry.TrinaryLeg` / `three_trinary_legs` — the copy the tree actually consumes; and the `3` is *derived* at `Convergence.OneReinforcingComponentAtTwoStrata.trinary_card_is_two_pow_two_minus_one` (`2² − 1`: the four two-bit addresses less the reinforcing one, whose action is the identity) |
| `LegPivot` + `pivotDiscrete` / `pivotBridge` / `pivotSpectral` — (macro, micro, signature) slots, all `Unit` | `Correspondences.TrinaryScopeFormalization` — the three legs' precision scopes as determination statements; and `Neuro.ScopeIsIndexedByTheVertex`, where a leg's scope is *computed* from its two position bits and mentions no vertex by name |
| `DDualityWitness`'s companion theorem `d_duality_pivot_correspondence` — `= ()` by `rfl` | `Neuro.DualScopeIsTheRegisterExchange.dualScope_is_induced_by_the_mirror` — the discrete↔spectral exchange computed from the mirror register's arrow reversal, an involution swapping the poles with the bridge its unique fixed point; and `Convergence.CA0SkeletonIsTetrahedron.gen_bridge_path` for the bridge being the only route between the two |
| `TemplateMarker.template_marker`, `template_adoption_witness` | nothing — `RET.META.RalphaCorrespondenceTemplate` declares its own marker and does not import this module, so this copy was unreferenced |
| `AmbientCascade` — GCC / IRC(A) / integration / form-distinction, all `Unit` | `Correspondences.AmbientCascadeFromSource.SubstantiveAmbientCascade` — the same triple with typed components and two proofs: `recursionIsIRCA` fixes the recursion at the IRC(A) variant, and `integrationLegsComplete` fixes the integration legs at three. Its two consumers now take that structure directly, and the one-way `toLegacyAmbientCascade` bridge — which nothing ever called — is gone with the shell |
-/

namespace RET.META.PivotTripleTemplate

/-! ## The 𝒟-duality witness -/

/-- 𝒟-duality witness: component-wise pairings between the discrete and spectral legs, with the
bridge as the intermediary realizing `𝒟 = X_BS ∘ X_DB`.

All fields are `Unit`, so a value of this type asserts nothing; the structure is retained because
`RET.META.DDualityTemplate` takes it as a field. The actual discrete↔spectral exchange is computed
in `Neuro.DualScopeIsTheRegisterExchange` (see the header table). -/
structure DDualityWitness where
  /-- Macro-slot pairing: discrete 1D axis ↔ spectral 1D time. -/
  macroPairing : Unit
  /-- Micro-slot pairing: discrete Im(J) ↔ spectral KMS-fixed. -/
  microPairing : Unit
  /-- Signature-slot pairing: η-twist ↔ i-twist Wick rotation. -/
  signaturePairing : Unit
  /-- Bridge-intermediary attestation: `𝒟 = X_BS ∘ X_DB`. -/
  pivotBridgeIntermediary : Unit
  /-- Coordinator-grade attestation. -/
  wshCoordinatorAttestation : Unit

end RET.META.PivotTripleTemplate
