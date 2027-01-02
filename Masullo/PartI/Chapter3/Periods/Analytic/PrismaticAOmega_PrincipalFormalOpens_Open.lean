module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Principal
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Restriction
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Rigidity

/-!
# The generic fibre of a principal formal open

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14. Let `f` be an arbitrary
element of `𝒪_C ⊗ E` and let `D(f)` be the principal formal open of the smooth affine model. Its
inverse image under specialization, transported along `smoothModelRigidIso c E`, is the image of the
open immersion `openInclusion c f`.

* `affineSpecialization`: the specialization map on `affineGeneric c E`.
* `mem_affineSpecialization`: its value is the prime of the functions with `|f| < 1`.
* `openInclusion_range`, `specialization_preimage`, `specialization_image`: the comparison of opens.
* `principalOpen_zero`, `openFibre_isEmpty`: the empty principal opens.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens

open CategoryTheory TauCeti Huber TopologicalSpace
open Analytification AnalyticSite AOmega.Specialization
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower affineGeneric
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)

section Specialization

/-- The specialization map on the affinoid generic fibre of the completed tensor product. -/
@[expose] def affineSpecialization :
    C((affineGeneric c E).obj, formalSpace (Analytification.sp ψ)) where
  toFun y := specialization (smoothModel c E) ((smoothModelRigidIso c E).inv.hom.base y)
  continuous_toFun := (specialization (smoothModel c E)).continuous.comp
    (smoothModelRigidIso c E).inv.hom.base.hom.continuous

theorem affineSpecialization_apply (x : (smoothModel c E).rigid.obj) :
    affineSpecialization c E ((smoothModelRigidIso c E).hom.hom.base x) =
      specialization (smoothModel c E) x :=
  congrArg (specialization (smoothModel c E))
    ((AdicSpace.comp_hom_base_apply _ _ x).symm.trans
      (congrArg (fun a : (smoothModel c E).rigid ⟶ (smoothModel c E).rigid => a.hom.base x)
        (smoothModelRigidIso c E).hom_inv_id))

private theorem rigidIso_apply (y : (affineGeneric c E).obj) :
    (smoothModelRigidIso c E).hom.hom.base ((smoothModelRigidIso c E).inv.hom.base y) = y :=
  (AdicSpace.comp_hom_base_apply _ _ y).symm.trans
    (congrArg (fun a : affineGeneric c E ⟶ affineGeneric c E => a.hom.base y)
      (smoothModelRigidIso c E).inv_hom_id)

variable {E}

private theorem mem_test (f : O ⊗[ℤ] E.obj) (y : (affineGeneric c E).obj) :
    f ∈ (affineSpecialization c E y).1.asIdeal ↔
      ((Period.test c E).valuations y).val.valuation
        (coefficient c E (modelTensor c E f)) < 1 := by
  have h := coordinateRigidIso_specialization c E f ((smoothModelRigidIso c E).inv.hom.base y)
  rw [← smoothModelRigidIso_eq, rigidIso_apply] at h
  exact h

private theorem range_test (f : O ⊗[ℤ] E.obj) (y : (affineGeneric c E).obj) :
    y ∈ Set.range (openInclusion c f).hom.base ↔
      (Period.test c E).valuations y ∈ principalDomain c E (modelTensor c E f) := by
  let s := modelTensor c E f
  let L : Test :=
    { R := _
      pair := Chart.localizedPair (chart c E) (coefficient c E s)
      sheaf := openFibre_sheafy c f }
  have hw (z : L.space.obj) : (Period.test c E).valuations ((openInclusion c f).hom.base z) =
      (principalMap c E s).spaComap (L.valuations z) :=
    (Test.valuations_apply (B := L) (C := Period.test c E) (openInclusion c f) z).trans
      (congrArg (fun a : Pair.Hom (affinePair c E) L.pair => a.spaComap (L.valuations z))
        (Test.pull_map (B := L) (C := Period.test c E) (principalMap c E s)))
  refine Iff.trans ?_ (Set.ext_iff.mp (range_principalMap c E s) ((Period.test c E).valuations y))
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, (hw z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨L.valuations.symm z, (Period.test c E).valuations.injective ?_⟩
    exact (hw _).trans ((congrArg (principalMap c E s).spaComap
      (L.valuations.apply_symm_apply z)).trans hz)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The image of the open immersion
`openInclusion c f` is the inverse image of the principal formal open `D(f)` under specialization.
The element `f` of `𝒪_C ⊗ E` is arbitrary. -/
theorem openInclusion_range (f : O ⊗[ℤ] E.obj) :
    Set.range (openInclusion c f).hom.base =
      affineSpecialization c E ⁻¹' (principalOpen ψ f : Set _) := by
  ext y
  refine (range_test c f y).trans ((mem_principalDomain c E _ _).trans (Iff.trans ?_
    (not_congr (mem_test c f y)).symm))
  refine ⟨fun h => h.not_lt, fun h => le_antisymm ?_ (not_lt.mp h)⟩
  exact ValuationSpectrum.valuation_le_one_of_mem_spa ((Period.test c E).valuations y).property
    ((chart c E).le_plus (coefficient_mem c E _))

/-- The specialization of a point is the prime of the functions of absolute value less than one. -/
theorem mem_affineSpecialization (f : O ⊗[ℤ] E.obj) (y : (affineGeneric c E).obj) :
    f ∈ (affineSpecialization c E y).1.asIdeal ↔
      (affineGenericPoints c E y).val.valuation (coefficient c E (modelTensor c E f)) < 1 := by
  have h₁ := Set.ext_iff.mp (openInclusion_range c f) y
  rw [openInclusion_image] at h₁
  have h₂ := (mem_principalDomain c E (modelTensor c E f) (affineGenericPoints c E y)).symm.trans h₁
  rw [← not_iff_not]
  refine Iff.trans h₂.symm ⟨fun h => h.not_lt, fun h => le_antisymm ?_ (not_lt.mp h)⟩
  exact ValuationSpectrum.valuation_le_one_of_mem_spa (affineGenericPoints c E y).property
    ((chart c E).le_plus (coefficient_mem c E _))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. On the generic fibre of the
smooth affine model the inverse image of `D(f)` under specialization is the inverse image of the open
`|f| = 1` under the comparison isomorphism. -/
theorem specialization_preimage (f : O ⊗[ℤ] E.obj) :
    specialization (smoothModel c E) ⁻¹' (principalOpen ψ f : Set _) =
      (smoothModelRigidIso c E).hom.hom.base ⁻¹' Set.range (openInclusion c f).hom.base := by
  rw [openInclusion_range]
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, affineSpecialization_apply]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The comparison isomorphism carries
the inverse image of `D(f)` under specialization onto the image of `openInclusion c f`. -/
theorem specialization_image (f : O ⊗[ℤ] E.obj) :
    (smoothModelRigidIso c E).hom.hom.base ''
        (specialization (smoothModel c E) ⁻¹' (principalOpen ψ f : Set _)) =
      Set.range (openInclusion c f).hom.base := by
  rw [specialization_preimage]
  exact Set.image_preimage_eq _ fun y => ⟨_, rigidIso_apply c E y⟩

end Specialization

section Order

variable {E}

/-- Inclusions of principal formal opens give inclusions of the opens `|f| = 1`. -/
theorem openInclusion_mono {f g : O ⊗[ℤ] E.obj}
    (h : principalOpen ψ g ≤ principalOpen ψ f) :
    Set.range (openInclusion c g).hom.base ⊆ Set.range (openInclusion c f).hom.base := by
  rw [openInclusion_range, openInclusion_range]
  exact Set.preimage_mono h

/-- The open `|f| = 1` depends only on the principal formal open `D(f)`. -/
theorem openInclusion_congr {f g : O ⊗[ℤ] E.obj}
    (h : principalOpen ψ f = principalOpen ψ g) :
    Set.range (openInclusion c f).hom.base = Set.range (openInclusion c g).hom.base := by
  rw [openInclusion_range, openInclusion_range, h]

theorem principalOpen_zero : principalOpen ψ 0 = ⊥ := by
  ext y
  exact iff_of_false (fun h => h (Ideal.zero_mem _)) id

/-- If `D(f)` is empty then so is the open `|f| = 1`. -/
theorem openFibre_isEmpty {f : O ⊗[ℤ] E.obj} (h : principalOpen ψ f = ⊥) :
    IsEmpty (openFibre c f).obj := by
  refine ⟨fun z => ?_⟩
  have hz : (openInclusion c f).hom.base z ∈ Set.range (openInclusion c f).hom.base := ⟨z, rfl⟩
  rw [openInclusion_range, h] at hz
  exact hz

/-- If `f` is nilpotent modulo `p` then `D(f)` is empty. -/
theorem principalOpen_eq_bot (f : O ⊗[ℤ] E.obj) (N : ℕ) (h : (p.val : O ⊗[ℤ] E.obj) ∣ f ^ N) :
    principalOpen ψ f = ⊥ := by
  ext y
  refine iff_of_false (fun hy => hy ?_) id
  have hp : (p.val : O ⊗[ℤ] E.obj) ∈ y.1.asIdeal := by
    have := y.2 (p.val : O) (by
      rw [Subring.coe_natCast]
      exact (Period.pseudo c).isTopologicallyNilpotent)
    change ψ (p.val : O) ∈ y.1.asIdeal at this
    rwa [map_natCast] at this
  exact y.1.isPrime.mem_of_pow_mem N (Ideal.mem_of_dvd _ h hp)

end Order

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens
