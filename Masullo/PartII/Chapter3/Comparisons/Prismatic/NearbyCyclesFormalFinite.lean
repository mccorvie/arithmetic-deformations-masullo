module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalValues
public import StacksFrontier.Homology.DerivedIndexing.Extend

/-!
# Finite cochains under exact evaluation

Complete II.3.8.4.1, pp. 211–212. Evaluation commutes with extension by
zero and the scalar cone. Both comparisons are natural in evaluation,
so they retain restriction maps of cohomology presheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof NearbyIntegral
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

open Stacks.DerivedIndexing HomologicalComplex

local notation "E" => ComplexShape.embeddingUpNat
local notation "Z" => ComplexShape.up ℤ
local notation "N" => ComplexShape.up ℕ

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (K : CochainComplex C ℕ) (m : ℕ)

private theorem extend_change (τ : F ⟶ G) :
    (τ.mapHomologicalComplex Z).app (K.extend E) ≫ (mapExtendIso G E K).inv =
      (mapExtendIso F E K).inv ≫ extendMap ((τ.mapHomologicalComplex N).app K) E := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp]
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : 0 ≤ i
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hj : (E).f j = j := rfl
    erw [comp_f, comp_f, mapExtendIso_hom_f_eq F E K hj,
      mapExtendIso_hom_f_eq G E K hj, extendMap_f _ E hj, assoc, assoc, assoc,
      Iso.inv_hom_id_assoc, NatTrans.mapHomologicalComplex_app_f, τ.naturality]
    rfl
  · exact (((F.mapHomologicalComplex N).obj K).isZero_extend_X E i (fun j => by
      rw [ComplexShape.embeddingUpNat_f]
      omega)).eq_of_src _ _

variable (F) in
/-- Apply an additive functor to the actual scalar cone, then evaluate the
two columns using extension by zero. -/
@[expose] def finiteEvaluation :
    Q.obj ((F.mapHomologicalComplex Z).obj ((FiniteFixed.reduction m).obj (K.extend E))) ≅
      (derivedReduction m).obj (Q.obj (((F.mapHomologicalComplex N).obj K).extend E)) :=
  Q.mapIso (scalarValue F m (K.extend E)) ≪≫
    ((derivedReductionIso m).app _).symm ≪≫
    (derivedReduction m).mapIso (Q.mapIso (mapExtendIso F E K).symm)

theorem finiteEvaluation_change (τ : F ⟶ G) :
    Q.map ((τ.mapHomologicalComplex Z).app ((FiniteFixed.reduction m).obj (K.extend E))) ≫
        (finiteEvaluation G K m).hom =
      (finiteEvaluation F K m).hom ≫
        (derivedReduction m).map (Q.map (extendMap ((τ.mapHomologicalComplex N).app K) E)) := by
  have h := congrArg Q.map (scalarValue_functor τ m (K.extend E))
  rw [Functor.map_comp, Functor.map_comp] at h
  have k := (derivedReductionIso m (C := D)).inv.naturality
    ((τ.mapHomologicalComplex Z).app (K.extend E))
  simp only [Functor.comp_map] at k
  simp only [finiteEvaluation, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
    assoc]
  erw [reassoc_of% h, reassoc_of% k, ← (derivedReduction m).map_comp,
    ← (derivedReduction m).map_comp, ← Q.map_comp, ← Q.map_comp, extend_change]

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (n : ℤ)

variable (F) in
/-- Evaluate cohomology of a finite scalar cone. -/
@[expose] def finiteCohomology :
    F.obj ((homologyFunctor C n).obj (Q.obj ((FiniteFixed.reduction m).obj (K.extend E)))) ≅
      (homologyFunctor D n).obj ((derivedReduction m).obj
        (Q.obj (((F.mapHomologicalComplex N).obj K).extend E))) :=
  (valueCohomologyIso F _ n).symm ≪≫ (homologyFunctor D n).mapIso (finiteEvaluation F K m)

theorem finiteCohomology_change (τ : F ⟶ G) :
    τ.app ((homologyFunctor C n).obj (Q.obj ((FiniteFixed.reduction m).obj (K.extend E)))) ≫
        (finiteCohomology G K m n).hom =
      (finiteCohomology F K m n).hom ≫ (homologyFunctor D n).map
        ((derivedReduction m).map (Q.map (extendMap ((τ.mapHomologicalComplex N).app K) E))) := by
  rw [finiteCohomology, finiteCohomology, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_hom, ← cancel_epi (valueCohomologyIso F _ n).hom, ← assoc, ← assoc,
    ← valueCohomology_transformation]
  simp only [assoc, Iso.hom_inv_id_assoc, Functor.mapIso_hom]
  rw [← (homologyFunctor D n).map_comp, ← (homologyFunctor D n).map_comp,
    finiteEvaluation_change]

end Masullo.Foundations.PrismaticSite.NearbyAssembly
