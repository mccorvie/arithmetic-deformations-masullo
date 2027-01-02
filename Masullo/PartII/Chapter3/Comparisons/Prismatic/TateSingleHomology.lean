module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Exact
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsScalars
import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology

/-!
# Single objects and the sheafification comparison

Complete II.3.8.1.2, p. 207. An exact functor acts on a single
cohomology object by the original functor. Apply this to the left
adjoint in the derived reflection to compute the comparison on the unit.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.PrismaticSite HodgeTateChart TateTwist

attribute [local instance] HasDerivedCategory.standard

local notation "c" => ComplexShape.up ℤ

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (n : ℤ) (M : C)

private theorem single_cycles :
    (HomologicalComplex.singleObjCyclesSelfIso c n (L.obj M)).inv ≫
      HomologicalComplex.cyclesMap ((L.mapCochainComplexSingleFunctor n).inv.app M) n ≫
        ((((CochainComplex.singleFunctor C n).obj M).sc n).mapCyclesIso L).hom =
      L.map (HomologicalComplex.singleObjCyclesSelfIso c n M).inv := by
  let K := (CochainComplex.singleFunctor C n).obj M
  apply (cancel_mono (L.map (K.iCycles n))).mp
  have h : ((K.sc n).mapCyclesIso L).hom ≫ L.map (K.iCycles n) =
      ((L.mapHomologicalComplex c).obj K).iCycles n :=
    ShortComplex.mapCyclesIso_hom_iCycles _ _
  rw [Category.assoc, Category.assoc]
  erw [h, HomologicalComplex.cyclesMap_i,
    ← Category.assoc _ _ (((L.mapCochainComplexSingleFunctor n).inv.app M).f n),
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles,
    ← L.map_comp, HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]
  exact (congrArg ((HomologicalComplex.singleObjXSelf c n (L.obj M)).inv ≫ ·)
    (HomologicalComplex.singleMapHomologicalComplex_inv_app_self L c n M)).trans
      (Iso.inv_hom_id_assoc _ _)

private theorem single_homology :
    (HomologicalComplex.singleObjHomologySelfIso c n (L.obj M)).inv ≫
      HomologicalComplex.homologyMap ((L.mapCochainComplexSingleFunctor n).inv.app M) n ≫
        (L.mapHomologicalComplexHomologyIso c n).hom.app
          ((CochainComplex.singleFunctor C n).obj M) =
      L.map (HomologicalComplex.singleObjHomologySelfIso c n M).inv := by
  let K := (CochainComplex.singleFunctor C n).obj M
  have hp : ((L.mapHomologicalComplex c).obj K).homologyπ n ≫
      (L.mapHomologicalComplexHomologyIso c n).hom.app K =
      ((K.sc n).mapCyclesIso L).hom ≫ L.map (K.homologyπ n) :=
    Stacks.Homology.mapHomologyIso_homologyπ (K.sc n) L
  erw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ,
    ← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ, L.map_comp, Category.assoc,
    HomologicalComplex.homologyπ_naturality_assoc, hp, ← Category.assoc _ _ (L.map _),
    ← Category.assoc _ _ (L.map _), single_cycles]

/-- The homology comparison of an exact functor respects the identification
of degree `n` of a single object. -/
theorem exact_single :
    (singleFunctorCompHomologyFunctorIso D n).inv.app (L.obj M) ≫
      (homologyFunctor D n).map ((L.mapDerivedCategorySingleFunctor n).inv.app M) ≫
        (L.mapDerivedCategoryHomologyIso n).hom.app ((singleFunctor C n).obj M) =
      L.map ((singleFunctorCompHomologyFunctorIso C n).inv.app M) := by
  let K := (CochainComplex.singleFunctor C n).obj M
  let f := (L.mapCochainComplexSingleFunctor n).inv.app M
  have he : (L.mapDerivedCategorySingleFunctor n).inv.app M =
      Q.map f ≫ L.mapDerivedCategoryFactors.inv.app K := by
    erw [Functor.mapDerivedCategorySingleFunctor_inv_app, singleFunctorIsoCompQ_hom_app,
      singleFunctorIsoCompQ_inv_app, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    rfl
  have hn := homologyFunctorFactors_hom_naturality f n
  have hc : (L.mapDerivedCategorySingleFunctor n).inv.app M ≫
      L.mapDerivedCategoryFactors.hom.app K = Q.map f := by
    erw [he, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have h₁ := congrArg (homologyFunctor D n).map hc
  rw [Functor.map_comp] at h₁
  rw [single_inv, single_inv, L.map_comp]
  have h₂ := L.mapDerivedCategoryHomologyIso_hom_app_Q n K
  erw [h₂, reassoc_of% h₁, reassoc_of% hn]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  exact (reassoc_of% (single_homology L n M)) _

section Adjunction

variable {L} {U : D ⥤ C} [U.Additive] [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U)
  (F : D)

/-- The transpose of the counit on an object in degree one. -/
@[expose] def singleUnit :
    (singleFunctor C n).obj (U.obj F) ⟶ U.rightDerivedFunctor.obj ((singleFunctor D n).obj F) :=
  (derivedReflection a).homEquiv _ _
    ((L.mapDerivedCategorySingleFunctor n).hom.app (U.obj F) ≫
      (singleFunctor D n).map (a.counit.app F))

theorem singleUnit_transpose :
    L.mapDerivedCategory.map (singleUnit n a F) ≫
      (derivedReflection a).counit.app ((singleFunctor D n).obj F) =
      (L.mapDerivedCategorySingleFunctor n).hom.app (U.obj F) ≫
        (singleFunctor D n).map (a.counit.app F) :=
  ((derivedReflection a).homEquiv _ _).symm_apply_apply _

private theorem exact_single_hom :
    L.map ((singleFunctorCompHomologyFunctorIso C n).inv.app M) ≫
      (L.mapDerivedCategoryHomologyIso n).inv.app ((singleFunctor C n).obj M) ≫
      (homologyFunctor D n).map ((L.mapDerivedCategorySingleFunctor n).hom.app M) =
      (singleFunctorCompHomologyFunctorIso D n).inv.app (L.obj M) := by
  rw [← exact_single L n M]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The comparison to the cohomology sheaf on the single-object unit. -/
theorem singleUnit_homology :
    (singleFunctorCompHomologyFunctorIso C n).inv.app (U.obj F) ≫
      (homologyFunctor C n).map (singleUnit n a F) ≫
      (underlyingHomology a n).app ((singleFunctor D n).obj F) =
    U.map ((singleFunctorCompHomologyFunctorIso D n).inv.app F) := by
  apply (a.homEquiv _ _).symm.injective
  have h := (L.mapDerivedCategoryHomologyIso n).inv.naturality (singleUnit n a F)
  have e := (singleFunctorCompHomologyFunctorIso D n).inv.naturality (a.counit.app F)
  dsimp only [Functor.comp_map, Functor.id_map] at h e
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm]
  erw [underlyingHomology_transpose, reflectHomologyHom_app, reassoc_of% h,
    ← Functor.map_comp, singleUnit_transpose, (homologyFunctor D n).map_comp ((L.mapDerivedCategorySingleFunctor n).hom.app (U.obj F)),
    reassoc_of% (exact_single_hom n (U.obj F) (L := L)), ← e,
    Adjunction.homEquiv_counit]
  exact (a.counit.naturality _).symm

end Adjunction

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
