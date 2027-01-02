module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Cyclotomic

/-!
# The underlying relative complex

Paper: Complete I.3.5.4.1, p. 106. On restricting scalars the realization computes
the very filtered total from the construction. We retain its natural unit map.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTower

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.HabiroRelativeComplex
open RelativeNerve RelativeTotal RelativeSheafBridge RelativeSheafLimit
open Holim SectionLimit.Reindex Masullo.Roos
attribute [local instance] RelativeTotal.cyclotomic_additive
open scoped TensorProduct

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "B" => Masullo.System.limit (baseSystem d)
local notation "k" => CommRingCat.of B
local notation "S" => Polynomial ℤ
local notation "H(" n ")" => algebraMap S Habiro (Hab.a n)
local notation "t₀(" n ")" => habiroBase d H(n)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "EC" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B : Type 1)
local notation "EH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
local notation "AC" => (affineCochains B ⋙ EC)
local notation "Rc" => ModuleCat.restrictScalars (habiroBase d)
local notation "RC" => CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℤ)
local notation "L" => (AC ⋙ RC ⋙ Q)
local notation "X" E:max => Functor.obj (overBase F) E
local notation "D" => TotalLoc.derivedAlgebras k
local notation "forgetA" => algebraToDerived k
local notation "U" => universal B

local notation "RN" => (CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℕ))
local notation "Res" => CategoryTheory.Functor.mapDerivedCategory Rc
local notation "N" => overBase F ⋙ RelativeAlgebra.cochains B
local notation "realize" => diagram (TotalFamily.functor U) ⋙ forgetA

variable (d)

/-- Underlying complex of any coherent algebra total, in alternating coordinates. -/
def realizedComplex : (realize) ≅ AC ⋙ Q := by
  let m := Functor.whiskerRight (alternatingProjection (R := B)) Q
  have hi : IsIso m := by
    have h (Z : SimplexCategory ⥤ CommAlgCat.{0} B) : IsIso (m.app Z) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (alternatingProjection_quasiIso Z)
    exact NatIso.isIso_of_isIso_app m
  exact (U).comparison (normalizedFamily B) ≪≫ (asIso m).symm

/-- The comparison after forgetting to the Habiro ring. -/
def restrictedComplex : ((realize) ⋙ Res) ≅ L :=
  Functor.isoWhiskerRight (realizedComplex d) (Res) ≪≫
    Functor.isoWhiskerLeft (AC) (Rc).mapDerivedCategoryFactors

private def toNormalized : affineCochains B ⟶ RelativeAlgebra.cochains B :=
  Functor.whiskerLeft (RelativeAlgebra.modules B) (RelativeTotal.projection B)

variable {d}

private def cochainMark : overBase F ⋙ AC ⋙ RC ⟶ complex F :=
  let e : ((N) ⋙ EC) ⋙ RC ≅ ((N) ⋙ RN) ⋙ EH :=
    NatIso.ofComponents (fun E => (mapHomologicalComplexExtendIso Rc ((N).obj E) upN).symm)
      (fun f => mapHomologicalComplexExtendIso_inv_naturality Rc _ ((N).map f) upN)
  Functor.whiskerRight (Functor.whiskerLeft (overBase F)
    (Functor.whiskerRight (toNormalized d) (EC))) (RC) ≫ e.hom ≫
      Functor.whiskerRight (normalizedRestriction F).hom (EH)

private theorem cochainMark_quasiIso (E : Sm) : QuasiIso ((cochainMark F).app E) := by
  have h : QuasiIso ((toNormalized d).app (X E)) :=
    RelativeTotal.projection_quasiIso ((RelativeAlgebra.modules B).obj (X E))
  have : QuasiIso ((EC).map ((toNormalized d).app (X E))) :=
    (quasiIso_extendMap_iff _ upN).mpr h
  change QuasiIso ((RC).map ((EC).map ((toNormalized d).app (X E))) ≫
    (mapHomologicalComplexExtendIso Rc ((N).obj E) upN).inv ≫
    (EH).map ((normalizedRestriction F).hom.app E))
  infer_instance

/-- The comparison before cyclotomic completion. -/
def beforeIso : overBase F ⋙ L ≅ total F := by
  let m := Functor.whiskerRight (cochainMark F) Q
  have hi : IsIso m := by
    have h (E : Sm) : IsIso (m.app E) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (cochainMark_quasiIso F E)
    exact NatIso.isIso_of_isIso_app m
  exact @asIso _ _ _ _ m hi

/-- The comparison on the uncompleted object is the normalized projection
followed by restriction of scalars on the same simplices. -/
theorem beforeIso_hom (E : Sm) :
    (beforeIso F).hom.app E = Q.map
      ((RC).map ((EC).map ((RelativeTotal.projection B).app
        ((RelativeAlgebra.modules B).obj (X E)))) ≫
        (mapHomologicalComplexExtendIso Rc ((N).obj E) upN).inv ≫
          (EH).map ((normalizedRestriction F).hom.app E)) := by
  exact Eq.refl _

end Masullo.Complete.EInfinity.RelativeTower
