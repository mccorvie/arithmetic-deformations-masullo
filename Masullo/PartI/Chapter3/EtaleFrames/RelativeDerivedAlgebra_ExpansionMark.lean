module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_TaylorMark

/-!
# The normalization square for expansion

Paper: Complete I.3.5.5.1, p. 107. Check the comparison with Taylor expansion termwise and
then on derived cochains.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor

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
open RelativeTower

local notation "S" => Polynomial ℤ
local notation "RQ" => S ⊗[ℤ] R
local notation "Sh" => AdicCompletion (Ideal.span {algebraMap S (RQ) h}) (RQ)
local notation "k" => CommRingCat.of Sh
local notation "hs" => algebraMap S Sh h
local notation "upN" => ComplexShape.embeddingUpNat
local notation "EC" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1)
local notation "Qℕ" => (EC ⋙ Q)
local notation "AC" => (affineCochains Sh ⋙ EC)
local notation "D" => TotalLoc.derivedAlgebras k
local notation "forgetA" => algebraToDerived k
local notation "U" => RelativeTower.universal Sh
local notation "X(" E ")" => (Functor.obj (relativeNerve F) E)
local notation "qΩ" => RelativeBridge.qOmegaRel F

local notation "B" => Masullo.System.limit (baseSystem d)
local notation "U₀" => restrictAlgebras (baseTaylor F)
local notation "W₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (U₀)
local notation "H₀" => algebraMap S Habiro h
local notation "H₁" => habiroBase d H₀
local notation "Z(" E ")" => (Functor.obj (overBase F) E)
local notation "Y(" E ")" => (Functor.obj (expandedNerve F) E)
local notation "J(" E ")" => (Functor.obj (completedNerve F) E)

local notation "T" => restrictedNerve F
local notation "P" => powerPrecision H₁
local notation "C" => RelativeTower.complete P
local notation "u" => RelativeTower.structureUnit F
local notation "e" => strictExpansion F
local notation "V" => algebraModules B
local notation "Vt" => RelativeTower.family P
local notation "w" => Functor.whiskerLeft (T) (RelativeTower.completionUnit P)

open Masullo.ADII.Site.ChartLabels Masullo.Foundations
open Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.Globalisation Masullo.Complete.Crystals
open PrimePower TaylorNatural
local notation "EB" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat B : Type 1)
local notation "AB" => (affineCochains B ⋙ EB)
local notation "Rc" => ModuleCat.restrictScalars (habiroBase d)
local notation "RC" => CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℤ)
local notation "G" => (AB ⋙ RC)
local notation "L" => (AB ⋙ RC ⋙ Q)
local notation "K" => (completedNerve F ⋙ L)
local notation "M" => (completedTaylor F ⋙ L)
local notation "v" => Functor.whiskerRight (toTaylor F) L

local notation "RN" => (CategoryTheory.Functor.mapHomologicalComplex Rc (ComplexShape.up ℕ))
local notation "EH" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1)
local notation "W₁" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (algebraModules Habiro)
local notation "B₁" => (T ⋙ RelativeAlgebra.modules B)
local notation "H₂" => (expandedNerve F ⋙ W₁)
local notation "Z₁(" E ")" => (Functor.obj B₁ E)
local notation "Z₂(" E ")" => (Functor.obj H₂ E)
local notation "N₁" => (T ⋙ RelativeAlgebra.cochains B)
local notation "N₀" => (overBase F ⋙ RelativeAlgebra.cochains B)

local notation "NB" => RelativeAlgebra.cochains B
local notation "F₀" => (NB ⋙ RN ⋙ EH)

theorem expandedMark_square (E : Sm) :
    (G).map ((e).app E) ≫ (projectAll d).app ((T).obj E) ≫
      (EH).map ((expandedRestriction F).hom.app E) =
      ((projectAll d).app Z(E) ≫ (EH).map ((normalizedRestriction F).hom.app E)) ≫
        (EH).map ((strictUnit F).app E) := by
  have i : (F₀).map ((e).app E) ≫ (EH).map ((expandedRestriction F).hom.app E) =
      (EH).map ((normalizedRestriction F).hom.app E) ≫ (EH).map ((strictUnit F).app E) :=
    ((EH).map_comp _ _).symm.trans
      ((congrArg (EH).map (normalization_square F E)).trans ((EH).map_comp _ _))
  rw [← Category.assoc, (projectAll d).naturality ((e).app E), Category.assoc, i, Category.assoc]

theorem expansionUnit_mark :
    Functor.whiskerRight e L ≫ (expandedIso F).hom =
      (beforeIso F).hom ≫ modelUnit F := by
  apply NatTrans.ext
  funext E
  rw [NatTrans.comp_app, NatTrans.comp_app, expandedIso_hom, beforeIso_proj]
  exact (Q.map_comp _ _).symm.trans
    ((congrArg Q.map (expandedMark_square F E)).trans (Q.map_comp _ _))

end Masullo.Complete.EInfinity.RelativeTaylor
