module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_SiteComparison
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_AffineReduction

/-!
# The restriction of the normalized inclusion

Paper: Complete I.3.5.1.1, p. 98. Identify the ordinary Taylor map with the given algebra morphism
and compare the two inclusions on restriction of scalars.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze
open Masullo.ADIV.PrimeComparison Masullo.Foundations.ChartSite
open CAlgEndpoint SectionLimit AlgebraTotalization
open DerivedCategory (Q)
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "RS" => CommRingCat.of Sh
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "upN" => ComplexShape.embeddingUpNat
local notation "Qℕ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1) ⋙ Q)
local notation "DSh" => TotalLoc.derivedAlgebras RS
local notation "forgetA" => algebraToDerived RS

open Masullo.ADII.Higher Masullo.Complete.CrystallineSite
open Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Holim SectionLimit.Reindex PrincipalTower Masullo.Roos
local notation "AC" => (affineCochains Sh ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))
local notation "hs" => algebraMap S Sh h
local notation "U" => universal

local notation "valA" X:max => HomotopyCategory.mk (algebra X)
local notation "res" f:max => homMk (arrow f)


local notation "H₀" => algebraMap S Habiro h
local notation "HN" => (SimplexCategory ⥤ (CommAlgCat Habiro : Type 1))


open Masullo.ADII.Site.ChartLabels Masullo.Foundations Masullo.ADII.Hab.TaylorNatural
open Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.Globalisation Masullo.Complete.Crystals
open Masullo.ADII.Hab.PrimePower.SiteProduct
open Masullo.Complete.UncompletedCrystalline
open Masullo.ADII.Scholze.RelativeTotal

local notation "X(" R ")" => smoothSpec.obj (op R)
local notation "D(" R ")" => siteNerve X(R)
local notation "B(" R ")" => Hab.common habiroData R
local notation "C" => Affine.commonFunctor
local notation "W" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (restrictAlgebras taylor)
local notation "AA(" R ")" => extendedLimit D(R)
variable (R : SmoothZ)

open Masullo.Complete.CrystallineSite.Comparison
open Masullo.Complete.CrystallineSite.TaylorSite
open Masullo.Complete.CrystallineSite.TaylorGlobal

local notation "AH" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))
local notation "ιD" => DerivedCategory.Plus.ι
local notation "R₀" => ModuleCat.restrictScalars taylor
local notation "Res" => Functor.mapDerivedCategory R₀
local notation "Γ(" R ")" => (Functor.obj DerivedCategory.Plus.ι (completedCohomology (affineScheme R)))
local notation "K(" R ")" => (Functor.obj Q (A AA(R)))
local notation "c(" R ")" => completionTaylorMap (affineScheme R)
local notation "d(" R ")" => (CategoryTheory.Functor.map DerivedCategory.Plus.ι (completionMap X(R)))
local notation "sc(" R ")" => (siteCochains X(R))

open Masullo.ADII.Hab.TaylorBaseChange
local notation "RCℕ" => CategoryTheory.Functor.mapHomologicalComplex R₀ (ComplexShape.up ℕ)
local notation "RCℤ" => CategoryTheory.Functor.mapHomologicalComplex R₀ (ComplexShape.up ℤ)
local notation "Eℋ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))
local notation "EŜ" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh : Type 1))
local notation "Qℋ" => (Eℋ ⋙ DerivedCategory.Q)
local notation "Y" => Affine.commonFunctor.obj R
local notation "T" => TaylorBaseChange.restrictionIso
local notation "N" => TaylorNatural.normalizationIso
local notation "I" X:max => NatTrans.app Descent.normalizationInclusion X

theorem taylorAlgebra_cochain :
    TaylorNatural.alternatingComparison.app R ≫ (taylorCoefficients Y).hom =
      (affineCochains Habiro).map (taylorAlgebra R) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (taylorCoefficients_apply Y n ((taylorNerve R).app ⦋n⦌ x)).trans
    (taylorAlgebra_apply R ⦋n⦌ x).symm

private theorem restricted_inclusion (X : Nerve) :
    TaylorNatural.normalizedInclusion.app X ≫ (taylorCoefficients X).hom ≫
        restrictAlternating.inv.app X =
      (RCℕ).map (I X) := by
  erw [← Category.assoc, normalization_restrict, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

private theorem extend_comm {K L : CochainComplex (ModuleCat.{0} Sh) ℕ} (f : K ⟶ L) :
    Q.map (mapHomologicalComplexExtendIso R₀ K upN).hom ≫
        (R₀).mapDerivedCategoryFactors.inv.app ((EŜ).obj K) ≫ (Res).map ((Qℕ).map f) =
      (Qℋ).map ((RCℕ).map f) ≫ Q.map (mapHomologicalComplexExtendIso R₀ L upN).hom ≫
        (R₀).mapDerivedCategoryFactors.inv.app ((EŜ).obj L) := by
  have e := mapHomologicalComplexExtendIso_inv_naturality R₀ K f upN
  have h : (mapHomologicalComplexExtendIso R₀ K upN).hom ≫ (RCℤ).map ((EŜ).map f) =
      (Eℋ).map ((RCℕ).map f) ≫ (mapHomologicalComplexExtendIso R₀ L upN).hom := by
    apply (cancel_mono (mapHomologicalComplexExtendIso R₀ L upN).inv).mp
    erw [Category.assoc, e, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rfl
  have hq := congrArg Q.map h
  rw [Functor.map_comp, Functor.map_comp] at hq
  have hr := (R₀).mapDerivedCategoryFactors.inv.naturality ((EŜ).map f)
  erw [← hr, ← Category.assoc, hq, Category.assoc]
  rfl

theorem normalization_mark :
    (T).inv.app R ≫ (Res).map ((Qℕ).map (I Y)) =
      (N).inv.app R ≫ (Qℋ).map (taylorCoefficients Y).hom ≫ (restrictedDerivedIso Y).inv := by
  have e := congrArg (Qℋ).map (restricted_inclusion Y)
  erw [Functor.map_comp, Functor.map_comp] at e
  erw [restrictionIso_inv_app, Category.assoc, extend_comm, restrictedDerivedIso_inv,
    TaylorNatural.normalizationIso_inv, ← e]
  erw [Category.assoc, Category.assoc]
  rfl

end Masullo.Complete.EInfinity.AbsoluteTaylor
