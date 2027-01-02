module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_AffineMark

/-!
# The marking on the Taylor algebra span

Paper: Complete I.3.5.1.1, p. 98. Recover the named normalized comparison on the affine end
of the algebra span, including its adjunction unit.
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

private theorem affineTranspose :
    qOmegaShRestrictUnit.app R ≫ (Res).map (qOmegaShIsoCochains.hom.app R) =
      TaylorNatural.comparison.app R ≫ (T).inv.app R := by
  apply (cancel_mono ((T).hom.app R)).mp
  rw [Category.assoc (TaylorNatural.comparison.app R), Iso.inv_hom_id_app, Category.comp_id]
  erw [Category.assoc,
    ← qOmegaPresentationComparison_adjoint R, ← qOmegaShUnit_iso_hom, Adjunction.homEquiv_unit,
    qOmegaShRestrictUnit_app, NatTrans.comp_app qOmegaShUnit qOmegaShIsoCochains.hom,
    (Res).map_comp (qOmegaShUnit.app R) (qOmegaShIsoCochains.hom.app R), Category.assoc,
    Category.assoc, Category.assoc]
  rfl

theorem taylor_mark :
    Q.map (Amap (taylorAlgebra R)) ≫ (restrictedDerivedIso Y).inv ≫
      (Res).map (affineCochainIso R).hom = qOmegaShRestrictUnit.app R := by
  apply (cancel_mono ((Res).map (affineCochainIso R).inv)).mp
  erw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id, affineCochainIso_inv, Functor.map_comp,
    ← Category.assoc (qOmegaShRestrictUnit.app R), affineTranspose, Category.assoc, normalization_mark, TaylorNatural.comparison,
    NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, ← Category.assoc ((Qℋ).map (TaylorNatural.alternatingComparison.app R)), ← (Qℋ).map_comp, taylorAlgebra_cochain]
  rfl

end Masullo.Complete.EInfinity.AbsoluteTaylor
