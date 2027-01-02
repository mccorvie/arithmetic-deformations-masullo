module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_AlgebraSpan

/-!
# The restricted unit square of the common limit

Paper: Complete I.3.5.1.1, p. 98. Compare the two maps on the original Habiro complex
through their common algebra limit, keeping track of both completion maps.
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

local notation "uA" => unit hs Y
local notation "θ" => siteToLimit R
local notation "mark" => Q.map (Amap (extendedUnit D(R)))
local notation "QH" => (AH ⋙ Q)

private theorem restrictArrow {X Z : Nerve} (f : X ⟶ Z) :
    (restrictedDerivedIso X).inv ≫ (Res).map (Q.map (Amap f)) =
      Q.map (Amap ((W).map f)) ≫ (restrictedDerivedIso Z).inv := by
  apply (cancel_mono (restrictedDerivedIso Z).hom).mp
  erw [Category.assoc, restrictedDerivedIso_natural, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem markedAlgebraSpan :
    mark ≫ Q.map (Amap ((W).map θ)) =
      (sc(R)).hom ≫ (affineIso R).hom ≫ Q.map (Amap (taylorAlgebra R)) ≫
        Q.map (Amap ((W).map uA)) := by
  have e := congrArg (QH).map (siteToLimit_unit R)
  rw [Functor.map_comp, Functor.map_comp] at e
  erw [(QH).map_comp (taylorAlgebra R) ((W).map uA)] at e
  erw [← Category.assoc, ← strictAffine_marked]
  exact e

theorem restrictedSpan :
    mark ≫ (restrictedDerivedIso AA(R)).inv ≫ (Res).map (Q.map (Amap θ)) =
      (sc(R)).hom ≫ (affineIso R).hom ≫ Q.map (Amap (taylorAlgebra R)) ≫
        (restrictedDerivedIso Y).inv ≫ (Res).map (Q.map (Amap uA)) := by
  erw [restrictArrow, restrictArrow, ← Category.assoc, markedAlgebraSpan,
    Category.assoc, Category.assoc, Category.assoc]

theorem cochainSpan (f : K(R) ⟶ Q.obj (A Y))
    (hf : f ≫ Q.map (Amap uA) = Q.map (Amap θ)) :
    mark ≫ (restrictedDerivedIso AA(R)).inv ≫ (Res).map (f ≫ (affineCochainIso R).hom) =
      (sc(R)).hom ≫ (affineIso R).hom ≫ qOmegaShRestrictUnit.app R := by
  have : IsIso (Q.map (Amap uA)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (unit_quasiIso hs Y (common_h R) (common_complete R))
  have e := restrictedSpan R
  erw [← hf, Functor.map_comp] at e
  have g : mark ≫ (restrictedDerivedIso AA(R)).inv ≫ (Res).map f =
      (sc(R)).hom ≫ (affineIso R).hom ≫ Q.map (Amap (taylorAlgebra R)) ≫
        (restrictedDerivedIso Y).inv := by
    apply (cancel_mono ((Res).map (Q.map (Amap uA)))).mp
    simp only [Category.assoc]
    erw [Category.assoc (Q.map (Amap (taylorAlgebra R)))]
    exact e
  rw [Functor.map_comp, ← Category.assoc (restrictedDerivedIso AA(R)).inv,
    ← Category.assoc, g]
  erw [Category.assoc, Category.assoc, Category.assoc, taylor_mark]

end Masullo.Complete.EInfinity.AbsoluteTaylor
