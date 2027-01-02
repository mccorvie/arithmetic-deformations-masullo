module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_SiteArrow
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# The alternating complex over the original ground ring

Paper: Complete I.3.5.1.1, p. 98. The restriction of the cochains of an algebra over Ŝ is computed
by restriction of the algebra in each cosimplicial degree.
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

local notation "R₀" => ModuleCat.restrictScalars taylor
local notation "RC" => Functor.mapHomologicalComplex R₀ (ComplexShape.up ℤ)
local notation "Res" => Functor.mapDerivedCategory R₀
local notation "A₀" => affineCochains Sh
local notation "E" => (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))

/-- The identification on unnormalized complexes. -/
def restrictedChainIso (X : Nerve) :
    (RC).obj (A X) ≅ A ((W).obj X) :=
  (mapHomologicalComplexExtendIso R₀ ((A₀).obj X) upN).symm ≪≫
    (E).mapIso (restrictAlternating.app X)

theorem restrictedChainIso_natural {X Y : Nerve} (f : X ⟶ Y) :
    (RC).map (Amap f) ≫ (restrictedChainIso Y).hom =
      (restrictedChainIso X).hom ≫ Amap ((W).map f) := by
  have h := congrArg (E).map (restrictAlternating.hom.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h
  have e := mapHomologicalComplexExtendIso_inv_naturality R₀ ((A₀).obj X) ((A₀).map f) upN
  dsimp only [restrictedChainIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom]
  erw [← Category.assoc, e, Category.assoc, h, Category.assoc]
  rfl

/-- The same restriction square in the derived category. -/
def restrictedDerivedIso (X : Nerve) :
    (Res).obj (Q.obj (A X)) ≅ Q.obj (A ((W).obj X)) :=
  (R₀).mapDerivedCategoryFactors.app (A X) ≪≫ Q.mapIso (restrictedChainIso X)

theorem restrictedDerivedIso_inv (X : Nerve) :
    (restrictedDerivedIso X).inv =
      Q.map ((E).map (restrictAlternating.inv.app X)) ≫
        Q.map (mapHomologicalComplexExtendIso R₀ ((A₀).obj X) upN).hom ≫
          (R₀).mapDerivedCategoryFactors.inv.app (A X) := by
  dsimp only [restrictedDerivedIso, restrictedChainIso, Iso.trans_inv, Functor.mapIso_inv,
    Iso.app_inv, Iso.symm_inv]
  exact (congrArg (· ≫ (R₀).mapDerivedCategoryFactors.inv.app (A X))
    (Q.map_comp ((E).map (restrictAlternating.inv.app X))
      (mapHomologicalComplexExtendIso R₀ ((A₀).obj X) upN).hom)).trans (Category.assoc _ _ _)

theorem restrictedDerivedIso_natural {X Y : Nerve} (f : X ⟶ Y) :
    (Res).map (Q.map (Amap f)) ≫ (restrictedDerivedIso Y).hom =
      (restrictedDerivedIso X).hom ≫ Q.map (Amap ((W).map f)) := by
  have h := (R₀).mapDerivedCategoryFactors.hom.naturality (Amap f)
  have e := congrArg Q.map (restrictedChainIso_natural f)
  rw [Functor.map_comp, Functor.map_comp] at e
  dsimp only [restrictedDerivedIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  erw [← Category.assoc, h, Category.assoc, e, Category.assoc]

end Masullo.Complete.EInfinity.AbsoluteTaylor
