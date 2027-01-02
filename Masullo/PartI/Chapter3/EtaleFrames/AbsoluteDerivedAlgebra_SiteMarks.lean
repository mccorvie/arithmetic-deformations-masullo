module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_SiteArrow
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraCompleted_Units

/-!
# Restriction to the completed structure sheaf

Paper: Complete I.3.5.1.1, p. 98. Restricting the site model over Ŝ to ℋ gives the bar on the
completed entries, with its given map from the uncompleted site.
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
open HabiroFamily (siteFromTower siteFromTower_unit siteUnderlying siteUnderlying_unit)

local notation "AH" => (affineCochains Habiro ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro : Type 1))
local notation "ιD" => DerivedCategory.Plus.ι
local notation "entry" => SiteMultiplication.completed (CrystallineSite.diagram X(R))
local notation "Σq" => SiteMultiplication.bar (entry ⋙ HabiroFamily.Completed.complete)

/-- The marked comparison in cosimplicial ℋ-algebras. -/
def completedRestriction :
    (W).obj AA(R) ≅ Σq :=
  (extendedIdentification D(R)).symm ≪≫ siteFromTower X(R)

open HabiroFamily (taylorNerveUnit taylorNerveUnit_π)

attribute [local instance] restrictionLimits

theorem extendedUnit_eq (X : HN) :
    extendedUnit X = taylorNerveUnit X ≫ (extendedIdentification X).hom := by
  apply (cancel_mono (preservesLimitIso W (extendTower X)).hom).mp
  apply limit.hom_ext
  intro n
  erw [Category.assoc, Category.assoc, preservesLimitIso_hom_π,
    extendedUnit_projection, Category.assoc (taylorNerveUnit X), extendedIdentification_projection,
    ← Category.assoc, taylorNerveUnit_π]
  rfl

theorem completedRestriction_unit :
    extendedUnit D(R) ≫ (completedRestriction R).hom =
      SiteMultiplication.barMap (HabiroFamily.Completed.unit entry) := by
  erw [completedRestriction, extendedUnit_eq, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc, siteFromTower_unit]

/-- The resulting derived object of sections over the original base. -/
def siteOverHabiro :
    Q.obj (A ((W).obj AA(R))) ≅ (ιD).obj (completedSiteCohomology X(R)) :=
  (AH ⋙ Q).mapIso (completedRestriction R) ≪≫
    HabiroFamily.barIso Σq ≪≫ siteUnderlying X(R)

theorem siteOverHabiro_unit :
    Q.map (Amap (extendedUnit D(R))) ≫ (siteOverHabiro R).hom =
      (siteCochains X(R)).hom ≫ (ιD).map (completionMap X(R)) := by
  have e := (AH ⋙ Q).map_comp (extendedUnit D(R)) (completedRestriction R).hom
  rw [completedRestriction_unit] at e
  erw [siteOverHabiro, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    ← e, ← Category.assoc, ← HabiroFamily.barIso_natural, Category.assoc]
  exact siteUnderlying_unit X(R)

end Masullo.Complete.EInfinity.AbsoluteTaylor
