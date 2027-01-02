module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_SiteMarks
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_SiteComparison

/-!
# The site completion arrow after restricting scalars

Paper: Complete I.3.5.1.1, p. 98. Recover the completion of the structure sheaf from the cochains
of the extended tower, prior to lifting the identification to Ŝ.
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

/-- The comparison from the derived sections over Ŝ to the completed
site cohomology over the original base. -/
def siteRestriction : (Res).obj Γ(R) ≅ (ιD).obj (completedSiteCohomology X(R)) :=
  letI := completedCohomologyRestrict_isIso (affineScheme R)
  let e := asIso ((ιD).map (completedCohomologyRestrict (affineScheme R)))
  e

theorem siteRestriction_unit :
    c(R) ≫ (siteRestriction R).hom = d(R) :=
  completionTaylorMap_restrict (affineScheme R)

/-- Identification over ℋ between the two actual endpoints. -/
def siteRestrictedIso : (Res).obj K(R) ≅ (Res).obj Γ(R) :=
  restrictedDerivedIso AA(R) ≪≫ siteOverHabiro R ≪≫ (siteRestriction R).symm

/-- The image of the unit over ℋ under the comparison with Ŝ-cochains. -/
@[expose] def siteCompletionUnit :
    (ιD).obj (cohomology X(R)) ⟶ (Res).obj K(R) :=
  (sc(R)).inv ≫ Q.map (Amap (extendedUnit D(R))) ≫ (restrictedDerivedIso AA(R)).inv

theorem siteRestrictedIso_unit :
    siteCompletionUnit R ≫ (siteRestrictedIso R).hom = c(R) := by
  apply (cancel_mono (siteRestriction R).hom).mp
  erw [siteRestriction_unit R]
  dsimp only [siteCompletionUnit, siteRestrictedIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  erw [siteOverHabiro_unit, Iso.inv_hom_id_assoc]

theorem rigid_endomorphism (f : (Res).obj Γ(R) ⟶ (Res).obj Γ(R))
    (hf : c(R) ≫ f = c(R)) : f = 𝟙 _ := by
  let e := siteRestriction R
  have eq : e.inv ≫ f ≫ e.hom = 𝟙 _ := by
    have h := completedSiteCohomology_isCompletion X(R)
    apply (bijective_precomp_of_taylor_reduction h.2 h.1).injective
    change d(R) ≫ e.inv ≫ f ≫ e.hom = d(R) ≫ 𝟙 _
    have he : c(R) ≫ e.hom = d(R) := siteRestriction_unit R
    erw [← he, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hf, Category.comp_id]
    rfl
  apply (cancel_epi e.inv).mp
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, eq, Category.comp_id, Iso.inv_hom_id]

end Masullo.Complete.EInfinity.AbsoluteTaylor
