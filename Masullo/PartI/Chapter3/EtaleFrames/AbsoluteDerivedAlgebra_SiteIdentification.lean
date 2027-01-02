module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_SiteRestriction
import Masullo.ForMathlib.Algebra.Homology.DerivedCategory.CompleteRestrictScalars
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# The site algebra has the named derived sections

Paper: Complete I.3.5.1.1, p. 98. Lift the identification of the completed site after restriction by the
universal property of the actual completed cohomology of the q-crystalline site.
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

theorem site_complete : IsDerivedComplete (Ideal.span {hs}) K(R) := by
  have hc := IsDerivedCompleteAt.of_restrictScalars_iso taylor K(R)
    (siteRestrictedIso R ≪≫ siteRestriction R) (completedSiteCohomology_isCompletion X(R)).1
  rwa [taylor_algebraMap] at hc

private theorem restriction_detects {K L : DerivedCategory (ModuleCat.{0} Sh)} (f : K ⟶ L)
    (hf : IsIso ((Res).map f)) : IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro n
  have := ((R₀).isIso_mapDerivedCategory_map_iff f).mp hf n
  exact isIso_of_reflects_iso _ (R₀)

theorem site_iso_exists :
    ∃ e : Γ(R) ≅ K(R), (Res).map e.hom = (siteRestrictedIso R).inv := by
  obtain ⟨g, hg⟩ := (completedCohomology_isCompletion (affineScheme R) K(R)
    (site_complete R)).surjective (siteCompletionUnit R)
  change c(R) ≫ (Res).map g = siteCompletionUnit R at hg
  have hc : (Res).map g ≫ (siteRestrictedIso R).hom = 𝟙 _ := by
    apply rigid_endomorphism
    erw [← Category.assoc, hg, siteRestrictedIso_unit]
  have he : (Res).map g = (siteRestrictedIso R).inv := by
    apply (cancel_mono (siteRestrictedIso R).hom).mp
    rw [hc, Iso.inv_hom_id]
  have hi : IsIso ((Res).map g) := he.symm ▸ (siteRestrictedIso R).isIso_inv
  have := restriction_detects g hi
  exact ⟨asIso g, he⟩

/-- The alternating model of the site, as a derived Ŝ-module. -/
def siteCochainIso : K(R) ≅ Γ(R) := (site_iso_exists R).choose.symm

theorem siteCochainIso_marked :
    (Res).map (siteCochainIso R).hom = (siteRestrictedIso R).hom := by
  apply (cancel_epi (siteRestrictedIso R).inv).mp
  have e : (Res).map (siteCochainIso R).inv = (siteRestrictedIso R).inv :=
    (site_iso_exists R).choose_spec
  rw [Iso.inv_hom_id, ← e, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- The underlying object of the independently constructed completed site algebra. -/
def siteCompletedIso : (forgetA).obj (valA AA(R)) ≅ Γ(R) :=
  (barIso AA(R)).symm ≪≫ siteCochainIso R

theorem siteCompletedIso_unit :
    Q.map (Amap (extendedUnit D(R))) ≫ (restrictedDerivedIso AA(R)).inv ≫
      (Res).map ((barIso AA(R)).hom ≫ (siteCompletedIso R).hom) =
      (sc(R)).hom ≫ c(R) := by
  have h := siteRestrictedIso_unit R
  apply (cancel_epi (sc(R)).inv).mp
  erw [siteCompletedIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
    siteCochainIso_marked, Iso.inv_hom_id_assoc]
  dsimp only [siteCompletionUnit] at h
  simp only [Category.assoc] at h
  exact h

end Masullo.Complete.EInfinity.AbsoluteTaylor
