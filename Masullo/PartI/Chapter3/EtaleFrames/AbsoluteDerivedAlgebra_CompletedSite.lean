module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_SiteIdentification
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_MarkedSpan

/-!
# The marked completed site comparison

Paper: Complete I.3.5.1.1, p. 98. The two algebra limits are connected by the actual
Taylor span. Its underlying comparison carries the designated sites' unit to the
designated affine unit.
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

private theorem algebraIsoOfEdge {X Z : Nerve} (f : X ⟶ Z)
    (hf : (arrow f).IsEquivalence) : IsIso (res f) := by
  have := (DSh).property
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mp hf

/-- Equivalence of the completed site and affine algebras through their common limit. -/
def siteAlgebraIso : valA AA(R) ≅ valA Y :=
  have := algebraIsoOfEdge θ (siteToLimit_equivalence R)
  have := algebraIsoOfEdge uA (affine_unit_equivalence R)
  asIso (res θ) ≪≫ (asIso (res uA)).symm

theorem siteAlgebraIso_hom :
    (siteAlgebraIso R).hom ≫ res uA = res θ := by
  have := algebraIsoOfEdge θ (siteToLimit_equivalence R)
  have := algebraIsoOfEdge uA (affine_unit_equivalence R)
  rw [siteAlgebraIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The isomorphism on forgetting algebras and identifying the two ends. -/
def siteComparison : Γ(R) ≅ qOmegaSh.obj R :=
  (siteCompletedIso R).symm ≪≫ (forgetA).mapIso (siteAlgebraIso R) ≪≫ affineUnderlying.app R

private def toAffine : K(R) ⟶ Q.obj (A Y) :=
  (barIso AA(R)).hom ≫ (forgetA).map (siteAlgebraIso R).hom ≫ (barIso Y).inv

private theorem toAffine_limit :
    toAffine R ≫ Q.map (Amap uA) = Q.map (Amap θ) := by
  apply (cancel_mono (barIso (completed hs Y)).hom).mp
  erw [Category.assoc, ← barIso_natural, ← barIso_natural, toAffine, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, siteAlgebraIso_hom]

private theorem siteComparison_cochain :
    (barIso AA(R)).hom ≫ (siteCompletedIso R).hom ≫ (siteComparison R).hom =
      toAffine R ≫ (affineCochainIso R).hom := by
  erw [siteComparison, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, toAffine, ← bar_affine, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc]

theorem siteComparison_mark :
    c(R) ≫ (Res).map (siteComparison R).hom =
      (affineIso R).hom ≫ qOmegaShRestrictUnit.app R := by
  apply (cancel_epi (sc(R)).hom).mp
  erw [← Category.assoc, ← siteCompletedIso_unit R, Category.assoc, Category.assoc,
    ← Functor.map_comp, Category.assoc, siteComparison_cochain]
  exact cochainSpan R (toAffine R) (toAffine_limit R)

/-- Paper: Complete I.3.5.1.1 (c4), p. 98. Marked comparison of the completed
q-crystalline site algebra and the affine algebra over Ŝ. The two equivalences into the
common h-power limit give the indicated isomorphism of algebras in its homotopy category.
The marking identifies its underlying map with the one specified by completion. -/
theorem completed_site_algebra_comparison :
    IsLimitCone (extendedCone D(R)) ∧
    IsLimitCone (powerCone hs Y) ∧
    (arrow θ).IsEquivalence ∧ (arrow uA).IsEquivalence ∧
    (siteAlgebraIso R).hom ≫ res uA = res θ ∧
    mark ≫ (restrictedDerivedIso AA(R)).inv ≫
      (Res).map ((barIso AA(R)).hom ≫ (siteCompletedIso R).hom) =
        (sc(R)).hom ≫ c(R) ∧
    (siteComparison R).hom = (siteCompletedIso R).inv ≫
      (forgetA).map (siteAlgebraIso R).hom ≫ affineUnderlying.hom.app R ∧
    c(R) ≫ (Res).map (siteComparison R).hom =
      (affineIso R).hom ≫ qOmegaShRestrictUnit.app R :=
  ⟨extendedCone_limit D(R), powerCone_limit hs Y, siteToLimit_equivalence R,
    affine_unit_equivalence R, siteAlgebraIso_hom R, siteCompletedIso_unit R,
    by rfl, siteComparison_mark R⟩

end Masullo.Complete.EInfinity.AbsoluteTaylor
