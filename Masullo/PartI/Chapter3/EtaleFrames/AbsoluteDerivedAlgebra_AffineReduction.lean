module

public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Equivalence

/-!
# Normalization and the affine projection

Paper: Complete I.3.5.1.1, p. 98. Fix the normalization by its effect on the normalized elements.
Its inverse in the derived category is the specified inclusion.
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


open Masullo.ADII.Scholze.RelativeTotal
local notation "C" => Affine.commonFunctor
local notation "M" => RelativeAlgebra.modules Sh
local notation "n" X:max => NatTrans.app (Iso.hom (normalizedCoordinates Sh)) X
local notation "m" X:max => NatTrans.app normalizedIso.hom X

private theorem norm_inclusion (X : Nerve) :
    n X ≫ m X ≫ Descent.normalizationInclusion.app X =
      (inclusion Sh).app ((M).obj X) := by
  ext j : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have e := normalizedCoordinates_val X j x
  let y : normalized X j := ((n X).f j) x
  let z : Affine.normalizedTerm X j := ((m X).f j) y
  exact (Descent.normalizationInclusion_apply X j z).trans
    ((normalizedIso_val X j y).trans (e.trans (inclusion_val ((M).obj X) j x).symm))

private theorem cancel_projection {V : Type*} [Category* V] {A B C₀ D : V}
    (p : A ⟶ B) (i : B ⟶ A) (r : B ⟶ C₀) (s : C₀ ⟶ D) (j : D ⟶ A)
    (hr : IsIso r) (hs' : IsIso s) (h : i ≫ p = 𝟙 B) (e : r ≫ s ≫ j = i) :
    j ≫ (p ≫ r) ≫ s = 𝟙 D := by
  apply (cancel_epi (r ≫ s)).mp
  rw [← Category.assoc, Category.assoc r s j, e, Category.assoc p, ← Category.assoc,
    h, Category.id_comp, Category.comp_id]

theorem normalize_section (X : Nerve) :
    Descent.normalizationInclusion.app X ≫ normalizeArrow X ≫ m X =
      𝟙 (Affine.normalize X) := by
  exact cancel_projection ((projection Sh).app ((M).obj X)) ((inclusion Sh).app ((M).obj X))
    (n X) (m X) (Descent.normalizationInclusion.app X)
    ((normalizedCoordinates Sh).app X).isIso_hom (normalizedIso.app X).isIso_hom
    (NatTrans.congr_app (inclusion_projection Sh) ((M).obj X)) (norm_inclusion X)

theorem affineCochainIso_inv (Y : SmoothZ) :
    (affineCochainIso Y).inv =
      qOmegaShIsoCochains.hom.app Y ≫
        (Qℕ).map (Descent.normalizationInclusion.app ((C).obj Y)) := by
  apply (cancel_mono (affineCochainIso Y).hom).mp
  rw [Iso.inv_hom_id, ← bar_affine, barIso_hom, affineUnderlying_hom]
  have e := congrArg (Qℕ).map (normalize_section ((C).obj Y))
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at e
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Category.assoc ((Qℕ).map (normalizeArrow _)),
    ← Category.assoc ((Qℕ).map (Descent.normalizationInclusion.app _)), e,
    Category.id_comp, Iso.hom_inv_id_app]

end Masullo.Complete.EInfinity.AbsoluteTaylor
