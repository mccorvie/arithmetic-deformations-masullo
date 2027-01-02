module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Multiplicative
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_SpecialLimits

/-!
# Normalization and the coherent realization

Paper: Complete I.3.5.5.1, pp. 107–108. In the derived category the inclusion of
normalized cochains is inverse to the specified normalization projection.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.RelativeTaylor.Ordered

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


local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "ι" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "L" => (ι ⋙ Q)
local notation "k" => (CommRingCat.of R)
local notation "under" => (diagram (realize R) ⋙ algebraToDerived k)
local notation "N" => RelativeAlgebra.cochains R
local notation "Alt" => affineCochains R
local notation "M" Z:max => Functor.obj (RelativeAlgebra.modules R) Z
local notation "j" Z:max => NatTrans.app (RelativeTotal.inclusion R) (M Z)
local notation "p₀" Z:max => NatTrans.app (RelativeTotal.projection R) (M Z)

theorem incl_proj (Z : Nerve) : j Z ≫ p₀ Z = 𝟙 _ :=
  NatTrans.congr_app (RelativeTotal.inclusion_projection R) (M Z)

theorem incl_normalize (Z : Nerve) :
    j Z ≫ normalizeArrow Z = (normalizedCoordinates R).hom.app Z := by
  unfold normalizeArrow
  erw [← Category.assoc, incl_proj, Category.id_comp]

variable (R) in
/-- From the coherent realization to the full alternating complex. -/
def alternatingRealization :
    (under) ≅ (Alt) ⋙ L := by
  let m : (N) ⋙ L ⟶ (Alt) ⋙ L := Functor.whiskerRight
    (Functor.whiskerLeft (RelativeAlgebra.modules R) (RelativeTotal.inclusion R)) (L)
  have hi : IsIso m := by
    have h (Z : Nerve) : IsIso (m.app Z) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
        ((quasiIso_extendMap_iff (j Z) ComplexShape.embeddingUpNat).mpr
          (RelativeTotal.inclusion_quasiIso (M Z)))
    exact NatIso.isIso_of_isIso_app m
  exact realizedNormalization R ≪≫ asIso m

theorem alternatingRealization_hom (Z : Nerve) :
    (alternatingRealization R).hom.app Z =
      (realizedNormalization R).hom.app Z ≫ (L).map (j Z) := by exact Eq.refl _

theorem alternatingRealization_normalize (Z : Nerve) :
    (alternatingRealization R).hom.app Z ≫ (L).map (normalizeArrow Z) =
      (realizeIso R).hom.app Z := by
  erw [alternatingRealization_hom, Category.assoc, ← Functor.map_comp, incl_normalize,
    realizedNormalization_hom]
  erw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

theorem inclusion_inverse (Z : Nerve) :
    (L).map (p₀ Z) ≫ (L).map (j Z) = 𝟙 _ := by
  have hi : IsIso ((L).map (j Z)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_extendMap_iff (j Z) ComplexShape.embeddingUpNat).mpr
        (RelativeTotal.inclusion_quasiIso (M Z)))
  erw [← cancel_epi ((L).map (j Z)), ← Category.assoc, ← Functor.map_comp, incl_proj,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end Masullo.Complete.EInfinity.RelativeTaylor.Ordered
