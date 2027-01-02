module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_Coordinates

/-!
# The normalized multiplicative comparison in the derived category

Paper: Complete I.3.5.5.1, pp. 107–108. The two legs of the normalized comparison
recover the given special-fibre isomorphism in the derived category.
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

open CochainComplex.DerivedExtensionScalars
open Masullo.Complete.Relative.BERealization
open SpecialComparison
local notation "Sp" => specialNerve F
local notation "Z" E:max => Functor.obj Sp E
local notation "Ω₀" => (relDeRham R ⋙ L)
local notation "β" E:max => NatTrans.app (specialToForms F) E
local notation "p" E:max => p₀ (Z E)
local notation "i" E:max => j (Z E)

/-- In derived coordinates, invert the inclusion and apply the normalized map. -/
def formsIso : (Sp) ⋙ ((Alt) ⋙ L) ≅ Ω₀ := by
  let f : (Sp) ⋙ ((Alt) ⋙ L) ⟶ Ω₀ :=
    Functor.whiskerRight ((Functor.whiskerLeft (specialModules F)
      (RelativeTotal.projection R)) ≫ specialToForms F) (L)
  have h (E : Sm) : IsIso (f.app E) := by
    have hq : QuasiIso (p E ≫ β E) :=
      quasiIso_comp _ _ (hφ := RelativeTotal.projection_quasiIso _)
        (hφ' := specialToForms_quasiIso F E)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((quasiIso_extendMap_iff (p E ≫ β E) ComplexShape.embeddingUpNat).mpr hq)
  have hi : IsIso f := NatIso.isIso_of_isIso_app f
  exact asIso f

theorem formsIso_hom (E : Sm) :
    (formsIso F).hom.app E = (L).map (p E) ≫ (L).map (β E) := by
  exact (L).map_comp (p E) (β E)

theorem inclusion_formsIso (E : Sm) :
    (L).map (i E) ≫ (formsIso F).hom.app E = (L).map (β E) := by
  erw [formsIso_hom, ← Category.assoc, ← Functor.map_comp, incl_proj,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

theorem alternating_forms (E : Sm) :
    (alternatingRealization R).hom.app (Z E) ≫ (formsIso F).hom.app E =
      (realizedNormalization R).hom.app (Z E) ≫ (L).map (β E) := by
  erw [alternatingRealization_hom, Category.assoc, inclusion_formsIso]
  rfl

theorem formsIso_specialFibre (E : Sm) :
    (relativeDerivedReduction F).hom.app E ≫ (L).map (i E) ≫
      (formsIso F).hom.app E = (specialFibre F).hom.app E := by
  erw [inclusion_formsIso]
  exact canonical_forms F E

end Masullo.Complete.EInfinity.RelativeTaylor.Ordered
