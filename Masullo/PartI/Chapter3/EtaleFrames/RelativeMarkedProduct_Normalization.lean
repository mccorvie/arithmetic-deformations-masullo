module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDerived_Folds
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeSpecialProduct_FormsIso

/-!
# Marking the normalized realization

Paper: Complete I.3.5.5.1, pp. 107–108. A change of coordinates on the entire underlying functor identifies the new marked object with normalized cochains. Its inclusion in alternating cochains is the prescribed marking.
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


open Holim.OrdinalResolution

variable (R) in
/-- Change coordinates on the same realization, naturally on all arrows. -/
@[expose] def reframe : (under) ≅ (under) :=
  realizationMark R ≪≫ (alternatingRealization R).symm

variable (R) in
/-- Normalized coordinates whose inclusion in alternating cochains uses
the actual unit and product of the algebra. -/
@[expose] def normalizedMark : (under) ≅ (N) ⋙ L :=
  reframe R ≪≫ realizedNormalization R

theorem reframe_hom (X : Nerve) :
    (reframe R).hom.app X ≫ (alternatingRealization R).hom.app X =
      (realizationMark R).hom.app X := by
  erw [reframe, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

theorem normalizedMark_inclusion (X : Nerve) :
    (normalizedMark R).hom.app X ≫ (L).map (j X) =
      (realizationMark R).hom.app X := by
  rw [← reframe_hom, alternatingRealization_hom]
  exact Category.assoc _ _ _

theorem normalizedMark_projection (X : Nerve) :
    (realizationMark R).hom.app X ≫ (L).map (p₀ X) =
      (normalizedMark R).hom.app X := by
  erw [← normalizedMark_inclusion, Category.assoc, ← Functor.map_comp, incl_proj,
    CategoryTheory.Functor.map_id, Category.comp_id]

theorem normalizedMark_forms (E : Sm) :
    (realizationMark R).hom.app (Z E) ≫ (formsIso F).hom.app E =
      (normalizedMark R).hom.app (Z E) ≫ (L).map (β E) := by
  erw [← normalizedMark_inclusion, Category.assoc, inclusion_formsIso]
  rfl

end Masullo.Complete.EInfinity.RelativeTaylor.Ordered
