module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalConstants_Every
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.CosimplicialCup

/-!
# Products on ordered flat inputs

Paper: Complete I.3.5.5.1, pp. 107–108. The order in the fibre of the active map specifies the iterated Alexander–Whitney product. A singleton removes the trailing tensor unit.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory MonoidalCategory HomologicalComplex
open TauCeti CAlgEndpoint CategoryOfOperators DiscreteResolution
open AlgebraTotalization RelativeTower Masullo.ADIV.PrimeComparison Masullo.ADII.Higher
open Masullo.ADII.Hab.PrimePower.CosimplicialCup Masullo.Foundations.ChartSite
open scoped Simplicial MonObj
attribute [local instance] CategoryTheory.uliftCategory HasDerivedCategory.standard
attribute [local instance high] resolutionFlatBraided

variable {R : Type} [CommRing R] {I : Type}
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "rep" B:max => Functor.obj (flatReplacement R) (A B)
local notation "aug" B:max => NatTrans.app (flatAugmentation R) (A B)

/-- Iterated Alexander–Whitney product on the ordered fibre. -/
@[expose] def orderedAW (B : S) (l : List I) :
    (listTensor (fun _ ↦ rep B) l).obj ⟶ A B :=
  match l with
  | [] => awUnit B
  | [_] => (ρ_ (rep B).obj).hom ≫ aug B
  | _ :: j :: l => (aug B ⊗ₘ orderedAW B (j :: l)) ≫ awMap B

theorem orderedAW_natural {B C : S} (f : B ⟶ C) (l : List I) :
    (listTensorMap (fun _ ↦ (flatReplacement R).map (Amap f)) l).hom ≫ orderedAW C l =
      orderedAW B l ≫ Amap f := by
  have h : ((flatReplacement R).map (Amap f)).hom ≫ aug C =
      aug B ≫ Amap f := (flatAugmentation R).naturality _
  induction l with
  | nil =>
    rw [listTensorMap_nil, orderedAW, orderedAW]
    exact (Category.id_comp _).trans (awUnit_map f).symm
  | cons i l ih =>
    cases l with
    | nil =>
      rw [listTensorMap_cons, listTensorMap_nil, orderedAW, orderedAW]
      change (((flatReplacement R).map (Amap f)).hom ⊗ₘ 𝟙 (𝟙_ Ch)) ≫ _ = _
      rw [← Category.assoc, tensorHom_id, rightUnitor_naturality, Category.assoc, h,
        Category.assoc]
    | cons j l =>
      rw [listTensorMap_cons, orderedAW, orderedAW]
      change (((flatReplacement R).map (Amap f)).hom ⊗ₘ
        (listTensorMap (fun _ ↦ (flatReplacement R).map (Amap f)) (j :: l)).hom) ≫ _ = _
      rw [← Category.assoc, tensorHom_comp_tensorHom, h, ih, ← tensorHom_comp_tensorHom,
        Category.assoc, Category.assoc, awMap_map]

theorem orderedAW_pair (B : S) (i j : I) :
    ((rep B).obj ◁ (ρ_ (rep B).obj).inv) ≫ orderedAW B [i,j] =
      (aug B ⊗ₘ aug B) ≫ awMap B := by
  rw [orderedAW, orderedAW]
  erw [whiskerLeft_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
