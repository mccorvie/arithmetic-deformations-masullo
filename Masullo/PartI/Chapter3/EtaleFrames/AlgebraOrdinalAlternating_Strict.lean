module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalAlternating_List

/-!
# Ordered products and the strict resolution

Paper: Complete I.3.5.5.1, pp. 107–108. A map preserving the unit and the binary operation identifies every ordered fibre product. The source is the same tuple of flat replacements on both sides.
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

theorem orderedAW_strict (B : S) (D : CommMon Flat)
    (f : D.X.obj ⟶ A B) (h₀ : η[D.X].hom ≫ f = awUnit B)
    (h₂ : μ[D.X].hom ≫ f = (f ⊗ₘ f) ≫ awMap B)
    {K : Flat} (h : K ⟶ D.X) (u : K ⟶ rep B)
    (hu : u.hom ≫ aug B = h.hom ≫ f) (l : List I) :
    (listTensorMap (fun _ ↦ u) l).hom ≫ orderedAW B l =
      (listTensorMap (fun _ ↦ h) l).hom ≫ (strictFibreProduct D l).hom ≫ f := by
  induction l with
  | nil =>
    rw [listTensorMap_nil, listTensorMap_nil, orderedAW, strictFibreProduct_nil, h₀]
  | cons i l ih =>
    cases l with
    | nil =>
      have hs : strictFibreProduct D [i] = (ρ_ D.X).hom := by
        rw [strictFibreProduct_cons, strictFibreProduct_nil, MonObj.mul_one]
      rw [listTensorMap_cons, listTensorMap_cons, listTensorMap_nil, listTensorMap_nil,
        orderedAW, hs]
      change (u.hom ⊗ₘ 𝟙 (𝟙_ Ch)) ≫ (ρ_ _).hom ≫ _ =
        (h.hom ⊗ₘ 𝟙 (𝟙_ Ch)) ≫ (ρ_ _).hom ≫ _
      rw [tensorHom_id, tensorHom_id, rightUnitor_naturality_assoc,
        rightUnitor_naturality_assoc, hu]
    | cons j l =>
      conv_rhs => rw [listTensorMap_cons]
      rw [listTensorMap_cons, orderedAW, strictFibreProduct_cons]
      let v := (listTensorMap (fun _ ↦ h) (j :: l)).hom
      let t := (strictFibreProduct D (j :: l)).hom
      change (u.hom ⊗ₘ (listTensorMap (fun _ ↦ u) (j :: l)).hom) ≫ _ =
        (h.hom ⊗ₘ v) ≫ (D.X.obj ◁ t ≫ μ[D.X].hom) ≫ f
      rw [← Category.assoc, tensorHom_comp_tensorHom, hu, ih, Category.assoc,
        h₂, ← Category.assoc (D.X.obj ◁ t), whiskerLeft_comp_tensorHom,
        ← Category.assoc (h.hom ⊗ₘ v), tensorHom_comp_tensorHom]

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
