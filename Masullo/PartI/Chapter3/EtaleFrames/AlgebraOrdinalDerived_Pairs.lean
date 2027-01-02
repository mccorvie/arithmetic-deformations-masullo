module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalRealized_Formula

/-!
# Alexander–Whitney on the derived tensor product

Paper: Complete I.3.5.5.1, pp. 107–108. The comparison on a pair of resolved inputs evaluates the derived product. It depends only on the ordered inputs.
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

open CochainComplex.DerivedTensor
local notation "L" => (DerivedCategory.Q : Ch ⥤ DerivedCategory (ModuleCat R : Type 1))
local notation "Sources" B:max l:max => Functor.obj (L)
  (ObjectProperty.FullSubcategory.obj (listTensor (fun _ ↦ rep B) l))
local notation "dt" => DerivedTensorProduct.tensor (canonicalDerivedTensorProduct R)
local notation "two" B:max => Functor.obj (Functor.obj (dt) (Functor.obj (L) (A B))) (Functor.obj (L) (A B))


/-- On one input, remove the right unit and augment. -/
@[expose] def singleInput (B : S) (i : I) :
    (Sources B [i]) ≅ (L).obj (A B) :=
  have : QuasiIso (aug B) := flatAugmentation_quasiIso R _
  (L).mapIso (ρ_ (rep B).obj) ≪≫ asIso ((L).map (aug B))

theorem singleInput_hom (B : S) (i : I) :
    (singleInput B i).hom = (L).map (orderedAW B [i]) := by
  rw [orderedAW, CategoryTheory.Functor.map_comp]
  rfl

/-- The tensor comparison on K-flat inputs, with the trailing unit removed. -/
@[expose] def pairInput (B : S) (i j : I) :
    (Sources B [i,j]) ≅ (two B) :=
  have : QuasiIso (aug B) := flatAugmentation_quasiIso R _
  (L).mapIso (whiskerLeftIso (rep B).obj (ρ_ (rep B).obj)) ≪≫
    ((canonicalDerivedTensorProduct R).comparison (rep B).obj (rep B).obj
      (rep B).property (rep B).property).symm ≪≫
    asIso (tensorMap ((L).map (aug B)) ((L).map (aug B)))

theorem pairInput_cupD (B : S) (i j : I) :
    (pairInput B i j).inv ≫ (L).map (orderedAW B [i,j]) = cupD B := by
  have : QuasiIso (aug B) := flatAugmentation_quasiIso R _
  rw [cupD_eq_of_resolutions B (aug B) (aug B) (rep B).property (rep B).property,
    ← orderedAW_pair B i j, CategoryTheory.Functor.map_comp]
  simp only [pairInput, Iso.trans_inv, Iso.symm_inv, asIso_inv, Functor.mapIso_inv,
    Category.assoc]
  rfl


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
