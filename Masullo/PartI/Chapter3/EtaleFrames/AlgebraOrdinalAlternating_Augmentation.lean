module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalAlternating_Constants

/-!
# The augmentation to constant cochains is multiplicative

Paper: Complete I.3.5.5.1, pp. 107–108. Use the actual augmentation from the commutative flat resolution followed by inclusion into degree zero.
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

open InjectionBar
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ S)
local notation "C" B:max => Functor.obj (C₀) B
local notation "V" B:max => Functor.obj (DiscreteResolution.underlying (RS)) B
local notation "D₀" => (DiscreteResolution.underlying (RS) ⋙ degreeZero (RS))
local notation "D" B:max => Functor.obj (resolution (RS)) B
local notation "sn" B:max => singleObjXSelf (ComplexShape.up ℤ) 0 (V B)
variable (B : CommAlgCat.{0} R)

local notation "u₀" => NatTrans.app (augmentation (RS)) B ≫ insertAlgebra B

theorem resolve_unit : η[(D B).X].hom ≫ (u₀) = awUnit (C B) := by
  erw [← Category.assoc, augmentation_one]
  exact insert_one B

private theorem composition_product {K L N : Ch}
    {u : K ⟶ L} {v : L ⟶ N} {k : K ⊗ K ⟶ K} {l : L ⊗ L ⟶ L} {n : N ⊗ N ⟶ N}
    (h : k ≫ u = (u ⊗ₘ u) ≫ l) (h' : l ≫ v = (v ⊗ₘ v) ≫ n) :
    k ≫ u ≫ v = ((u ≫ v) ⊗ₘ (u ≫ v)) ≫ n := by
  rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc, tensorHom_comp_tensorHom]

theorem resolve_product :
    μ[(D B).X].hom ≫ (u₀) = ((u₀) ⊗ₘ (u₀)) ≫ awMap (C B) :=
  composition_product (R := R) (K := (D B).X.obj) (L := ((discrete (RS)).obj B).X)
    (N := A (C B)) (u := (augmentation (RS)).app B) (v := insertAlgebra B)
    (k := μ[(D B).X].hom) (l := μ[((discrete (RS)).obj B).X]) (n := awMap (C B))
    (augmentation_mul (R := RS) B) (insert_mul B)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
