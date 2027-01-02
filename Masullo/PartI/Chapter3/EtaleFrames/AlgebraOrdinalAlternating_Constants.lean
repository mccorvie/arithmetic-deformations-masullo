module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalAlternating_List

/-!
# Multiplication of constant cochains

Paper: Complete I.3.5.5.1, pp. 107–108. The prescribed inclusion of elements in degree zero intertwines the ordinary commutative multiplication and the Alexander–Whitney product, including the unit.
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
local notation "X₀" B:max => CommMon.X (Functor.obj (discrete (RS)) B)
local notation "sn" B:max => singleObjXSelf (ComplexShape.up ℤ) 0 (V B)
variable (B : CommAlgCat.{0} R)

theorem insert_basis (x : B) :
    (basis (R := RS) (M := V B) x).map (insertAlgebra B) =
      Element.mk 0 (Masullo.ADII.Hab.PrimePower.CosimplicialCup.cochain (C B) 0 x) :=
  congrArg (Element.mk 0) (insert_apply B x)

theorem insert_one :
    η[X₀ B] ≫ insertAlgebra B = awUnit (C B) := by
  apply (Element.Generates.unit (RS)).ext
  intro _
  erw [Element.map_comp, discrete_one, insert_basis]
  have h := awUnit_apply (C B) (1 : R)
  rw [one_smul] at h
  exact congrArg (Element.mk 0) h.symm

theorem insert_mul :
    μ[X₀ B] ≫ insertAlgebra B =
      (insertAlgebra B ⊗ₘ insertAlgebra B) ≫ awMap (C B) := by
  apply (basis_generates.pair basis_generates).ext
  rintro ⟨x, y⟩
  erw [Element.map_comp, discrete_mul, insert_basis,
    Element.map_comp, Element.tensor, insert_basis, insert_basis]
  exact congrArg (Element.mk 0)
    (awMap_pure (C B) (i := 0) (j := 0) (n := 0) rfl x y).symm

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
