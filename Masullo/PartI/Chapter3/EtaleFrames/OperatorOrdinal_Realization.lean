module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Limit
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Read

/-!
# The realized constant comparison

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The comparison of the weighted total of a constant diagram with the prescribed discrete functor is natural on the whole category of ordinary algebras.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Higher Masullo.ADII.Scholze
open SSet CAlgEndpoint SectionLimit AlgebraTotalization Holim Holim.OrdinalResolution
open scoped Simplicial

open Masullo.ADIV.PrimeComparison RelativeTower Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.Foundations.ChartSite TauCeti Opposite
attribute [local instance] CategoryTheory.uliftCategory HasDerivedCategory.standard

variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "S" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "AC" => (affineCochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor M)
local notation "W" => RelativeAlgebra.functor R
local notation "E" => ChainAlgebra.evaluation (RS)


local notation "T" => RelativeTower.universal R
local notation "C₀" => (Functor.const Δ : Alg ⥤ S)
local notation "D₀" => (TotalLoc.derivedAlgebras RS)
local notation "D" => (ULift.downFunctor : (ULift Δ : Type 1) ⥤ Δ)
local notation "u" => (TotalLoc.underlying RS)
local notation "r" => realize R

open OperatorConstant OperatorDescent

variable (R)

/-- The augmentation after taking the coherent algebra object. -/
theorem constants_positive :
    Alike (OperatorDiscrete.embed (RS) ≫ OperatorRealization.algebras (RS))
      (nerveMap (C₀) ≫ r) := by
  have := (D₀).property
  let t := Functor.whiskerLeft
    (ULiftHom.down : ULiftHom.{1} (CommAlgCat.{0} R) ⥤ CommAlgCat.{0} R) (augmentation R)
  have h := AlgebraRoof.Family.mapTransformation_equivalence (OperatorRealization.algebras (RS))
    t (fun s => OperatorSingleton.inverts (RS) _ (augmentation_quasi (ULiftHom.down.obj s)))
  refine alike_iff_exists.mpr ?_
  exact equivalent_pre ⟨_, h⟩ (raiseIndex (CommAlgCat.{0} R))

/-- On constant algebras agree with the polynomial resolution. -/
theorem constants :
    Alike (nerveMap (C₀) ≫ r) (DiscreteResolution.toCAlg (RS)) := by
  have := (D₀).property
  exact (constants_positive R).symm.trans (alike_iff_exists.mpr (OperatorDiscrete.discrete_equiv (RS)))

end Masullo.Complete.EInfinity.OperatorOrdinal
