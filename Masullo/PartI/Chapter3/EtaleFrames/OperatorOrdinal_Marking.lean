module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Limit
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Read
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Presentation
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDiscrete_Inclusion

/-!
# The standard inclusion on constants

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. The positive-algebra augmentation recovers the canonical inclusion into alternating cochains as an equality of chain maps.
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

local notation "pt" => FintypeCat.of (Fin 1)
variable (B : CommAlgCat.{0} R)

/-- The comparison with alternating cochains respects the chosen degree-zero inclusion. -/
theorem augmentation_insert :
    ((augmentation R).app B).app pt ≫
      (RelativeAlgebra.toAlternating R).app ((C₀).obj B) =
      OperatorDiscrete.read (R := RS) B pt ≫ insertAlgebra B := by
  obtain ⟨o, e, he⟩ := BEDecalage.Residue.alternating_display R
  ext p : 1
  by_cases hp : p = 0
  · subst p
    apply (cancel_mono (insertTerm B).inv).mp
    erw [comp_f, comp_f, OperatorDiscrete.read_zero, insert_zero,
      Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    ext x
    exact read_augmentation B o e he x
  exact ((RelativeAlgebra.discrete R).zero_off B pt p hp).eq_of_src _ _

end Masullo.Complete.EInfinity.OperatorOrdinal
