module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Values
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalDetection_Post

/-!
# The simultaneous ordinal-sum diagram

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. After evaluating at any input the single cone is the image of the ordinal-sum cone, including its mixed simplices.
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

open MonoidalClosed

variable (R)

/-- Apply the second-block inclusion simultaneously. -/
@[expose] def inclusions : inputs R ⋙ Functor.const Δ ⟶ OrdinalResolution.family R where
  app Z := (source Z).π
  naturality _ _ f := NatTrans.ext (funext (source_map _ f))

theorem cones_left :
    apexFunctor (cones (inclusions R) (r)) = r := by
  rw [cones_apex]
  exact Category.id_comp _

theorem cones_limit (Z : SimplexCategory ⥤ CommAlgCat.{0} R) :
    IsLimitCone (cones (inclusions R) (r) ≫ evalAt (nerveEquiv.symm Z) (D₀).obj) := by
  rw [cones_at, ← Category.assoc, strict_post]
  exact weighted_limit Z

theorem levels_alike :
    Alike (families (OrdinalResolution.family R ⋙ (Functor.whiskeringLeft _ _ _).obj D) (r))
      (families (AlgebraTotalization.levels (R := RS) (inputs R)) (nerveMap (C₀) ≫ r)) := by
  have := (D₀).property
  refine (on_levels (r) (levelComparison R) (front_equiv (R := R))).symm.trans ?_
  exact Alike.refl _

end Masullo.Complete.EInfinity.OperatorOrdinal
