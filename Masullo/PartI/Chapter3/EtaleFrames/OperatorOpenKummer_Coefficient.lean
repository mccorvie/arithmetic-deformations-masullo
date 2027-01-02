module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAugmentDouble
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenNerve_Values
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAugmentTotal

/-!
# The coefficient change on the actual powers

Paper: Complete I.3.5.3.1, pp. 102–103. The unit of sheafification only needs to be invertible on the terms of the Čech nerve. This allows us to apply the comparison on sheaves to the presheaf representative.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open DerivedCech Simplicial AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard

namespace CoverRows

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {A : Type 1} [CommRing A]
local notation "V" => (ModuleCat A : Type 2)
local notation "Ch" B:max => CochainComplex B ℤ
local notation "sing" B:max => HomologicalComplex.single B (ComplexShape.up ℤ) 0
local notation "emb" => ComplexShape.embeddingUpNat


open scoped Simplicial
open HomologicalComplex
variable {B : Type 1} [Category.{0} B]

open FixedCech ComplexShape
attribute [local instance 2000] frameSheafify frameGrothendieck
variable (N : SimplicialObject C) {J : GrothendieckTopology C}
local notation "P" => (Cᵒᵖ ⥤ V)
local notation "S" => Sheaf J V
local notation "ch" F:max => CategoryTheory.Functor.mapHomologicalComplex F (up ℤ)
local notation "tot" => HomologicalComplex₂.totalFunctor V (up ℤ) (up ℤ) (up ℤ)
local notation "rows" => FixedCech.cech J (Functor.rightOp N) A ⋙ embeddingUpNat.extendFunctor V
local notation "read" => Ordinary.evaluate N A
local notation "forgetSheaf" => sheafToPresheaf J V
variable {M : Cᵒᵖ ⥤ ModuleCat.{1} A} {L : Sheaf J (ModuleCat.{1} A)}
  {K : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ}
  (v : M ⟶ L.obj) (g : (single _ (up ℤ) 0).obj L ⟶ K)

private theorem valuesSingle_iso (hv : ∀ n, IsIso (v.app (N.rightOp.obj n))) :
    IsIso ((read).map ((sing P).map v)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_
  let F := (CategoryTheory.evaluation Cᵒᵖ V).obj (N.rightOp.obj n)
  have : IsIso (F.map v) := hv n
  exact (NatIso.isIso_map_iff (singleMapHomologicalComplex F (up ℤ) 0) v).mpr
    ((sing V).map_isIso (F.map v))

theorem values_lift (hv : ∀ n, IsIso (v.app (N.rightOp.obj n)))
    {H : Type*} [Category* H] (W : DerivedCategory V ⥤ H) :
    IsIso (W.map (Q.map (cechTotal.map (nerveValuesMap N ((sing P).map v ≫ presheafLift g))))) ↔
      IsIso (W.map (Q.map ((ch (rows) ⋙ tot).map g))) := by
  let F := (read) ⋙ cechTotal ⋙ Q ⋙ W
  have hi := valuesSingle_iso N v hv
  change IsIso (F.map ((sing P).map v ≫ presheafLift g)) ↔ _
  have hu : IsIso (F.map ((sing P).map v)) :=
    (cechTotal ⋙ Q ⋙ W).map_isIso ((read).map ((sing P).map v))
  rw [F.map_comp, isIso_comp_left_iff, Ordinary.lift_eq, F.map_comp, isIso_comp_left_iff]
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight (Ordinary.comparison J N A) (Q ⋙ W)) g).symm

end CoverRows

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
