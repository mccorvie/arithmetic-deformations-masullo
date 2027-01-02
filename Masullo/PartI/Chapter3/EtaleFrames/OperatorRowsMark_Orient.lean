module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsMark_Components

/-!
# Currying a comparison in the derived category

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the equivalence of diagram categories, then evaluate on the parameter. These operations keep the entire diagram in the other variable.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

namespace Labelled

open DerivedCategory CoherentChange Holim
variable {I J : Type} [SmallCategory I] [SmallCategory J] {R : Type} [CommRing R]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "Curry" => (Functor.curry : ((I × J) ⥤ N) ⥤ (I ⥤ J ⥤ N))
local notation "Rows" => (collectQ (J := J) (V := N) ⋙ DerivedCategory.Q)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "Z" => ComplexShape.up ℤ

/-- Apply the equivalence of diagram categories, then evaluate on the parameter. -/
@[expose] def rowIso {X Y : I × J ⥤ CochainComplex N ℤ}
    (e : Q.obj (collectQ.obj X) ≅ Q.obj (collectQ.obj Y)) :
    (Functor.curry.obj X ⋙ Rows) ≅ (Functor.curry.obj Y ⋙ Rows) := by
  have : (Curry).IsEquivalence :=
    inferInstanceAs ((Functor.currying : (I ⥤ J ⥤ N) ≌ ((I × J) ⥤ N)).inverse.IsEquivalence)
  have : (Curry).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
  let V := derivedEval I (J ⥤ N)
  let a := ((Curry).mapDerivedCategoryFactors.app (collectQ.obj X)).symm ≪≫
    (Curry).mapDerivedCategory.mapIso e ≪≫
    (Curry).mapDerivedCategoryFactors.app (collectQ.obj Y)
  exact ((derivedEvalQ I (J ⥤ N)).app
      (((Curry).mapHomologicalComplex Z).obj (collectQ.obj X))).symm ≪≫
    V.mapIso a ≪≫ (derivedEvalQ I (J ⥤ N)).app
      (((Curry).mapHomologicalComplex Z).obj (collectQ.obj Y))

end Labelled

end Masullo.Complete.EInfinity.CechLimit
