module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeOrdinaryColumn
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeOrdinaryMap
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeTerminal

/-!
# Comparison with the derived terminal projection

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the projection on the complex of a
resolution with the terminal projection in the derived category.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite DerivedCech Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex

attribute [local instance 10000] ProperPullback.directSheafify

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (N : SimplicialObject C) (A : Type 1) [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "forgetSheaf" => sheafToPresheaf J V

open FixedCech DirectComparison.Refinement Stacks.DerivedFunctor
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard frameGrothendieck

variable {D : Type 1} [Category.{0} D] {P₀ : SimplicialObject (D ⥤ C)} {T : D ⥤ C}
    {J A} (d : D)

local notation "Γ" => (sheafToPresheaf J V ⋙ lim)

open GlobalComparison FormalLeg.PushComposition
attribute [local instance] ordinaryLimits ordinaryAdditive

variable {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))} (I : InjectiveModel X)
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F
local notation "R" F:max => Functor.mapDerivedCategory F
local notation "atx" x:max => Functor.obj (CategoryTheory.evaluation (Opposite C) V) (op x)

/-- Computation of the specified projection on a representative. -/
theorem projection_value {x : C} (ht : IsTerminal x) [I.complex.IsKInjective] :
    (eqToIso (RΓ_def J A)).hom.app (Q.obj I.complex) ≫
      (injectiveComputation (Γ) I.complex).inv ≫
      Q.map ((NatTrans.mapHomologicalComplex (projection (J := J) (A := A) x) (up ℤ)).app I.complex) ≫
      (φ (atx x)).inv.app I.presheaves ≫
      (R (atx x)).map (CoverRows.values forgetSheaf I).hom =
    (RΓ J A).map I.iso.hom ≫ (terminalProjection J A ht).hom.app X := by
  rw [(terminalProjection J A ht).hom.naturality, terminalProjection_eq, Iso.trans_hom,
    NatTrans.comp_app, Category.assoc]
  refine congrArg ((eqToIso (RΓ_def J A)).hom.app (Q.obj I.complex) ≫ ·) ?_
  rw [CoverRows.value_eq, Functor.comp_map]
  erw [(R (atx x)).map_comp ((modelUnit forgetSheaf).app I.complex) _, ← cancel_epi
    (injectiveComputation (Γ) I.complex).hom, Iso.hom_inv_id_assoc, ← Category.assoc
      (injectiveComputation (Γ) I.complex).hom]
  have w := terminal_modelUnit (Γ) forgetSheaf (atx x) (terminalMap J A ht) I.complex
  have he : (injectiveComputation (Γ) I.complex).hom = (modelUnit (Γ)).app I.complex := by
    rw [modelUnit_eq, ← complexUnit_injective]
    rfl
  erw [he, w, Category.assoc, Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.CoverRows.Ordinary
