module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePickedMap

/-!
# Sections at a terminal index

Paper: Complete I.3.5.3.1, pp. 102–103. The evaluation of sections on a diagram at a
terminal open is identified with global sections by the specified terminal projection.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory CategoryTheory.Limits Opposite DerivedCech Simplicial AlgebraicTopology
open ComplexShape HomologicalComplex

attribute [local instance 10000] ProperPullback.directSheafify

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  (N : SimplicialObject C) (A : Type 1) [CommRing A]

local notation "V" => (ModuleCat A : Type 2)
local notation "S" => Sheaf J V
local notation "forgetSheaf" => sheafToPresheaf J V

open FixedCech DirectComparison.Refinement Stacks.DerivedFunctor
open DerivedCategory (Q)
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard frameGrothendieck

variable {D : Type 1} [Category.{0} D] {P₀ : SimplicialObject (D ⥤ C)} {T : D ⥤ C}
    {J A} (d : D)

open GlobalComparison
variable {I : Type} [SmallCategory I] (x : I ⥤ Cᵒᵖ) (i : I)
local notation "ρ" t:max => Functor.obj (Functor.whiskeringLeft _ _ V) t
local notation "ev" => Functor.obj (CategoryTheory.evaluation I V) i
local notation "D₀" F:max => Functor.mapDerivedCategory F
local notation "cmp" F:max G:max => Functor.mapDerivedCategoryCompIso F G
local notation "T₀" => totalRightDerived forgetSheaf

variable (J A) in
/-- Evaluate a diagram on a terminal open by the actual projection. -/
@[expose] def atTop (ht : IsTerminal (x.obj i).unop) :
    sectionsOn A J x ⋙ D₀ ev ≅ RΓ J A :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (T₀) (cmp (ρ x) ev) ≪≫
    (terminalProjection J A ht).symm

theorem atTop_hom (ht : IsTerminal (x.obj i).unop) (X : DerivedCategory S) :
    (atTop J A x i ht).hom.app X =
      (cmp (ρ x) ev).hom.app ((T₀).obj X) ≫ (terminalProjection J A ht).inv.app X := by
  exact Category.id_comp ((cmp (ρ x) ev).hom.app ((T₀).obj X) ≫ (terminalProjection J A ht).inv.app X)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
