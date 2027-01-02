module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreRows_Assemble

/-!
# The Kummer target obtained by descent over single atlases

Paper: Complete I.3.5.3.1, pp. 102–103. A comparison and its refinement square on the full diagram of intersections of a single atlas suffice to mark the target of the integral comparison over every atlas.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Complete.EInfinity CechLimit CechLimit.Labelled
open Principal.Tuple hiding pull pull_id pull_comp
open scoped CategoryTheory.Prod
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
variable {S : Type} [SmallCategory S] (s : S ⥤ Atlas)

local notation "Δ" => SimplexCategory
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "Idx" A:max => (Functor.Elements (TupleSupport.labels (Cover.ι (Atlas.cover A))))ᵒᵖ
local notation "L" i:max => TupleSupport.labels (Cover.ι (Atlas.cover (Functor.obj s i)))



open OperatorEmpty.Boundary
attribute [local instance] Atlas.essentiallySmall
local notation "W" => Ainf c
local notation "M" => (ModuleCat (Ainf c) : Type 1)
local notation "up" => (ModuleCat.uliftFunctor W : M ⥤ N)
local notation "shift" => CategoryTheory.Functor.mapHomologicalComplex (up) (ComplexShape.up ℤ)
local notation "Dof" A:max => DerivedCategory (Idx A ⥤ N)
local notation "global" => Atlas.underlying ⋙ IntegralLift.formalFunctor c

/-- The raised Kummer coefficient diagram on individual factors, with the
specified convention for empty pieces. -/
@[expose] def kummerOnFactors : Factor ⥤ CochainComplex N ℤ :=
  Factor.charts c ⋙ padded (Marked.edgePairs c) ⋙ shift

/-- The Kummer rows over the small model suffice. The comparisons and their
naturality are required in the derived categories of the full tuple diagrams. -/
def targetByFactors
    (D : ∀ A : Atlas, Dof A)
    (r : ∀ {A B : Atlas} (f : A ⟶ B), (onRefinement c f).obj (D A) ⟶ D B)
    (e : ∀ A, factorValue c (kummerOnFactors c) A ≅ D A)
    (m : ∀ A, (global).obj A ≅ (coverDerivedLimit (Idx A) (Ainf c)).obj (D A))
    (change : ∀ {A B : Atlas} (f : A ⟶ B), factorArrow c (kummerOnFactors c) f ≫ (e B).hom =
      (onRefinement c f).map (e A).hom ≫ r f)
    (descend : ∀ {A B : Atlas} (f : A ⟶ B),
      (global).map f ≫ (m B).hom = (m A).hom ≫
        (coverDerivedLimitPull (Ainf c) (pull f)).app (D A) ≫
          (coverDerivedLimit (Idx B) (Ainf c)).map (r f)) :
    targetTotal c ≅ (global) :=
  markByKummer c
    (byFactors c Atlas.models (kummerOnFactors c) (global) D r e m change descend)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
