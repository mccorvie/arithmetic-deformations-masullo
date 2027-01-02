module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreRows_Incidence

/-!
# The comparison square on all intersections at once

Paper: Complete I.3.5.3.1, pp. 102–103. The change of fibre is induced from the strict map of diagrams on the receiving atlas.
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


variable (F : Factor ⥤ CochainComplex (ModuleCat.{1} (Ainf c)) ℤ)
local notation "pre(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ N) w
local notation "Dof" A:max => DerivedCategory (Idx A ⥤ N)
local notation "fib" i:max => fibre s i ⋙ incidence s ⋙ F
local notation "over" A:max => factors A ⋙ F

section Change

variable {R : Type} [CommRing R] {I J : Type} [SmallCategory I] [SmallCategory J]
local notation "ModR" => (ModuleCat R : Type 2)
local notation "preR(" w ")" => Functor.obj (Functor.whiskeringLeft _ _ ModR) w

/-- A square on strict complexes induces the corresponding square on the
derived restriction. -/
theorem square_after_restriction (w : J ⥤ I)
    {A B : I ⥤ CochainComplex ModR ℤ} {X Y : J ⥤ CochainComplex ModR ℤ}
    (a : A ⟶ B) (b : X ⟶ Y) (u : w ⋙ A ⟶ X) (v : w ⋙ B ⟶ Y)
    (h : u ≫ b = Functor.whiskerLeft w a ≫ v) :
    ((preR(w)).mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫
      DerivedCategory.Q.map (collectQ.map u)) ≫ DerivedCategory.Q.map (collectQ.map b) =
    (preR(w)).mapDerivedCategory.map (DerivedCategory.Q.map (collectQ.map a)) ≫
      (preR(w)).mapDerivedCategoryFactors.hom.app (collectQ.obj B) ≫
      DerivedCategory.Q.map (collectQ.map v) := by
  have key :
      (preR(w)).mapDerivedCategory.map (DerivedCategory.Q.map (collectQ.map a)) ≫
        (preR(w)).mapDerivedCategoryFactors.hom.app (collectQ.obj B) =
      (preR(w)).mapDerivedCategoryFactors.hom.app (collectQ.obj A) ≫
        DerivedCategory.Q.map (collectQ.map (Functor.whiskerLeft w a)) :=
    (preR(w)).mapDerivedCategoryFactors.hom.naturality (collectQ.map a)
  erw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h,
    Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, key]
  rfl

end Change

/-- The isomorphisms identifying the individual atlas diagrams respect all
transition maps, as maps in the derived category of diagrams. -/
theorem atAtlasIso_square {i j : S} (f : i ⟶ j) :
    atRefinement c s (incidence s ⋙ F) f ≫ (atAtlasIso c s F j).hom =
      (onRefinement c (s.map f)).map (atAtlasIso c s F i).hom ≫
      factorArrow c F (s.map f) :=
  square_after_restriction (pull (s.map f)) (incidenceIso c s F i).hom
    (incidenceIso c s F j).hom (Functor.whiskerRight (fibreChange s f) (incidence s ⋙ F))
    (Functor.whiskerRight (factorChange (s.map f)) F) (incidence_square c s F f)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
