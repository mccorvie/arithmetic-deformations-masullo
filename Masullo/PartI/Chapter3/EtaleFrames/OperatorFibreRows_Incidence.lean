module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreRows_Descent

/-!
# Incidence of a family on each fixed atlas

Paper: Complete I.3.5.3.1, pp. 102–103. Only the chosen refinement of two atlases enters the comparison on their fibres. The identity law for the parameter functor is used before passing to the derived category.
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

/-- The fixed diagram of all the ordered intersections of one atlas. -/
@[expose] def factorValue (A : Atlas) : Dof A :=
  DerivedCategory.Q.obj (collectQ.obj (over A))

/-- The natural map from the restrictions on the parent tuples. -/
@[expose] def factorArrow {A B : Atlas} (f : A ⟶ B) :
    (onRefinement c f).obj (factorValue c F A) ⟶ factorValue c F B :=
  (pre(pull f)).mapDerivedCategoryFactors.hom.app (collectQ.obj (over A)) ≫
    DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (factorChange f) F))

/-- On objects the labels agree definitionally. For the arrows the identity
law for the parameter functor identifies the two maps of factors. -/
def incidenceIso (i : S) : (fib i) ≅ (over (s.obj i)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} u => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact congrArg F.map (Factor.Change.ext (Prod.ext (s.map_id i) rfl)))

theorem incidence_square {i j : S} (f : i ⟶ j) :
    Functor.whiskerRight (fibreChange s f) (incidence s ⋙ F) ≫ (incidenceIso c s F j).hom =
      Functor.whiskerLeft (pull (s.map f)) (incidenceIso c s F i).hom ≫
        Functor.whiskerRight (factorChange (s.map f)) F := by
  apply NatTrans.ext
  funext x
  change F.map ((incidence s).map ((fibreChange s f).app x)) ≫ 𝟙 _ =
    𝟙 _ ≫ F.map ((factorChange (s.map f)).app x)
  rw [Category.comp_id, Category.id_comp]
  rfl

/-- Remove the parameter category from the derived complex of a fibre. -/
@[expose] def atAtlasIso (i : S) :
    atAtlas c s (incidence s ⋙ F) i ≅ factorValue c F (s.obj i) :=
  DerivedCategory.Q.mapIso (collectQ.mapIso (incidenceIso c s F i))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
