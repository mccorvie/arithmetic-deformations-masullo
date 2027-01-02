module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFibreRows_Change

/-!
# Assembly from the comparisons of single atlases

Paper: Complete I.3.5.3.1, pp. 102–103. Factorwise descent is used after deriving the diagrams, so the compatibility hypothesis is a square on the receiving atlas.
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

/-- Assemble the comparison by changing from the common incidence category
to the diagram of each atlas separately. -/
def byFactors (T : Atlas ⥤ DerivedCategory N)
    (D : ∀ A : Atlas, Dof A)
    (r : ∀ {A B : Atlas} (f : A ⟶ B), (onRefinement c f).obj (D A) ⟶ D B)
    (e : ∀ A, factorValue c F A ≅ D A)
    (m : ∀ A, T.obj A ≅ (coverDerivedLimit (Idx A) (Ainf c)).obj (D A))
    (change : ∀ {A B : Atlas} (f : A ⟶ B), factorArrow c F f ≫ (e B).hom =
      (onRefinement c f).map (e A).hom ≫ r f)
    (descend : ∀ {A B : Atlas} (f : A ⟶ B),
      T.map f ≫ (m B).hom = (m A).hom ≫
        (coverDerivedLimitPull (Ainf c) (pull f)).app (D A) ≫
          (coverDerivedLimit (Idx B) (Ainf c)).map (r f)) :
    readLabelled c s (incidence s ⋙ F) ≅ s ⋙ T :=
  readByDescent c s (incidence s ⋙ F) (s ⋙ T) (fun i => D (s.obj i))
    (fun {_ _} f => r (s.map f)) (fun i => atAtlasIso c s F i ≪≫ e (s.obj i))
    (fun i => m (s.obj i))
    (fun {_ _} f => by
      simp only [Iso.trans_hom, Functor.map_comp]
      erw [← Category.assoc, atAtlasIso_square, Category.assoc, change, Category.assoc]
      rfl)
    (fun {_ _} f => descend (s.map f))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.AtlasOpens
