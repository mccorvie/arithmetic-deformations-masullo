module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlas_FunctorLaws
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnion_ParamContraction

/-!
# Forgetting both markings

Paper: Complete I.3.5.3.1, pp. 102–103. The base category only records existence of a very small presentation. Its maps are all smooth-ring chart maps, with no condition on generators.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "Qb" => QBase.period c

open Masullo.Complete.EInfinity OperatorDescent
open OperatorDescent.Union

/-- A very small smooth ring with nonzero completed model. -/
structure Unmarked where
  base : smoothZ.FullSubcategory
  frames : Nonempty (VerySmallFrame base.obj)
  good : Nontrivial ((qTarget (.period c)).obj base)

namespace Unmarked

variable {c}

instance : SmallCategory (Unmarked c) where
  Hom X Y := ULift.{1} (X.base ⟶ Y.base)
  id X := ⟨𝟙 X.base⟩
  comp f g := ⟨f.down ≫ g.down⟩
  id_comp f := congrArg ULift.up (Category.id_comp f.down)
  comp_id f := congrArg ULift.up (Category.comp_id f.down)
  assoc f g h := congrArg ULift.up (Category.assoc f.down g.down h.down)

variable (c)

/-- The base smooth ring. -/
@[expose] def baseFunctor : Unmarked c ⥤ smoothZ.FullSubcategory where
  obj x := x.base
  map f := f.down
  map_id _ := rfl
  map_comp _ _ := rfl

end Unmarked

namespace Marked

/-- Forget the lists, keeping the fact that a very small frame exists. -/
@[expose] def forgetLists : Marked c ⥤ Unmarked c where
  obj X := ⟨X.base, ⟨X.frame⟩, X.good⟩
  map a := ⟨a.ring⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forgetLists_faithful : (forgetLists c).Faithful where
  map_injective h := Change.ext (congrArg ULift.down h)

theorem forgetLists_obj (d : Unmarked c) :
    ∃ X, (forgetLists c).obj X = d :=
  ⟨⟨d.base, d.frames.some, ⊥, d.good⟩, rfl⟩

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
