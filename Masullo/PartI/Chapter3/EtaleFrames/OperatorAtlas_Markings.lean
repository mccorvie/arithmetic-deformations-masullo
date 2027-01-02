module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlas_Envelopes

/-!
# Marked charts for the period comparison

Paper: Complete I.3.5.3.1, pp. 102–103. The source remembers the integral generators, the target the finite list of completed units. A morphism preserves both lists. Empty completed charts require a separate zero object.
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

/-- A nonempty completed chart with both sets of units. -/
structure Marked where
  base : smoothZ.FullSubcategory
  frame : VerySmallFrame base.obj
  units : Set.Ici (frame.completedUnits (.period c))
  good : Nontrivial ((qTarget (.period c)).obj base)

namespace Marked

variable {c}


/-- Changing both lists over a map of smooth rings. -/
@[ext] structure Change (X Y : Marked c) : Type 1 where
  ring : X.base ⟶ Y.base
  integral : IntegralImages ring X.frame Y.frame
  completed : Carries c ring X.frame Y.frame X.units Y.units

instance : SmallCategory (Marked c) where
  Hom X Y := Change X Y
  id X := ⟨𝟙 _, IntegralImages.ident X.frame, Carries.refl c X.frame X.units⟩
  comp {X Y Z} a b := ⟨a.ring ≫ b.ring,
    IntegralImages.comp _ _ _ _ _ a.integral b.integral,
    Carries.trans c _ _ _ _ _ _ _ _ a.completed b.completed⟩
  id_comp f := Change.ext (Category.id_comp f.ring)
  comp_id f := Change.ext (Category.comp_id f.ring)
  assoc f g h := Change.ext (Category.assoc f.ring g.ring h.ring)

variable (c)

/-- The smooth base chart, without either list. -/
@[expose] def baseFunctor : Marked c ⥤ smoothZ.FullSubcategory where
  obj X := X.base
  map f := f.ring
  map_id _ := rfl
  map_comp _ _ := rfl

theorem faithful : (baseFunctor c).Faithful where
  map_injective h := Change.ext h

/-- Every very small nonempty completed chart has a marking. -/
@[expose] def initialList {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    [h : Nontrivial ((qTarget (.period c)).obj E)] : Marked c :=
  ⟨E, F, ⊥, h⟩

end Marked

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
