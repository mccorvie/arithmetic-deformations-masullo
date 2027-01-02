module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCovers_Category
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Vertical

/-!
# Projection to all smooth integral algebras

Paper: Complete I.3.5.3.1, pp. 102–103. Lift the morphism universe only, keeping every smooth ring and
every ring map. This puts the base and its marked covers in the same
simplicial universe.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite
namespace Atlas
variable {X Y Z : Atlas}

open Masullo.Complete.EInfinity OperatorDescent OperatorDescent.Union

/-- Forget the covering and the two lists. -/
@[expose] def projection : Atlas ⥤ ULiftHom.{1} smoothZ.FullSubcategory where
  obj X := ULiftHom.objUp X.base
  map f := ⟨f.ring⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Underlying smooth rings, without raising the universe of arrows. -/
@[expose] def underlying : Atlas ⥤ smoothZ.FullSubcategory :=
  projection ⋙ ULiftHom.down

theorem hits (R : ULiftHom.{1} smoothZ.FullSubcategory) :
    ∃ X, projection.obj X = R := ⟨select R.objDown, rfl⟩

theorem projects (f : X ⟶ Y) : projection.map f = ULift.up f.ring := rfl

theorem over_iff (f : X ⟶ Y) :
    OverId projection f ↔ ∃ e : X.base = Y.base, f.ring = eqToHom e := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨congrArg ULiftHom.objDown e, ?_⟩
    have h := congrArg (ULiftHom.down.map) he
    rw [eqToHom_map] at h
    exact h
  · rintro ⟨e, he⟩
    refine ⟨congrArg (ULiftHom.objUp.{1}) e, ?_⟩
    change ULiftHom.up.map f.ring = _
    rw [he, eqToHom_map]
    rfl

end Atlas

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
