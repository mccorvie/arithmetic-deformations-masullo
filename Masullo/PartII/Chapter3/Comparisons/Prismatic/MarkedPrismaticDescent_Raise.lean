module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsPrecision
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Limit
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Limits

/-!
# Raising the index and coefficient universes for diagrams of modules

Paper: Complete Theorem II.3.8.2.1, p. 208. Keep the base ring fixed throughout.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.StringCobar
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard

universe u

variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  (R : Type u) [CommRing R] (e : J ≌ I)

/-- Reindex a small diagram by an equivalence, raising the module universe by one. -/
@[expose] def raiseDiagram :
    (I ⥤ ModuleCat.{u} R) ⥤ J ⥤ ModuleCat.{u + 1} R :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.uliftFunctor.{u + 1,u} R) ⋙
    (Functor.whiskeringLeft _ _ _).obj e.functor

attribute [local instance] uliftCategory

theorem raised_injective (V : I ⥤ ModuleCat.{u} R) (h : Injective V) :
    Injective ((raiseDiagram R e).obj V) := by
  let U : I ≌ ULift.{u + 1} I := CategoryTheory.ULift.equivalence
  let L : J ≌ ULift.{u + 1} I := e.trans U
  have t : Injective (U.inverse ⋙ V) :=
    (U.congrLeft (E := ModuleCat.{u} R)).functor.injective_obj_of_injective h
  have w := lift_injective (U.inverse ⋙ V) t
  exact (L.congrLeft (E := ModuleCat.{u + 1} R)).inverse.injective_obj_of_injective w

end Masullo.ADIV.PrimeComparison.MarkedDescent
