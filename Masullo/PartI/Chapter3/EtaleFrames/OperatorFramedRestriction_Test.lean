module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorFramedRestriction_Index

/-!
# The full family of q-crystalline tests

Paper: Complete I.3.5.3.1, pp. 102–103. Naturality of the substitutions is
detected on the maps of the actual envelope rings.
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


open Masullo.ADII.Scholze Masullo.ADII.Higher Masullo.Complete.EInfinity
open Masullo.ADI.Scholze
open scoped Simplicial
attribute [local instance] SplitEnvelope.frameEnvelopes

namespace Principal

namespace Frames

open DerivedCategory PointResolution Masullo.ADII ToricNerve

variable {I : Type} [SmallCategory I] (P : Frames I)
local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "F(" i ")" => CategoryTheory.Functor.obj (qPoints b)
  (op (CategoryTheory.Functor.obj (Frames.rings P) i))
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)

theorem test_ext {d : QBase p} {T U : AsSmall.{1} (QTest d)} (f g : T ⟶ U)
    (h : (AsSmall.down.{0,1,1} ⋙ QTest.forget d ⋙ underAlgebras d.P).map f =
      (AsSmall.down.{0,1,1} ⋙ QTest.forget d ⋙ underAlgebras d.P).map g) : f = g := by
  apply ULift.ext
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (congrArg (fun u => u.hom.toRingHom) h)


/-- The small envelopes as tests, including both simplex operators
and all substitutions in the small diagram. -/
@[expose] def testFamily : I ⥤ AsSmall.{1} SimplexCategory ⥤ AsSmall.{1} (QTest b) where
  obj i := P.index c i ⋙ projection F(i)
  map {i _} f := Functor.whiskerRight (P.indexMap c f) (projection F(i))
  map_id i := by
    apply NatTrans.ext
    funext m
    apply test_ext
    rw [NatTrans.id_app]
    refine Eq.trans ?_ ((AsSmall.down.{0,1,1} ⋙ QTest.forget b ⋙ underAlgebras (QBase.P b)).map_id _).symm
    exact NatTrans.congr_app ((P.nerves c).map_id i) (ULift.down m)
  map_comp {i j k} f g := by
    apply NatTrans.ext
    funext m
    apply test_ext
    refine Eq.trans ?_ ((AsSmall.down.{0,1,1} ⋙ QTest.forget b ⋙ underAlgebras (QBase.P b)).map_comp
      ((Functor.whiskerRight (P.indexMap c f) (projection F(i))).app m)
      ((Functor.whiskerRight (P.indexMap c g) (projection F(j))).app m)).symm
    exact NatTrans.congr_app ((P.nerves c).map_comp f g) (ULift.down m)


end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
