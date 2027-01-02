module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechTotal_Criterion

/-!
# Diagrams of all framed envelopes

Paper: Complete I.3.5.3.1, pp. 102–103. Retain the actual q-PD envelopes on
every tuple of the cover, including a tuple with empty completed intersection.
This presents the algebraic side before making any choice of analytic tower.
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

local notation "RW" => CommRingCat.of (Ainf c)
local notation "Rel" => RelativeAlgebra.functor (Ainf c)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of (Ainf c))

universe v u

/-- A smooth ring diagram with a very small frame at each vertex and
substitution of the integral generators for each arrow. -/
structure Frames (J : Type u) [Category.{v} J] where
  rings : J ⥤ smoothZ.FullSubcategory
  frame : ∀ j, VerySmallFrame (rings.obj j).obj
  images : ∀ {x y : J} (f : x ⟶ y), IntegralImages (rings.map f) (frame x) (frame y)

namespace Frames

variable {J : Type u} [Category.{v} J] (P : Frames J)

/-- The genuine, uncollapsed cosimplicial algebra. -/
@[expose] def nerveAt (j : J) : CosimplicialObject (CommAlgCat.{0} (Ainf c)) :=
  smallNerve Qb (P.rings.obj j) (framePolynomial Qb (P.frame j))

/-- The map obtained by substituting the slots of the frame. -/
@[expose] def along {i j : J} (f : i ⟶ j) : P.nerveAt c i ⟶ P.nerveAt c j :=
  slotMap c (P.rings.map f) (P.frame i) (P.frame j) (P.images f)

theorem slot_congr {i j : J} {f g : P.rings.obj i ⟶ P.rings.obj j}
    (h : IntegralImages f (P.frame i) (P.frame j))
    (k : IntegralImages g (P.frame i) (P.frame j)) (e : f = g) :
    slotMap c f _ _ h = slotMap c g _ _ k := by
  subst g
  rfl

/-- The strict diagram of cosimplicial envelope algebras. -/
@[expose] def nerves : J ⥤ CosimplicialObject (CommAlgCat.{0} (Ainf c)) where
  obj := P.nerveAt c
  map := P.along c
  map_id i := (slot_congr c P (P.images (𝟙 i)) (IntegralImages.ident _) (P.rings.map_id i)).trans
    (slotMap_id c _)
  map_comp f g :=
    (slot_congr c P (P.images (f ≫ g)) (IntegralImages.comp _ _ _ _ _ (P.images f) (P.images g))
      (P.rings.map_comp f g)).trans (slotMap_comp c _ _ _ _ _ (P.images f) (P.images g)).symm

end Frames

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
