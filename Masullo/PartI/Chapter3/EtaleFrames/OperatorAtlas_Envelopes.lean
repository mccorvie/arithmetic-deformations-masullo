module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlas_Comparison
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlas_Elements

/-!
# Composing substitutions on the Čech envelopes

Paper: Complete I.3.5.3.1, pp. 102–103. Uniqueness of the map out of the envelope proves strict functoriality for the specified indices.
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
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))
local notation "P₀" => framePolynomial Qb F
local notation "P₁" => framePolynomial Qb G
local notation "P₂" => framePolynomial Qb H
open scoped Simplicial

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
  [d' : SmallEnvelopes (.period c) E' (framePolynomial (.period c) G)]

variable [d'' : SmallEnvelopes (.period c) E'' (framePolynomial (.period c) H)]
local notation "π₀" => Functor.Elements.π (CategoryTheory.Functor.obj (qPoints Qb) (op E)) ⋙
  QTest.forget Qb ⋙ underAlgebras (QBase.P Qb)

local notation "L" => QTest.forget Qb ⋙ underAlgebras (QBase.P Qb)

theorem slotTests_id (m : SimplexCategory) :
    (slotTests c (𝟙 E) F F (IntegralImages.ident F)).app m =
      pointedId (qPoints Qb) (d.env m).test := by
  let y := slotLifts c (𝟙 E) F F (IntegralImages.ident F) m
  refine (muZero_unique (d.env m) y _ ?_).symm
  intro i j
  refine (Prism.Hom.id_apply (d.env m).test.obj.U.right.obj.prism ((d.env m).lift.x i j)).trans ?_
  change (d.env m).lift.x i j = (d.env m).lift.x i (slot (𝟙 E) F F (IntegralImages.ident F) j)
  exact congrArg ((d.env m).lift.x i) (slot_id F j).symm

theorem slotMap_id : slotMap c (𝟙 E) F F (IntegralImages.ident F) = 𝟙 _ := by
  apply NatTrans.ext
  funext m
  exact (congrArg (π₀).map (slotTests_id c F m)).trans ((L).map_id (d.env m).test.obj)

theorem slotTests_comp (h : IntegralImages f F G) (k : IntegralImages g G H) (m : SimplexCategory) :
    pointedComp (qPoints Qb) f g (d.env m).test (d'.env m).test (d''.env m).test
      ((slotTests c f F G h).app m) ((slotTests c g G H k).app m) =
      (slotTests c (f ≫ g) F H (IntegralImages.comp f g F G H h k)).app m := by
  let y := slotLifts c f F G h m
  let z := slotLifts c g G H k m
  let r := muZero (d.env m) y
  let w := muZero (d'.env m) z
  refine muZero_unique (d.env m) (slotLifts c (f ≫ g) F H (IntegralImages.comp f g F G H h k) m) _ ?_
  intro i j
  refine (Prism.Hom.comp_apply w.hom.map.right.hom r.hom.map.right.hom _).trans ?_
  refine (congrArg w.hom.map.right.hom.toRingHom (muZero_apply (d.env m) y i j)).trans ?_
  refine (muZero_apply (d'.env m) z i (slot f F G h j)).trans ?_
  exact congrArg ((d''.env m).lift.x i) (slot_comp f g F G H h k j)

theorem slotMap_comp (h : IntegralImages f F G) (k : IntegralImages g G H) :
    slotMap c f F G h ≫ slotMap c g G H k =
      slotMap c (f ≫ g) F H (IntegralImages.comp f g F G H h k) := by
  apply NatTrans.ext
  funext m
  exact ((L).map_comp ((slotTests c f F G h).app m).hom
    ((slotTests c g G H k).app m).hom).symm.trans
      (congrArg (π₀).map (slotTests_comp c f g F G H h k m))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
