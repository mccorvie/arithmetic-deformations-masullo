module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Coordinates

/-!
# Comparison of the two actual q-PD envelopes

Paper: Complete I.3.5.3.1–2, pp. 102–104. Pull the specified generators from one polynomial presentation into the other, functorially in the simplex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t


local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))
local notation "Mod₀" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E)
local notation "Mod₁" => CommAlgCat.carrier (CategoryTheory.Functor.obj R E')
local notation "Cₛ" => Completed c b U
local notation "Cₜ" => Completed c b' V
local notation "Wₛ" => WittVector q (PreTilt Cₛ q)
local notation "Wₜ" => WittVector q (PreTilt Cₜ q)
local notation "Gₛ" => gamma q (Finset.card (Subtype.val s)) O
local notation "Gₜ" => gamma q (Finset.card (Subtype.val t)) O
local notation "P₀" => framePolynomial Qb F
local notation "Dₛ" => normalizedPoint c F s
local notation "Dₜ" => normalizedPoint c G t
local notation "vₜ" => RingHom.comp (modelToTower c G t)
  (AlgHom.toRingHom (CommAlgCat.Hom.hom (CategoryTheory.Functor.map R f)))


local notation "P₁" => framePolynomial Qb G
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
open scoped Simplicial
variable {m n : SimplexCategory}

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]
  [d' : SmallEnvelopes (.period c) E' (framePolynomial (.period c) G)]

local notation "N" => smallNerve Qb E P₀
local notation "N'" => smallNerve Qb E' P₁
local notation "T" => SmallEnvelopes.tests Qb E P₀
local notation "T'" => SmallEnvelopes.tests Qb E' P₁

/-- Lifts of the source coordinates on the target envelope. -/
@[expose] def targetLifts (h : PreservesGenerators c f F G) (m : SimplexCategory) :
    QLifts Qb E P₀ m ((pull).obj (d'.env m).test) where
  x i j := (d'.env m).lift.x i (targetIndex c f F G h j)
  delta i j := (d'.env m).lift.delta i (targetIndex c f F G h j)
  reduce i j := ((d'.env m).lift.reduce i (targetIndex c f F G h j)).trans
    (congrArg (qPointHom Qb («R» := E') (E := (d'.env m).test.obj) (d'.env m).test.val)
      (targetIndex_val c f F G h j))

/-- The morphism of cosimplicial pointed tests attached to the coordinates. -/
@[expose] def changeTests (h : PreservesGenerators c f F G) :
    T ⟶ T' ⋙ pull where
  app m := muZero (d.env m) (targetLifts c f F G h m)
  naturality {m n} u := by
    let y := targetLifts c f F G h n
    let z : QLifts Qb E P₀ m ((pull).obj (d'.env n).test) :=
      ⟨fun i => y.x (u.toOrderHom i), fun i => y.delta (u.toOrderHom i),
        fun i => y.reduce (u.toOrderHom i)⟩
    let r := muZero (d.env n) y
    let v := SmallEnvelopes.operator Qb E P₀ u
    refine ((d.env m).universal _ z).unique ?_ ?_
    · intro i j
      exact (Prism.Hom.comp_apply r.hom.map.right.hom v.hom.map.right.hom _).trans
        ((congrArg r.hom.map.right.hom.toRingHom
          (SmallEnvelopes.operator_apply Qb E P₀ u i j)).trans
            (muZero_apply (d.env n) y (u.toOrderHom i) j))
    · intro i j
      let w := SmallEnvelopes.operator Qb E' P₁ u
      let a := muZero (d.env m) (targetLifts c f F G h m)
      exact (Prism.Hom.comp_apply w.hom.map.right.hom a.hom.map.right.hom _).trans
        ((congrArg w.hom.map.right.hom.toRingHom
          (muZero_apply (d.env m) (targetLifts c f F G h m) i j)).trans
            (SmallEnvelopes.operator_apply Qb E' P₁ u i (targetIndex c f F G h j)))

/-- Change of the cosimplicial envelope algebras. -/
@[expose] def envelopeMap (h : PreservesGenerators c f F G) : N ⟶ N' :=
  CategoryTheory.Functor.whiskerRight (changeTests c f F G h)
    (CategoryTheory.Functor.Elements.π ((qPoints Qb).obj (op E)) ⋙ QTest.forget Qb ⋙
      underAlgebras (Qb).P)

theorem smallRes_map (h : PreservesGenerators c f F G) :
    (qSections Qb).map f ≫ smallRes Qb E' P₁ =
      smallRes Qb E P₀ ≫ nerveTotalMap (envelopeMap c f F G h) := by
  rw [← restrict_small, ← restrict_small]
  exact restrict_natural f _ _ (changeTests c f F G h)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
