module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralChange_Division

/-!
# Changing the designated slots of a presentation

Paper: Complete I.3.5.3.1, pp. 102–103. A map of lists preserving their coordinate values gives the restriction of small envelopes and the same comparison of normalized sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Opposite TauCeti Masullo.Foundations.ChartSite PeriodChart
open NormalizedLimit
attribute [local instance] HasDerivedCategory.standard
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p}
  {E : smoothZ.FullSubcategory} {P Q : QPresentation b E}

/-- Each old slot has an equally labelled slot in the new presentation. -/
structure Positions (P Q : QPresentation b E) where
  slot : Fin P.n → Fin Q.n
  coord : ∀ j, Q.coord b E (slot j) = P.coord b E j

namespace Positions
variable (w : Positions P Q) [d : SmallEnvelopes b E P] [d' : SmallEnvelopes b E Q]
local notation "N" => smallNerve b E P
local notation "N'" => smallNerve b E Q
local notation "T" => SmallEnvelopes.tests b E P
local notation "T'" => SmallEnvelopes.tests b E Q

@[expose] def chosen (m : SimplexCategory) :
    QLifts b E P m (d'.env m).test where
  x i j := (d'.env m).lift.x i (w.slot j)
  delta i j := (d'.env m).lift.delta i (w.slot j)
  reduce i j := by rw [(d'.env m).lift.reduce, w.coord]

@[expose] def tests : T ⟶ T' where
  app m := muZero (d.env m) (w.chosen m)
  naturality {m n} u := by
    let y := w.chosen n
    let z : QLifts b E P m (d'.env n).test :=
      ⟨fun i => y.x (u.toOrderHom i), fun i => y.delta (u.toOrderHom i),
        fun i => y.reduce (u.toOrderHom i)⟩
    let r := muZero (d.env n) y
    let v := SmallEnvelopes.operator b E P u
    refine ((d.env m).universal _ z).unique ?_ ?_
    · intro i j
      exact (Prism.Hom.comp_apply r.hom.map.right.hom v.hom.map.right.hom _).trans
        ((congrArg r.hom.map.right.hom.toRingHom
          (SmallEnvelopes.operator_apply b E P u i j)).trans
            (muZero_apply (d.env n) y (u.toOrderHom i) j))
    · intro i j
      let v' := SmallEnvelopes.operator b E Q u
      let a := muZero (d.env m) (w.chosen m)
      exact (Prism.Hom.comp_apply v'.hom.map.right.hom a.hom.map.right.hom _).trans
        ((congrArg v'.hom.map.right.hom.toRingHom (muZero_apply (d.env m) (w.chosen m) i j)).trans
            (SmallEnvelopes.operator_apply b E Q u i (w.slot j)))

theorem tests_apply (m : SimplexCategory) (i j) :
    (w.tests.app m).hom.map.right.hom.toRingHom ((d.env m).lift.x i j) =
      (d'.env m).lift.x i (w.slot j) :=
  muZero_apply (d.env m) (w.chosen m) i j

@[expose] def algebras : N ⟶ N' :=
  Functor.whiskerRight w.tests
    (Functor.Elements.π ((qPoints b).obj (op E)) ⋙ QTest.forget b ⋙ underAlgebras b.P)

end Positions

namespace Positions

section Comparison

open IntegralQPeriod
variable {c : Cyclo p} [PeriodPair c]
  {P₀ P₁ : QPresentation (QBase.period c) E}
  (w : Positions P₀ P₁)
  [d₀ : SmallEnvelopes (QBase.period c) E P₀] [d₁ : SmallEnvelopes (QBase.period c) E P₁]
local notation "N₀" => smallNerve (QBase.period c) E P₀
local notation "N₁" => smallNerve (QBase.period c) E P₁

theorem restriction :
    smallRes (QBase.period c) E P₀ ≫ nerveTotalMap w.algebras = smallRes (QBase.period c) E P₁ := by
  rw [← restrict_small, ← restrict_small]
  exact restrict_change w.tests

theorem normalized :
    smallRes (QBase.period c) E P₀ ≫ (normalizationLimit N₀).inv ≫ liftNormalizedMap w.algebras =
      smallRes (QBase.period c) E P₁ ≫ (normalizationLimit N₁).inv := by
  rw [← w.restriction, Category.assoc]
  congr 1
  symm
  apply (cancel_epi (normalizationLimit N₀).hom).mp
  erw [← Category.assoc, ← normalizationLimit_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

end Comparison
end Positions
end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
