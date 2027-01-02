module

public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Evaluation

/-!
# Integral morphisms and common unit enlargements

Paper: Complete I.3.5.3.1, p. 102, BS §16 and BMS §9.
We restrict along the geometric tests of the target, after adjoining
the images of the source generators. Labels need not be injective.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

open scoped Classical

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' : smoothZ.FullSubcategory} (f : E ⟶ E')
  (F : VerySmallFrame E.obj) (F' : VerySmallFrame E'.obj)

local notation "Qb" => QBase.period c
local notation "M" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E')
local notation "P₀" => framePolynomial (QBase.period c) F
local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints Qb) (Quiver.Hom.op f))

/-- Adjoin the images of the whole chosen unit list to a target list.
This applies also to two unrelated frames of the same integral algebra. -/
def common (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (F'.completedUnits (.period c))) :
    Set.Ici (F'.completedUnits (.period c)) :=
  ⟨t.val ∪ VerySmallFrame.unitImage ((qTarget Qb).map f).hom.toRingHom s.val,
    fun _ h => Finset.mem_union_left _ (t.property h)⟩

theorem le_common (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (F'.completedUnits (.period c))) :
    t ≤ common c f F F' s t :=
  fun _ h => Finset.mem_union_left _ h

variable (t : Set.Ici (F'.completedUnits (.period c)))

/-- A target list can be used as soon as it contains each source coordinate. -/
def HasImages : Prop :=
  ∀ j : Fin F.units.card, ∃ i : Fin t.val.card, (t.val.equivFin.symm i).val.val =
    ((qTarget Qb).map f).hom ((P₀).coord Qb E j)

/-- Every entry of a source list has an image in the common target list. -/
theorem common_image_mem (s : Set.Ici (F.completedUnits (.period c)))
    (u : s.val) :
    Units.map ((qTarget Qb).map f).hom.toRingHom.toMonoidHom u.val ∈
      (common c f F F' s t).val :=
  Finset.mem_union_right _ (VerySmallFrame.unitImage_mem _ u.property)

/-- Construct the image condition by giving a slot for each original coordinate. -/
theorem hasImages_of_slots (h : ∀ j : Fin F.units.card, ∃ i : Fin t.val.card,
    (t.val.equivFin.symm i).val.val = ((qTarget Qb).map f).hom ((P₀).coord Qb E j)) :
    HasImages c f F F' t := h

theorem common_hasImages (s : Set.Ici (F.completedUnits (.period c))) :
    HasImages c f F F' (common c f F F' s t) := by
  intro j
  let u := s.val.equivFin.symm (integralSlot Qb F s j)
  let r := ((qTarget Qb).map f).hom.toRingHom
  let v : (common c f F F' s t).val :=
    ⟨Units.map r.toMonoidHom u.val, Finset.mem_union_right _ (VerySmallFrame.unitImage_mem r u.property)⟩
  refine ⟨(common c f F F' s t).val.equivFin v, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact congrArg r (integralSlot_val Qb F s j)

/-- The selected slot is independent of the proof of membership. -/
def imageSlot (h : HasImages c f F F' t) (j : Fin F.units.card) : Fin t.val.card :=
  (h j).choose

theorem imageSlot_val (h : HasImages c f F F' t) (j : Fin F.units.card) :
    (t.val.equivFin.symm (imageSlot c f F F' t h j)).val.val =
      ((qTarget Qb).map f).hom ((P₀).coord Qb E j) :=
  (h j).choose_spec


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F') (periodUnits c F' t))]

attribute [local instance] periodNerve_nonunit

local notation "Y" k:max => powerTest c F' t k
local notation "π" => Functor.Elements.π (CategoryTheory.Functor.obj (qPoints Qb) (op E)) ⋙
  QTest.forget Qb ⋙ underAlgebras (QBase.P (QBase.period c))

/-- The rank-one lifts of the source variables on the target nerve.
The morphism f enters through restriction of the point modulo θ. -/
@[expose] def pullLifts (h : HasImages c f F F' t) (m : SimplexCategory) :
    QLifts Qb E P₀ m ((pull).obj (Y m.len)) where
  x i j := (lifts c F' t m).x i (imageSlot c f F F' t h j)
  delta i j := (lifts c F' t m).delta i (imageSlot c f F F' t h j)
  reduce i j := ((lifts c F' t m).reduce i (imageSlot c f F F' t h j)).trans
    (congrArg (qPointHom Qb (R := E') («E» := (Y m.len).obj) (Y m.len).val)
      (imageSlot_val c f F F' t h j))

variable [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

/-- Universal evaluation over an integral morphism, on the target powers. -/
@[expose] def pullEvaluation (h : HasImages c f F F' t) :
    SmallEnvelopes.tests Qb E P₀ ⟶ tests c F' t ⋙ pull where
  app m := muZero (d.env m) (pullLifts c f F F' t h m)
  naturality {m n} u := by
    let y := pullLifts c f F F' t h n
    let z : QLifts Qb E P₀ m ((pull).obj (Y n.len)) :=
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
      let a := powerMap c F' t u.toOrderHom
      let w := muZero (d.env m) (pullLifts c f F F' t h m)
      refine (Prism.Hom.comp_apply a.hom.map.right.hom w.hom.map.right.hom _).trans
        ((congrArg a.hom.map.right.hom.toRingHom (muZero_apply (d.env m) _ i j)).trans ?_)
      refine (powerMap_apply c F' t u.toOrderHom _).trans ?_
      exact period_comp (r := p.val) _ _ _ (selectCompleted_vertex c F' t u.toOrderHom i)
        (normalizedTeich c (coeff c F') (periodUnits c F' t) (imageSlot c f F F' t h j))

/-- The cosimplicial algebra homomorphism for the given integral map. -/
@[expose] def pullComparison (h : HasImages c f F F' t) :
    smallNerve Qb E P₀ ⟶ coefficients (tests c F' t) :=
  Functor.whiskerRight (pullEvaluation c f F F' t h) π

/-- Paper: Complete I.3.5.3.1, p. 102 and I.3.5.3.2, p. 104.
The derived square for any integral morphism with the indicated common
list. The source of the vertical map is the entire q-site. -/
theorem toNerve_natural (h : HasImages c f F F' t) :
    (qSections Qb).map f ≫ toNerve c F' t =
      smallRes Qb E P₀ ≫ nerveTotalMap (pullComparison c f F F' t h) := by
  rw [← restrict_small]
  exact restrict_natural f _ _ (pullEvaluation c f F F' t h)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
