module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Labels

/-!
# The period blocks on unpadded frames

Paper: Complete I.3.5.3.1, p. 102. Repeat the lifts of the marked units
and insert constant ones for the redundant equations. This gives the
actual arrow of pointed tests into the original envelope at each ordinal.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Scholze
open Masullo.ADII.Affine Hab Hab.TaylorNatural Hab.PeriodNormalization Hab.TaylorBaseChange
open ToricNerve RelativeTotal CochainComplex.DerivedExtensionScalars DerivedCompletion
open scoped Simplicial TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open DirectComparison.Starred.Frame
open scoped Classical
variable {A A₂ : smoothZ.FullSubcategory} (F : VerySmallFrame A.obj) (G : VerySmallFrame A₂.obj)
local notation "φ(" A ")" => JacksonLog.fibre A
local notation "q(" F ")" => Stabilized.q (padded F)

open Masullo.Foundations.ChartSite NormalizedLimit PeriodChart Opposite TauCeti
open BlockEvaluation Principal
attribute [local instance] blockEvalNonunit blockEvalComplete
  SplitEnvelope.frameEnvelopes periodEnvelopes

local notation "b₀" => QBase.period c
local notation "P(" F ")" => framePolynomial b₀ F
local notation "Q(" F "," A ")" => present c q(F) A φ(A)
local notation "X(" F "," A ")" => smallNerve b₀ A P(F)
local notation "Y(" F "," A ")" => smallNerve b₀ A Q(F,A)
local notation "d(" F ")" => SplitEnvelope.frameEnvelopes c F
local notation "e(" F "," A ")" => periodEnvelopes c q(F) A φ(A)
local notation "π(" A ")" => Functor.Elements.π (Functor.obj (qPoints b₀) (op A)) ⋙
  QTest.forget b₀ ⋙ underAlgebras (QBase.P b₀)

/-- Padding with the designated extra slot used in changes of presentation. -/
@[expose] def padding : SplitEnvelope.Padding P(F) Q(F,A) where
  slot := insertSlot F
  fromSlot := decode F
  left := decode_insert F
  coord j := by
    erw [present_coord c q(F) A φ(A) j, label_decode F j]
    cases decode F j with
    | none => exact map_one (integralInput b₀ A)
    | some k => exact (framePolynomial_coord b₀ F k).symm

/-- At a padded slot the chosen lift is the original lift or the constant one. -/
@[expose] def fill (m : SimplexCategory) :
    QLifts b₀ A Q(F,A) m ((d(F)).env m).test :=
  (padding c F).pad ((d(F)).env m).lift

theorem fill_apply (m : SimplexCategory) (i j) :
    (fill c F m).x i j =
      ((decode F j).map (((d(F)).env m).lift.x i)).getD 1 := rfl

@[expose] def projectTests : SmallEnvelopes.tests b₀ A Q(F,A) ⟶
    SmallEnvelopes.tests b₀ A P(F) where
  app m := muZero ((e(F,A)).env m) (fill c F m)
  naturality {m n} u := by
    let y := fill c F n
    let z : QLifts b₀ A Q(F,A) m ((d(F)).env n).test :=
      ⟨fun i => y.x (u.toOrderHom i), fun i => y.delta (u.toOrderHom i),
        fun i => y.reduce (u.toOrderHom i)⟩
    let r := muZero ((e(F,A)).env n) y
    let v := SmallEnvelopes.operator b₀ A Q(F,A) u
    refine (((e(F,A)).env m).universal _ z).unique ?_ ?_
    · intro i j
      exact (Prism.Hom.comp_apply r.hom.map.right.hom v.hom.map.right.hom _).trans
        ((congrArg r.hom.map.right.hom.toRingHom
          (SmallEnvelopes.operator_apply b₀ A Q(F,A) u i j)).trans
            (muZero_apply ((e(F,A)).env n) y (u.toOrderHom i) j))
    · intro i j
      let w := SmallEnvelopes.operator b₀ A P(F) u
      let a := muZero ((e(F,A)).env m) (fill c F m)
      refine (Prism.Hom.comp_apply w.hom.map.right.hom a.hom.map.right.hom _).trans
        ((congrArg w.hom.map.right.hom.toRingHom
          (muZero_apply ((e(F,A)).env m) (fill c F m) i j)).trans ?_)
      change _ = (fill c F n).x (u.toOrderHom i) j
      rw [fill_apply, fill_apply]
      cases decode F j with
      | none => exact map_one _
      | some k => exact SmallEnvelopes.operator_apply b₀ A P(F) u i k

theorem projectTests_apply (m : SimplexCategory) (i j) :
    ((projectTests c F).app m).hom.map.right.hom.toRingHom
        (((e(F,A)).env m).lift.x i j) = (fill c F m).x i j :=
  muZero_apply ((e(F,A)).env m) (fill c F m) i j

/-- Projection from the regular period envelope to the exact frame envelope. -/
@[expose] def project : Y(F,A) ⟶ X(F,A) :=
  Functor.whiskerRight (projectTests c F) (π(A))

theorem project_res :
    smallRes b₀ A Q(F,A) ≫ nerveTotalMap (project c F) = smallRes b₀ A P(F) := by
  rw [← restrict_small, ← restrict_small]
  exact restrict_change (projectTests c F)

variable (f : A ⟶ A₂)
local notation "pull" => NatTrans.mapElements (CategoryTheory.Functor.map (qPoints b₀) (Quiver.Hom.op f))
local notation "v(" a ")" => moveSlot F G f a
local notation "hv(" a ")" => periodPresent_coord c q(F) A φ(A) q(G) φ(A₂) f v(a) (move_eval F G f a)
local notation "k(" a ")" => envelopeSubstitutionNat (t := Q(F,A)) (s := Q(G,A₂)) f v(a) hv(a)

theorem fill_change (a : IntegralImages f F G) (m : SimplexCategory) (i j) :
    ((slotTests c f F G a).app m).hom.map.right.hom.toRingHom ((fill c F m).x i j) =
      (fill c G m).x i (v(a) j) := by
  erw [fill_apply c F, fill_apply c G, move_decode F G f a]
  cases decode F j with
  | none => exact map_one _
  | some k => exact muZero_apply ((d(F)).env m) (slotLifts c f F G a m) i k

theorem projectTests_change (a : IntegralImages f F G) (m : SimplexCategory) :
    (k(a)).app m ≫ (pull).map ((projectTests c G).app m) =
      (projectTests c F).app m ≫ (slotTests c f F G a).app m := by
  let t := envelopeSubstitution (t := Q(F,A)) (s := Q(G,A₂)) f v(a) hv(a) m
  let w := (projectTests c G).app m
  let y := (padding c F).pad (slotLifts c f F G a m)
  refine (((e(F,A)).env m).universal _ y).unique ?_ ?_
  · intro i j
    refine (Prism.Hom.comp_apply w.hom.map.right.hom t.hom.map.right.hom _).trans
      ((congrArg w.hom.map.right.hom.toRingHom
        (envelopeSubstitution_apply (t := Q(F,A)) (s := Q(G,A₂)) f v(a) hv(a) m i j)).trans
      ((projectTests_apply c G m i _).trans ?_))
    erw [fill_apply c G, move_decode F G f a]
    change _ = ((decode F j).map ((slotLifts c f F G a m).x i)).getD 1
    cases decode F j <;> rfl
  · intro i j
    let r := (projectTests c F).app m
    let s := (slotTests c f F G a).app m
    refine (Prism.Hom.comp_apply s.hom.map.right.hom r.hom.map.right.hom _).trans
      ((congrArg s.hom.map.right.hom.toRingHom (projectTests_apply c F m i j)).trans
        ((fill_change c F G f a m i j).trans ?_))
    erw [fill_apply c G, move_decode F G f a]
    change _ = ((decode F j).map ((slotLifts c f F G a m).x i)).getD 1
    cases decode F j <;> rfl

theorem project_change (a : IntegralImages f F G) :
    envelopeNerveSubstitution (t := Q(F,A)) (s := Q(G,A₂)) f v(a) hv(a) ≫ project c G =
      project c F ≫ slotMap c f F G a := by
  refine NatTrans.ext (funext fun m => ?_)
  exact ((π(A)).map_comp ((k(a)).app m) ((pull).map ((projectTests c G).app m))).symm.trans
    ((congrArg (π(A)).map (projectTests_change c F G f a m)).trans
      ((π(A)).map_comp _ _))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
