module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaIntegralSource_Completed

/-!
# The coordinate Kummer tower as a diagram of pointed q-PD tests

Paper: Complete Theorem I.3.5.3.1, p. 102, BS §§16–17. Reindexing
the tower to include more units is a morphism on the whole diagram.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open FixedCech IntegralQPeriod
open scoped NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "Qb" => QBase.period c
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "G" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "Gₛ" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Hₛ" k:max => (Fin k → Gₛ)
local notation "Γ" => analyticPlus X
local notation "I" => integralPresheaf S Γ
local notation "Y" k:max => GlobalComparison.frameFibrePowers c F k
local notation "Z" k:max => periodFibrePowers c F s k
local instance testLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn
local notation "Dₖ" k:max => Functor.obj I (op (PowerPresentation.Z (Y k)))
local notation "Dₛ" k:max => Functor.obj I (op (PowerPresentation.Z (Z k)))
local notation "Cₖ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Y k)))
local notation "Cₛ" k:max => Functor.obj (completedColimit S Γ q) (op (PowerPresentation.Z (Z k)))
local notation "π" => EnlargedKummer.reindex c b U V (frameSlots c F s) (periodUnits_frame c F s)
local notation "pr" => project c (frameSlots c F s)

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

attribute [local instance] frameNerve_nonunit framePower_perfectoid
  periodNerve_nonunit periodNerveCompleted_perfectoid

local notation "Tₖ" k:max => WittVector q (PreTilt (Cₖ k : CommRingCat) q)
local notation "Tₛ" k:max => WittVector q (PreTilt (Cₛ k : CommRingCat) q)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints Qb) (op E))
local notation "sc" k:max => RingHom.comp (model c F k) (algebraMap (QBase.V (QBase.period c)) Model)
local notation "scₛ" k:max => RingHom.comp (toPower c F s k) (algebraMap (QBase.V (QBase.period c)) Model)

/-- The pointed test of the actual coordinate power. -/
@[expose] def point (k : ℕ) : Tests :=
  wittPoint c (sc k) (framePower_regular c E F k) (model c F k) (fun _ => rfl)

variable {k l m : ℕ}

/-- Pullback between the pointed tests of the coordinate tower. -/
def arrow (σ : Fin (k+1) → Fin (l+1)) : point c F k ⟶ point c F l :=
  wittPointMap c (sc k) (framePower_regular c E F k) (model c F k)
    (sc l) (framePower_regular c E F l) (model c F l)
    (fun _ => rfl) (fun _ => rfl) (choose c F σ) (choose_model c F σ)

theorem arrow_apply (σ : Fin (k+1) → Fin (l+1)) (x : Tₖ k) :
    (arrow c F σ).hom.map.right.hom.toRingHom x = EtaleKummerTower.periodMap q (choose c F σ) x :=
  wittPointMap_apply c (sc k) (framePower_regular c E F k) (model c F k)
    (sc l) (framePower_regular c E F l) (model c F l)
    (fun _ => rfl) (fun _ => rfl) (choose c F σ) (choose_model c F σ) x

private theorem test_ext {r : Nat.Primes} [Fact r.val.Prime] {A : QBase r}
    {R : smoothZ.FullSubcategory} {W₁ W₂ : ((qPoints A).obj (op R)).Elements}
    {f g : W₁ ⟶ W₂} (h : ∀ x, f.hom.map.right.hom.toRingHom x =
      g.hom.map.right.hom.toRingHom x) : f = g := by
  apply Functor.Elements.hom_ext
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (RingHom.ext h)

theorem arrow_id (k : ℕ) : arrow c F (k := k) (l := k) id = 𝟙 _ := by
  apply test_ext
  intro x
  refine (arrow_apply c F (k := k) (l := k) id x).trans ?_
  rw [choose_id, periodMap_id]
  exact (Prism.Hom.id_apply _ _).symm

theorem arrow_comp (σ : Fin (k+1) → Fin (l+1)) (τ : Fin (l+1) → Fin (m+1)) :
    arrow c F σ ≫ arrow c F τ = arrow c F (τ ∘ σ) := by
  apply test_ext
  intro x
  refine (Prism.Hom.comp_apply (arrow c F τ).hom.map.right.hom
    (arrow c F σ).hom.map.right.hom x).trans ?_
  refine (congrArg (arrow c F τ).hom.map.right.hom.toRingHom
    (arrow_apply c F σ x)).trans ((arrow_apply c F τ _).trans ?_)
  refine Eq.trans ?_ (arrow_apply c F (τ ∘ σ) x).symm
  exact period_comp (r := q) _ _ _ (choose_comp c F σ τ) x


/-- The cosimplicial diagram on the coordinate Kummer tower. -/
@[expose] def diagram : SimplexCategory ⥤ Tests where
  obj n := point c F n.len
  map f := arrow c F f.toOrderHom
  map_id n := arrow_id c F n.len
  map_comp f g := (arrow_comp c F f.toOrderHom g.toOrderHom).symm

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

/-- Reindexing of towers lifts to the pointed Witt tests. -/
def move (k : ℕ) : point c F k ⟶ powerTest c F s k :=
  wittPointMap c (sc k) (framePower_regular c E F k) (model c F k)
    (scₛ k) (power_regular c F s k) (toPower c F s k)
    (fun _ => rfl) (fun _ => rfl) (pull c F s k) (pull_model c F s k)

theorem move_apply (k : ℕ) (x : Tₖ k) :
    (move c F s k).hom.map.right.hom.toRingHom x = EtaleKummerTower.periodMap q (pull c F s k) x :=
  wittPointMap_apply c (sc k) (framePower_regular c E F k) (model c F k)
    (scₛ k) (power_regular c F s k) (toPower c F s k)
    (fun _ => rfl) (fun _ => rfl) (pull c F s k) (pull_model c F s k) x

private theorem power_apply (σ : Fin (k+1) → Fin (l+1)) (x : Tₛ k) :
    (powerMap c F s σ).hom.map.right.hom.toRingHom x =
      EtaleKummerTower.periodMap q (chooseEnlarged c F s σ) x := by
  rw [powerMap_select, periodWittSelect_eq, periodMap_eq_map]
  rfl

theorem move_natural (σ : Fin (k+1) → Fin (l+1)) :
    arrow c F σ ≫ move c F s l = move c F s k ≫ powerMap c F s σ := by
  apply test_ext
  intro x
  refine (Prism.Hom.comp_apply (move c F s l).hom.map.right.hom
    (arrow c F σ).hom.map.right.hom x).trans ?_
  refine (congrArg (move c F s l).hom.map.right.hom.toRingHom
    (arrow_apply c F σ x)).trans ((move_apply c F s l _).trans ?_)
  refine Eq.trans ?_ (Prism.Hom.comp_apply (powerMap c F s σ).hom.map.right.hom
    (move c F s k).hom.map.right.hom x).symm
  refine Eq.trans ?_ ((congrArg (powerMap c F s σ).hom.map.right.hom.toRingHom
    (move_apply c F s k x)).trans (power_apply c F s σ _)).symm
  refine (period_comp (r := q) _ _ _ (pull_natural c F s σ) x).trans ?_
  exact (period_comp (r := q) _ _ _ rfl x).symm

/-- The natural transformation on all simplices. -/
@[expose] def toEnlargement : diagram c F ⟶ tests c F s where
  app i := move c F s i.len
  naturality _ _ f := move_natural c F s f.toOrderHom

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.IntegralSource.FrameNerve
