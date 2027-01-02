module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CompletedPowers

/-!
# The morphism of cosimplicial Witt tests over the smooth map

Paper: Complete I.3.5.3.1–2, pp. 102–104. The coordinate change respects
arbitrary vertex selections. This gives a naturality square for restriction
from the q-site, through the actual tests on the integral powers.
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
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "C₀" => Stage(q, c, VerySmallFrame.d H, VerySmallFrame.torus H, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "b''" => EnlargedKummer.coeff c H
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t
local notation "W" => periodUnits c H v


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

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]


open DirectComparison.Refinement DirectComparison.Starred.Selection

local notation "Xₛ" => affineGeneric c E
local notation "Xₜ" => affineGeneric c E'
local notation "Sₛ" => analyticData Xₛ (affineGeneric_isLocallyNoetherianAnalytic c E)
local notation "Sₜ" => analyticData Xₜ (affineGeneric_isLocallyNoetherianAnalytic c E')
local notation "Iₛ" => integralPresheaf Sₛ (analyticPlus Xₛ)
local notation "Iₜ" => integralPresheaf Sₜ (analyticPlus Xₜ)
local notation "Zₛ" k:max => periodFibrePowers c F s k
local notation "Zₜ" k:max => periodFibrePowers c G t k
attribute [local instance] fibreSource fibreTarget
local notation "Lₛ" k:max => Functor.obj Iₛ (op (PowerPresentation.Z (Zₛ k)))
local notation "Lₜ" k:max => Functor.obj Iₜ (op (PowerPresentation.Z (Zₜ k)))
local notation "Bₛ" k:max => Functor.obj (completedColimit Sₛ (analyticPlus Xₛ) q)
  (op (PowerPresentation.Z (Zₛ k)))
local notation "Bₜ" k:max => Functor.obj (completedColimit Sₜ (analyticPlus Xₜ) q)
  (op (PowerPresentation.Z (Zₜ k)))


attribute [local instance] periodNerve_nonunit nerve_nonunit periodNerveCompleted_perfectoid
local notation "Tₛ" k:max => WittVector q (PreTilt (Bₛ k : CommRingCat) q)
local notation "Tₜ" k:max => WittVector q (PreTilt (Bₜ k : CommRingCat) q)
local notation "μₛ" k:max => RingHom.comp (toPower c F s k) (algebraMap (QBase.V Qb) Mod₀)
local notation "μₜ" k:max => RingHom.comp (toPower c G t k) (algebraMap (QBase.V Qb) Mod₁)
local notation "xₜ" k:max => RingHom.comp (toPower c G t k)
  (AlgHom.toRingHom (CommAlgCat.Hom.hom (CategoryTheory.Functor.map R f)))


open NormalizedLimit

private theorem witt_square {r : ℕ} [Fact r.Prime] {A B C D : CommRingCat.{0}}
    [Fact ¬IsUnit (r : (completeRing r).obj A)] [Fact ¬IsUnit (r : (completeRing r).obj B)]
    [Fact ¬IsUnit (r : (completeRing r).obj C)] [Fact ¬IsUnit (r : (completeRing r).obj D)]
    (u : A ⟶ B) (v : C ⟶ D) (a : A ⟶ C) (d : B ⟶ D)
    (e : u ≫ d = a ≫ v)
    (x : WittVector r (PreTilt ((completeRing r).obj A : CommRingCat) r)) :
    pullWitt r d (pullWitt r u x) = pullWitt r v (pullWitt r a x) := by
  have he := congrArg (completeRing r).map e
  rw [Functor.map_comp, Functor.map_comp] at he
  have hc : (((completeRing r).map d).hom).comp (((completeRing r).map u).hom) =
      (((completeRing r).map v).hom).comp (((completeRing r).map a).hom) :=
    congrArg CommRingCat.Hom.hom he
  unfold pullWitt
  rw [← periodMap_eq_map, ← periodMap_eq_map, ← periodMap_eq_map, ← periodMap_eq_map]
  exact (period_comp (r := r) _ _ _ hc x).trans (period_comp (r := r) _ _ _ rfl x).symm

private theorem test_change_ext {r : Nat.Primes} [Fact r.val.Prime] {A : QBase r}
    {«R» : smoothZ.FullSubcategory} {Y Y' : ((qPoints A).obj (op «R»)).Elements}
    {f g : Y ⟶ Y'} (h : ∀ x, f.hom.map.right.hom.toRingHom x =
      g.hom.map.right.hom.toRingHom x) : f = g := by
  apply Functor.Elements.hom_ext
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (RingHom.ext h)


theorem changePower_select (h : Carries c f F G s t) {k l : ℕ} (σ : Fin (k+1) → Fin (l+1)) :
    powerMap c F s σ ≫ changePower c f F G s t h l =
      changePower c f F G s t h k ≫ (pull).map (powerMap c G t σ) := by
  apply test_change_ext
  intro x
  refine (Prism.Hom.comp_apply (changePower c f F G s t h l).hom.map.right.hom
    (powerMap c F s σ).hom.map.right.hom x).trans ?_
  refine (congrArg (changePower c f F G s t h l).hom.map.right.hom.toRingHom
    (powerMap_select c F s σ x)).trans ((changePower_apply c f F G s t h l _).trans ?_)
  refine Eq.trans ?_ (Prism.Hom.comp_apply (powerMap c G t σ).hom.map.right.hom
    (changePower c f F G s t h k).hom.map.right.hom x).symm
  refine Eq.trans ?_ ((congrArg (powerMap c G t σ).hom.map.right.hom.toRingHom
    (changePower_apply c f F G s t h k x)).trans (powerMap_select c G t σ _)).symm
  rw [periodWittSelect_eq, periodWittSelect_eq,
    periodMap_eq_map, periodMap_eq_map]
  exact @witt_square q hp _ _ _ _ (periodNerve_nonunit c F s k) (periodNerve_nonunit c F s l)
    (periodNerve_nonunit c G t k) (periodNerve_nonunit c G t l)
    ((Iₛ).map ((Zₛ k).select (Zₛ l) σ).op)
    ((Iₜ).map ((Zₜ k).select (Zₜ l) σ).op)
    (CommRingCat.ofHom (changeIntegral c f F G s t h k)) (CommRingCat.ofHom (changeIntegral c f F G s t h l))
    (CommRingCat.hom_ext (changeIntegral_select c f F G s t h σ)) x

/-- The change of the actual cosimplicial families of Witt tests. -/
@[expose] def testChange (h : Carries c f F G s t) : tests c F s ⟶ tests c G t ⋙ pull where
  app n := changePower c f F G s t h n.len
  naturality _ _ σ := changePower_select c f F G s t h σ.toOrderHom

/-- The induced map of coefficient algebras on the two nerves. -/
@[expose] def nerveChange (h : Carries c f F G s t) :
    coefficients (tests c F s) ⟶ coefficients (tests c G t) :=
  Functor.whiskerRight (testChange c f F G s t h)
    (Functor.Elements.π ((qPoints Qb).obj (op E)) ⋙ QTest.forget Qb ⋙ underAlgebras (Qb).P)

theorem toNerve_change (h : Carries c f F G s t) :
    (qSections Qb).map f ≫ toNerve c G t =
      toNerve c F s ≫ nerveTotalMap (nerveChange c f F G s t h) :=
  restrict_natural f _ _ (testChange c f F G s t h)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
