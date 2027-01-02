module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CochainEvaluation

/-!
# The naturality square from the entire q-site

Paper: Complete I.3.5.3.1–2, pp. 102–104. Evaluation followed by a
change of tower agrees with pullback on q-crystalline cohomology
followed by evaluation at the target.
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


open AlgebraicTopology NormalizedLimit
open scoped Simplicial
attribute [local instance] periodNerve_nonunit

local notation "W₀" => WittVector q (PreTilt O q)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)
local notation "PC" => coefficients (tests c F s)
local notation "PC'" => coefficients (tests c G t)

local notation "L₀" => liftComplex W₀

private theorem normalize_before {K : Type} [CommRing K]
    {X Y : SimplexCategory ⥤ CommAlgCat.{0} K} (v : X ⟶ Y)
    {T : CochainComplex (ModuleCat.{0} K) ℕ}
    (a : (alternatingCofaceMapComplex _).obj (levelModules Y) ⟶ T) :
    (normalizationLimit X).hom ≫ nerveTotalMap v ≫ (normalizationLimit Y).inv ≫
        (liftComplex K).map (inclusion (levelModules Y) ≫ a) =
      (liftComplex K).map (inclusion (levelModules X) ≫
        (alternatingCofaceMapComplex _).map (nerveModulesMap v) ≫ a) := by
  erw [← Category.assoc, ← normalizationLimit_natural, Category.assoc,
    Iso.hom_inv_id_assoc, liftNormalizedMap, ← CategoryTheory.Functor.map_comp,
    ← Category.assoc, inclusion_natural, Category.assoc]


theorem nerve_square (h : Carries c f F G s t) :
    nerveToContinuous c F s ≫ (L₀).map (chartCochains c f F G s t h) =
      nerveTotalMap (nerveChange c f F G s t h) ≫ nerveToContinuous c G t := by
  apply (cancel_epi (normalizationLimit PC).hom).mp
  erw [nerveToContinuous_eq, nerveToContinuous_eq, normalize_before (nerveChange c f F G s t h),
    Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
    Category.assoc, cochain_square c f F G s t h]
  rfl

/-- Paper: Complete I.3.5.3.1, p. 102. For arbitrary chosen frames, the
map of the continuous models makes the direct q-site restriction
natural whenever the target list contains the images of the source. -/
theorem directContinuous_change (h : Carries c f F G s t) :
    directContinuous c F s ≫ (L₀).map (chartCochains c f F G s t h) =
      (qSections Qb).map f ≫ directContinuous c G t := by
  unfold directContinuous
  erw [← Category.assoc ((qSections Qb).map f), toNerve_change c f F G s t h,
    Category.assoc, Category.assoc, nerve_square c f F G s t h]

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
