module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeBases

/-!
# Naturality on the entire receiving diagram of analytic images

Paper: Complete I.3.5.3.1, pp. 102–103. Compare the analytic morphisms under a change of
family before taking any limit. Both sides are maps in the derived category of diagrams.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber
open AnalyticSite AnalyticEtale ProEtale PrincipalCech LocalizedTower
open scoped NormedField Valued
open KummerTorus Masullo.ADI.Scholze FormalLeg ProperPullback Analytification GlobalComparison FixedCech
open DerivedCategory DerivedCech Stacks.DerivedFunctor PullbackClosure DirectComparison
open ConstantsAssembly PrincipalOpens FormalLeg.PushComposition CoverRows
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance] HasDerivedCategory.standard legSheafGrothendieck
attribute [local instance 10000] directSheafify
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] towerLimitAdditive

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open Principal Principal.Tuple AtlasOpens PointwiseEta
attribute [local instance] uliftCategory
variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {R S : Space c} {s : I ⥤ Factor} {t : J ⥤ Factor}
local notation "Site" B:max => AnalyticProEtale (Space.space B) (Space.analytic B)
local notation "Top" B:max => ProEtale.analyticTopology (Space.space B) (Space.analytic B)
local notation "V" => (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)

namespace Family
variable {c} (A : Family c R s)

open Masullo.Complete.EInfinity
open AlgebraicTopology
local notation "ρ" v:max => Functor.obj (Functor.whiskeringLeft _ _ V) v
local notation "D" F:max => Functor.mapDerivedCategory F

variable (x : I ⥤ (Site R)ᵒᵖ)
  (a : ∀ i, (x.obj i).unop ≅ (A.column i).analyticProObject)

variable (H : Resolution c R)

variable {A} {B : Family c S t} (w : Change A B)
  (y : J ⥤ (Site S)ᵒᵖ)
  (b : ∀ j, (y.obj j).unop ≅ (B.column j).analyticProObject)
local notation "U" => proChange (Map.hom (Change.site w)) (Space.analytic R) (Space.analytic S)

variable (G : Resolution c S)
local notation "A₀" => LargeRing (Ainf c)
local notation "W" => Family.Change.site w
local notation "P" => Family.cover A x a
local notation "P₂" => Family.cover B y b

theorem analytic_change (l : (w.index ⋙ x) ⋙ (U).op ⟶ y) :
    (D (ρ w.index)).map (analytic A x a H) ≫
        refineRows A₀ (Top R) w.index x (w.index ⋙ x) (𝟙 _) (period c R) ≫
          periodAcross c (W).hom R.analytic S.analytic R.scalars S.scalars
            (W).scalar (w.index ⋙ x) y l =
      rawChange w ≫ analytic B y b G := by
  have h := selected_restriction (parent w) (Resolution.periodModel c H)
    (P).1 (P).2 (Resolution.arrow c H) (choose I) w.index (choose J) (rowIndex w)
    x (w.index ⋙ x) (pickedBase x).hom (parentBase x w) (𝟙 _) (by
      intro i
      change 𝟙 _ ≫ 𝟙 _ = (bases x).op.map (𝟙 _) ≫ 𝟙 _
      rw [CategoryTheory.Functor.map_id])
  have g := selected_periodRows c w.site H G (choose J) (w.index ⋙ x) y
    (restrictAugment (parent w) (P).1) (restrictCover (parent w) (P).2)
    (P₂).1 (P₂).2 (changeNerves w) (baseChange x w y l)
    (baseChange_augments x a w y b l) (parentBase x w) (pickedBase y).hom l (by
      intro i
      change l.app i ≫ 𝟙 _ = (U).op.map (𝟙 _) ≫ l.app i
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  unfold analytic rawChange
  erw [← Category.assoc, h, Category.assoc, g]
  exact (Category.assoc _ _ _).symm

end Family

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
