module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Opens
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeOne

/-!
# A whole tuple over the spectrum cover

Paper: Complete I.3.5.3.2, pp. 103–104. Transport the given frame to the ring of the unique
intersection. Localization at 1 yields a system of ordered tuples whose base maps are
isomorphisms.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory Limits Opposite DerivedCategory
open Masullo.ADII Masullo.Complete.BettiLattices Masullo.Complete.EInfinity
open IntegralQPeriod IntegralQPeriod.Principal Tuple Ambient
open AnalyticSite ProEtale Analytification PointwiseEta
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic pushModuleGrothendieck
attribute [local instance 10000] directSheafify

open FiniteAffines GlobalComparison Masullo.ADI.Scholze
namespace Spectrum

open Hab.TaylorNatural AlgebraicGeometry
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
local notation "Y" => Functor.obj smoothSpec (op E)
local notation "U" => spectrumCover E
local notation "D" => QIntegralModel.ofAffine c E
local notation "R" => rings Y U
local notation "r" i:max => periodRestriction E U i
local notation "v" => spectrumTop E

theorem unique (E : smoothZ.FullSubcategory) (i j : (spectrumCover E).intersections) : i = j :=
  (PeriodLabels.spectrumCover_eq_top E i).trans (PeriodLabels.spectrumCover_eq_top E j).symm

theorem restriction_iso (E : smoothZ.FullSubcategory) (i : (spectrumCover E).intersections) :
    IsIso (periodRestriction E (spectrumCover E) i) := by
  rw [unique E i (spectrumTop E)]
  exact spectrumTop_restriction_iso E

/-- The original frame transported to the actual coordinate ring of the intersection. -/
@[expose] def transported (i : (spectrumCover E).intersections) : VerySmallFrame ((R).obj i).obj :=
  have := restriction_iso E i
  F.transport (smoothZ.ι.mapIso (asIso (r i))).commRingCatIsoToRingEquiv

/-- A principal cover diagram formed using the unit denominator. -/
@[expose] def system : CoverDiagram R := CoverDiagram.one R (unique E) (transported (E := E) F)

local notation "A" => system (E := E) F
local notation "s" => CoverDiagram.atlas A
local notation "k" => outer s
local notation "T" => tupleCharts A
local notation "I" => (Functor.Elements (labels s))ᵒᵖ

/-- The zero simplex above the unique chart. -/
@[expose] def index : I := CoverDiagram.oneVertex R (transported (E := E) F) (unique E) v

local notation "B" i:max => Functor.obj Factor.rings (Functor.obj (incidence s) i)
local notation "a" i:max => NatTrans.app (tupleBase s) i

theorem base_iso (i : I) : IsIso (a i) :=
  CoverDiagram.one_iso R (transported (E := E) F) (unique E) i

/-- The ring map for each actual tuple is a composite of two isomorphisms. -/
@[expose] def ringMap (i : I) : E ⟶ B i :=
  r ((k).obj i) ≫ a i

private theorem compose_iso {C : Type*} [Category* C] {a₀ b₀ c₀ : C} (f : a₀ ⟶ b₀) (g : b₀ ⟶ c₀)
    (hf : IsIso f) (hg : IsIso g) : IsIso (f ≫ g) := by infer_instance

theorem ringMap_iso (i : I) : IsIso (ringMap F i) := by
  exact compose_iso _ _ (restriction_iso E ((k).obj i)) (base_iso F i)

theorem intersection_j (i : (spectrumCover E).intersections) :
    (Chart.intersection Y U i).j = Spec.map (r i).hom := (Spec.map_preimage _).symm

theorem tuple_j (i : I) :
    ((T).chart i).j = Spec.map (ringMap F i).hom := by
  change Spec.map (a i).hom ≫ (Chart.intersection Y U ((k).obj i)).j =
    Spec.map ((r ((k).obj i)).hom ≫ (a i).hom)
  exact (congrArg (Spec.map (a i).hom ≫ ·) (intersection_j ((k).obj i))).trans
    (Spec.map_comp (r ((k).obj i)).hom (a i).hom).symm

private theorem map_model {S : smoothZ.FullSubcategory} (j : Chart Y S) (u : E ⟶ S)
    (h : j.j = Spec.map u.hom) : j.model D = smoothModelMap c u := by
  apply (D).square.hom_ext
  · exact (Chart.model_projection j D).trans ((congrArg (affineIntegralProjection c S ≫ ·) h).trans
      (smoothModelMap_projection c u).symm)
  · exact (Chart.model_over j D).trans (smoothModelMap_over c u).symm

theorem tuple_model (i : I) :
    ((T).chart i).model D = smoothModelMap c (ringMap F i) :=
  map_model c _ _ (tuple_j F i)

end Spectrum

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
