module

public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Nonunit
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Frame
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Continuous
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Cochains
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Localized
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Gaussian
public import Masullo.PartI.Chapter3.Periods.Analytic.IntegralQSiteToPeriodNerve_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation

/-!
# Integral q-site restriction on geometric Kummer fibre powers

Paper: Complete I.3.5.3.1, p. 102 and I.3.5.3.2, pp. 103–104.
The actual tests and their restriction are defined in the companion
modules without the small-envelope existence or descent assumptions.
Here we use BS §16 to compare the computations by different frames,
all with the same geometric target. The target is before décalage.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory Masullo.Foundations.ChartSite
open EtaleKummerTower EnlargedKummer PeriodChart

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E B : smoothZ.FullSubcategory} (f : E ⟶ B)
  (F : VerySmallFrame E.obj) (G : VerySmallFrame B.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  [Nontrivial ((qTarget (.period c)).obj B)]

attribute [local instance] modelNonunit

local notation "Q" => qSections (QBase.period c)
local notation "J" => common c f F G s t

/-- Restrict on a common enlargement for the source and target.
Only the target completed model needs to be nonzero. -/
def commonRestriction :
    (Q).obj E ⟶ nerveTotal (coefficients (tests c G J)) :=
  (Q).map f ≫ toNerve c G J

attribute [local instance] chosenSmallEnvelopes

/-- The restriction is computed by universal evaluation of the source
envelopes in the enlarged target powers. -/
theorem commonRestriction_source :
    commonRestriction c f F G s t =
      (frameRestriction c F).hom ≫
        nerveTotalMap (pullComparison c f F G J (common_hasImages c f F G t s)) := by
  rw [frameRestriction_hom]
  exact toNerve_natural c f F G J (common_hasImages c f F G t s)

/-- Computing first in the target envelopes gives exactly the same arrow. -/
theorem commonRestriction_target :
    commonRestriction c f F G s t =
      (Q).map f ≫ (frameRestriction c G).hom ≫ nerveTotalMap (comparison c G J) := by
  rw [frameRestriction_hom, toNerve_fac]
  rfl

/-- For any two source frames admitting lifts in the same list, the
derived maps out of the q-site agree in that geometric nerve. -/
theorem source_independent (F' : VerySmallFrame E.obj)
    (h : HasImages c f F G t) (h' : HasImages c f F' G t) :
    (frameRestriction c F).hom ≫ nerveTotalMap (pullComparison c f F G t h) =
      (frameRestriction c F').hom ≫ nerveTotalMap (pullComparison c f F' G t h') := by
  rw [frameRestriction_hom, frameRestriction_hom]
  exact (toNerve_natural c f F G t h).symm.trans (toNerve_natural c f F' G t h')

/-- Comparison of the two small nerves after transporting along the
integral q-site map. Here we use invertibility of the restriction. -/
theorem compare_frames (h : HasImages c f F G t) :
    (frameRestriction c F).inv ≫ (Q).map f ≫ (frameRestriction c G).hom ≫
        nerveTotalMap (comparison c G t) = nerveTotalMap (pullComparison c f F G t h) := by
  rw [frameRestriction_hom c G, toNerve_fac, toNerve_natural c f F G t h,
    ← frameRestriction_hom c F, Iso.inv_hom_id_assoc]

/-- Pullback on an integral morphism followed by restriction to continuous
cochains is computed on any source frame whose labels have images.
The target Witt trivialization is unchanged. -/
theorem directContinuous_natural (h : HasImages c f F G t) :
    (Q).map f ≫ directContinuous c G t =
      (frameRestriction c F).hom ≫
        nerveTotalMap (pullComparison c f F G t h) ≫ nerveToContinuous c G t := by
  unfold directContinuous
  erw [frameRestriction_hom, ← Category.assoc, toNerve_natural c f F G t h, Category.assoc]

/-- On a single smooth algebra the derived comparison with any second
frame evaluates in the common unit enlargement of the two frames. -/
theorem common_frame (G' : VerySmallFrame B.obj)
    (s' : Set.Ici (G'.completedUnits (.period c))) :
    let u := common c (𝟙 B) G' G s' t
    directContinuous c G u =
      (frameRestriction c G').hom ≫ nerveTotalMap (pullComparison c (𝟙 B) G' G u
        (common_hasImages c (𝟙 B) G' G t s')) ≫ nerveToContinuous c G u := by
  dsimp only
  have e := directContinuous_natural c (𝟙 B) G' G _
    (common_hasImages c (𝟙 B) G' G t s')
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at e
  exact e

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
