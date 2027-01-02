module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Adjoin
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_TestAt
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorTupleDescent_Descent
import Masullo.PartI.Chapter3.Periods.Analytic.CoverTaylorQData

/-!
# The test on the actual augmented cover

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the q-site descent
calculation to the augmented diagram, before discarding the base.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory Limits Opposite Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Foundations.ChartSite Masullo.Complete.EInfinity Principal
open scoped NormedField Valued Classical Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

open Principal.Tuple Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open CechLimit Labelled DerivedCategory
open scoped CategoryTheory.Prod

variable (X : Atlas)
local notation "s" => Functor.obj (Functor.const (Discrete Unit)) X
local notation "j" => (Discrete.mk () : Discrete Unit)
local notation "A₀" => Atlas.base X
local notation "U" => Atlas.affineCover X
local notation "δ" => SimplexCategory
local notation "P" => TupleSupport.labels (Cover.ι (Atlas.cover X))
local notation "v" => supports s j
local notation "r" => rings (Functor.obj smoothSpec (op A₀)) U
local notation "W" => Ainf c
local notation "N" => (ModuleCat (Ainf c) : Type 2)
local notation "Sm" => smoothZ.FullSubcategory
local notation "R₀" => augmentedRings A₀ U
local notation "i₀" => (v ⋙ insertSupports (FiniteAffines.intersections U))
local notation "q" => qLowerComplex (QBase.period c)
local notation "X₁" => CochainComplex N ℤ

theorem support_finite (n : δ) : Finite ((P).obj (op n)) :=
  inferInstanceAs (Finite (Label (X,n)))

theorem augmented_site :
    IsIso ((coverDerivedLimitPull W (i₀)).app (Q.obj (collectQ.obj ((R₀) ⋙ q)))) := by
  refine (augmented_test (i₀) ((R₀) ⋙ q) SimplexCategory.isTerminalZero
    (initialBase (U).intersections) (support_finite X)
    (singlePresentation c s j) (single c s j) ?_).mp
      (single_inv c s j (coverTaylorQData c))
  intro n x
  exact single_projection c s j n x

theorem augmented_descent {L : Sm ⥤ CochainComplex (ModuleCat.{1} (Ainf c)) ℤ}
    (e : Q.obj (collectQ.obj ((R₀) ⋙ L)) ≅ Q.obj (collectQ.obj ((R₀) ⋙ q)))
    {D : δ ⥤ X₁} (a : Labelled.Presentation P (v ⋙ r ⋙ L) D)
    (f : (Functor.const δ).obj (L.obj A₀) ⟶ D)
    (h : ∀ n x, f.app n ≫ a.π n x = L.map (periodRestriction A₀ U
      ((v).obj (node P n x)))) :
    IsIso ((compute c).map f) := by
  have h₀ := (augmented_congr (i₀) e).mpr (augmented_site c X)
  exact (augmented_test (i₀) ((R₀) ⋙ L) SimplexCategory.isTerminalZero
    (initialBase (U).intersections) (support_finite X) a f h).mpr h₀

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
