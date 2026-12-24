module

public import Masullo.PartI.Chapter3.CompletedCrystals.DescentLiftingCore
import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting

/-! Lifting descent data along a morphism of complete cosimplicial rings. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory Opposite AlgebraicTopology
local notation "S" => Polynomial ℤ
local notation "Δ" => SimplexCategory

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. If reduced scalar extension is an equivalence
and its maps on the Hom complexes induce the three cohomology isomorphisms,
extension on complete descent data is an equivalence. -/
theorem lift_descent {C D : Δ ⥤ CommAlgCat.{0} S} (f : C ⟶ D)
    (hC : CompleteRegular C) (hD : CompleteRegular D)
    (P : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor
      (Functor.whiskerRight f (forget₂ _ CommRingCat))))
    (P₀ : Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor
      (Functor.whiskerRight f reduction)))
    (he : P₀.push.IsEquivalence) (hH : LowDegrees P₀) : P.push.IsEquivalence :=
  lift_descent_of_strat f hC hD P P₀ he hH

end Masullo.ADII.Site.Lifting
