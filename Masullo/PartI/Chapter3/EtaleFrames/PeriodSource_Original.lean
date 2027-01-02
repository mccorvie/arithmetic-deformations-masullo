module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodSource_Habiro
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOrdinal_Total
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_Comparison

/-!
# The algebra sources before changing coefficients

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.1.1, p. 98. Identify the
two strict models by the universal property of the limits of the very
same discrete algebras. For Taylor this includes the h-adic tower.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource

open CategoryTheory SSet Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
open Masullo.ADII.Higher Masullo.ADII.Scholze Masullo.Complete.EInfinity
open SectionLimit AlgebraTotalization AbsoluteTaylor PrincipalTower
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "HB" => Hab.commonFunctor habiroData
local notation "SB" => Affine.commonFunctor
local notation "D(" R ")" => TotalLoc.derivedAlgebras (CommRingCat.of R)

/-- Realization of the given chain algebra functor. -/
@[expose] def habiro : nerve Sm ⟶ (D(Habiro)).obj :=
  nerveMap HB ≫ OperatorOrdinal.realize Habiro

theorem habiro_simplex {n : SimplexCategoryᵒᵖ} (x : (nerve Sm).obj n) :
    habiro.app n x = (OperatorRealization.algebras (CommRingCat.of Habiro)).app n
      (x ⋙ habiroAlgebraFunctor) := rfl

/-- Realization of the same cosimplicial model as in the absolute theorem. -/
@[expose] def absolute : nerve Sm ⟶ (D(Sh)).obj :=
  nerveMap SB ≫ OperatorOrdinal.realize Sh

theorem habiro_limit :
    Alike habiro (nerveMap HB ≫ (RelativeTower.universal Habiro).functor) :=
  (OperatorOrdinal.compare_total Habiro).pre (nerveMap HB)

section

theorem realize_limit (R : Type) [CommRing R]
    (U : TotalFamily (R := CommRingCat.of R) (RelativeTower.inputs R)) :
    Alike (OperatorOrdinal.realize R) U.functor := by
  have := (D(R)).property
  obtain ⟨e, he, -⟩ := (RelativeTower.universal R).exists_equivalence U
  exact (OperatorOrdinal.compare_total R).trans (alike_iff_exists.mpr ⟨e, he⟩)

end

theorem absolute_limit :
    Alike absolute (nerveMap SB ≫ AbsoluteTaylor.universal.functor) :=
  (realize_limit Sh AbsoluteTaylor.universal).pre (nerveMap SB)

theorem absolute_tower :
    Alike absolute (nerveMap (SB ⋙ AbsoluteTaylor.complete (algebraMap S Sh h)) ≫
      AbsoluteTaylor.universal.functor) :=
  absolute_limit.trans absolute_algebra_comparison.1

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PeriodSource
