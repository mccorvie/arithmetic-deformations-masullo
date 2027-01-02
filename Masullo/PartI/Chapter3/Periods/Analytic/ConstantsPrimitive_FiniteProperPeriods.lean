module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_FlatTorsion
public import Masullo.PartI.Chapter3.Periods.ScalarComparison.PeriodCoefficientBridge
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Scalars

import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# Finite generation on the smooth proper algebraic side

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the integral Taylor cohomology of the proper scheme before
extension. Flatness is used on the kernel of multiplication by p.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices

open CategoryTheory AlgebraicGeometry
open Masullo.Foundations.PrismaticSite AOmega.ConstantsAssembly.Primitive
attribute [local instance] HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)
    {Y : Scheme.{0}} (g : Y ⟶ Base(N))


/-- The integral completed period complex for a smooth proper scheme
has finite cohomology with finite p-torsion in every degree. -/
theorem completedDW_finite_pair (s : Smooth g) (h : IsProper g) (i : ℤ) :
    finitePair (p.val : d.W) (Hmod i (completedDW d (siteD g s))) := by
  let e := (extendDWH d g s i).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso (siteDCompletionIso d g s h)
  exact finitePair_iso p.val e (finitePair_extend d.dw (DtoW_flat d) p.val _
    (finite_cohomologyD g s i h))

/-- Retain both bounds after the universe change in the proper integral
period comparison. -/
theorem liftedDW_finite_pair (s : Smooth g) (h : IsProper g) (i : ℤ) :
    finitePair (p.val : d.W) (Hmod i ((liftW d).obj (completedDW d (siteD g s)))) := by
  let e := ((ModuleCat.uliftFunctor.{1,0} d.W).mapDerivedCategoryHomologyIso i).app
    (completedDW d (siteD g s))
  exact finitePair_iso p.val e.symm
    (finitePair_lift p.val (completedDW_finite_pair d g s h i))

end Masullo.Complete.BettiLattices
