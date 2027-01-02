module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_TotalLift
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Rows
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Vertices

/-!
# Divisibility through the injection bar

Paper: Complete I.3.5.3.1, pp. 102–103. This criterion uses the actual realization and its chain maps.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

open Masullo.ADII.Higher InjectionBar AlgebraicTopology Opposite
open scoped Simplicial

variable {R : CommRingCat.{0}} {A B D : ChainAlgebra R}
local notation "Z" => ComplexShape.up ℤ


/-- The positive image test on the realized map follows from detection and
positive lifts on the levels, lifts of boundaries at the preceding degree,
and vanishing of the indicated cohomology of the image realization. -/
@[expose] def barPositive (μ : R) (f : A ⟶ B) (π : A ⟶ D) (n : ℤ) (hn : 0 < n+1)
    (h : ∀ I (q : ℤ), 0 < q → Detect (μ^(n+1).toNat) ((f.app I).f q) ((π.app I).f q))
    (hs : ∀ I (q : ℤ), 0 < q → Function.Surjective ((π.app I).f q).hom)
    (hl : ∀ I, LiftBoundaries ((π.app I).f n) ((D.level I).d n (n+1)))
    (hv : ((realization R).obj D).ExactAt (n+1)) :
    PositiveImage μ ((realizationBEFunctor R).map f) n where
  K := (realization R).obj D
  π := (realization R).map π
  lift := total_lift (π := (InjectionBar.simplicial R).map π) (by omega : 0 ≤ n)
    (row_lift (π := π) ⦋0⦌ n hl)
    (fun p q hq => row_onto (π := π) ⦋p⦌ q (fun I => hs I q hq))
  vanish := hv
  kernel := fun i hi => total_detect (f := (InjectionBar.simplicial R).map f)
    (π := (InjectionBar.simplicial R).map π) hi
    (fun p q hq => row_detect (f := f) (π := π) ⦋p⦌ q (fun I => h I q hq))
end Masullo.Complete.EInfinity.BEDecalage.Residue
