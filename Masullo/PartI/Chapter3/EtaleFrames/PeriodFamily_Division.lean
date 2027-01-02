module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Components
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodFamily_Integral

/-!
# A coherent comparison after division

Paper: Complete I.3.5.3.1, pp. 102–103. The criterion for a diagram is the ordinary quasi-isomorphism test at every singleton.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof.Family

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {C : Type 1} [SmallCategory C]

variable {R : CommRingCat.{0}} {U A B : C ⥤ ChainAlgebra R}

open Levels

variable (μ : R) (f : A ⟶ B)

/-- Inclusion of the divided subalgebra as a natural transformation. -/
@[expose] def back (h : ∀ c, Ready μ (B.obj c)) : divided μ h ⟶ B where
  app c := etaInclusion μ (h c)
  naturality c d g := etaMap_inclusion μ (h c) (h d) (B.map g)

theorem square (hp : ∀ c, (source μ (f.app c)).Positive) (h : ∀ c, Ready μ (B.obj c)) :
    right μ f hp h ≫ back μ h = left μ f hp ≫ f :=
  NatTrans.ext (funext fun c => Levels.square μ (f.app c) (hp c) (h c))

/-- The comparison in the functor quasicategory of derived algebras. -/
@[expose] def divide (hp : ∀ c, (source μ (f.app c)).Positive) (h : ∀ c, Ready μ (B.obj c))
    (hl : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (Levels.forget μ (f.app c) (hp c)))) :
    Edge (point A) (point (divided μ h)) :=
  comparison (left μ f hp) (right μ f hp h) hl

theorem divide_equiv (hp : ∀ c, (source μ (f.app c)).Positive) (h : ∀ c, Ready μ (B.obj c))
    (hl : ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (Levels.forget μ (f.app c) (hp c)))) :
    (divide μ f hp h hl).IsEquivalence ↔
      ∀ c, QuasiIso ((ChainAlgebra.evaluation R).map (lift μ (f.app c) (hp c) (h c))) :=
  comparison_equiv (left μ f hp) (right μ f hp h) hl

end Masullo.Complete.EInfinity.AlgebraRoof.Family
