module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodCoherent_Edge
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodLevelSpan_Squares

/-!
# Naturality of the algebra class

Paper: Complete I.3.5.3.1, pp. 102–103. A commuting square on the input determines the map of the divided subalgebras and both triangles.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.AlgebraRoof

open CategoryTheory HomologicalComplex Masullo.ADII.Higher SSet
open SSet.HomotopyCategory OperatorSingleton BEDecalage.Residue DerivedCategory
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {R : CommRingCat.{0}} {P A B : ChainAlgebra R}

variable {P' A' B' : ChainAlgebra R}

theorem natural (l : P ⟶ A) (r : P ⟶ B) (hl : QuasiIso ((ChainAlgebra.evaluation R).map l))
    (l' : P' ⟶ A') (r' : P' ⟶ B') (hl' : QuasiIso ((ChainAlgebra.evaluation R).map l'))
    (u : A ⟶ A') (v : B ⟶ B') (k : P ⟶ P') (ha : k ≫ l' = l ≫ u) (hb : k ≫ r' = r ≫ v) :
    (realize R).map u ≫ span l' r' hl' = span l r hl ≫ (realize R).map v := by
  have := (map_iso_iff l).mpr hl
  apply (cancel_epi ((realize R).map l)).mp
  rw [← Category.assoc, ← Functor.map_comp, ← ha, Functor.map_comp, Category.assoc,
    span_left, ← Category.assoc, span_left, ← Functor.map_comp, hb, Functor.map_comp]

open Levels

theorem natural_integral (μ : R) (f : A ⟶ B) (g : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (e : f ≫ v = u ≫ g) (hp : (source μ f).Positive) (hq : (source μ g).Positive)
    (h : Ready μ B) (k : Ready μ B')
    (ha : QuasiIso ((ChainAlgebra.evaluation R).map (Levels.forget μ f hp)))
    (hb : QuasiIso ((ChainAlgebra.evaluation R).map (Levels.forget μ g hq))) :
    (realize R).map u ≫ span (Levels.forget μ g hq) (Levels.lift μ g hq k) hb =
      span (Levels.forget μ f hp) (Levels.lift μ f hp h) ha ≫ (realize R).map (etaMap μ h k v) :=
  natural _ _ _ _ _ _ _ _ (integralMap μ f g u v e hp hq)
    (forget_natural μ f g u v e hp hq) (lift_natural μ f g u v e hp hq h k).symm

end Masullo.Complete.EInfinity.AlgebraRoof
