module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPeriod_Horizontal

/-!
# Recognizing a map on a period nerve

Paper: Complete I.3.5.3.1, pp. 102–103. Equality on all terms of the alternating complex detects equality before passing to the derived category.
-/

public section
noncomputable section


namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory AlgebraicTopology Masullo.Foundations.ChartSite
open NormalizedLimit
open scoped Simplicial

variable {A : Type} [CommRing A] {X Y : SimplexCategory ⥤ CommAlgCat.{0} A}

local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A : Type 1)

theorem equal_of_alternating {f g : X ⟶ Y}
    (h : (Alt).map (nerveModulesMap f) = (Alt).map (nerveModulesMap g)) : f = g := by
  apply NatTrans.ext
  funext m
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun x => ?_
  exact congrArg (fun t => (t.f m.len).hom x) h

theorem modules_id (Z : SimplexCategory ⥤ CommAlgCat.{0} A) :
    nerveModulesMap (𝟙 Z) = 𝟙 _ := rfl

theorem modules_comp {Z : SimplexCategory ⥤ CommAlgCat.{0} A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    nerveModulesMap (f ≫ g) = nerveModulesMap f ≫ nerveModulesMap g := rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
