module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Components

/-!
# Transition maps on products of intersections

Paper: Complete I.3.5.3.1, pp. 102–103. A target projection picks out the pullback of its label and the given restriction to the smaller open.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

open Masullo.Foundations.ChartSite
open scoped Simplicial

namespace Tuple

open Masullo.ADII.Higher
variable {R : CommRingCat.{0}} {D E F : Atlas × SimplexCategory}
variable (A : Factor ⥤ ChainAlgebra R)

/-- Change the cover, the Čech degree, or both at once. -/
@[expose] def transition (f : D ⟶ E) : term A D ⟶ term A E :=
  ChainAlgebra.productLift (factor A E) fun y =>
    project A D (pull f y) ≫ A.map (Factor.arrow f y)

theorem transition_project (f : D ⟶ E) (y : Label E) :
    transition A f ≫ project A E y = project A D (pull f y) ≫ A.map (Factor.arrow f y) :=
  rfl

theorem transition_id (D : Atlas × SimplexCategory) : transition A (𝟙 D) = 𝟙 _ := by
  apply term_ext
  intro x
  rw [transition_project, Category.id_comp]
  change project A D x ≫ A.map (𝟙 (⟨D, x⟩ : Factor)) = _
  rw [A.map_id]
  exact Category.comp_id _

theorem transition_comp (f : D ⟶ E) (g : E ⟶ F) :
    transition A (f ≫ g) = transition A f ≫ transition A g := by
  apply term_ext
  intro z
  rw [Category.assoc (transition A f), transition_project A g]
  erw [← Category.assoc (transition A f)]
  rw [transition_project A f]
  erw [Category.assoc (project A D _)]
  exact congrArg (project A D _ ≫ ·) (A.map_comp (Factor.arrow f (pull g z)) (Factor.arrow g z))

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
