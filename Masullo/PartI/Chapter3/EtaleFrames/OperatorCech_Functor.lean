module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Action

/-!
# The Čech product as a functor

Paper: Complete I.3.5.3.1, pp. 102–103. Products in all degrees preserve identities and composition of transformations of the factors.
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
variable {A B C : Factor ⥤ ChainAlgebra R}

theorem transform_id (A : Factor ⥤ ChainAlgebra R) :
    transform (𝟙 A) = 𝟙 (terms A) := by
  apply NatTrans.ext
  funext D
  change action (𝟙 A) D = 𝟙 _
  apply term_ext
  intro x
  rw [action_project, Category.id_comp, NatTrans.id_app]
  exact Category.comp_id _

private theorem compose_post {K : Type*} [Category* K] {a b c x y z : K}
    {i : a ⟶ b} {j : b ⟶ c} {k : a ⟶ c} {t : a ⟶ x} {u : b ⟶ y} {v : c ⟶ z}
    {f : x ⟶ y} {g : y ⟶ z}
    (hl : i ≫ u = t ≫ f) (hr : j ≫ v = u ≫ g) (ht : k ≫ v = t ≫ f ≫ g) :
    k ≫ v = (i ≫ j) ≫ v := by
  rw [ht, Category.assoc i, hr, ← Category.assoc i, hl, Category.assoc]

theorem transform_comp (v : A ⟶ B) (w : B ⟶ C) :
    transform (v ≫ w) = transform v ≫ transform w := by
  apply NatTrans.ext
  funext D
  change action (v ≫ w) D = action v D ≫ action w D
  apply term_ext
  intro x
  exact compose_post (action_project v D x) (action_project w D x)
    (action_project (v ≫ w) D x)

/-- Assemble the factors into the strict Čech diagram in positive chain algebras. -/
@[expose] def assemble (R : CommRingCat.{0}) :
    (Factor ⥤ ChainAlgebra R) ⥤ (Atlas × SimplexCategory ⥤ ChainAlgebra R) where
  obj := terms
  map := transform
  map_id := transform_id
  map_comp := transform_comp

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
