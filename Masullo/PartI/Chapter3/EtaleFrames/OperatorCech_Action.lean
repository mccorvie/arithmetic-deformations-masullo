module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Diagram

/-!
# The induced map on the cosimplicial diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. A natural transformation on individual intersections gives a map of the diagrams of finite products over covers and ordinals.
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

/-- Apply a transformation in each factor. -/
@[expose] def action (v : A ⟶ B) (D : Atlas × SimplexCategory) : term A D ⟶ term B D :=
  ChainAlgebra.productMap (A := factor A D) (B := factor B D)
    (fun x => v.app ⟨D, x⟩)

theorem action_project (v : A ⟶ B) (D : Atlas × SimplexCategory) (x : Label D) :
    action v D ≫ project B D x = project A D x ≫ v.app ⟨D, x⟩ :=
  rfl

private theorem project_square {K : Type*} [Category* K]
    {a b c d a' b' c' d' : K}
    {p : a ⟶ a'} {q : b ⟶ b'} {u : c ⟶ c'} {t : d ⟶ d'}
    {i : a ⟶ b} {j : b ⟶ d} {k : a ⟶ c} {l : c ⟶ d}
    {i' : a' ⟶ b'} {j' : b' ⟶ d'} {k' : a' ⟶ c'} {l' : c' ⟶ d'}
    (hi : i ≫ q = p ≫ i') (hj : j ≫ t = q ≫ j')
    (hk : k ≫ u = p ≫ k') (hl : l ≫ t = u ≫ l')
    (e : i' ≫ j' = k' ≫ l') :
    (i ≫ j) ≫ t = (k ≫ l) ≫ t := by
  rw [Category.assoc, hj, ← Category.assoc, hi, Category.assoc, e,
    Category.assoc k l t, hl, ← Category.assoc k, hk, Category.assoc]

theorem action_natural (v : A ⟶ B) (f : D ⟶ E) :
    transition A f ≫ action v E = action v D ≫ transition B f := by
  exact term_ext B fun y =>
    project_square (transition_project A f y) (action_project v E y)
      (action_project v D (pull f y)) (transition_project B f y)
      (v.naturality (Factor.arrow f y))

/-- Map of diagrams on the product of the cover and simplex categories. -/
@[expose] def transform (v : A ⟶ B) : terms A ⟶ terms B where
  app := action v
  naturality _ _ f := action_natural v f

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
