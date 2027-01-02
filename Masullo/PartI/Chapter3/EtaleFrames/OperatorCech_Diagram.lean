module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCech_Transition

/-!
# The cosimplicial diagram on every framed cover

Paper: Complete I.3.5.3.1, pp. 102–103. Composing with every ordinal operator is encoded in a single functor. It is strictly natural for refinement of covers.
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

/-- The diagram of all Čech terms, prior to any totalization. -/
@[expose] def terms : Atlas × SimplexCategory ⥤ ChainAlgebra R where
  obj := term A
  map := transition A
  map_id := transition_id A
  map_comp := transition_comp A

/-- The corresponding family of cosimplicial diagrams indexed by covers. -/
@[expose] def cosimplicial : Atlas ⥤ CosimplicialObject (ChainAlgebra R) :=
  Functor.curry.obj (terms A)

theorem cosimplicial_project {X : Atlas} {m n : SimplexCategory}
    (u : m ⟶ n) (y : Label (X, n)) :
    ((cosimplicial A).obj X).map u ≫ project A _ y =
      project A (X, m) (pull (CategoryTheory.Prod.mkHom (𝟙 X) u) y) ≫ A.map (Factor.arrow (CategoryTheory.Prod.mkHom (𝟙 X) u) y) :=
  transition_project A (CategoryTheory.Prod.mkHom (𝟙 X) u) y

theorem refinement_project {X Y : Atlas} (f : X ⟶ Y) (n : SimplexCategory)
    (y : Label (Y, n)) :
    ((cosimplicial A).map f).app n ≫ project A _ y =
      project A (X, n) (pull (CategoryTheory.Prod.mkHom f (𝟙 n)) y) ≫ A.map (Factor.arrow (CategoryTheory.Prod.mkHom f (𝟙 n)) y) :=
  transition_project A (CategoryTheory.Prod.mkHom f (𝟙 n)) y

end Tuple

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
