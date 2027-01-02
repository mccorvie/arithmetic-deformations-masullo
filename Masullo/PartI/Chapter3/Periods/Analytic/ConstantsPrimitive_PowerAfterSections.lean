module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DiagramBounds

import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.BoundedAmplitude

/-!
# A power factorization after taking derived sections

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
A left t-exact functor followed by cohomology in degree i is insensitive
to the part above i. The maps obtained through décalage apply to the
unbounded derived functor on a bounded below object.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open Stacks.Cohomology.SiteCohomologyPresheaf

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)
    (A : Type 1) [CommRing A]

local instance sectionFunctorGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

local notation "M" => (ModuleCat A : Type 2)
local notation "S" => Sheaf J M

theorem sections_factor (t : A) (G : S ⥤ M) [G.Additive] [G.Linear A]
    (X : DerivedCategory S) (b i : ℤ) [X.IsGE b] :
    powerFactor t ((totalRightDerived G ⋙ homologyFunctor M i).obj X)
      ((totalRightDerived G ⋙ homologyFunctor M i).obj ((Lη J A t).obj X)) := by
  have : EnoughInjectives S := IsGrothendieckAbelian.enoughInjectives.{1}
  obtain ⟨_,_⟩ := exists_isTriangulated_totalRightDerived G
  let l := fromSmall J A
  let F := l ⋙ totalRightDerived G
  let H := homologyFunctor M i
  let : l.CommShift ℤ := by unfold l fromSmall; infer_instance
  have : l.IsTriangulated := by unfold l fromSmall; infer_instance
  have : l.Linear A := fromSmall_linear J A
  have := linear_derived (A := A) G
  have : H.Linear A := homologyFunctor_linear (C := M) A i
  have hF (Z : DerivedCategory (AsSmall.{1} Bᵒᵖ ⥤ M)) (hZ : Z.IsGE (i+1)) :
      (F.obj Z).IsGE (i+1) := by
    have := fromSmall_lower J A Z (i+1)
    exact derived_lower_bound G ((fromSmall J A).obj Z) (i+1)
  have := toSmall_lower J A X b
  have e := factor_derived t (F ⋙ H) ((toSmall J A).obj X) b i (upper_iso F i hF)
  rw [Lη_eq]
  exact powerFactor_iso t ((totalRightDerived G ⋙ H).mapIso ((retractIso J A).app X).symm)
    (Iso.refl _) e

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
