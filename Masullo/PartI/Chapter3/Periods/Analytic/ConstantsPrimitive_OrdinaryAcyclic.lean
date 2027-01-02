module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_AcyclicTransfer

/-!
# The cohomology map on an acyclic direct image

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The isomorphism concerns the original coefficient arrow in every
degree, including the unit and the choice of derived transfer.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso


variable {C D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
    {R : Type 1} [CommRing R] (P : D ⥤ C) [P.Additive]
    (G : C ⥤ ModuleCat.{1} R) [G.Additive]


theorem ordinarySite_acyclic (h : AcyclicImage P G) {X : C} {Y : D}
    (a : X ⟶ P.obj Y) [IsIso a] (hy : P.rightAcyclic Y) (i : ℤ) :
    IsIso (ordinarySite P G h a i) := by
  have := siteArrow_acyclic P G h a hy
  unfold ordinarySite
  exact (DerivedCategory.homologyFunctor (ModuleCat.{1} R) i).map_isIso
    (ι.map (siteArrow P G (P ⋙ G) (𝟙 _) h a))

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
