module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_BoundaryShift
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_OrdinaryGroups

/-!
# Ordinary cohomology and the shifted group

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Compare the two conventions for the single object in degree zero
by the natural isomorphism of the single functor with the quotient.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits DerivedCategory.Plus ConstantsArrow
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
    {R : Type 1} [CommRing R] (G : C ⥤ ModuleCat.{1} R) [G.Additive]


open CategoryTheory.Pretriangulated Stacks.DerivedIndexing

local notation "I" => DerivedCategory.Plus.singleFunctor C 0


/-- Identify the shift at the preceding degree. -/
def precedingIso (i : ℤ) :
    shiftFunctor (DerivedCategory.Plus C) (1 : ℤ) ⋙ groups G (i - 1) ≅ groups G i :=
  groupsShift G 1 (i - 1) ≪≫ eqToIso (congrArg (groups G) (sub_add_cancel i 1))

/-- Comparison between the two conventions for the degree-zero object. -/
def singleOrdinaryIso (C : Type 2) [Category.{1} C] [Abelian C] :
    DerivedCategory.Plus.singleFunctor C 0 ≅ inDegreeZero C ⋙ Q :=
  NatIso.ofComponents
    (fun X => ι.preimageIso ((DerivedCategory.singleFunctorIsoCompQ C 0).app X))
    (by
      intro X Y f
      apply ι.map_injective
      erw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom,
        Functor.preimageIso_hom, Functor.map_preimage, Functor.map_preimage]
      exact (DerivedCategory.singleFunctorIsoCompQ C 0).hom.naturality f)

/-- The induced comparison on cohomology. -/
def singleGroupsIso (i : ℤ) : (I ⋙ groups G i) ≅ ordinaryGroups G i :=
  Functor.isoWhiskerRight (singleOrdinaryIso C) (groups G i)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
