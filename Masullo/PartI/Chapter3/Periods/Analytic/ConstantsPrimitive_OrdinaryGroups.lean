module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_GroupsLinear

/-!
# Cohomology of the ordinary coefficient objects

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the same injective derived sections as in the ordinary comparison,
now as a functor of the coefficient object.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits DerivedCategory.Plus ConstantsArrow
attribute [local instance] HasDerivedCategory.standard Functor.commShiftRightDerivedFunctorPlus
  Functor.isTriangulated_rightDerivedFunctorPlus
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
    {R : Type 1} [CommRing R] (G : C ⥤ ModuleCat.{1} R) [G.Additive] (i : ℤ)


/-- Cohomology of the derived sections of a coefficient object. -/
@[expose] def ordinaryGroups : C ⥤ ModuleCat.{1} R :=
  inDegreeZero C ⋙ Q ⋙ groups G i

theorem ordinaryGroups_additive : (ordinaryGroups G i).Additive := by
  have : (inDegreeZero C).Additive := by
    constructor
    intro X Y f g
    apply (CochainComplex.Plus.ι _).map_injective
    exact (CochainComplex.singleFunctor C 0).map_add
  have : (groups G i).Additive := by unfold groups; infer_instance
  unfold ordinaryGroups
  infer_instance

theorem ordinaryGroups_linear [Linear R C] [G.Linear R] :
    (ordinaryGroups G i).Linear R := by
  have : (inDegreeZero C).Linear R := by
    rw [Functor.linear_iff]
    intro X r
    apply (CochainComplex.Plus.ι _).map_injective
    exact (Functor.linear_iff (R := R) (CochainComplex.singleFunctor C 0)).mp inferInstance X r
  have : (Q (C := C)).Linear R := by
    rw [Functor.linear_iff]
    intro K r
    apply ι.map_injective
    exact (Functor.linear_iff (R := R) DerivedCategory.Q).mp inferInstance K.obj r
  have := groups_linear G i
  unfold ordinaryGroups
  infer_instance

theorem ordinaryGroups_nsmul (M : C) (p : ℕ) (hp : p • 𝟙 M = 0)
    (x : (ordinaryGroups G i).obj M) : p • x = 0 := by
  have := ordinaryGroups_additive G i
  have e := congrArg (ordinaryGroups G i).map hp
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at e
  exact ConcreteCategory.congr_hom e x

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
