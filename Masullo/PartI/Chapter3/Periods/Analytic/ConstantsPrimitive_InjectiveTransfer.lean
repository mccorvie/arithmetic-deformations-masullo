module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantComplex

/-!
# Transfer on a complex of injectives

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The pushforward has acyclic image. Thus an isomorphism before
derivation remains invertible on this chosen representative.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable
  {C : Type 2} {D : Type 2} {M : Type 2} {N : Type 2}
  [Category.{1} C] [Category.{1} D] [Category.{1} M] [Category.{1} N]
  [Abelian C] [Abelian D] [Abelian M] [Abelian N]
  [EnoughInjectives C] [EnoughInjectives D]
  (P : D ⥤ C) [P.Additive] (G : C ⥤ M) [G.Additive]
  (H : D ⥤ N) [H.Additive] (W : N ⥤ M) [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]



private theorem goodUnit (K : CochainComplex.Plus C)
    (h : ∀ n : ℤ, G.rightAcyclic (K.obj.X n)) :
    IsIso (G.mapCochainComplexPlusDerivedUnit.app K) := by
  have := Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic G
    ((HomotopyCategory.Plus.quotient C).obj K) h
  rw [G.mapCochainComplexPlusDerivedUnit_app]
  infer_instance

theorem transfer_iso_on_injectives (e : P ⋙ G ≅ H ⋙ W) (h : AcyclicImage P G)
    (K : CochainComplex.Plus D) (hK : ∀ n : ℤ, Injective (K.obj.X n)) :
    IsIso ((scalarTransfer P G H W e.hom h).app K) := by
  have hp := goodUnit G (P.mapCochainComplexPlus.obj K) (fun i => h _ (hK i))
  have hq := goodUnit H K (fun i => by
    have := hK i
    exact H.rightAcyclic_of_injective _)
  have hi : IsIso (e.hom.mapCochainComplexPlus.app K) := by
    change IsIso ((changeComplex e).hom.app K)
    infer_instance
  have ht : IsIso (G.mapCochainComplexPlusDerivedUnit.app (P.mapCochainComplexPlus.obj K) ≫
      (scalarTransfer P G H W e.hom h).app K) := by
    rw [scalarTransfer_fac]
    infer_instance
  exact IsIso.of_isIso_comp_left (G.mapCochainComplexPlusDerivedUnit.app
    (P.mapCochainComplexPlus.obj K)) _

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
