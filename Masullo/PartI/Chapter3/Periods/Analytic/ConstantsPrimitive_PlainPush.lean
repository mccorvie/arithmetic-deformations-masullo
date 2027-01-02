module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransferComparison

/-!
# Ordinary scalar restriction on both sites

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The untowered form of the argument for restriction on towers in
ConstantsToAInfAssembly_Limits. The direct image and the evaluation
functors on sheaves of modules respect multiplication by scalars.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow ProEtale
attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance] enoughSheaves ConstantsArrow.enoughTowers levelLex levelRex
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)

theorem restrict_injective {B : Type 1} [Category.{0} B]
    (J : GrothendieckTopology B) (hf : f.Flat) :
    (sheafCompose J (ModuleCat.restrictScalars.{1} f)).PreservesInjectiveObjects := by
  let E := ModuleCat.extendScalars.{1,1,1} f
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).isLeftAdjoint
  have : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let L := Sheaf.composeAndSheafify J E
  have : L.PreservesMonomorphisms := by
    constructor
    intro X Y g hg
    have (i : Bᵒᵖ) : Mono ((Functor.whiskerRight g.hom E).app i) :=
      E.map_mono (((sheafToPresheaf J (ModuleCat.{1} R) ⋙ (evaluation Bᵒᵖ _).obj i)).map g)
    have : Mono (Functor.whiskerRight g.hom E) := NatTrans.mono_of_mono_app _
    exact (presheafToSheaf J (ModuleCat.{1} A)).map_mono (Functor.whiskerRight g.hom E)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f))

theorem push_injective (hf : f.Flat) : (push S f).PreservesInjectiveObjects := by
  have := restrict_injective f (EtaleSite S) hf
  unfold push
  infer_instance

theorem sections_linear (A : Type 1) [CommRing A] :
    (directImage S A ⋙ global S A).Linear A := by
  rw [Functor.linear_iff]
  intro X r
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
