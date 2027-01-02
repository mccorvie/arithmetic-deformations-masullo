module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_MixedLift

/-!
# Sections of the atlas with a given exact coefficient functor
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}
variable {J : Type u} [PartialOrder J]

attribute [local instance] ModuleCat.hasLimitsOfShape
local notation "upN" => ComplexShape.up ℕ

local notation "Idx" => SimplexCategory × ℕᵒᵖ

variable (I : InjectiveResolution (structureSheaf g U))

open DerivedCategory VerticalTotal DiagramRoof HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

namespace Atlas

variable (D : Atlas g U J) (N : J ⥤ Idx ⥤ (Object g U)ᵒᵖ)

open Masullo.Foundations.ChartSite
attribute [local instance 2000] instHasLimitsModule

variable {R : Type u} [CommRing R] (V : ModuleCat.{u} R ⥤ ModuleCat.{u+1} A)
  [V.Additive] [PreservesLimitsOfSize.{u,u} V] [PreservesFiniteLimits V] [PreservesFiniteColimits V]

/-- Comparison on the atlas after lifting from a given coefficient category. -/
@[expose] def withCoefficients (hv : (liftAt J V).PreservesInjectiveObjects)
    (hn : ∀ j, D.Presented j (N.obj j))
    (K : J ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (e : K ⋙ V.mapHomologicalComplex upN ≅ N ⋙ functions g U) :
    V.mapDerivedCategoryPlus.obj (sections (plus K)) ≅ crystallineSections I :=
  mixedLimit V hv K (D.chartComplex I) (D.chartComplex_injective I)
    (diagramIso e.hom (fun _ ↦ inferInstance) ≪≫ D.edgesIso I N hn) ≪≫
  Plus.Q.mapIso (ObjectProperty.isoMk _
    ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso (D.globalIso I)))

end Atlas

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
