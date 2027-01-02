module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TruncationEstimate

import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedLinear

/-!
# Scalar linearity of derived sections and sheafification

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The maps on cohomology retain the integral scalar. Sheafification
uses the adjunction with the linear inclusion of sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C E : Type 2} [Category.{1} C] [Category.{1} E] [Abelian C] [Abelian E]
    {A : Type 1} [CommRing A]
local notation "M" => (ModuleCat A : Type 2)


theorem linear_derived [IsGrothendieckAbelian.{1} C]
    [Linear A C] [Linear A E] (F : C ⥤ E) [F.Additive] [F.Linear A] :
    (totalRightDerived F).Linear A :=
  Functor.linear_of_isRightDerivedFunctor A (HomotopyCategory.quasiIso C (.up ℤ))
    (totalRightDerived F) ((homotopyMap F).totalRightDerivedUnit Qh _)

theorem linear_adj [Linear A C] [Linear A E] {F : C ⥤ E} {G : E ⥤ C}
    (a : F ⊣ G) [G.Linear A] : F.Linear A := by
  rw [Functor.linear_iff]
  intro X r
  apply (a.homEquiv X (F.obj X)).injective
  rw [a.homEquiv_unit,a.homEquiv_unit,G.map_smul,G.map_id,
    ← Functor.comp_map,← a.unit.naturality,Functor.id_map]
  change (r • 𝟙 X) ≫ a.unit.app X = a.unit.app X ≫ (r • 𝟙 (G.obj (F.obj X)))
  rw [Linear.smul_comp,Category.id_comp,Linear.comp_smul]
  exact congrArg (fun u => r • u) (Category.comp_id (a.unit.app X)).symm

variable {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D)

theorem sheafification_linear : (presheafToSheaf J M).Linear A := by
  have : (sheafToPresheaf J M).Linear A := by
    rw [Functor.linear_iff]
    intro X r
    rfl
  exact linear_adj (sheafificationAdjunction J M)

theorem limit_linear {B : Type 1} [Category.{0} B] [HasLimitsOfShape B M] :
    (lim : (B ⥤ M) ⥤ M).Linear A := by
  rw [Functor.linear_iff]
  intro X r
  apply limit.hom_ext
  intro j
  change limMap (r • 𝟙 X) ≫ limit.π X j = _
  rw [limMap_π,Linear.smul_comp,Category.id_comp]
  change limit.π X j ≫ (r • 𝟙 (X.obj j)) = _
  rw [Linear.comp_smul,Category.comp_id]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive.Power
