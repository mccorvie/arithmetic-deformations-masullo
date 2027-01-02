module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_DerivedTower

/-!
# Global sections on the two towers

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
The right adjoints on the two sites preserve injective diagrams
of modules.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
attribute [local instance] HasDerivedCategory.standard

variable {B : Type 1} [Category.{0} B] [HasFiniteLimits B] (V : Data B)
    (R : Type 1) [CommRing R]

theorem levelGlobal_injective : (levelwise (global V R)).PreservesInjectiveObjects := by
  have : PreservesFiniteLimits (constantSheaf (EtaleSite V) (ModuleCat.{1} R)) := by
    unfold constantSheaf
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((constantSheafAdj (EtaleSite V) (ModuleCat.{1} R)
      (terminalIsTerminal (C := B))).whiskerRight ℕᵒᵖ)

theorem levelDirect_injective :
    (levelwise (directImage V R ⋙ global V R)).PreservesInjectiveObjects := by
  have := levelGlobal_injective V R
  change (levelwise (directImage V R) ⋙ levelwise (global V R)).PreservesInjectiveObjects
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
