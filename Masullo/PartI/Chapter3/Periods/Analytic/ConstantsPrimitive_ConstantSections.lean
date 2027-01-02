module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ConstantLimit
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedPlusExactSquare

/-!
# Derived sections of constant towers

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
This comparison is natural for all bounded below complexes,
including the maps from a sheaf to a complex of injectives.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Δ(" C ")" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)


/-- Apply a functor to a constant diagram. -/
@[expose] def constantSwap {C D : Type 2} [Category.{1} C] [Category.{1} D] (G : C ⥤ D) :
    G ⋙ Δ(D) ≅ Δ(C) ⋙ levelwise G :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j f
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ G.map (𝟙 X)
    rw [G.map_id])) (by
      intro X Y f
      apply NatTrans.ext
      funext i
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
    [EnoughInjectives (ℕᵒᵖ ⥤ C)] {R : Type 1} [CommRing R]
    (G : C ⥤ ModuleCat.{1} R) [G.Additive]

local notation "M" => (ModuleCat R : Type 2)

/-- Passing to the constant tower and taking the derived limit of
derived sections gives back derived sections naturally. -/
def constantSections :
    Q ⋙ G.rightDerivedFunctorPlus ≅
      (Δ(C)).mapCochainComplexPlus ⋙ Q ⋙ (levelwise G).rightDerivedFunctorPlus ⋙
        RlimModules R := by
  have : (Δ(C)).PreservesInjectiveObjects := const_preserves_injectives C
  let e := Functor.rightDerivedFunctorPlusExactSquareIso (constantSwap G)
    (fun I h => Functor.rightAcyclic_obj_of_preservesInjectiveObjects _ _ I h)
  exact Functor.isoWhiskerLeft (Q ⋙ G.rightDerivedFunctorPlus) (constantLimitIso R).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft Q e) (RlimModules R) ≪≫
    Functor.isoWhiskerRight (factors Δ(C)).symm
      ((levelwise G).rightDerivedFunctorPlus ⋙ RlimModules R)

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
