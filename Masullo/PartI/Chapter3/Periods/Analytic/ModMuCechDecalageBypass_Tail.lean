module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Derived
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Completion
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Limit
import StacksFrontier.Algebra.Homology.DerivedCategory.RightAcyclicComposite
import StacksFrontier.Algebra.Homology.DerivedCategory.CochainComplexPlusDerivedUnit
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The two terms of the derived p-completion tower

The first derived limit has invertible multiplication by p because
its shift to the tail is an isomorphism. The second tower is constant.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type 2} [Category.{1} C] [Abelian C]

private def toTail (p : ℕ) (X : C) :
    pPowerTower p X ≅ successor ⋙ pPowerTower p X :=
  NatIso.ofComponents (fun n => Iso.refl X) fun {n m} _ => by
    dsimp only [Functor.comp_map, pPowerTower, successor, Iso.refl_hom, unop_op]
    rw [Category.comp_id, Category.id_comp, Nat.add_sub_add_right]

private theorem toTail_transition (p : ℕ) (X : C) :
    (toTail p X).hom ≫ transition (pPowerTower p X) = p • 𝟙 _ := by
  ext n
  change 𝟙 X ≫ (p ^ (n.unop + 1 - n.unop) • 𝟙 X) = p • 𝟙 X
  rw [Category.id_comp, Nat.add_sub_cancel_left, pow_one]

variable [HasLimitsOfShape ℕᵒᵖ C] [EnoughInjectives C] [EnoughInjectives (ℕᵒᵖ ⥤ C)]
local notation "L" => (lim : (ℕᵒᵖ ⥤ C) ⥤ C)
local notation "F" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)
local notation "H" => (Plus.singleFunctor (ℕᵒᵖ ⥤ C) 0 ⋙ Functor.rightDerivedFunctorPlus L ⋙ Plus.ι)

variable [Functor.Additive (lim : (ℕᵒᵖ ⥤ C) ⥤ C)]

/-- Multiplication by p is invertible on the inverse system's derived limit
when all successive transition maps are multiplication by p. -/
theorem pPower_invertible (p : ℕ) (X : C) :
    IsIso (p • 𝟙 ((H).obj (pPowerTower p X))) := by
  have hi : IsIso ((H).map (transition (pPowerTower p X))) :=
    derived_limit_transition_isIso _
  rw [← (H).map_id, ← (H).map_nsmul, ← toTail_transition, Functor.map_comp]
  infer_instance

private theorem const_acyclic (X : C) : (L).rightAcyclic ((F).obj X) := by
  let e : 𝟭 C ≅ F ⋙ L := asIso constLimAdj.unit
  have : (F).PreservesInjectiveObjects := const_preserves_injectives C
  have : PreservesFiniteLimits (F ⋙ L) := preservesFiniteLimits_of_natIso e
  have : PreservesFiniteColimits (F ⋙ L) := preservesFiniteColimits_of_natIso e
  have : PreservesFiniteLimits F := ⟨by intros; infer_instance⟩
  have : PreservesFiniteColimits F := ⟨by intros; infer_instance⟩
  have hFL : ∀ I : C, Injective I → (L).rightAcyclic ((F).obj I) := fun I h =>
    Functor.rightAcyclic_obj_of_preservesInjectiveObjects F L I h
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
  intro n hn
  exact IsZero.of_iso
    ((Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat (F ⋙ L) X).1
      ((F ⋙ L).rightAcyclic_of_exact X) n hn)
    (Stacks.Cohomology.AffineComparison.rightDerivedCollapseIso F L hFL X
      ((F).rightAcyclic_of_exact X) n).symm

/-- The derived limit unit computes the ordinary limit on constant inverse systems. -/
theorem constant_unit (X : C) :
    IsIso ((L).rightDerivedFunctorPlusUnit.app ((inDegreeZero _).obj ((F).obj X))) := by
  let K := (inDegreeZero _).obj ((F).obj X)
  have u : ∀ n : ℤ, (L).rightAcyclic (K.obj.X n) := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact const_acyclic X
    · have hz : IsZero (K.obj.X n) := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 ((F).obj X) n hn
      have := hz.injective
      exact (L).rightAcyclic_of_injective _
  have hu := Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic L
    ((HomotopyCategory.Plus.quotient _).obj K) u
  have hu' : (L).rightDerivedFunctorPlusUnit.app K =
      (Plus.quotientCompQhIso C).inv.app ((L).mapCochainComplexPlus.obj K) ≫
      Plus.Qh.map ((L).quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
      (L).rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient _).obj K) ≫
      (L).rightDerivedFunctorPlus.map ((Plus.quotientCompQhIso _).hom.app K) :=
    (L).rightDerivedFunctorPlusUnit_app K
  rw [hu']
  infer_instance

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
