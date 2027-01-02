module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementCech
public import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution

/-!
# Strict lifting from a module in degree zero

Paper: Complete I.3.5.3.1, p. 102. A quasi-isomorphic replacement of a module
admits strict comparison with any nonnegative complex of injectives.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex ComplexShape StacksDraft.TotalComplexQuasiIso
open Stacks.DerivedFunctor FixedCech

attribute [local instance] HasDerivedCategory.standard

variable {A B C : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C]
  [Abelian A] [Abelian B] [Abelian C]

local notation "cc" => ComplexShape.up ℤ

theorem single_homotopy_eq {X : A} {I : CochainComplex A ℤ} [I.IsStrictlyGE 0]
    {f g : (single A cc 0).obj X ⟶ I} (h : Homotopy f g) : f = g := by
  apply from_single_hom_ext
  have hm := h.comm 0
  rw [dNext_eq h.hom (show (cc).Rel 0 1 from rfl),
    prevD_eq h.hom (show (cc).Rel (-1) 0 from rfl)] at hm
  have e₁ : ((single A cc 0).obj X).d 0 1 = 0 :=
    (isZero_single_obj_X _ _ _ _ (by decide : (1 : ℤ) ≠ 0)).eq_of_tgt _ _
  have e₂ : I.d (-1) 0 = 0 := (I.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src _ _
  rwa [e₁, e₂, zero_comp, comp_zero, zero_add, zero_add] at hm

theorem resolution_lift {X : A} {I J : CochainComplex A ℤ}
    (i : (single A cc 0).obj X ⟶ I) [QuasiIso i]
    (t : (single A cc 0).obj X ⟶ J) [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)] :
    ∃ f : I ⟶ J, i ≫ f = t := by
  have := CochainComplex.isKInjective_of_injective J 0
  obtain ⟨f, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso i t).1
  exact ⟨f, single_homotopy_eq h⟩

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
