module

public import Masullo.AppendixA.PeriodComparison.GeometricBaseChange.ProEtale

/-!
# Unique division of linear maps

Paper: Complete I.3.5.3.1, p. 102 and A.7.6.11, p. 595. A map divisible term by term has a
canonical linear quotient when the scalar acts injectively on the target.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralLift

open CategoryTheory Masullo.ADI.Scholze
variable {R : Type} [CommRing R] {c : R}

variable {M N : ModuleCat.{0} R}

@[expose] def Factors (c : R) (f : M ⟶ N) : Prop := ∀ x, ∃ y : N, f.hom x = c • y

theorem exists_linear (h : IsSMulRegular N c) (f : M ⟶ N) (hf : Factors c f) :
    ∃ g : M ⟶ N, ∀ x, f.hom x = c • g.hom x := by
  choose u hu using (show ∀ x, ∃ y : N, f.hom x = c • y from hf)
  let v : M →ₗ[R] N :=
    { toFun := u
      map_add' := by
        intro x y
        apply h
        change c • u (x+y) = c • (u x + u y)
        rw [smul_add, ← hu, ← hu, ← hu, map_add]
      map_smul' := by
        intro a x
        apply h
        change c • u (a • x) = c • (a • u x)
        rw [smul_comm c a, ← hu, ← hu, map_smul] }
  exact ⟨ModuleCat.ofHom v,hu⟩

/-- The unique quotient of a linear map by a regular scalar on the target. -/
@[expose] def divide (h : IsSMulRegular N c) (f : M ⟶ N) (hf : Factors c f) : M ⟶ N :=
  (exists_linear h f hf).choose

theorem divide_eq (h : IsSMulRegular N c) (f : M ⟶ N) (hf : Factors c f) (x : M) :
    c • (divide h f hf).hom x = f.hom x :=
  ((exists_linear h f hf).choose_spec x).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralLift
