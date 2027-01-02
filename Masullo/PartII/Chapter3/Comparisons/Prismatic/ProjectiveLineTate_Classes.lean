module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate_DeRham
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate_Point
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate_Scalars
public import StacksFrontier.AlgebraicGeometry.DeRham.ProjectiveSpaceDeRhamEveryDimension

/-!
# The de Rham cohomology of the projective line

Complete, Theorem II.3.8.1.2, p. 207 (proof). The de Rham cohomology of the projective line over a
ring `T` is free on the unit in degree zero and on the first power of `c₁^dR(𝒪(1))` in degree two,
and vanishes in the other degrees. This is Stacks, Tag 0FMJ, for `n = 1`, read on
`zariskiDeRhamCohomology` through `zariskiDeRhamIso`.
-/

public section
noncomputable section

namespace Masullo.ADIV.ProjectiveLineTate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 Masullo.ADIV.PrimeComparison
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.AlgebraicGeometry.ProjectiveSpaceDeRham
open Stacks.AlgebraicGeometry.ProjectiveSpaceHodge

attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra

universe u

variable (T : Type u) [CommRing T]

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The unit `1` in the de Rham cohomology of
the projective line in degree zero. -/
@[expose] def deRhamUnitClass : (DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0).obj
    (zariskiDeRhamCohomology (projectiveLineMap T)) :=
  (zariskiDeRhamIso (projectiveLineMap T) 0).inv.hom
    (Scheme.Hom.deRhamUnit (X := AlgebraicGeometry.Proj (polyGrading T 1)) (projectiveLineMap T))

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The first power of the de Rham class
`c₁^dR(𝒪(1))` of the projective line, in degree two. -/
@[expose] def deRhamChernClass : (DerivedCategory.homologyFunctor (ModuleCat.{u} T) 2).obj
    (zariskiDeRhamCohomology (projectiveLineMap T)) :=
  (zariskiDeRhamIso (projectiveLineMap T) 2).inv.hom
    (Scheme.Hom.deRhamChernPow (X := AlgebraicGeometry.Proj (polyGrading T 1)) (projectiveLineMap T)
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading T 1) 1)
      (isInvertible_projectiveTwistingSheafOne T 1) 1)

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The unit map `T → RΓ_dR(ℙ¹)`, the map with
class `deRhamUnitClass`. -/
def deRhamUnitMap : (DerivedCategory.singleFunctor (ModuleCat.{u} T) 0).obj (ModuleCat.of T T) ⟶
    zariskiDeRhamCohomology (projectiveLineMap T) :=
  ((unitValue_bijective _).2 (deRhamUnitClass T)).choose

/-- The class of the de Rham unit map is the unit. -/
theorem deRhamUnitMap_value : unitValue (deRhamUnitMap T) = deRhamUnitClass T :=
  ((unitValue_bijective _).2 (deRhamUnitClass T)).choose_spec

section Transport

variable {T}

private theorem plcl_basis {M N : ModuleCat.{u} T} (e : M ≅ N) (b : Module.Basis (Fin 1) T N)
    (x : N) (hb : b 0 = x) : Function.Bijective fun c : T => c • e.inv.hom x := by
  have h₁ : Function.Bijective fun c : T => c • x := by
    have h : (fun c : T => c • x) = fun c : T => b.equivFun.symm fun _ => c := by
      funext c
      rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_one, hb]
    rw [h]
    exact b.equivFun.symm.bijective.comp
      ⟨fun c d h => congrFun h 0, fun g => ⟨g 0, funext fun i => by rw [Subsingleton.elim i 0]⟩⟩
  have h₂ : (fun c : T => c • e.inv.hom x) = e.inv.hom ∘ fun c : T => c • x :=
    funext fun c => (map_smul e.inv.hom c x).symm
  exact h₂ ▸ ((ConcreteCategory.isIso_iff_bijective e.inv).mp inferInstance).comp h₁

private theorem plcl_classes
    (p : AlgebraicGeometry.Proj (polyGrading T 1) ⟶ Spec (CommRingCat.of T))
    (h : projToSpecCoeff T 1 = p) :
    (Function.Bijective fun c : T => c • (show (DerivedCategory.homologyFunctor (ModuleCat.{u} T)
      0).obj (zariskiDeRhamCohomology p) from
        (zariskiDeRhamIso p 0).inv.hom (Scheme.Hom.deRhamUnit p))) ∧
    (Function.Bijective fun c : T => c • (show (DerivedCategory.homologyFunctor (ModuleCat.{u} T)
      2).obj (zariskiDeRhamCohomology p) from
        (zariskiDeRhamIso p 2).inv.hom (Scheme.Hom.deRhamChernPow p
          (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading T 1) 1)
          (isInvertible_projectiveTwistingSheafOne T 1) 1))) ∧
    ∀ i : ℤ, i ≠ 0 → i ≠ 2 → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) i).obj
      (zariskiDeRhamCohomology p)) := by
  subst h
  obtain ⟨h₁, h₂⟩ := exists_basis_and_isZero_projectiveDeRhamCohomology T 1
  refine ⟨?_, ?_, fun i h₀ h₃ => ?_⟩
  · obtain ⟨b, hb⟩ := h₁ 0 (by decide)
    exact plcl_basis (zariskiDeRhamIso (projToSpecCoeff T 1) 0) b _ hb
  · obtain ⟨b, hb⟩ := h₁ 1 le_rfl
    exact plcl_basis (zariskiDeRhamIso (projToSpecCoeff T 1) 2) b _ hb
  · refine (h₂ i fun k hk => ?_).of_iso (zariskiDeRhamIso (projToSpecCoeff T 1) i)
    interval_cases k
    · exact h₀
    · exact h₃

end Transport

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The de Rham cohomology of the projective
line in degree zero is free on the unit. -/
theorem deRhamUnitClass_bijective : Function.Bijective fun c : T => c • deRhamUnitClass T :=
  (plcl_classes (projectiveLineMap T) (projToSpecCoeff_eq_projectiveLineMap T)).1

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The de Rham cohomology of the projective
line in degree two is free on the first power of `c₁^dR(𝒪(1))`. -/
theorem deRhamChernClass_bijective : Function.Bijective fun c : T => c • deRhamChernClass T :=
  (plcl_classes (projectiveLineMap T) (projToSpecCoeff_eq_projectiveLineMap T)).2.1

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The de Rham cohomology of the projective
line vanishes outside the degrees zero and two. -/
theorem isZero_deRham_projectiveLine (i : ℤ) (h₀ : i ≠ 0) (h₂ : i ≠ 2) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) i).obj
      (zariskiDeRhamCohomology (projectiveLineMap T))) :=
  (plcl_classes (projectiveLineMap T) (projToSpecCoeff_eq_projectiveLineMap T)).2.2 i h₀ h₂

end Masullo.ADIV.ProjectiveLineTate
