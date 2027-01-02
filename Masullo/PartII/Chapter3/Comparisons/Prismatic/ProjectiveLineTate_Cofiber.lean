module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineTate_Scalars

/-!
# Cofibres of units and modules in one degree

Complete, Definition II.3.8.1.1 and Theorem II.3.8.1.2, pp. 206–207 (proof). If `X → Y` is an
isomorphism on cohomology in degree zero and `X` is concentrated there, the cofibre has the
cohomology of `Y` outside degree zero (`isIso_cofiber`, `isZero_cofiber`). An object whose only
cohomology lies in degree zero and is free on one generator is the base ring placed in degree zero
(`isIso_of_unitValue`).
-/

public section
noncomputable section

namespace Masullo.ADIV.ProjectiveLineTate

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance] HasDerivedCategory.standard

universe u

section Triangle

variable {C : Type*} [Category* C] [Abelian C] {T : Triangle (DerivedCategory C)}

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). Outside degree zero the cofibre of a unit
which is injective in degree zero has the cohomology of the target of the unit. -/
theorem isIso_cofiber
    (hT : T ∈ distTriang (DerivedCategory C))
    (h₁ : ∀ i, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor C i).obj T.obj₁))
    (h : Mono ((DerivedCategory.homologyFunctor C 0).map T.mor₁)) (i : ℤ)
    (hi : i ≠ 0) : IsIso ((DerivedCategory.homologyFunctor C i).map T.mor₂) := by
  have hm : Mono ((DerivedCategory.homologyFunctor C i).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT i).mpr
      ((h₁ i hi).eq_of_src _ _)
  have he : Epi ((DerivedCategory.homologyFunctor C i).map T.mor₂) := by
    refine (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl).mpr ?_
    by_cases hj : i + 1 = 0
    · obtain rfl : i = -1 := by omega
      exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0 rfl).mp h
    · exact (h₁ (i + 1) hj).eq_of_tgt _ _
  exact isIso_of_mono_of_epi _

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). The cofibre of a unit which is surjective
in degree zero has no cohomology in degree zero. -/
theorem isZero_cofiber
    (hT : T ∈ distTriang (DerivedCategory C))
    (h₁ : ∀ i, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor C i).obj T.obj₁))
    (h : Epi ((DerivedCategory.homologyFunctor C 0).map T.mor₁)) :
    IsZero ((DerivedCategory.homologyFunctor C 0).obj T.obj₃) := by
  have h₂ : (DerivedCategory.homologyFunctor C 0).map T.mor₂ = 0 :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 0).mp h
  have he : Epi ((DerivedCategory.homologyFunctor C 0).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT 0 1 rfl).mpr
      ((h₁ 1 one_ne_zero).eq_of_tgt _ _)
  exact IsZero.of_epi_eq_zero _ h₂

end Triangle

section Modules

variable {R : Type u} [CommRing R]

/-- The cohomology of a module placed in degree zero vanishes in the other degrees. -/
theorem isZero_homology_single (M : ModuleCat.{u} R) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). On cohomology in degree zero, a map out of
the base ring is bijective exactly when its class generates a free module of rank one. -/
theorem isIso_homology_zero_iff {T : DerivedCategory (ModuleCat.{u} R)}
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ T) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map f) ↔
      Function.Bijective fun r : R => r • unitValue f := by
  have h : (fun r : R => r • unitValue f) =
      (DerivedCategory.homologyFromSingle (ModuleCat.of R R) T 0 f).hom :=
    funext fun r => (homologyFromSingle_value f r).symm
  rw [h]
  refine Iff.trans ?_ (ConcreteCategory.isIso_iff_bijective
    (DerivedCategory.homologyFromSingle (ModuleCat.of R R) T 0 f))
  rw [DerivedCategory.homologyFromSingle_apply]
  exact (isIso_comp_left_iff _ _).symm

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). A map from the base ring in degree zero to
an object without cohomology in other degrees is an isomorphism if its class generates a free module
of rank one. -/
theorem isIso_of_unitValue {T : DerivedCategory (ModuleCat.{u} R)}
    (hT : ∀ i, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj T))
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ T)
    (hf : Function.Bijective fun r : R => r • unitValue f) : IsIso f := by
  refine (DerivedCategory.isIso_iff (f := f)).mpr fun i => ?_
  by_cases hi : i = 0
  · subst hi
    exact (isIso_homology_zero_iff f).mpr hf
  · exact ⟨0, (isZero_homology_single _ i hi).eq_of_src _ _, (hT i hi).eq_of_src _ _⟩

/-- The cohomology of the base ring in degree zero is finite. -/
private theorem plc_finite_single (i : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) := by
  by_cases hi : i = 0
  · subst hi
    have : Module.Finite R ((𝟭 (ModuleCat.{u} R)).obj (ModuleCat.of R R)) :=
      inferInstanceAs (Module.Finite R R)
    exact Module.Finite.equiv ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{u} R) 0).app (ModuleCat.of R R)).symm.toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero (isZero_homology_single (ModuleCat.of R R) i hi)
    infer_instance

/-- Paper: Complete, Theorem II.3.8.1.2, p. 207 (proof). Over a noetherian ring the cofibre of a map
from the base ring to an object with finite cohomology has finite cohomology. -/
theorem finite_cofiber [IsNoetherianRing R] {Y K : DerivedCategory (ModuleCat.{u} R)}
    {f : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ Y}
    {j : Y ⟶ K} {δ : K ⟶ _}
    (hT : Triangle.mk f j δ ∈ distTriang (DerivedCategory (ModuleCat.{u} R)))
    (hY : ∀ i, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj Y))
    (i : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) := by
  have h := DerivedCategory.HomologySequence.exact₃ _ hT i (i + 1) rfl
  have h₁ := hY i
  have h₂ := plc_finite_single (R := R) (i + 1)
  have hn₁ : IsNoetherian R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj Y) :=
    isNoetherian_of_isNoetherianRing_of_finite R _
  have hn₂ : IsNoetherian R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + 1)).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) :=
    isNoetherian_of_isNoetherianRing_of_finite R _
  have hn := @isNoetherian_of_range_eq_ker _ _ _ _ _ _ _ _ _ _ _ hn₁ hn₂
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map j).hom
    (DerivedCategory.HomologySequence.δ (Triangle.mk f j δ) i (i + 1) rfl).hom
    h.moduleCat_range_eq_ker
  exact Module.IsNoetherian.finite R _

end Modules

end Masullo.ADIV.ProjectiveLineTate
