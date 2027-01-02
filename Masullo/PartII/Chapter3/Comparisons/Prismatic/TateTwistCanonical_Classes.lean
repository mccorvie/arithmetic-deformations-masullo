module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineConormal_Scalars
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Reduction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_LineFibre

/-!
# Base change of cohomology classes

Complete, Proposition II.3.8.3.2, p. 210 (setup). Let `φ : R → S` be a ring map, flat or not, and let `K` be
a complex of `R`-modules. We describe the map `Hᵠ(K) → Hᵠ(S ⊗ᴸ_R K)`, `x ↦ 1 ⊗ x`, on cohomology classes.

* `baseChangeClass`: the map, semilinear for `φ`.
* `baseChangeClass_unit`: a class `R[-q] ⟶ K` and its image `S[-q] ⟶ S ⊗ᴸ_R K` correspond under the unit
  `K ⟶ S ⊗ᴸ_R K`. This property determines the image (`baseChangeClass_unique`).
* `baseChangeClass_natural`: the map is natural in `K`.
* `baseChangeEquiv`: if `K` has cohomology only in degree `q`, and this cohomology is free of rank one, then
  `S ⊗_R Hᵠ(K) ≅ Hᵠ(S ⊗ᴸ_R K)`.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits
open Masullo.ADIV.CompletedSupplements Masullo.PartII.Chapter2 Masullo.ADIV.StringCobar
open Masullo.ADIV.LineConormal (extendRaise reducedHomology cohomologyAt)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

section Map

variable (K : DerivedCategory (ModuleCat.{u} R)) (q : ℤ)

/-- The map from classes of `K` to classes of `S ⊗ᴸ_R K`. -/
private def classChange : ((DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R) ⟶ K) →ₛₗ[φ]
    classModule ((extendRaise φ).obj K) q :=
  (classExtend φ ((extendRaise φ).obj K) q).comp
    ((classMap ((totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((raise R).obj K)) q).comp
      (raiseClass K q))

private theorem classChange_spec (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R) ⟶ K) :
    classAlong φ q ≫ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map (classChange φ K q x) =
      raiseClass K q x ≫
        (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((raise R).obj K) :=
  classExtend_spec φ _ q _

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). The base change `x ↦ 1 ⊗ x` of cohomology
classes, from `Hᵠ(K)` to `Hᵠ(S ⊗ᴸ_R K)`. It is semilinear for `φ : R → S`. -/
def baseChangeClass : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj K →ₛₗ[φ]
    (reducedHomology φ q).obj K where
  toFun x := classEquiv ((extendRaise φ).obj K) q (classChange φ K q ((ringClassEquiv K q).symm x))
  map_add' x y := by rw [map_add, map_add]; exact map_add (classEquiv ((extendRaise φ).obj K) q) _ _
  map_smul' r x := by
    rw [map_smul, map_smulₛₗ]
    exact map_smul (classEquiv ((extendRaise φ).obj K) q) _ _

/-- The base change of a class is the class which corresponds to it under the unit
`K ⟶ S ⊗ᴸ_R K`. -/
theorem baseChangeClass_unit (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R) ⟶ K)
    (y : classModule ((extendRaise φ).obj K) q)
    (h : classAlong φ q ≫ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map y =
      raiseClass K q x ≫
        (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((raise R).obj K)) :
    baseChangeClass φ K q (ringClassEquiv K q x) = classEquiv ((extendRaise φ).obj K) q y := by
  refine congrArg (classEquiv ((extendRaise φ).obj K) q) ?_
  refine (congrArg (classChange φ K q) ((ringClassEquiv K q).symm_apply_apply x)).trans ?_
  exact (classAlong_universal φ q).ext ((classChange_spec φ K q x).trans h.symm)

/-- There is exactly one class of `S ⊗ᴸ_R K` which corresponds to a class of `K` under the unit. Its
cohomology class is the base change. -/
theorem baseChangeClass_unique (x : (DerivedCategory.singleFunctor _ q).obj (ModuleCat.of R R) ⟶ K) :
    ∃! y : classModule ((extendRaise φ).obj K) q,
      classAlong φ q ≫ (ModuleCat.restrictScalars.{u + 1} φ).mapDerivedCategory.map y =
        raiseClass K q x ≫
          (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.app ((raise R).obj K) :=
  ⟨classChange φ K q x, classChange_spec φ K q x, fun _ h =>
    (classAlong_universal φ q).ext (h.trans (classChange_spec φ K q x).symm)⟩

variable {K} in
/-- The base change of classes is natural in the complex. -/
theorem baseChangeClass_natural {K' : DerivedCategory (ModuleCat.{u} R)} (g : K ⟶ K')
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj K) :
    baseChangeClass φ K' q (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).map g).hom x) =
      ((reducedHomology φ q).map g).hom (baseChangeClass φ K q x) := by
  obtain ⟨x, rfl⟩ := (ringClassEquiv K q).surjective x
  obtain ⟨y, hy, -⟩ := baseChangeClass_unique φ K q x
  rw [baseChangeClass_unit φ K q x y hy, ← ringClassEquiv_natural]
  refine (baseChangeClass_unit φ K' q (x ≫ g) (y ≫ (extendRaise φ).map g) ?_).trans
    (classEquiv_natural _ q y)
  have n := (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction.unit.naturality ((raise R).map g)
  have hr : raiseClass K' q (x ≫ g) = raiseClass K q x ≫ (raise R).map g := by
    rw [raiseClass_apply, raiseClass_apply, (raise R).map_comp]
    exact (Category.assoc _ _ _).symm
  refine Eq.trans ?_ ((congrArg (· ≫ _) hr).trans (Category.assoc _ _ _)).symm
  refine (congrArg (classAlong φ q ≫ ·) (Functor.map_comp _ y _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hy).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (raiseClass K q x ≫ ·) n.symm)

end Map

section Basis

variable {K : DerivedCategory (ModuleCat.{u} R)} {q : ℤ}

/-- If `K` is free of rank one in degree `q`, a basis of `Hᵠ(K)` goes to a basis of `Hᵠ(S ⊗ᴸ_R K)`. -/
theorem baseChangeClass_basis
    (h : ∀ i, i ≠ q → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K))
    {x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj K}
    (hx : Function.Bijective fun r : R => r • x) :
    Function.Bijective fun s : S => s • baseChangeClass φ K q x := by
  obtain ⟨x, rfl⟩ := (ringClassEquiv K q).surjective x
  have := isIso_ringClass h x hx
  obtain ⟨y, hy, -⟩ := baseChangeClass_unique φ K q x
  have h₀ : IsIso (X := freeOne R) (Y := (ModuleCat.uliftFunctor.{u + 1, u} R).obj (ModuleCat.of R R))
    (𝟙 (freeOne R)) := inferInstanceAs (IsIso (𝟙 (freeOne R)))
  have h₁ := singleAlong_isIso (ModuleCat.uliftFunctor.{u + 1, u} R) (Y := ModuleCat.of R R)
    (𝟙 (freeOne R)) q
  let e := @asIso _ _ _ _ _ h₁ ≪≫ (raise R).mapIso (asIso x)
  have hu := (UniversalMap.unit (totalDerivedExtensionScalars.{u, u, u + 1} φ).adjunction
    ((raise R).obj K)).iso_comp e
  obtain ⟨i, hi⟩ := (classAlong_universal φ q).iso hu
  have hyi : y = i.hom := (classAlong_universal φ q).ext
    ((hy.trans (congrArg (· ≫ _) (raiseClass_apply K q x))).trans hi.symm)
  rw [baseChangeClass_unit φ K q x y hy, hyi]
  have hs := single_scalars (S := S) freeOne_scalars q
  have hc : Function.Bijective fun z : classModule ((DerivedCategory.singleFunctor _ q).obj (freeOne S)) q =>
      (show classModule ((extendRaise φ).obj K) q from z ≫ i.hom) :=
    ⟨fun _ _ e => (cancel_mono i.hom).mp e, fun z => ⟨z ≫ i.inv, (Category.assoc _ _ _).trans
      ((congrArg (z ≫ ·) i.inv_hom_id).trans (Category.comp_id _))⟩⟩
  refine cast (congrArg Function.Bijective (funext fun s => ?_))
    ((classEquiv ((extendRaise φ).obj K) q).bijective.comp (hc.comp hs))
  refine Eq.trans (congrArg (classEquiv ((extendRaise φ).obj K) q) ?_)
    (map_smul (classEquiv ((extendRaise φ).obj K) q) s i.hom)
  exact (Linear.smul_comp _ _ _ s _ _).trans (congrArg (s • ·) (Category.id_comp _))

/-- Paper: Complete, Proposition II.3.8.3.2, p. 210 (setup). If `K` is free of rank one in degree `q`, the
base change of classes is an isomorphism `S ⊗_R Hᵠ(K) ≅ Hᵠ(S ⊗ᴸ_R K)`. -/
def baseChangeEquiv [Algebra R S] (hφ : φ = algebraMap R S)
    (h : ∀ i, i ≠ q → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K))
    (hx : ∃ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj K,
      Function.Bijective fun r : R => r • x) :
    S ⊗[R] (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj K ≃ₗ[S] (reducedHomology φ q).obj K :=
  LinearEquiv.ofBijective (semilinearLift hφ (baseChangeClass φ K q)) (by
    obtain ⟨x, hx⟩ := hx
    exact semilinearLift_bijective hφ _ hx (baseChangeClass_basis φ h hx))

theorem baseChangeEquiv_tmul [Algebra R S] (hφ : φ = algebraMap R S)
    (h : ∀ i, i ≠ q → IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K))
    (hx : ∃ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj K,
      Function.Bijective fun r : R => r • x) (s : S)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj K) :
    baseChangeEquiv φ hφ h hx (s ⊗ₜ x) = s • baseChangeClass φ K q x :=
  semilinearLift_tmul hφ (baseChangeClass φ K q) s x

end Basis

end Masullo.ADIV.TateTwist
