module

public import Masullo.PartII.Chapter3.Comparisons.Classical.EtaleCoefficients.Derived
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The unit of a right derived functor in degree zero

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

For an additive functor `G` and an object `X` we write down the map from `G X` in degree zero to
the value `derivedValue G X` of the right derived functor. It is computed from a resolution of `X`
and does not depend on it (`derivedUnit_eq`). It is natural in `X`, and an isomorphism on `H⁰` when
`G` is left exact (`derivedUnit_homology`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
open Masullo.ADIV.PrimeComparison.EtaleCoefficients

local notation "N" => ComplexShape.up ℕ

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive]

section Resolution

variable {X Y : C} (R : InjectiveResolution X) (S : InjectiveResolution Y)

/-- The value of `G` maps to the first term of the image of a resolution. -/
private def toTerms : (single D N 0).obj (G.obj X) ⟶ (G.mapHomologicalComplex N).obj R.cocomplex :=
  mkHomFromSingle (G.map (R.ι.f 0)) (fun i _ ↦ by
    have h := R.ι.comm 0 i
    rw [single_obj_d, zero_comp] at h
    exact (G.map_comp _ _).symm.trans ((congrArg G.map h).trans (G.map_zero _ _)))

/-- The unit of the right derived functor of `G` at `X`, computed from a resolution. -/
def derivedUnit : (singleFunctor D 0).obj (G.obj X) ⟶ (derivedValue G).obj X :=
  (singleFunctorIsoCompQ D 0).hom.app (G.obj X) ≫
    Q.map ((extendSingleIso ComplexShape.embeddingUpNat (G.obj X) 0 0 rfl).inv ≫
      extendMap (toTerms G R) ComplexShape.embeddingUpNat) ≫ (resolutionIso G R).hom

private theorem toTerms_f : (toTerms G R).f 0 =
    (singleObjXSelf N 0 (G.obj X)).hom ≫ G.map (R.ι.f 0) :=
  mkHomFromSingle_f _ _

private theorem toTerms_naturality {f : X ⟶ Y} (φ : InjectiveResolution.Hom R S f) :
    (toTerms G R).f 0 ≫ G.map (φ.hom.f 0) =
      (singleObjXSelf N 0 (G.obj X)).hom ≫ G.map f ≫ (singleObjXSelf N 0 (G.obj Y)).inv ≫
        (toTerms G S).f 0 := by
  rw [toTerms_f, toTerms_f, Iso.inv_hom_id_assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have h := φ.ι_f_zero_comp_hom_f_zero
  rw [CochainComplex.single₀_map_f_zero] at h
  exact (G.map_comp _ _).symm.trans ((congrArg G.map h).trans (G.map_comp _ _))

/-- The unit is natural in the object, for any choice of resolutions. -/
theorem derivedUnit_naturality (f : X ⟶ Y) :
    derivedUnit G R ≫ (derivedValue G).map f =
      (singleFunctor D 0).map (G.map f) ≫ derivedUnit G S := by
  let φ : InjectiveResolution.Hom R S f := ⟨InjectiveResolution.desc f S R,
    congrArg (fun a ↦ a.f 0) (InjectiveResolution.desc_commutes f S R)⟩
  let E := ComplexShape.embeddingUpNat
  have h₁ : ((extendSingleIso E (G.obj X) 0 0 rfl).inv ≫ extendMap (toTerms G R) E) ≫
      extendMap ((G.mapHomologicalComplex N).map φ.hom) E =
      (CochainComplex.singleFunctor D 0).map (G.map f) ≫
        (extendSingleIso E (G.obj Y) 0 0 rfl).inv ≫ extendMap (toTerms G S) E := by
    apply from_single_hom_ext
    have h₀ : E.f 0 = (0 : ℤ) := rfl
    rw [comp_f, comp_f, comp_f, comp_f, extendSingleIso_inv_f, extendSingleIso_inv_f,
      extendMap_f _ E h₀, extendMap_f _ E h₀, extendMap_f _ E h₀]
    have h := toTerms_naturality G R S φ
    have h' : ((CochainComplex.singleFunctor D 0).map (G.map f)).f 0 =
        (singleObjXSelf (.up ℤ) 0 (G.obj X)).hom ≫ G.map f ≫
          (singleObjXSelf (.up ℤ) 0 (G.obj Y)).inv := single_map_f_self _ _ _
    rw [h', Functor.mapHomologicalComplex_map_f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, Iso.inv_hom_id_assoc]
  have h₂ := resolutionIso_naturality G φ
  have h₃ := (singleFunctorIsoCompQ D 0).hom.naturality (G.map f)
  rw [derivedUnit, derivedUnit, Category.assoc, Category.assoc, ← h₂, ← Q.map_comp_assoc, h₁,
    Q.map_comp_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃.symm).trans (Category.assoc _ _ _))

/-- The unit does not depend on the resolution. -/
theorem derivedUnit_eq (R' : InjectiveResolution X) : derivedUnit G R = derivedUnit G R' := by
  have h := derivedUnit_naturality G R R' (𝟙 X)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h

private theorem toTerms_quasi [PreservesFiniteLimits G] : QuasiIsoAt (toTerms G R) 0 := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have e : (singleObjCyclesSelfIso N 0 (G.obj X)).inv ≫ cyclesMap (toTerms G R) 0 =
      R.toRightDerivedZero' G := by
    apply (cancel_mono (iCycles _ _)).mp
    rw [Category.assoc, cyclesMap_i, R.toRightDerivedZero'_comp_iCycles,
      singleObjCyclesSelfIso_inv_iCycles_assoc, toTerms_f, Iso.inv_hom_id_assoc]
  have : IsIso (cyclesMap (toTerms G R) 0) := by
    have : IsIso ((singleObjCyclesSelfIso N 0 (G.obj X)).inv ≫ cyclesMap (toTerms G R) 0) := by
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_left (singleObjCyclesSelfIso N 0 (G.obj X)).inv _
  have h := homologyπ_naturality (toTerms G R) 0
  have h₁ : IsIso (((single D N 0).obj (G.obj X)).homologyπ 0) :=
    inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ _).hom)
  have h₂ : IsIso (((G.mapHomologicalComplex N).obj R.cocomplex).homologyπ 0) :=
    inferInstanceAs (IsIso (CochainComplex.isoHomologyπ₀ _).hom)
  have : IsIso (((single D N 0).obj (G.obj X)).homologyπ 0 ≫ homologyMap (toTerms G R) 0) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (((single D N 0).obj (G.obj X)).homologyπ 0) _

/-- The unit of a left exact functor is an isomorphism on cohomology in degree zero. -/
theorem derivedUnit_homology [PreservesFiniteLimits G] :
    IsIso ((homologyFunctor D 0).map (derivedUnit G R)) := by
  have := toTerms_quasi G R
  have h : QuasiIsoAt (extendMap (toTerms G R) ComplexShape.embeddingUpNat) (0 : ℤ) :=
    (quasiIsoAt_extendMap_iff _ ComplexShape.embeddingUpNat (j := 0) rfl).mpr this
  rw [quasiIsoAt_iff_isIso_homologyMap] at h
  have : IsIso ((homologyFunctor D 0).map (Q.map
      (extendMap (toTerms G R) ComplexShape.embeddingUpNat))) :=
    (NatIso.isIso_map_iff (homologyFunctorFactors D 0) _).mpr h
  rw [derivedUnit, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

end Resolution

end Masullo.Foundations.PrismaticSite.ArcTopology
