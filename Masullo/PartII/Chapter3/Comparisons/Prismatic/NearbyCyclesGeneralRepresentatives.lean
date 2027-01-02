module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralClasses

/-!
# Classes of integral representatives on a punctured spectrum
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre

open CategoryTheory Category Limits CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison

attribute [local instance] HasDerivedCategory.standard

universe u


local notation "S" => CochainComplex.singleFunctor AddCommGrpCat 0
variable (m : ℕ)

@[expose] def zeroIso : (S) ⋙ cohom.{u} 0 ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft (S) (DerivedCategory.homologyFunctorFactors _ _) ≪≫
    homologyFunctorSingleIso _ (.up ℤ) 0

/-- The degree-zero class of an integral representative. -/
@[expose] def scalarClass (A : AddCommGrpCat.{u}) :
    A ⟶ (cohom 0).obj ((red m).obj A) :=
  zeroIso.inv.app A ≫ (cohom 0).map (mappingCone.inr (m • 𝟙 ((S).obj A)))

theorem scalar_natural {U W : AddCommGrpCat.{u}} (f : U ⟶ W) :
    scalarClass m U ≫ (cohom 0).map ((red m).map f) = f ≫ scalarClass m W := by
  have h : mappingCone.inr (m • 𝟙 ((S).obj U)) ≫ (red m).map f =
      (S).map f ≫ mappingCone.inr (m • 𝟙 ((S).obj W)) :=
    (mappingCone.triangleMap (m • 𝟙 ((S).obj U)) (m • 𝟙 ((S).obj W)) ((S).map f)
      ((S).map f) (by simp)).comm₂
  unfold scalarClass
  erw [assoc, ← (cohom 0).map_comp, h, (cohom 0).map_comp]
  exact ((reassoc_of% (zeroIso.inv.naturality f)) _).symm

theorem scalar_surjective (U : AddCommGrpCat.{u}) : Function.Surjective (scalarClass m U) := by
  let f := m • 𝟙 ((S).obj U)
  have ht := DerivedCategory.mappingCone_triangle_distinguished f
  have hz : IsZero ((cohom 1).obj ((S).obj U)) :=
    (isZero_single_obj_homology (.up ℤ) 0 U 1 one_ne_zero).of_iso
      ((DerivedCategory.homologyFunctorFactors _ _).app _)
  have : Epi ((cohom 0).map (mappingCone.inr f)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ ht 0 1).mpr (hz.eq_of_tgt _ _)
  exact (AddCommGrpCat.epi_iff_surjective _).mp (epi_comp (zeroIso.inv.app U)
    ((cohom 0).map (mappingCone.inr f)))

theorem scalar_zero (U : AddCommGrpCat.{u}) (x : U) :
    scalarClass m U x = 0 ↔ ∃ y : U, m • y = x := by
  let f := m • 𝟙 ((S).obj U)
  have ht := DerivedCategory.mappingCone_triangle_distinguished f
  have he : Function.Exact ((cohom 0).map f) ((cohom 0).map (mappingCone.inr f)) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (DerivedCategory.HomologySequence.exact₂ _ ht 0)
  have hf (z : (cohom 0).obj ((S).obj U)) : (cohom 0).map f z = m • z := by
    have h : (cohom 0).map f = m • 𝟙 _ := by
      unfold f cohom
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rw [h]
    change (m • 𝟙 ((cohom 0).obj ((S).obj U))).hom z = _
    rw [AddCommGrpCat.hom_nsmul]
    rfl
  let a := zeroIso.{u}.app U
  refine (he (a.inv x)).trans ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    refine ⟨a.hom z, ?_⟩
    rw [← map_nsmul, ← hf, hz]
    exact ConcreteCategory.congr_hom a.inv_hom_id x
  · rintro ⟨y, rfl⟩
    exact ⟨a.inv y, (hf _).trans (map_nsmul _ _ _).symm⟩

/-- Maps on classes are determined by their effect on the local
values of integral sections, including over an empty space. -/
theorem functions_bijective {U W : AddCommGrpCat.{u+1}} (X : Type u) [TopologicalSpace X]
    (i : (cohom 0).obj ((red m).obj U) ≅ W)
    (g : (cohom 0).obj ((red m).obj (AddCommGrpCat.of (LocallyConstant X U))) →
      LocallyConstant X W)
    (h : ∀ t : LocallyConstant X U, g (scalarClass m _ t) =
      LocallyConstant.map (fun z => i.hom (scalarClass m U z)) t) :
    Function.Bijective g := by
  constructor
  · intro a b hab
    obtain ⟨t, rfl⟩ := scalar_surjective m _ a
    obtain ⟨s, rfl⟩ := scalar_surjective m _ b
    rw [h, h] at hab
    rw [← sub_eq_zero, ← map_sub, scalar_zero]
    have hd (x : X) : ∃ y : U, m • y = (t - s : LocallyConstant X U) x := by
      rw [← scalar_zero, LocallyConstant.sub_apply, map_sub, sub_eq_zero]
      exact (ConcreteCategory.bijective_of_isIso i.hom).1 (DFunLike.congr_fun hab x)
    classical
    let q := fun z : U => if h : ∃ y : U, m • y = z then h.choose else 0
    refine ⟨LocallyConstant.map q (t - s), LocallyConstant.ext fun x => ?_⟩
    change m • q _ = _
    unfold q
    rw [dite_eq_left (hd x)]
    exact (hd x).choose_spec
  · intro t
    choose k hk using scalar_surjective m U
    refine ⟨scalarClass m _ (LocallyConstant.map (fun z => k (i.inv z)) t), ?_⟩
    rw [h]
    refine LocallyConstant.ext fun x => ?_
    exact (congrArg i.hom (hk (i.inv (t x)))).trans (ConcreteCategory.congr_hom i.inv_hom_id _)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre
