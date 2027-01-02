module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Prismatic
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_SmallComplex

/-!
# The universe lift on derived categories is fully faithful

Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The lift `raise` from the universe of the scheme
to the universe of its sites loses nothing. It is fully faithful on the entire derived category, and
its essential image consists of the objects with small cohomology. Thus a comparison proved after
`raise` holds before it.
-/

public section
noncomputable section

namespace Masullo.ADIV.SmallModel

open CategoryTheory CategoryTheory.Limits DerivedCategory Pretriangulated
open Masullo.ADIV.CompletedSupplements

attribute [local instance] HasDerivedCategory.standard

universe u

section Triangulated

/-- A full triangulated functor which reflects zero objects is faithful. -/
private theorem faithful_of_full {C D : Type*} [Category* C] [Category* D] [HasZeroObject C]
    [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.Additive] [F.Full] [F.ReflectsIsomorphisms] : F.Faithful := by
  have key {X Y : C} (f : X ⟶ Y) (hf : F.map f = 0) : f = 0 := by
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
    have hT' := F.map_distinguished _ hT
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT' (𝟙 (F.obj Y))
      ((Category.comp_id _).trans hf)
    obtain ⟨r, rfl⟩ := F.map_surjective r
    have hi : IsIso (g ≫ r) := by
      have : IsIso (F.map (g ≫ r)) := by
        rw [F.map_comp]
        exact hr ▸ inferInstanceAs (IsIso (𝟙 (F.obj Y)))
      exact isIso_of_reflects_iso _ F
    rw [← cancel_mono (g ≫ r), zero_comp, ← Category.assoc]
    exact (congrArg (· ≫ r) (comp_distTriang_mor_zero₁₂ _ hT)).trans zero_comp
  exact ⟨fun {X Y f g} h => sub_eq_zero.mp (key _ (by rw [F.map_sub, h, sub_self]))⟩

end Triangulated

variable (R : Type u) [CommRing R]

/-- Cohomology of an object of the large derived category is small in every degree. -/
@[expose] def HasSmallCohomology {R : Type u} [CommRing R]
    (X : DerivedCategory (ModuleCat.{u+1} R)) : Prop :=
  ∀ n : ℤ, Small.{u} ((homologyFunctor (ModuleCat.{u+1} R) n).obj X)

variable {R}

theorem HasSmallCohomology.of_iso {X Y : DerivedCategory (ModuleCat.{u+1} R)} (e : X ≅ Y)
    (h : HasSmallCohomology X) : HasSmallCohomology Y := fun n => by
  have := h n
  exact small_map ((homologyFunctor (ModuleCat.{u+1} R) n).mapIso e).toLinearEquiv.toEquiv.symm

/-- The condition may be read on a complex. -/
theorem hasSmallCohomology_Q (K : CochainComplex (ModuleCat.{u+1} R) ℤ) :
    HasSmallCohomology (Q.obj K) ↔ ∀ n, Small.{u} (K.homology n) := by
  refine forall_congr' fun n => ?_
  let e := (((homologyFunctorFactors (ModuleCat.{u+1} R) n).app K).toLinearEquiv).toEquiv
  exact ⟨fun h => @small_map _ _ h e.symm, fun h => @small_map _ _ h e⟩

theorem hasSmallCohomology_raise (X : DerivedCategory (ModuleCat.{u} R)) :
    HasSmallCohomology ((raise R).obj X) := by
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (Q.obj K ≅ X) := ⟨_, ⟨Q.objObjPreimageIso X⟩⟩
  refine .of_iso (((ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors.app K).symm ≪≫ (raise R).mapIso e) ?_
  refine (hasSmallCohomology_Q _).mpr fun n => ?_
  let a := ((K.sc n).mapHomologyIso (ModuleCat.uliftFunctor.{u+1,u} R)).toLinearEquiv.toEquiv
  exact small_map (α := ((K.sc n).map (ModuleCat.uliftFunctor.{u+1,u} R)).homology) (β := ULift.{u+1} (K.homology n)) a

/-- A map from a large complex to a lifted small complex factors through a small complex, if the
large complex has small cohomology. -/
private theorem small_source (K : CochainComplex (ModuleCat.{u+1} R) ℤ)
    (h : HasSmallCohomology (Q.obj K)) :
    ∃ (K₀ : CochainComplex (ModuleCat.{u} R) ℤ) (f : ((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀ ⟶ K), IsIso (Q.map f) := by
  obtain ⟨K₀, f, hf, -⟩ := exists_small_complex K ((hasSmallCohomology_Q K).mp h)
  exact ⟨K₀, f, (isIso_Q_map_iff_quasiIso _ f).mpr hf⟩

private theorem reflects_quasi {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L)
    (h : IsIso (Q.map (((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (ComplexShape.up ℤ)).map f))) : IsIso (Q.map f) := by
  rw [isIso_Q_map_iff_quasiIso] at h ⊢
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f (ModuleCat.uliftFunctor.{u+1,u} R)).mp h

instance raise_full : (raise R).Full := by
  have key (K L : CochainComplex (ModuleCat.{u} R) ℤ)
      (φ : (raise R).obj (Q.obj K) ⟶ (raise R).obj (Q.obj L)) :
      ∃ f, (raise R).map f = φ := by
    let e : Q ⋙ raise R ≅ (ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ Q := (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors
    obtain ⟨M, s, hs, g, hg⟩ := right_fac (e.inv.app K ≫ φ ≫ e.hom.app L)
    have hM : HasSmallCohomology (Q.obj M) := .of_iso
      ((e.app K) ≪≫ (@asIso _ _ _ _ (Q.map s) hs).symm) (hasSmallCohomology_raise (Q.obj K))
    obtain ⟨M₀, i, hi⟩ := small_source M hM
    obtain ⟨s₀, hs₀⟩ := ((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (ComplexShape.up ℤ)).map_surjective (i ≫ s)
    obtain ⟨g₀, hg₀⟩ := ((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (ComplexShape.up ℤ)).map_surjective (i ≫ g)
    have hs' : IsIso (Q.map s₀) := reflects_quasi s₀ (by
      rw [hs₀, Q.map_comp]
      infer_instance)
    refine ⟨inv (Q.map s₀) ≫ Q.map g₀, ?_⟩
    rw [Functor.map_comp, Functor.map_inv, IsIso.inv_comp_eq]
    refine (cancel_mono (e.hom.app L)).mp ((cancel_epi (e.inv.app M₀)).mp ?_)
    have n₁ : e.inv.app M₀ ≫ (raise R).map (Q.map g₀) ≫ e.hom.app L = Q.map i ≫ Q.map g := by
      rw [← Q.map_comp, ← hg₀]
      exact NatIso.naturality_1 e g₀
    have n₂ : e.inv.app M₀ ≫ (raise R).map (Q.map s₀) = Q.map i ≫ Q.map s ≫ e.inv.app K := by
      rw [← Category.assoc, ← Q.map_comp, ← hs₀]
      exact (e.inv.naturality s₀).symm
    refine n₁.trans (Eq.symm ?_)
    rw [← Category.assoc, ← Category.assoc, n₂, Category.assoc, Category.assoc,
      Category.assoc, hg, IsIso.hom_inv_id_assoc]
  refine ⟨fun {X Y} φ => ?_⟩
  let a := Q.objObjPreimageIso X
  let b := Q.objObjPreimageIso Y
  obtain ⟨f, hf⟩ := key _ _ ((raise R).map a.hom ≫ φ ≫ (raise R).map b.inv)
  refine ⟨a.inv ≫ f ≫ b.hom, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, hf]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

instance raise_reflectsIsomorphisms : (raise R).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have key {K L : CochainComplex (ModuleCat.{u} R) ℤ} (g : Q.obj K ⟶ Q.obj L)
        (h : IsIso ((raise R).map g)) : IsIso g := by
      obtain ⟨M, s, hs, t, rfl⟩ := right_fac g
      rw [Functor.map_comp] at h
      have h₁ : IsIso ((raise R).map (Q.map t)) :=
        IsIso.of_isIso_comp_left ((raise R).map (inv (Q.map s))) ((raise R).map (Q.map t))
      have h₂ := reflects_quasi t (((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
        (Arrow.isoOfNatIso (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors
          (Arrow.mk t))).mp h₁)
      infer_instance
    let a := Q.objObjPreimageIso X
    let b := Q.objObjPreimageIso Y
    have h := key (a.hom ≫ f ≫ b.inv) (by
      rw [Functor.map_comp, Functor.map_comp]
      infer_instance)
    have h' : f = a.inv ≫ (a.hom ≫ f ≫ b.inv) ≫ b.hom := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [h']
    infer_instance

instance raise_additive : (raise R).Additive :=
  inferInstanceAs (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.Additive

instance raise_faithful : (raise R).Faithful := by
  have : (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.Full := raise_full (R := R)
  have : (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.ReflectsIsomorphisms :=
    raise_reflectsIsomorphisms (R := R)
  exact faithful_of_full (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The lift to the universe of the sites is fully
faithful on the entire derived category. -/
def raiseFullyFaithful (R : Type u) [CommRing R] : (raise R).FullyFaithful := .ofFullyFaithful _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). An object of the large derived category comes
from the universe of the scheme if and only if its cohomology is small. -/
theorem mem_essImage_raise (X : DerivedCategory (ModuleCat.{u+1} R)) :
    (raise R).essImage X ↔ HasSmallCohomology X := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    exact .of_iso e (hasSmallCohomology_raise Y)
  · intro h
    let a := Q.objObjPreimageIso X
    obtain ⟨K₀, f, hf⟩ := small_source _ (h.of_iso a.symm)
    exact ⟨Q.obj K₀, ⟨(ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors.app K₀ ≪≫
      asIso (Q.map f) ≪≫ a⟩⟩

section Scalars

variable {S : Type u} [CommRing S] (φ : R →+* S)

/-- Restriction of scalars does not change the cohomology groups. -/
theorem hasSmallCohomology_restrict (X : DerivedCategory (ModuleCat.{u+1} S)) :
    HasSmallCohomology ((ModuleCat.restrictScalars.{u+1} φ).mapDerivedCategory.obj X) ↔
      HasSmallCohomology X := by
  let V := ModuleCat.restrictScalars.{u+1} φ
  let a := Q.objObjPreimageIso X
  let K := Q.objPreimage X
  let e : V.mapDerivedCategory.obj X ≅ Q.obj ((V.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    V.mapDerivedCategory.mapIso a.symm ≪≫ V.mapDerivedCategoryFactors.app K
  have h₁ : HasSmallCohomology (V.mapDerivedCategory.obj X) ↔
      ∀ n, Small.{u} (K.homology n) := by
    refine (Iff.intro (fun h => h.of_iso e) (fun h => h.of_iso e.symm)).trans
      ((hasSmallCohomology_Q _).trans (forall_congr' fun n => ?_))
    let t := ((K.sc n).mapHomologyIso V).toLinearEquiv.toEquiv
    exact ⟨fun h => @small_map _ _ h t.symm, fun h => @small_map _ _ h t⟩
  exact h₁.trans ((hasSmallCohomology_Q K).symm.trans
    (Iff.intro (fun h => h.of_iso a) (fun h => h.of_iso a.symm)))

end Scalars

end Masullo.ADIV.SmallModel
