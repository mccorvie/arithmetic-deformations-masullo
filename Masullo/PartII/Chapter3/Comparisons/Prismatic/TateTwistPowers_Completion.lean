module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteEtaleComparison_Universal
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusCompIsoh
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence

/-!
# Derived completion commutes with an equivalence of the coefficients

Complete, §II.3.8.1, p. 206. Let `T` be an `R`-linear self-equivalence of the category of
`R`-modules, for example the tensor product with an invertible module. The derived completion at a
scalar commutes with `T`. The isomorphism is characterized by the completion maps, so it is natural
and is compatible with composition of equivalences.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Masullo.ADIV.CompletedEtaleComparison DerivedCompletionReflection

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {R : Type u} [CommRing R]


/-- Derived completion at a scalar. -/
@[expose] def completionAt (a : R) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  completionFunctor (Ideal.span {a}) (Submodule.fg_span_singleton _)

/-- The completion map at a scalar. -/
@[expose] def completionAtUnit (a : R) : 𝟭 (DerivedCategory (ModuleCat.{u} R)) ⟶ completionAt a :=
  completionUnit (Ideal.span {a}) (Submodule.fg_span_singleton _)

section One

variable (T : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [T.IsEquivalence] [T.Additive] [T.Linear R] (a : R)


theorem coefficient_smul (X : DerivedCategory (ModuleCat.{u} R)) : T.mapDerivedCategory.map (a • 𝟙 X) = a • 𝟙 _ := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

/-- An equivalence of the coefficients preserves completeness at a scalar. -/
theorem coefficient_complete {X : DerivedCategory (ModuleCat.{u} R)} (hX : IsDerivedCompleteAt X a) :
    IsDerivedCompleteAt (T.mapDerivedCategory.obj X) a := by
  have := Stacks.Injectives.mapDerivedCategory_isEquivalence T
  rw [isDerivedCompleteAt_iff_forall_eq_zero]
  intro N _ g
  let N' := T.mapDerivedCategory.objPreimage N
  let i : T.mapDerivedCategory.obj N' ≅ N := T.mapDerivedCategory.objObjPreimageIso N
  have h₁ : IsIso (a • 𝟙 (T.mapDerivedCategory.obj N')) := by
    have h : a • 𝟙 (T.mapDerivedCategory.obj N') = i.hom ≫ (a • 𝟙 N) ≫ i.inv := by
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
    rw [h]
    infer_instance
  have h₂ : IsIso (a • 𝟙 N') := by
    rw [← coefficient_smul] at h₁
    exact isIso_of_reflects_iso _ T.mapDerivedCategory
  obtain ⟨g', hg'⟩ := T.mapDerivedCategory.map_surjective (i.hom ≫ g)
  rw [← cancel_epi i.hom, ← hg', hX.eq_zero_of_isIso_smul g', Functor.map_zero, comp_zero]

/-- The image of the completion map is a completion map. -/
theorem coefficient_reflection (X : DerivedCategory (ModuleCat.{u} R)) {E : DerivedCategory (ModuleCat.{u} R)} (hE : IsDerivedCompleteAt E a) :
    Function.Bijective fun q : T.mapDerivedCategory.obj ((completionAt a).obj X) ⟶ E =>
      T.mapDerivedCategory.map ((completionAtUnit a).app X) ≫ q :=
  ((completionUnit_scalarEquiv a X).map T.mapDerivedCategory (coefficient_smul T a)).bijective hE

theorem existsUnique_completionCoefficient (X : DerivedCategory (ModuleCat.{u} R)) :
    ∃! e : (completionAt a).obj (T.mapDerivedCategory.obj X) ≅ T.mapDerivedCategory.obj ((completionAt a).obj X),
      (completionAtUnit a).app (T.mapDerivedCategory.obj X) ≫ e.hom = T.mapDerivedCategory.map ((completionAtUnit a).app X) := by
  have h (X : DerivedCategory (ModuleCat.{u} R)) := completion_reflection (Ideal.span {a}) (Submodule.fg_span_singleton _) X
  exact existsUnique_iso_of_universal (fun E : DerivedCategory (ModuleCat.{u} R) => IsDerivedCompleteAt E a)
    ((complete_span_iff a _).mp (h _).1)
    (coefficient_complete T a ((complete_span_iff a _).mp (h X).1))
    (fun E hE => (h _).2 E ((complete_span_iff a E).mpr hE))
    (fun _ hE => coefficient_reflection T a X hE)

/-- The derived completion of `T(X)` is `T` of the derived completion of `X`. -/
def completionCoefficientObj (X : DerivedCategory (ModuleCat.{u} R)) :
    (completionAt a).obj (T.mapDerivedCategory.obj X) ≅ T.mapDerivedCategory.obj ((completionAt a).obj X) :=
  (existsUnique_completionCoefficient T a X).choose

theorem completionCoefficientObj_unit (X : DerivedCategory (ModuleCat.{u} R)) :
    (completionAtUnit a).app (T.mapDerivedCategory.obj X) ≫ (completionCoefficientObj T a X).hom =
      T.mapDerivedCategory.map ((completionAtUnit a).app X) :=
  (existsUnique_completionCoefficient T a X).choose_spec.1

/-- Maps out of a completion into a complete object agree if they agree before completion. -/
theorem completion_ext {X E : DerivedCategory (ModuleCat.{u} R)} (hE : IsDerivedCompleteAt E a) {s t : (completionAt a).obj X ⟶ E}
    (h : (completionAtUnit a).app X ≫ s = (completionAtUnit a).app X ≫ t) : s = t :=
  ((completion_reflection (Ideal.span {a}) (Submodule.fg_span_singleton _) X).2 E
    ((complete_span_iff a E).mpr hE)).injective h

theorem coefficient_complete_obj (X : DerivedCategory (ModuleCat.{u} R)) :
    IsDerivedCompleteAt (T.mapDerivedCategory.obj ((completionAt a).obj X)) a :=
  coefficient_complete T a ((complete_span_iff a _).mp
    (completion_reflection (Ideal.span {a}) (Submodule.fg_span_singleton _) X).1)

/-- Paper: Complete, §II.3.8.1, p. 206. The derived completion at a scalar commutes with an
equivalence of the coefficients, naturally in the complex. -/
def completionCoefficient : T.mapDerivedCategory ⋙ completionAt a ≅ completionAt a ⋙ T.mapDerivedCategory :=
  NatIso.ofComponents (completionCoefficientObj T a) fun {X Y} g =>
    completion_ext a (coefficient_complete_obj T a Y) (by
      have h₁ := (completionAtUnit a).naturality (T.mapDerivedCategory.map g)
      have h₂ := (completionAtUnit a).naturality g
      calc (completionAtUnit a).app (T.mapDerivedCategory.obj X) ≫ (completionAt a).map (T.mapDerivedCategory.map g) ≫
            (completionCoefficientObj T a Y).hom
          = T.mapDerivedCategory.map g ≫ (completionAtUnit a).app (T.mapDerivedCategory.obj Y) ≫
            (completionCoefficientObj T a Y).hom :=
            (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))
        _ = T.mapDerivedCategory.map (g ≫ (completionAtUnit a).app Y) := by
            rw [completionCoefficientObj_unit, Functor.map_comp]
        _ = T.mapDerivedCategory.map ((completionAtUnit a).app X) ≫ T.mapDerivedCategory.map ((completionAt a).map g) := by
            rw [← Functor.map_comp]
            exact congrArg _ h₂
        _ = _ := by
            rw [← completionCoefficientObj_unit, Category.assoc]
            rfl)

theorem completionCoefficient_unit (X : DerivedCategory (ModuleCat.{u} R)) :
    (completionAtUnit a).app (T.mapDerivedCategory.obj X) ≫ (completionCoefficient T a).hom.app X =
      T.mapDerivedCategory.map ((completionAtUnit a).app X) :=
  completionCoefficientObj_unit T a X

end One

section Two

variable {T T' T'' : ModuleCat.{u} R ⥤ ModuleCat.{u} R} [T.IsEquivalence] [T'.IsEquivalence]
  [T''.IsEquivalence] [T.Additive] [T'.Additive] [T''.Additive] [T.Linear R] [T'.Linear R]
  [T''.Linear R] (e : T ⋙ T' ≅ T'') (a : R)

local notation "φ" => Functor.mapDerivedCategoryCompIsoh e

/-- Paper: Complete, §II.3.8.1, p. 206. The comparison for a composition of equivalences is the
composition of the comparisons. -/
theorem completionCoefficient_comp (X : DerivedCategory (ModuleCat.{u} R)) :
    (completionAt a).map ((φ).hom.app X) ≫ (completionCoefficient T'' a).hom.app X =
      (completionCoefficient T' a).hom.app (T.mapDerivedCategory.obj X) ≫
        T'.mapDerivedCategory.map ((completionCoefficient T a).hom.app X) ≫
          (φ).hom.app ((completionAt a).obj X) := by
  apply completion_ext a (coefficient_complete_obj T'' a X)
  have h₁ := (completionAtUnit a).naturality ((φ).hom.app X)
  have h₂ := (φ).hom.naturality ((completionAtUnit a).app X)
  have h₃ := completionCoefficient_unit T' a (T.mapDerivedCategory.obj X)
  have h₄ := congrArg T'.mapDerivedCategory.map (completionCoefficient_unit T a X)
  calc _ = (φ).hom.app X ≫ (completionAtUnit a).app (T''.mapDerivedCategory.obj X) ≫
        (completionCoefficient T'' a).hom.app X :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))
    _ = (φ).hom.app X ≫ T''.mapDerivedCategory.map ((completionAtUnit a).app X) := by
        rw [completionCoefficient_unit]
    _ = T'.mapDerivedCategory.map (T.mapDerivedCategory.map ((completionAtUnit a).app X)) ≫
        (φ).hom.app ((completionAt a).obj X) := h₂.symm
    _ = T'.mapDerivedCategory.map ((completionAtUnit a).app (T.mapDerivedCategory.obj X)) ≫
        T'.mapDerivedCategory.map ((completionCoefficient T a).hom.app X) ≫
          (φ).hom.app ((completionAt a).obj X) := by
        rw [← h₄, Functor.map_comp]
        exact Category.assoc _ _ _
    _ = _ := by
        rw [← h₃]
        exact Category.assoc _ _ _

end Two

end Masullo.ADIV.TateTwist
