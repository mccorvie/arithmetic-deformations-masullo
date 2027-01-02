module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Augmentation
import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ComplexUnit
import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# Testing the Čech comparison after a map to a complex of injectives

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison followed by derived
sections of a coefficient map is represented by the total of that map, up to
isomorphisms at both ends. No invertibility hypothesis is needed on the coefficient map.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open StacksDraft.TotalComplexQuasiIso Stacks.DerivedFunctor DirectComparison.Refinement
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "cc" => ComplexShape.up ℤ

section Derived

variable {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
  [IsGrothendieckAbelian.{1} A] [HasCoproducts.{0} B]

local notation "tot" => HomologicalComplex₂.totalFunctor B cc cc cc
local notation "T" F:max => (Functor.mapHomologicalComplex F cc ⋙ tot)
local notation "σ" => DerivedCategory.singleFunctorIsoCompQ A 0

section

/-- Lift strictly by first factoring through the nonnegative stupid truncation.
The lift up to homotopy is strict there because the source is concentrated
in degree zero and the target vanishes in negative degrees. -/
private theorem liftToInjectives {X : A} {I K : CochainComplex A ℤ}
    (ι : (single A cc 0).obj X ⟶ I) [QuasiIso ι] [∀ n, Injective (K.X n)]
    (g : (single A cc 0).obj X ⟶ K) :
    ∃ t : I ⟶ K, ι ≫ t = g := by
  let e := embeddingUpIntGE 0
  have hK (n : ℤ) : Injective ((K.stupidTrunc e).X n) := by
    by_cases hn : ∃ i, e.f i = n
    · obtain ⟨i, hi⟩ := hn
      exact Injective.of_iso (K.stupidTruncXIso e hi).symm inferInstance
    · exact (K.isZero_stupidTrunc_X e n (fun i hi => hn ⟨i, hi⟩)).injective
  let s := ((single A cc 0).obj X).ιStupidTrunc e
  obtain ⟨t, ht⟩ := resolution_lift ι (inv s ≫ stupidTruncMap g e)
  exact ⟨t ≫ K.ιStupidTrunc e, by
    rw [← Category.assoc, ht, Category.assoc, ιStupidTrunc_naturality, IsIso.inv_hom_id_assoc]⟩

end

section

variable (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B cc 0 ⟶ F)

private theorem row_naturality {I K : CochainComplex A ℤ} (t : I ⟶ K) :
    (Γ.mapHomologicalComplex cc).map t ≫ rowArrow F Γ ε K =
      rowArrow F Γ ε I ≫ (T F).map t := by
  unfold rowArrow
  have h := (NatTrans.mapHomologicalComplex ε cc).naturality t
  erw [Functor.comp_map, Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp,
    ← Category.assoc, ← totalSingleRowZeroUnit_naturality ((Γ.mapHomologicalComplex cc).map t),
    Category.assoc]
  rfl

private theorem row_iso
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X))
    (K : CochainComplex A ℤ) (b : ℤ) [K.IsStrictlyGE b] [∀ n, Injective (K.X n)] :
    IsIso (Q.map (rowArrow F Γ ε K)) := by
  let a := (NatTrans.mapHomologicalComplex ε cc).app K
  have ha : QuasiIso ((tot).map a) :=
    quasiIso_total_map a b
      (fun _ _ h => isZero_single_obj_X _ _ _ _ (ne_of_lt h))
      (fun i h => (Γ ⋙ single B cc 0).map_isZero (K.isZero_of_isStrictlyGE b i h))
      (fun _ _ h => hF _ _ h) (fun i h => F.map_isZero (K.isZero_of_isStrictlyGE b i h))
      (fun _ => hε _ inferInstance)
  have hr := isIso_totalSingleRowZeroUnit ((Γ.mapHomologicalComplex cc).obj K)
  unfold rowArrow
  erw [Q.map_comp]
  let r := asIso (totalSingleRowZeroUnit ((Γ.mapHomologicalComplex cc).obj K))
  let j := @asIso _ _ _ _ (Q.map ((tot).map a))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ha)
  exact (Q.mapIso r ≪≫ j).isIso_hom

private theorem fromResolution_comp {X : A} {I K : CochainComplex A ℤ}
    [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)] [K.IsKInjective]
    (ι : (single A cc 0).obj X ⟶ I) [QuasiIso ι] (t : I ⟶ K) :
    (fromResolution Γ I ι).hom ≫
        (totalRightDerived Γ).map ((σ).hom.app X ≫ Q.map (ι ≫ t)) =
      Q.map ((Γ.mapHomologicalComplex cc).map t) ≫ (injectiveComputation Γ K).hom := by
  have := CochainComplex.isKInjective_of_injective I 0
  let e := (σ).app X ≪≫ asIso (Q.map ι)
  have h : (σ).hom.app X ≫ Q.map (ι ≫ t) = e.hom ≫ Q.map t := by
    rw [Q.map_comp, ← Category.assoc]
    rfl
  rw [h]
  change (complexUnit Γ I ≫ (totalRightDerived Γ).map e.inv) ≫ _ =
    _ ≫ complexUnit Γ K
  rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc, complexUnit_naturality]

/-- Compute the composite on a chosen resolution by cancelling the derived
unit on the target and using the naturality of the row augmentation. -/
private theorem totalComparison_comp
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X))
    {X : A} {I K : CochainComplex A ℤ}
    [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)] [K.IsKInjective] [∀ n, Injective (K.X n)]
    (ι : (single A cc 0).obj X ⟶ I) [QuasiIso ι] (g : (single A cc 0).obj X ⟶ K) :
    totalComparison F hF Γ ε hε X I ι ≫
        (totalRightDerived Γ).map ((σ).hom.app X ≫ Q.map g) ≫
        (injectiveComputation Γ K).inv ≫ Q.map (rowArrow F Γ ε K) =
      Q.map (entry F X K g) := by
  obtain ⟨t, rfl⟩ := liftToInjectives ι g
  have h := congrArg Q.map (row_naturality F Γ ε t)
  rw [Q.map_comp, Q.map_comp] at h
  rw [totalComparison_factor, Category.assoc, ← Category.assoc (fromResolution Γ I ι).hom,
    fromResolution_comp, Category.assoc, Iso.hom_inv_id_assoc, h,
    ← Category.assoc, resolvedEntry_row, ← Q.map_comp]
  unfold entry
  rw [(F.mapHomologicalComplex cc).map_comp, (tot).map_comp, Category.assoc]
  rfl

end

/-- Paper: Complete I.3.5.3.1, p. 102. After postcomposition with derived sections
of a map into a bounded-below complex of injectives, the comparison fits in a
commutative square with the total of that map and two invertible vertical arrows. -/
theorem derivedComparison_comp_presentation
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B cc 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) (X : A)
    {K : CochainComplex A ℤ} (b : ℤ) [K.IsStrictlyGE b] [∀ n, Injective (K.X n)]
    (g : (single A cc 0).obj X ⟶ K) :
    ∃ (e : F.obj X ≅ (T F).obj ((single A cc 0).obj X))
      (j : (totalRightDerived Γ).obj (Q.obj K) ≅ Q.obj ((T F).obj K)),
      (derivedComparison F hF Γ ε hε X ≫
        (totalRightDerived Γ).map ((σ).hom.app X ≫ Q.map g)) ≫ j.hom =
          Q.map e.hom ≫ Q.map ((T F).map g) := by
  let p := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((CochainComplex.singleFunctor A 0).obj X) 0
  have := p.choose_spec.choose_spec.1
  have := p.choose_spec.choose_spec.2.1
  have := p.choose_spec.choose_spec.2.2
  have := CochainComplex.isKInjective_of_injective K b
  have := row_iso F Γ ε hF hε K b
  let e := ((shiftFunctorZero (CochainComplex B ℤ) ℤ).symm.app (F.obj X) ≪≫
    @asIso _ _ _ _ (totalSingleColumnUnit (F.obj X) 0) (isIso_totalSingleColumnUnit _ _)) ≪≫
    (tot).mapIso ((singleMapHomologicalComplex F cc 0).app X).symm
  let j := (injectiveComputation Γ K).symm ≪≫ asIso (Q.map (rowArrow F Γ ε K))
  refine ⟨e, j, ?_⟩
  rw [Category.assoc, ← Q.map_comp]
  exact totalComparison_comp F Γ ε hF hε p.choose_spec.choose g

/-- Paper: Complete I.3.5.3.1, p. 102. Any functor on the derived category
inverts the postcomposed comparison exactly when it inverts the totalized
coefficient map. -/
theorem isIso_map_derivedComparison_comp_iff
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B cc 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) (X : A)
    {K : CochainComplex A ℤ} (b : ℤ) [K.IsStrictlyGE b] [∀ n, Injective (K.X n)]
    (g : (single A cc 0).obj X ⟶ K) {E : Type*} [Category* E] (W : DerivedCategory B ⥤ E) :
    IsIso (W.map (derivedComparison F hF Γ ε hε X ≫
      (totalRightDerived Γ).map ((σ).hom.app X ≫ Q.map g))) ↔
        IsIso (W.map (Q.map ((T F).map g))) := by
  obtain ⟨e, j, hj⟩ := derivedComparison_comp_presentation F hF Γ ε hε X b g
  rw [← isIso_comp_right_iff _ (W.map j.hom), ← W.map_comp, hj, W.map_comp,
    isIso_comp_left_iff]

end Derived

section Transport

private theorem isIso_map_comp_transport {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {R S : C ⥤ D} (e : R ≅ S) {X : D} {Y Z : C} (f : X ⟶ R.obj Y) (g : Y ⟶ Z)
    (W : D ⥤ E) :
    IsIso (W.map ((f ≫ e.hom.app Y) ≫ S.map g)) ↔ IsIso (W.map (f ≫ R.map g)) := by
  rw [Category.assoc, ← e.hom.naturality, ← Category.assoc, W.map_comp, isIso_comp_right_iff]

end Transport

section Cech

open scoped Simplicial

attribute [local instance 2000] frameSheafify frameGrothendieck

variable {C : Type 1} [Category.{0} C] (D : CosimplicialObject Cᵒᵖ) {U : C}
  (π : ∀ n : ℕ, Fin (n + 1) → ((D.obj ⦋n⦌).unop ⟶ U))
  (J : GrothendieckTopology C) (R : Type 1) [CommRing R]

/-- The alternating Čech cochain functor is additive in the sheaf. -/
theorem cech_additive : (cech J D R).Additive where
  map_add {X Y f g} := by
    apply HomologicalComplex.hom_ext
    intro n
    rfl

local notation "M" => (ModuleCat R : Type 2)

/-- The Čech functor used in the total complex remains additive after extension
from natural to integer degrees. -/
theorem cech_extend_additive : (cech J D R ⋙ embeddingUpNat.extendFunctor M).Additive := by
  have := cech_additive D J R
  infer_instance

/-- Paper: Complete I.3.5.3.1, p. 102. For a Čech power diagram and a map
from a sheaf in degree zero into a bounded-below complex of injectives,
test the comparison followed by derived global sections on the map of totals. -/
theorem isIso_map_fromCech_comp_iff
    (h : ∀ n, IsPower (π n)) (hd : faces D π) (hu : J.CoversTop (fun _ : Unit => U))
    (X : Sheaf J M) {K : CochainComplex (Sheaf J M) ℤ} (b : ℤ)
    [K.IsStrictlyGE b] [∀ n, Injective (K.X n)] (g : (single _ cc 0).obj X ⟶ K)
    {E : Type*} [Category* E] (W : DerivedCategory M ⥤ E) :
    IsIso (W.map (fromCech D π J R h hd hu X ≫
      (RΓ J R).map ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app X ≫ Q.map g))) ↔
        IsIso (W.map (Q.map (((cech J D R ⋙ embeddingUpNat.extendFunctor M).mapHomologicalComplex cc ⋙
          HomologicalComplex₂.totalFunctor M cc cc cc).map g))) := by
  let : HasLimitsOfShape Cᵒᵖ M := hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ M) ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  unfold fromCech
  refine (isIso_map_comp_transport (eqToIso (RΓ_def J R)).symm _ _ W).trans ?_
  exact isIso_map_derivedComparison_comp_iff _ _ _ _ _ X b g W

end Cech

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
