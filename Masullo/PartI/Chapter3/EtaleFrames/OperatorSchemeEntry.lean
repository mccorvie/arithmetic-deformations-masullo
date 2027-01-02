module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ComplexUnit
import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# The two specified maps in the augmentation calculation

Paper: Complete I.3.5.3.1, pp. 102–103. Keep the maps at both ends
of the presentation in OperatorAugmentTotal explicit, to compare them
with evaluation of the simultaneous nerve on a single column.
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

/-- The comparison with the specified entry and row augmentation. -/
theorem derivedComparison_entry
    (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B cc 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) (X : A)
    {K : CochainComplex A ℤ} [K.IsKInjective] [∀ n, Injective (K.X n)]
    (g : (single A cc 0).obj X ⟶ K) :
    derivedComparison F hF Γ ε hε X ≫
        (totalRightDerived Γ).map ((σ).hom.app X ≫ Q.map g) ≫
        (injectiveComputation Γ K).inv ≫ Q.map (rowArrow F Γ ε K) =
      Q.map (entry F X K g) := by
  let p := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective
    ((CochainComplex.singleFunctor A 0).obj X) 0
  have := p.choose_spec.choose_spec.1
  have := p.choose_spec.choose_spec.2.1
  have := p.choose_spec.choose_spec.2.2
  exact totalComparison_comp F Γ ε hF hε p.choose_spec.choose g

end Derived

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
