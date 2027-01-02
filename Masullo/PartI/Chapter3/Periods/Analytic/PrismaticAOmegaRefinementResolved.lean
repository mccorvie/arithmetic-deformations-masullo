module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaRefinementEntry

/-!
# Refinement of the resolved comparison

Paper: Complete I.3.5.3.1, p. 102. A map of augmented complexes commutes with the derived
comparison whenever the two augmentations compute sections of injectives.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex ComplexShape StacksDraft.TotalComplexQuasiIso
open Stacks.DerivedFunctor FixedCech

attribute [local instance] HasDerivedCategory.standard

variable {A B : Type 2} [Category.{1} A] [Category.{1} B] [Abelian A] [Abelian B]
  [IsGrothendieckAbelian.{1} A] [HasCoproducts.{0} B]

local notation "cc" => ComplexShape.up ℤ


private theorem pass {C : Type*} [Category* C] {x y x' y' z w : C}
    {u : x ⟶ x'} {v : y ⟶ y'} {d : x ⟶ y} {d' : x' ⟶ y'}
    {a : z ⟶ y} {b : z ⟶ y'} [IsIso a] [IsIso b]
    (hd : u ≫ d' = d ≫ v) (ha : a ≫ v = b) (t : z ⟶ w) :
    u ≫ d' ≫ inv b ≫ t = d ≫ inv a ≫ t := by
  have hx : v ≫ inv b = inv a := by
    apply (cancel_epi a).mp
    rw [← Category.assoc, ha, IsIso.hom_inv_id, IsIso.hom_inv_id]
  rw [← Category.assoc, hd, Category.assoc, ← Category.assoc v, hx]

variable {F F' : A ⥤ CochainComplex B ℤ} [F.PreservesZeroMorphisms]
  [F'.PreservesZeroMorphisms]

local notation "tot" => HomologicalComplex₂.totalFunctor B cc cc cc

private theorem rows (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B cc 0 ⟶ F)
    (hε : ∀ X, Injective X → QuasiIso (ε.app X))
    (I : CochainComplex A ℤ) [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)] :
    QuasiIso ((tot).map ((NatTrans.mapHomologicalComplex ε cc).app I)) := by
  let a := (NatTrans.mapHomologicalComplex ε cc).app I
  exact quasiIso_total_map a 0
      (fun _ _ h => isZero_single_obj_X _ _ _ _ (ne_of_lt h))
      (fun i h => (Γ ⋙ single B cc 0).map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ _ h => hF _ _ h) (fun i h => F.map_isZero (I.isZero_of_isStrictlyGE 0 i h))
      (fun _ => hε _ inferInstance)

theorem total_natural
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (hF' : ∀ X i, i < 0 → IsZero ((F'.obj X).X i))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B cc 0 ⟶ F) (ε' : Γ ⋙ single B cc 0 ⟶ F')
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) (hε' : ∀ X, Injective X → QuasiIso (ε'.app X))
    (τ : F ⟶ F') (X : A) (I : CochainComplex A ℤ) [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    (ι : (single A cc 0).obj X ⟶ I) [QuasiIso ι] (hτ : ε ≫ τ = ε') :
    DerivedCategory.Q.map (τ.app X) ≫ totalComparison F' hF' Γ ε' hε' X I ι =
      totalComparison F hF Γ ε hε X I ι := by
  have ha := rows hF Γ ε hε I
  have hb := rows hF' Γ ε' hε' I
  have hn := congrArg DerivedCategory.Q.map (entry_natural X I ι τ)
  rw [Functor.map_comp, Functor.map_comp] at hn
  have h : (NatTrans.mapHomologicalComplex ε cc).app I ≫
      (NatTrans.mapHomologicalComplex τ cc).app I =
      (NatTrans.mapHomologicalComplex ε' cc).app I := by
    subst ε'
    rfl
  have ht := congrArg DerivedCategory.Q.map (congrArg (tot).map h)
  rw [Functor.map_comp, Functor.map_comp] at ht
  exact pass hn ht _

theorem derived_natural
    (hF : ∀ X i, i < 0 → IsZero ((F.obj X).X i))
    (hF' : ∀ X i, i < 0 → IsZero ((F'.obj X).X i))
    (Γ : A ⥤ B) [Γ.Additive] (ε : Γ ⋙ single B cc 0 ⟶ F) (ε' : Γ ⋙ single B cc 0 ⟶ F')
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) (hε' : ∀ X, Injective X → QuasiIso (ε'.app X))
    (τ : F ⟶ F') (X : A) (hτ : ε ≫ τ = ε') :
    DerivedCategory.Q.map (τ.app X) ≫ derivedComparison F' hF' Γ ε' hε' X =
      derivedComparison F hF Γ ε hε X := by
  let K := (CochainComplex.singleFunctor A 0).obj X
  let h := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K 0
  let i := h.choose_spec.choose
  have hi := h.choose_spec.choose_spec.1
  have hi' := h.choose_spec.choose_spec.2.1
  have hI := h.choose_spec.choose_spec.2.2
  exact total_natural hF hF' Γ ε ε' hε hε' τ X h.choose i hτ

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
