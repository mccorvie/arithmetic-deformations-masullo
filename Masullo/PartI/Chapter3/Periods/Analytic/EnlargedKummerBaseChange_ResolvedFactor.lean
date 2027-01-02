module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ResolvedEntry

/-!
# Factorization through the complexes of sections

Paper: Complete I.3.5.3.1, p. 102. The comparison defined by the chosen
injective model agrees with the construction using the invertible augmented rows.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex ComplexShape StacksDraft.TotalComplexQuasiIso
open Stacks.DerivedFunctor FixedCech

attribute [local instance] HasDerivedCategory.standard

variable {A B C : Type 2} [Category.{1} A] [Category.{1} B] [Category.{1} C]
  [Abelian A] [Abelian B] [Abelian C]

local notation "cc" => ComplexShape.up ℤ

variable [IsGrothendieckAbelian.{1} A] [IsGrothendieckAbelian.{1} C] [HasCoproducts.{0} B]
  (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
  (G : C ⥤ CochainComplex B ℤ) [G.PreservesZeroMorphisms]
  (U : C ⥤ A) [U.PreservesZeroMorphisms]
  (Γ : A ⥤ B) (Λ : C ⥤ B) [Γ.Additive] [Λ.Additive]

local notation "tot" => HomologicalComplex₂.totalFunctor B cc cc cc
local notation "cmp" H:max => CategoryTheory.Functor.mapHomologicalComplex H cc
local notation "sg" H:max => singleMapHomologicalComplex H cc 0
local notation "s" D:max => single D cc 0

variable (ε : Γ ⋙ (s B) ⟶ F) (η : Λ ⋙ (s B) ⟶ G) (θ : U ⋙ Γ ⟶ Λ)
  (τ : U ⋙ F ⟶ G)
local notation "nt" t:max => NatTrans.mapHomologicalComplex t cc

open DerivedCategory (Q)
local notation "row" Ξ:max K:max => totalSingleRowZeroUnit (Functor.obj (cmp Ξ) K)

section

variable {X : A} (I : CochainComplex A ℤ) [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
  (i : (s A).obj X ⟶ I) [QuasiIso i]

/-- The canonical isomorphism from sections of an injective resolution to derived sections. -/
@[expose] def fromResolution :
    Q.obj ((cmp Γ).obj I) ≅
      (totalRightDerived Γ).obj ((DerivedCategory.singleFunctor A 0).obj X) := by
  have := CochainComplex.isKInjective_of_injective I 0
  exact injectiveComputation Γ I ≪≫ (totalRightDerived Γ).mapIso
    (((DerivedCategory.singleFunctorIsoCompQ A 0).app X ≪≫ asIso (Q.map i)).symm)

private theorem resolved_by_inverse
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) :
    letI := augmentation_quasi F Γ ε I hF hε
    let r := @asIso _ _ _ _ (row Γ I) (isIso_totalSingleRowZeroUnit _)
    resolvedEntry F Γ ε I i hF hε =
      Q.map (entry F X I i) ≫ inv (Q.map ((tot).map ((nt ε).app I))) ≫ Q.map r.inv := by
  have := rowArrow_iso F Γ ε I hF hε
  have := augmentation_quasi F Γ ε I hF hε
  intro r
  apply (cancel_mono (Q.map (rowArrow F Γ ε I))).mp
  rw [resolvedEntry_row]
  have he : Q.map (rowArrow F Γ ε I) =
      Q.map r.hom ≫ Q.map ((tot).map ((nt ε).app I)) :=
    Q.map_comp r.hom ((tot).map ((nt ε).app I))
  erw [he, Category.assoc, Category.assoc, ← Category.assoc (Q.map r.inv), ← Q.map_comp,
    r.inv_hom_id, Q.map_id, Category.id_comp, IsIso.inv_hom_id, Category.comp_id]

theorem totalComparison_factor
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) :
    totalComparison F hF Γ ε hε X I i =
      resolvedEntry F Γ ε I i hF hε ≫ (fromResolution Γ I i).hom := by
  rw [resolved_by_inverse]
  simp only [Category.assoc]
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
