module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_AugmentedRows

/-!
# The resolved Čech comparison before passage to sections

Paper: Complete I.3.5.3.1, p. 102. The row unit and augmentation are both
invertible after localization. The resolved comparison is uniquely characterized by its composite.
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

variable (I : CochainComplex A ℤ) [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]

theorem augmentation_quasi
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) :
    QuasiIso ((tot).map ((nt ε).app I)) := by
  let a := (nt ε).app I
  exact quasiIso_total_map a 0
    (fun _ _ h => isZero_single_obj_X _ _ _ _ (ne_of_lt h))
    (fun i h => (Γ ⋙ single B cc 0).map_isZero (I.isZero_of_isStrictlyGE 0 i h))
    (fun _ _ h => hF _ _ h) (fun i h => F.map_isZero (I.isZero_of_isStrictlyGE 0 i h))
    (fun _ => hε _ inferInstance)

theorem rowArrow_iso
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X)) : IsIso (Q.map (rowArrow F Γ ε I)) := by
  let r := @asIso _ _ _ _ (totalSingleRowZeroUnit ((cmp Γ).obj I))
    (isIso_totalSingleRowZeroUnit _)
  let e := @asIso _ _ _ _ (Q.map ((tot).map ((nt ε).app I)))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      (augmentation_quasi F Γ ε I hF hε))
  unfold rowArrow
  erw [Q.map_comp]
  exact Iso.isIso_hom (Q.mapIso r ≪≫ e)

/-- The map to the complex of sections of the chosen injective resolution. -/
def resolvedEntry {X : A} (i : (s A).obj X ⟶ I)
    (h₀ : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (h₁ : ∀ X, Injective X → QuasiIso (ε.app X)) :
    Q.obj (F.obj X) ⟶ Q.obj ((cmp Γ).obj I) := by
  have := rowArrow_iso F Γ ε I h₀ h₁
  exact Q.map (entry F X I i) ≫ inv (Q.map (rowArrow F Γ ε I))

theorem resolvedEntry_row
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X))
    {X : A} (i : (s A).obj X ⟶ I) :
    resolvedEntry F Γ ε I i hF hε ≫ Q.map (rowArrow F Γ ε I) =
      Q.map (entry F X I i) := by
  have := rowArrow_iso F Γ ε I hF hε
  unfold resolvedEntry
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end

theorem resolvedEntry_change
    (hF : ∀ X n, n < 0 → IsZero ((F.obj X).X n))
    (hG : ∀ Y n, n < 0 → IsZero ((G.obj Y).X n))
    (hε : ∀ X, Injective X → QuasiIso (ε.app X))
    (hη : ∀ Y, Injective Y → QuasiIso (η.app Y))
    {X : A} {Y : C}
    {I : CochainComplex A ℤ} [I.IsStrictlyGE 0] [∀ n, Injective (I.X n)]
    {J : CochainComplex C ℤ} [J.IsStrictlyGE 0] [∀ n, Injective (J.X n)]
    (i : (s A).obj X ⟶ I) (j : (s C).obj Y ⟶ J) (ρ : X ⟶ U.obj Y)
    (a : I ⟶ (cmp U).obj J)
    (ha : i ≫ a = (s A).map ρ ≫ (sg U).inv.app Y ≫ (cmp U).map j)
    (hθ : ∀ Y, ε.app (U.obj Y) ≫ τ.app Y = (s B).map (θ.app Y) ≫ η.app Y) :
    Q.map (F.map ρ ≫ τ.app Y) ≫ resolvedEntry G Λ η J j hG hη =
      resolvedEntry F Γ ε I i hF hε ≫ Q.map (rowChange U Γ Λ θ a) := by
  have := rowArrow_iso G Λ η J hG hη
  apply (cancel_mono (Q.map (rowArrow G Λ η J))).mp
  have hs := congrArg Q.map (total_square F G U Γ Λ ε η θ τ a hθ)
  have he := congrArg Q.map (entry_change F G U i j ρ τ a ha)
  rw [Q.map_comp, Q.map_comp] at hs
  rw [Category.assoc, resolvedEntry_row, Category.assoc, ← hs, ← Category.assoc,
    resolvedEntry_row, ← Q.map_comp, ← Q.map_comp]
  exact he

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
