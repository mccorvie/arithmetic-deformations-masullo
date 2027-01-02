module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_EntryChange

/-!
# Naturality on the augmented rows

Paper: Complete I.3.5.3.1, p. 102. Respect for the underived augmentation gives
the square on complexes of resolutions before totalization.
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

/-- The map on the complexes of sections of two resolutions. -/
@[expose] def rowChange {I : CochainComplex A ℤ} {J : CochainComplex C ℤ}
    (a : I ⟶ (cmp U).obj J) : (cmp Γ).obj I ⟶ (cmp Λ).obj J :=
  (cmp Γ).map a ≫ (nt θ).app J

theorem rows_square {I : CochainComplex A ℤ} {J : CochainComplex C ℤ}
    (a : I ⟶ (cmp U).obj J)
    (hθ : ∀ Y, ε.app (U.obj Y) ≫ τ.app Y = (s B).map (θ.app Y) ≫ η.app Y) :
    (nt ε).app I ≫ ((cmp F).map a ≫ (nt τ).app J) =
      (cmp (s B)).map (rowChange U Γ Λ θ a) ≫ (nt η).app J := by
  apply HomologicalComplex.hom_ext
  intro n
  change ε.app (I.X n) ≫ F.map (a.f n) ≫ τ.app (J.X n) =
    (s B).map (Γ.map (a.f n) ≫ θ.app (J.X n)) ≫ η.app (J.X n)
  rw [← Category.assoc, ← ε.naturality, Category.assoc, Functor.comp_map,
    Functor.map_comp (s B), Category.assoc]
  exact congrArg (_ ≫ ·) (hθ (J.X n))

/-- The augmentation from sections into the total Čech complex of a resolution. -/
@[expose] def rowArrow (I : CochainComplex A ℤ) :
    (cmp Γ).obj I ⟶ (tot).obj ((cmp F).obj I) :=
  totalSingleRowZeroUnit ((cmp Γ).obj I) ≫ (tot).map ((nt ε).app I)

theorem total_square {I : CochainComplex A ℤ} {J : CochainComplex C ℤ}
    (a : I ⟶ (cmp U).obj J)
    (hθ : ∀ Y, ε.app (U.obj Y) ≫ τ.app Y = (s B).map (θ.app Y) ≫ η.app Y) :
    rowArrow F Γ ε I ≫ (tot).map ((cmp F).map a ≫ (nt τ).app J) =
      rowChange U Γ Λ θ a ≫ rowArrow G Λ η J := by
  unfold rowArrow
  erw [Category.assoc, ← Functor.map_comp, rows_square F G U Γ Λ ε η θ τ a hθ,
    Functor.map_comp, ← Category.assoc, totalSingleRowZeroUnit_naturality,
    Category.assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
