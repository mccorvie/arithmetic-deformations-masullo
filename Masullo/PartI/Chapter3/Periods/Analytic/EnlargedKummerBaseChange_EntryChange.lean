module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_ResolutionLift

import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedColimitByPointResolutionNaturality

/-!
# Entry of the Čech comparison across categories

Paper: Complete I.3.5.3.1, p. 102. Resolve the source and target in their own
categories. The map on the resolutions intertwines the entry maps into both totals.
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

open Stacks.ChaoticSite.ModuleValued

variable [IsGrothendieckAbelian.{1} A] [IsGrothendieckAbelian.{1} C] [HasCoproducts.{0} B]
  (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
  (G : C ⥤ CochainComplex B ℤ) [G.PreservesZeroMorphisms]
  (U : C ⥤ A) [U.PreservesZeroMorphisms]

local notation "tot" => HomologicalComplex₂.totalFunctor B cc cc cc
local notation "cmp" H:max => CategoryTheory.Functor.mapHomologicalComplex H cc
local notation "sg" H:max => singleMapHomologicalComplex H cc 0
local notation "s" D:max => single D cc 0

private theorem paste_coeff {C : Type*} [Category* C] {x y z w x' y' z' w' : C}
    {u : x ⟶ x'} {v : y ⟶ y'} {t : z ⟶ z'} {w₁ : w ⟶ w'}
    {a : x ⟶ y} {b : y ⟶ z} {e : z ⟶ w} {a' : x' ⟶ y'} {b' : y' ⟶ z'} {e' : z' ⟶ w'}
    (ha : u ≫ a' = a ≫ v) (hb : v ≫ b' = b ≫ t) (he : t ≫ e' = e ≫ w₁) :
    u ≫ (a' ≫ b') ≫ e' = ((a ≫ b) ≫ e) ≫ w₁ := by
  rw [← Category.assoc, ← Category.assoc, ha, Category.assoc a, hb,
    ← Category.assoc, Category.assoc, he]
  simp only [Category.assoc]


theorem entry_coeff {X Y : A} {I J : CochainComplex A ℤ}
    (i : (s A).obj X ⟶ I) (j : (s A).obj Y ⟶ J) (ρ : X ⟶ Y) (a : I ⟶ J)
    (ha : i ≫ a = (s A).map ρ ≫ j) :
    F.map ρ ≫ entry F Y J j =
      entry F X I i ≫ (tot).map ((cmp F).map a) := by
  have hc : F.map ρ ≫ (shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.app _ ≫
      totalSingleColumnUnit (F.obj Y) 0 =
      ((shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.app _ ≫ totalSingleColumnUnit (F.obj X) 0) ≫
        (tot).map ((s (CochainComplex B ℤ)).map (F.map ρ)) :=
    totalSingleColumnZeroIso_hom_naturality (F.map ρ)
  have hb := congrArg (tot).map ((sg F).inv.naturality ρ)
  have he := congrArg (fun v => (tot).map ((cmp F).map v)) ha
  dsimp only [Functor.comp_map] at hb
  rw [Functor.map_comp, Functor.map_comp] at hb
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at he
  exact paste_coeff hc hb he.symm

theorem entry_composite (Y : C) (J : CochainComplex C ℤ) (j : (s C).obj Y ⟶ J) :
    entry F (U.obj Y) ((cmp U).obj J) ((sg U).inv.app Y ≫ (cmp U).map j) =
      entry (U ⋙ F) Y J j := by
  unfold entry
  rw [singleMapHomologicalComplex_comp_inv_app, Functor.map_comp, Functor.map_comp,
    Functor.map_comp]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  rfl

theorem entry_change {X : A} {Y : C} {I : CochainComplex A ℤ} {J : CochainComplex C ℤ}
    (i : (s A).obj X ⟶ I) (j : (s C).obj Y ⟶ J) (ρ : X ⟶ U.obj Y)
    (τ : U ⋙ F ⟶ G) (a : I ⟶ (cmp U).obj J)
    (ha : i ≫ a = (s A).map ρ ≫ (sg U).inv.app Y ≫ (cmp U).map j) :
    (F.map ρ ≫ τ.app Y) ≫ entry G Y J j = entry F X I i ≫
      (tot).map ((cmp F).map a ≫ (NatTrans.mapHomologicalComplex τ cc).app J) := by
  rw [Category.assoc, entry_natural, ← Category.assoc, ← entry_composite,
    entry_coeff F _ _ _ _ ha, Category.assoc, Functor.map_comp]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
