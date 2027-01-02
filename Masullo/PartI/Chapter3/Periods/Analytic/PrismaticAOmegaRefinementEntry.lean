module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Augmentation
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedColimitByPointResolutionNaturality

/-!
# Naturality at the entry to the total complex

Paper: Complete I.3.5.3.1, p. 102. A map of augmented complexes is compatible with the
identification of the column in degree zero and the given injective resolution.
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

open Stacks.ChaoticSite.ModuleValued

variable (F : A ⥤ CochainComplex B ℤ) [F.PreservesZeroMorphisms]
  (X : A) (I : CochainComplex A ℤ) (ι : (single A cc 0).obj X ⟶ I)

local notation "tot" => HomologicalComplex₂.totalFunctor B cc cc cc

/-- The arrow out of a column of total degree zero into the resolved total complex. -/
@[expose] def entry :
    F.obj X ⟶ (tot).obj ((F.mapHomologicalComplex cc).obj I) :=
  (((shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.app _ ≫ totalSingleColumnUnit (F.obj X) 0) ≫
    (tot).map ((singleMapHomologicalComplex F cc 0).inv.app X)) ≫
      (tot).map ((F.mapHomologicalComplex cc).map ι)

variable {F} {G : A ⥤ CochainComplex B ℤ} [G.PreservesZeroMorphisms]

private theorem paste {C : Type*} [Category* C] {x y z w x' y' z' w' : C}
    {u : x ⟶ x'} {v : y ⟶ y'} {t : z ⟶ z'} {s : w ⟶ w'}
    {a : x ⟶ y} {b : y ⟶ z} {e : z ⟶ w} {a' : x' ⟶ y'} {b' : y' ⟶ z'} {e' : z' ⟶ w'}
    (ha : u ≫ a' = a ≫ v) (hb : v ≫ b' = b ≫ t) (he : t ≫ e' = e ≫ s) :
    u ≫ (a' ≫ b') ≫ e' = ((a ≫ b) ≫ e) ≫ s := by
  rw [← Category.assoc, ← Category.assoc, ha, Category.assoc a, hb,
    ← Category.assoc, Category.assoc, he]
  simp only [Category.assoc]

theorem entry_natural (τ : F ⟶ G) :
    τ.app X ≫ entry G X I ι =
      entry F X I ι ≫ (tot).map ((NatTrans.mapHomologicalComplex τ cc).app I) := by
  have he : (single _ cc 0).map (τ.app X) ≫ (singleMapHomologicalComplex G cc 0).inv.app X =
      (singleMapHomologicalComplex F cc 0).inv.app X ≫
        (NatTrans.mapHomologicalComplex τ cc).app ((single A cc 0).obj X) := by
    apply (cancel_mono ((singleMapHomologicalComplex G cc 0).hom.app X)).mp
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc,
      singleMapHomologicalComplex_hom_naturality, Iso.inv_hom_id_app_assoc]
  have hc : τ.app X ≫ (shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.app _ ≫
      totalSingleColumnUnit (G.obj X) 0 =
      ((shiftFunctorZero (CochainComplex B ℤ) ℤ).inv.app _ ≫ totalSingleColumnUnit (F.obj X) 0) ≫
        (tot).map ((single _ cc 0).map (τ.app X)) :=
    totalSingleColumnZeroIso_hom_naturality (τ.app X)
  have h₁ := congrArg (tot).map he
  have h₂ := congrArg (tot).map ((NatTrans.mapHomologicalComplex τ cc).naturality ι).symm
  rw [Functor.map_comp, Functor.map_comp] at h₁ h₂
  exact paste hc h₁ h₂

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
