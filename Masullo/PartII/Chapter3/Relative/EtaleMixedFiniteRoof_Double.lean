module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Stages
public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalTotal_Projection

/-!
# Product resolution of a complex on a finite poset

Put the resolution degree first and the degree of the original complex
second. Quotient followed by inclusion gives the first differential.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

open HomologicalComplex HomologicalComplex₂

local notation "upN" => ComplexShape.up ℕ
local notation "cx" => CochainComplex
local notation "st(" n ")" => stage J R n
local notation "inc" => includeAll J R
local notation "quo" => quotient J R

variable (K : CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)

/-- Column of coinduced diagrams. -/
@[expose] def column (p : ℕ) : cx (J ⥤ ModuleCat.{u} R) ℕ :=
  ((st(p) ⋙ cofree J R).mapHomologicalComplex upN).obj K

/-- The differential in the product resolution. -/
@[expose] def step (p : ℕ) : column K p ⟶ column K (p+1) where
  f q := (quo).app ((st(p)).obj (K.X q)) ≫ (inc).app ((st(p+1)).obj (K.X q))
  comm' q r _ := by
    let t := (st(p)).map (K.d q r)
    exact (Category.assoc _ _ _).trans
      ((congrArg ((quo).app _ ≫ ·) ((inc).naturality ((next J R).map t)).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (inc).app _) ((quo).naturality t).symm).trans (Category.assoc _ _ _))))

theorem step_comp (p : ℕ) : step K p ≫ step K (p+1) = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun q ↦ ?_
  change (_ ≫ (inc).app ((st(p+1)).obj (K.X q))) ≫
    (quo).app ((st(p+1)).obj (K.X q)) ≫ _ = 0
  erw [Category.assoc, ← Category.assoc ((inc).app _), include_quotient, zero_comp, comp_zero]

/-- Resolution as a first-quadrant double complex. -/
@[expose] def double : HomologicalComplex₂ (J ⥤ ModuleCat.{u} R) upN upN :=
  CochainComplex.of (column K) (step K) (step_comp K)

theorem double_d (p : ℕ) : (double K).d p (p+1) = step K p :=
  CochainComplex.of_d _ _ p

/-- Augment in degree zero of the product resolution. -/
@[expose] def firstMap : K ⟶ (double K).X 0 where
  f q := (inc).app (K.X q)
  comm' q r _ := ((inc).naturality (K.d q r)).symm

theorem first_zero : firstMap K ≫ (double K).d 0 1 = 0 := by
  rw [double_d K 0]
  refine HomologicalComplex.hom_ext _ _ fun q ↦ ?_
  change (inc).app (K.X q) ≫ (quo).app (K.X q) ≫ _ = 0
  erw [← Category.assoc, include_quotient, zero_comp]

/-- The map of double complexes realizing the augmentation. -/
@[expose] def augmented :
    (CochainComplex.single₀ (CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)).obj K ⟶ double K :=
  (CochainComplex.fromSingle₀Equiv (double K) K).symm ⟨firstMap K, first_zero K⟩

theorem augmented_zero : (augmented K).f 0 = firstMap K :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
