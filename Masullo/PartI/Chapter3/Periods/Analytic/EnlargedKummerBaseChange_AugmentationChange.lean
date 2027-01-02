module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_SectionsCalculation
public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_CechMap

/-!
# The augmentation for a varying Čech diagram

Paper: Complete I.3.5.3.1, p. 102. Restriction of limits and refinement of the
cover give precisely the two sides of the naturality square.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement

open CategoryTheory CategoryTheory.Limits Opposite ProEtale AnalyticSite
open HomologicalComplex ComplexShape AlgebraicTopology FixedCech
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (R : Type 1) [CommRing R] (u : C ⥤ B) [u.IsContinuous J K]
  {D : CosimplicialObject Cᵒᵖ} {D' : CosimplicialObject Bᵒᵖ} (τ : D ⋙ u.op ⟶ D')
  {M : Sheaf J (ModuleCat.{1} R)} {N : Sheaf K (ModuleCat.{1} R)}

open Stacks.DerivedFunctor PullbackFinal DerivedCategory

variable [RepresentablyFlat u]

attribute [local instance] limits additive

local notation "Γ" T:max => (sheafToPresheaf T (ModuleCat R) ⋙ lim)
local notation "W" => Functor.sheafPushforwardContinuous u (ModuleCat R : Type 2) J K
local notation "tR" H:max => totalRightDerived H
local notation "S₀" T:max => DerivedCategory.singleFunctor T 0
local notation "γ" L:max => eqToIso (RΓ_def L R)

local notation "s" => CochainComplex.single₀ (ModuleCat R : Type 2)

theorem restrict_augmentation (D : CosimplicialObject Cᵒᵖ) (N : Sheaf K (ModuleCat.{1} R)) :
    (s).map ((sectionsChange J K R u).inv.app N) ≫ (augmentation J D R).app ((W).obj N) =
      (augmentation K (D ⋙ u.op) R).app N := by
  apply from_single_hom_ext
  rw [comp_f, CochainComplex.single₀_map_f_zero]
  dsimp only [augmentation]
  erw [mkHomFromSingle_f, mkHomFromSingle_f, Category.id_comp, Category.id_comp]
  exact limit.pre_π N.obj u.op (D.obj ⦋0⦌)

theorem change_aug (N : Sheaf K (ModuleCat.{1} R)) :
    (augmentation J D R).app ((W).obj N) ≫ (refineCech K R τ).app N =
      (s).map ((sectionsChange J K R u).hom.app N) ≫ (augmentation K D' R).app N := by
  have ha : (augmentation K (D ⋙ u.op) R).app N ≫ (refineCech K R τ).app N =
      (augmentation K D' R).app N := NatTrans.congr_app (refineCech_aug K R τ) N
  rw [← restrict_augmentation J K R u D N] at ha
  rw [← ha]
  erw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    (s).map_id, Category.id_comp]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
