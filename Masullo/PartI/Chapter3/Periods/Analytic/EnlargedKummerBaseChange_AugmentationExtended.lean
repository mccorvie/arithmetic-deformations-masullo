module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_AugmentationChange

/-!
# Change of augmentation on extended complexes

Paper: Complete I.3.5.3.1, p. 102. Check compatibility with restriction after
extension to integer degrees, as in the definition of the Čech comparison.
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

local notation "ext₀" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 2)
local notation "sℤ" => HomologicalComplex.single (ModuleCat R : Type 2) (ComplexShape.up ℤ) 0

/-- The same degree-zero map as in the canonical comparison. -/
@[expose] def extendedAug (D : CosimplicialObject Cᵒᵖ) :
    Γ J ⋙ (sℤ) ⟶ cech J D R ⋙ (ext₀) :=
  (Functor.isoWhiskerLeft (Γ J) (cechSingleExtend _)).inv ≫
    Functor.whiskerRight (augmentation J D R) (ext₀)

theorem extended_change (N : Sheaf K (ModuleCat.{1} R)) :
    (extendedAug J R D).app ((W).obj N) ≫ (ext₀).map ((refineCech K R τ).app N) =
      (sℤ).map ((sectionsChange J K R u).hom.app N) ≫ (extendedAug K R D').app N := by
  let θ := (sectionsChange J K R u).hom.app N
  have hn := (cechSingleExtend (ModuleCat.{1} R)).inv.naturality θ
  simp only [Functor.comp_map] at hn
  unfold extendedAug
  simp only [NatTrans.comp_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  erw [Category.assoc, ← Functor.map_comp, change_aug J K R u τ N,
    (ext₀).map_comp, ← Category.assoc, ← hn, Category.assoc]

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Refinement
