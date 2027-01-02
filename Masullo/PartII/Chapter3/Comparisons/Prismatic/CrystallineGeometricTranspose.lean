module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricTranspose_Restriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius_Limit
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Transposing the PD comparison and its restriction of scalars

Complete II.3.8.2.1, pp. 208–209. Resolve the restricted completed diagram
independently. Its section comparison supplies the change of coefficients
before reduction to the tower.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline TauCeti DerivedCategory
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite Coherent Geometric
open scoped Simplicial

universe u
attribute [local instance] HasDerivedCategory.standard crystallineBaseFactPrime

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "B" => CompletedBase G p
local notation "S" => B ⧸ Ideal.map (toCompletedBase G p) G.I
local notation "Index" => DiagonalChart f × SimplexCategory
local notation "U" => ModuleCat.restrictScalars (basePhi p N)
local notation "W" => Functor.obj (Functor.whiskeringRight Index (ModuleCat S) (ModuleCat S)) (U)
local notation "TT" => PrecisionData.positiveTower (pdPrecision p N f)
local notation "E" => MarkedFamily.completedModules p N f
local notation "D" => doubleConstant Index S
local notation "L" => largeLimit Index S
local notation "F" => Evaluation.towerLift Index S
local notation:max "mc" H:arg => Functor.mapHomologicalComplex H (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor _ (0 : ℤ)

/-- Paper: Complete II.3.8.2.1, p. 208. The transpose of the section comparison
is constant in precision followed by reduction on the full diagram. -/
theorem pdSectionsIso_transpose
    (K : InjectiveResolution (E))
    (I : InjectiveResolution (TT)) :
    Geometric.transpose I (pdSectionsIso p N f K I).hom =
      (D).mapDerivedCategory.map (largeLimitIso K).inv ≫ completedTranspose K ≫
        Q.map ((mc (F)).map ((single).map (pdCone p N f))) :=
  (transpose_pre I (largeLimitIso K).inv
    (derivedLimitComparison (L) (pdCone p N f) (pdCone_exact p N f) K I).hom).trans
      (congrArg (_ ≫ ·) (transpose_comparison K (pdCone p N f) (pdCone_exact p N f) I))

/-- Transpose on restriction of the completed sections, with a fresh resolution
over the source ring. -/
theorem pdRestrictedIso_transpose
    (K : InjectiveResolution (E))
    (J : InjectiveResolution (E ⋙ U))
    (H : InjectiveResolution (TT ⋙ W)) :
    Geometric.transpose H (pdRestrictedIso p N f K J H).inv =
      (D).mapDerivedCategory.map (restrictedLevelIso (basePhi p N) J K).inv ≫
        completedTranspose J ≫ Q.map ((mc (F)).map ((single).map (pdTwistedCone p N f))) :=
  (transpose_pre H (restrictedLevelIso (basePhi p N) J K).inv
    (derivedLimitComparison (L) (pdTwistedCone p N f) (pdTwistedCone_exact p N f) J H).hom).trans
      (congrArg (_ ≫ ·) (transpose_comparison J (pdTwistedCone p N f) (pdTwistedCone_exact p N f) H))

/-- Transport from the restriction of the PD limit to the limit of the
restricted tower. -/
@[expose] def pdRestriction
    (K : InjectiveResolution (E))
    (J : InjectiveResolution (E ⋙ U))
    (I : InjectiveResolution (TT))
    (H : InjectiveResolution (TT ⋙ W)) :
    (ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.obj (coherentLimit I) ≅
      coherentLimit H :=
  (ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.mapIso
    (pdSectionsIso p N f K I).symm ≪≫ (pdRestrictedIso p N f K J H).symm

/-- Compute the transpose after restriction by first returning to completed
sections. The reduction is the restriction of the entire original cone. -/
theorem transpose_pdRestriction
    (K : InjectiveResolution (E))
    (J : InjectiveResolution (E ⋙ U))
    (I : InjectiveResolution (TT))
    (H : InjectiveResolution (TT ⋙ W))
    {Z : DerivedCategory (ModuleCat.{u+1} S)} (g : Z ⟶ coherentLimit I) :
    Geometric.transpose H
      ((ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map g ≫
        (pdRestriction p N f K J I H).hom) =
      (D).mapDerivedCategory.map
        ((ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map
          (g ≫ (pdSectionsIso p N f K I).inv)) ≫
      (D).mapDerivedCategory.map (restrictedLevelIso (basePhi p N) J K).inv ≫
        completedTranspose J ≫ Q.map ((mc (F)).map ((single).map
          (Functor.whiskerRight (pdCone p N f) (W)))) := by
  unfold pdRestriction
  erw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.symm_hom, ← Functor.map_comp_assoc,
    transpose_pre, pdRestrictedIso_transpose]
  rfl

private theorem postComparison {Y : Type*} [Category* Y] {x y z w t : Y}
    {a : x ⟶ y} {b : y ⟶ z} {d : x ⟶ w} {e : w ⟶ z}
    (h : a ≫ b = d ≫ e) (k : z ⟶ t) : a ≫ b ≫ k = d ≫ e ≫ k := by
  rw [← Category.assoc, h, Category.assoc]

/-- Compute restriction on the original completed complex and then apply
the restricted reductions. The formula on the right is independent of the
fresh resolutions of both restricted diagrams. -/
theorem transpose_pdRestriction_strict
    (K : InjectiveResolution (E))
    (J : InjectiveResolution (E ⋙ U))
    (I : InjectiveResolution (TT))
    (H : InjectiveResolution (TT ⋙ W))
    {Z : DerivedCategory (ModuleCat.{u+1} S)} (g : Z ⟶ coherentLimit I) :
    Geometric.transpose H
      ((ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map g ≫
        (pdRestriction p N f K J I H).hom) =
      (D).mapDerivedCategory.map
        ((ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.map
          (g ≫ (pdSectionsIso p N f K I).inv)) ≫
      (D).mapDerivedCategory.map (restrictionSource (basePhi p N) K) ≫
        coneValue ((HomologicalComplex.singleMapHomologicalComplex (W) (.up ℤ) 0).inv.app (E) ≫
          (mc (W)).map K.ι') ≫
        Q.map ((mc (F)).map ((single).map
          (Functor.whiskerRight (pdCone p N f) (W)))) := by
  erw [transpose_pdRestriction]
  have e := completedTranspose_restrict (basePhi p N) K J
  exact congrArg (_ ≫ ·) (postComparison e _)

private theorem undoRestriction {Y : Type*} [Category* Y] {w x y z : Y}
    (a : w ⟶ x) (b : x ≅ y) (c : y ≅ z) :
    (a ≫ b.hom ≫ c.hom) ≫ (c.symm ≪≫ b.symm).hom = a := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, c.hom_inv_id_assoc,
    b.hom_inv_id, Category.comp_id]

/-- The actual limit Frobenius is detected by the action on the entire
lifted precision diagram, for every derived source. -/
theorem pdLimitFrobenius_iff
    (K : InjectiveResolution (E))
    (J : InjectiveResolution (E ⋙ U))
    (I : InjectiveResolution (TT))
    (H : InjectiveResolution (TT ⋙ W))
    {Z : DerivedCategory (ModuleCat.{u+1} S)} (g : Z ⟶ coherentLimit I)
    (h : Z ⟶ (ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.obj
      (coherentLimit I)) :
    h = g ≫ pdLimitFrobenius p N f K J I H ↔
      Geometric.transpose H (h ≫ (pdRestriction p N f K J I H).hom) =
        Geometric.transpose I g ≫ Q.map ((mc (F)).map ((single).map (pdPositivePhi p N f))) := by
  have e : pdLimitFrobenius p N f K J I H ≫ (pdRestriction p N f K J I H).hom =
      coherentLimitMap (pdPositivePhi p N f) I H :=
    undoRestriction (pdLimitPhi p N f I H) (pdRestrictedIso p N f K J H)
      ((ModuleCat.restrictScalars.{u+1} (basePhi p N)).mapDerivedCategory.mapIso
        (pdSectionsIso p N f K I))
  erw [← transpose_map, ← e, (transpose_injective H).eq_iff,
    ← Category.assoc g (pdLimitFrobenius p N f K J I H) (pdRestriction p N f K J I H).hom,
    cancel_mono (pdRestriction p N f K J I H).hom]

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
