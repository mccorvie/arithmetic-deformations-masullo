module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Affine
public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Refine
public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Data
public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Piece
public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Monoidal

/-! # Effective descent for completed crystal coefficients

Complete Theorem I.3.4.2.1 and Proposition I.3.4.3.1. The functors
`restrictEt` and `EtaleDescent.restrictPrincipal` use the same descent
category for the whole chart diagram and for the two-order list nerve.
For an affine target `descentAt_affine` gives the equivalence with all
tests directly, with no restriction on the source of a pullback.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
open TestPull MonoidalCategory

open EtaleDescent
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

section
variable {Y : SmSch} (U : Test Y)

/-- Every test has a finite cover subordinate to affine opens on the
target for which the fixed-list comparison is an equivalence. -/
theorem test_cover_descent :
    ∃ (s : Finset U.pres.ring.obj) (h : Ideal.span (s : Set U.pres.ring.obj) = ⊤),
      (∀ r ∈ s, Nonempty (Piece U r)) ∧
      (restrictPrincipal U.pres.ring U.pres.list s h).IsEquivalence := by
  obtain ⟨s, h, hs⟩ := principalCover U
  exact ⟨s, h, hs, restrictPrincipal_isEquivalence _ _ _ _⟩

end

namespace AffinePull
section
variable {X Y Z W : SmSch}

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Pullback from an
affine target to an arbitrary smooth scheme. -/
@[expose] def pullHat (f : X ⟶ Y) [IsAffine Y.obj] : HatCrys Y ⥤ HatCrys X :=
  Crystals.pullHat f (descentAt_affine Y)

instance pullHatBraided (f : X ⟶ Y) [IsAffine Y.obj] : (pullHat f).Braided :=
  Crystals.pullHatBraided f (descentAt_affine Y)

def pullHatTensor (f : X ⟶ Y) [IsAffine Y.obj] (M N : HatCrys Y) :
    (pullHat f).obj (M ⊗ N) ≅ (pullHat f).obj M ⊗ (pullHat f).obj N :=
  Crystals.pullHatTensor f (descentAt_affine Y) M N

def pullHatUnit (f : X ⟶ Y) [IsAffine Y.obj] :
    (pullHat f).obj (𝟙_ (HatCrys Y)) ≅ 𝟙_ (HatCrys X) :=
  Crystals.pullHatUnit f (descentAt_affine Y)

@[expose] def pullHatId (X : SmSch) [IsAffine X.obj] :
    pullHat (𝟙 X) ≅ 𝟭 (HatCrys X) :=
  Crystals.pullHatId X (descentAt_affine X)

@[expose] def pullHatComp (f : X ⟶ Y) (g : Y ⟶ Z) [IsAffine Y.obj] [IsAffine Z.obj] :
    pullHat g ⋙ pullHat f ≅ pullHat (f ≫ g) :=
  Crystals.pullHatComp f g (descentAt_affine Y) (descentAt_affine Z)

theorem pullHat_comp_id_source (f : X ⟶ Y) [IsAffine X.obj] [IsAffine Y.obj]
    (M : HatCrys Y) :
    SourceLaw (pullHat f) (pullHat (𝟙 X)) (pullHat (𝟙 X ≫ f))
      (pullHatComp (𝟙 X) f) (pullHatId X) M
      (congrArg (fun a => (pullHat a).obj M) (Category.id_comp f)) :=
  Crystals.pullHat_comp_id_source f (descentAt_affine X) (descentAt_affine Y) M

theorem pullHat_comp_id_target (f : X ⟶ Y) [IsAffine Y.obj] (M : HatCrys Y) :
    TargetLaw (pullHat f) (pullHat (𝟙 Y)) (pullHat (f ≫ 𝟙 Y))
      (pullHatComp f (𝟙 Y)) (pullHatId Y) M
      (congrArg (fun a => (pullHat a).obj M) (Category.comp_id f)) :=
  Crystals.pullHat_comp_id_target f (descentAt_affine Y) M

theorem pullHat_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W)
    [IsAffine Y.obj] [IsAffine Z.obj] [IsAffine W.obj] (M : HatCrys W) :
    AssocLaw (pullHat k) (pullHat g) (pullHat f) (pullHat (g ≫ k))
      (pullHat (f ≫ g)) (pullHat (f ≫ g ≫ k)) (pullHat ((f ≫ g) ≫ k))
      (pullHatComp g k) (pullHatComp f g) (pullHatComp f (g ≫ k))
      (pullHatComp (f ≫ g) k) M
      (congrArg (fun a => (pullHat a).obj M) (Category.assoc f g k)) :=
  Crystals.pullHat_assoc f g k (descentAt_affine Y) (descentAt_affine Z) (descentAt_affine W) M

local notation:max "Ix" X:arg => (Index (etaleRings X) × ℕ+)

def onPair (f : X ⟶ Y) [IsAffine Y.obj] {i : Ix Y} {j : Ix X} (p : PairMap f i j) :
    evalHat Y i ⋙ ModuleCat.extendScalars (pairSubstitution f p).hom ≅
      pullHat f ⋙ evalHat X j :=
  Crystals.onPair f p (descentAt_affine Y)

@[expose] def pullJoint (f : X ⟶ Y) [IsAffine Y.obj] : HatCrys Y ⥤ Sys (jointRings f) :=
  Crystals.pullJoint f (descentAt_affine Y)

instance pullJointBraided (f : X ⟶ Y) [IsAffine Y.obj] : (pullJoint f).Braided :=
  Crystals.pullJointBraided f (descentAt_affine Y)

@[expose] def pullJointUnit (f : X ⟶ Y) [IsAffine Y.obj] :
    (pullJoint f).obj (𝟙_ (HatCrys Y)) ≅ jointUnit f :=
  Crystals.pullJointUnit f (descentAt_affine Y)

theorem pullJointUnit_map (f : X ⟶ Y) [IsAffine Y.obj] :
    JointUnitLaw f (pullJointUnit f) := by
  unfold pullJointUnit pullJoint
  exact Crystals.pullJointUnit_map f (descentAt_affine Y)

def pullJoint_target (f : X ⟶ Y) [IsAffine Y.obj] :
    pullJoint f ⋙ toTarget f ≅ 𝟭 (HatCrys Y) :=
  Crystals.pullJoint_target f (descentAt_affine Y)

def pullJoint_source (f : X ⟶ Y) [IsAffine Y.obj] :
    pullJoint f ⋙ toSource f ≅ pullHat f :=
  Crystals.pullJoint_source f (descentAt_affine Y)

end
end AffinePull
end Masullo.Complete.Crystals
