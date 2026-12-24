module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Monoidal
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Full
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Essential

/-! # Pullback of completed crystals on smooth schemes -/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory TestPull Masullo.ADII Masullo.ADII.Site.ChartLabels
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite MonoidalCategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

/-- The extension problem on objects is equivalent to descent on all
tests, since maps descend uniquely on every smooth target. -/
theorem descentAt_iff_essSurj (Y : SmSch) : DescentAt Y ↔ (onCharts Y).EssSurj := by
  constructor
  · intro h
    have : (onCharts Y).IsEquivalence := h
    infer_instance
  · exact fun h => ⟨EtaleDescent.onCharts_faithful Y,EtaleDescent.onCharts_full Y,h⟩

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Restriction to
affine étale charts is an equivalence for every smooth target. -/
theorem descentAt (Y : SmSch) : TestPull.DescentAt Y :=
  (descentAt_iff_essSurj Y).mpr (EtaleDescent.Rows.essential Y)

namespace GlobalPull
section
variable {X Y Z W : SmSch}

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. Pullback along any
morphism of smooth schemes. -/
@[expose] def pullHat (f : X ⟶ Y) : HatCrys Y ⥤ HatCrys X :=
  Crystals.pullHat f (descentAt Y)

instance pullHatBraided (f : X ⟶ Y) : (pullHat f).Braided :=
  Crystals.pullHatBraided f (descentAt Y)

def pullHatTensor (f : X ⟶ Y) (M N : HatCrys Y) :
    (pullHat f).obj (M ⊗ N) ≅ (pullHat f).obj M ⊗ (pullHat f).obj N :=
  Crystals.pullHatTensor f (descentAt Y) M N

def pullHatUnit (f : X ⟶ Y) :
    (pullHat f).obj (𝟙_ (HatCrys Y)) ≅ 𝟙_ (HatCrys X) :=
  Crystals.pullHatUnit f (descentAt Y)

@[expose] def pullHatId (X : SmSch) :
    pullHat (𝟙 X) ≅ 𝟭 (HatCrys X) :=
  Crystals.pullHatId X (descentAt X)

@[expose] def pullHatComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullHat g ⋙ pullHat f ≅ pullHat (f ≫ g) :=
  Crystals.pullHatComp f g (descentAt Y) (descentAt Z)

theorem pullHatId_monoidal (X : SmSch) : (pullHatId X).hom.IsMonoidal :=
  Crystals.pullHatId_monoidal X (descentAt X)

theorem pullHatComp_monoidal (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullHatComp f g).hom.IsMonoidal :=
  Crystals.pullHatComp_monoidal f g (descentAt Y) (descentAt Z)

theorem pullHat_comp_id_source (f : X ⟶ Y)
    (M : HatCrys Y) :
    SourceLaw (pullHat f) (pullHat (𝟙 X)) (pullHat (𝟙 X ≫ f))
      (pullHatComp (𝟙 X) f) (pullHatId X) M
      (congrArg (fun a => (pullHat a).obj M) (Category.id_comp f)) :=
  Crystals.pullHat_comp_id_source f (descentAt X) (descentAt Y) M

theorem pullHat_comp_id_target (f : X ⟶ Y) (M : HatCrys Y) :
    TargetLaw (pullHat f) (pullHat (𝟙 Y)) (pullHat (f ≫ 𝟙 Y))
      (pullHatComp f (𝟙 Y)) (pullHatId Y) M
      (congrArg (fun a => (pullHat a).obj M) (Category.comp_id f)) :=
  Crystals.pullHat_comp_id_target f (descentAt Y) M

theorem pullHat_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W)
    (M : HatCrys W) :
    AssocLaw (pullHat k) (pullHat g) (pullHat f) (pullHat (g ≫ k))
      (pullHat (f ≫ g)) (pullHat (f ≫ g ≫ k)) (pullHat ((f ≫ g) ≫ k))
      (pullHatComp g k) (pullHatComp f g) (pullHatComp f (g ≫ k))
      (pullHatComp (f ≫ g) k) M
      (congrArg (fun a => (pullHat a).obj M) (Category.assoc f g k)) :=
  Crystals.pullHat_assoc f g k (descentAt Y) (descentAt Z) (descentAt W) M

local notation:max "Ix" X:arg => (Index (etaleRings X) × ℕ+)

def onPair (f : X ⟶ Y) {i : Ix Y} {j : Ix X} (p : PairMap f i j) :
    evalHat Y i ⋙ ModuleCat.extendScalars (pairSubstitution f p).hom ≅
      pullHat f ⋙ evalHat X j :=
  Crystals.onPair f p (descentAt Y)

@[expose] def pullJoint (f : X ⟶ Y) : HatCrys Y ⥤ Sys (jointRings f) :=
  Crystals.pullJoint f (descentAt Y)

instance pullJointBraided (f : X ⟶ Y) : (pullJoint f).Braided :=
  Crystals.pullJointBraided f (descentAt Y)

@[expose] def pullJointUnit (f : X ⟶ Y) :
    (pullJoint f).obj (𝟙_ (HatCrys Y)) ≅ jointUnit f :=
  Crystals.pullJointUnit f (descentAt Y)

theorem pullJointUnit_map (f : X ⟶ Y) :
    JointUnitLaw f (pullJointUnit f) := by
  unfold pullJointUnit pullJoint
  exact Crystals.pullJointUnit_map f (descentAt Y)

def pullJoint_target (f : X ⟶ Y) :
    pullJoint f ⋙ toTarget f ≅ 𝟭 (HatCrys Y) :=
  Crystals.pullJoint_target f (descentAt Y)

def pullJoint_source (f : X ⟶ Y) :
    pullJoint f ⋙ toSource f ≅ pullHat f :=
  Crystals.pullJoint_source f (descentAt Y)

end
end GlobalPull
end Masullo.Complete.Crystals
