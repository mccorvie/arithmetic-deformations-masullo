module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Extension
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Canonical

/-! # Equivalence for compatible coactions on lifted covers -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
open CategoryTheory.Limits
namespace Geometric

local notation "Idx" Y:arg => (Test Y × Shape)ᵒᵖᵒᵖ

open ModuleCat
variable {K : Type*} [Category.{0} K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}
variable {D : Basis A} {i j k : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {T : Stage D k}
  {g : i ⟶ j} {h : j ⟶ k}


namespace Datum
variable {d e c : Datum D}

/-- The coefficient system obtained by taking compatible sections
and comparing choices of lifts on common refinements. -/
def glued (d : Datum D) : Cart A := d.effective.choose

def solution (d : Datum D) : d.Solution d.glued := d.effective.choose_spec.some

def glueMap (m : d ⟶ e) : d.glued ⟶ e.glued :=
  (d.solution.descendMap e.solution m).exists.choose

theorem glueMap_app (m : d ⟶ e) (P : Stage D i) (x) :
    e.solution.app P ((glueMap m).hom.app i x) = Map.app m P (d.solution.app P x) :=
  (d.solution.descendMap e.solution m).exists.choose_spec P x

theorem glueMap_id (d : Datum D) : glueMap (𝟙 d) = 𝟙 d.glued :=
  (d.solution.descendMap d.solution (identity d)).unique
    (fun P x => glueMap_app (𝟙 d) P x) (fun _ _ => rfl)

theorem glueMap_comp (m : d ⟶ e) (n : e ⟶ c) :
    glueMap (m ≫ n) = glueMap m ≫ glueMap n := by
  refine (d.solution.descendMap c.solution (Map.comp m n)).unique (fun P x =>
    glueMap_app (m ≫ n) P x) ?_
  intro i P x
  exact (glueMap_app n P ((glueMap m).hom.app i x)).trans
    (congrArg (Map.app n P) (glueMap_app m P x))

@[expose] def descend (D : Basis A) : Datum D ⥤ Cart A where
  obj := glued
  map := glueMap
  map_id := glueMap_id
  map_comp := glueMap_comp

theorem descend_equivalence (D : Basis A) : (descend D).IsEquivalence := by
  refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · intro d e m n h
    change glueMap m = glueMap n at h
    refine map_ext fun {i} P => base_ext (d.solution.base P) _ _ fun x => ?_
    exact (glueMap_app m P x).symm.trans ((congrArg
      (fun t : d.glued ⟶ e.glued => e.solution.app P (t.hom.app i x)) h).trans (glueMap_app n P x))
  · intro d e l
    let m := d.solution.extend e.solution l
    refine ⟨m,(d.solution.descendMap e.solution m).unique (fun P x => ?_) ?_⟩
    · exact glueMap_app (show d ⟶ e from m) P x
    · exact fun P x => d.solution.square e.solution l P x
  · intro X
    let d := Canonical.datum X D
    obtain ⟨l,_⟩ := d.solution.unique (Canonical.solution X D)
    exact ⟨d,⟨l⟩⟩

end Datum

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
