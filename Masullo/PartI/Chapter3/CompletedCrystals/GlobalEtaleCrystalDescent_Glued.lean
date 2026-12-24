module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Change

/-! # Gluing over a system of lifted affine covers -/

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
variable (d : Datum D)

/-- A simultaneous solution with the prescribed transition maps and
overlap invariants, including all changes of the covering rings. -/
structure Solution (X : Cart A) where
  app {i : Kᵒᵖ} (P : Stage D i) : X.obj.obj i → d.M P
  base {i : Kᵒᵖ} (P : Stage D i) : Base P.p.hom (app P)
  inj {i : Kᵒᵖ} (P : Stage D i) : Function.Injective (app P)
  fixed {i : Kᵒᵖ} (P : Stage D i) (x) : (∃ z, app P z = x) ↔ (d.overlap P).Fixed x
  nat {i j : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {g : i ⟶ j} (a : Arrow P Q g) (x) :
    d.send a (app P x) = app Q (X.obj.map g x)

private theorem change_iso (P : Stage D i) (Q : Stage D i) :
    ∃ e : (d.fiber P).X ≅ (d.fiber Q).X, ∀ x, e.hom x = d.change P Q (𝟙 i) x := by
  have h := d.change_base P Q (𝟙 i)
  rw [A.map_id] at h
  exact (identity_base _).compare h

private def attach (P : Stage D i) : (d.fiber (D.pick i)).X → d.M P :=
  fun x => (d.fiber P).app (d.change (D.pick i) P (𝟙 i) x)

private theorem attach_base (P : Stage D i) : Base P.p.hom (d.attach P) := by
  have h := d.change_base (D.pick i) P (𝟙 i)
  rw [A.map_id] at h
  exact h.comp (d.fiber P).base rfl

private theorem attach_inj (P : Stage D i) : Function.Injective (d.attach P) := by
  obtain ⟨e,he⟩ := d.change_iso (D.pick i) P
  exact fun x y h => e.toLinearEquiv.injective
    ((he x).trans (((d.fiber P).inj h).trans (he y).symm))

private theorem attach_fixed (P : Stage D i) (x) :
    (∃ y, d.attach P y = x) ↔ (d.overlap P).Fixed x := by
  rw [← (d.fiber P).fixed]
  obtain ⟨e,he⟩ := d.change_iso (D.pick i) P
  refine ⟨fun ⟨y,h⟩ => ⟨_,h⟩,?_⟩
  rintro ⟨y,rfl⟩
  exact ⟨e.inv y,congrArg (d.fiber P).app
    ((he _).symm.trans (CategoryTheory.congr_fun e.inv_hom_id y))⟩

private theorem attach_nat (a : Arrow P Q g) (x) :
    d.send a (d.attach P x) = d.attach Q (d.change (D.pick i) (D.pick j) g x) := by
  unfold attach
  rw [← d.act_app,← d.change_act a,d.change_comp _ _ _ _ _ (Category.id_comp _),
    d.change_comp _ _ _ _ _ (Category.comp_id _)]

private def system : PresheafOfModulesOfCommRing.{0} A :=
  PresheafOfModulesOfCommRing.mk
    (fun i => (d.fiber (D.pick i)).X)
    (fun g => (d.change_base (D.pick _) (D.pick _) g).hom.choose)
    (fun i => by
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => ((d.change_base _ _ (𝟙 i)).hom.choose_spec x).trans
        (d.change_id _ x))
    (fun {i j k} g h => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x =>
        ((d.change_base (D.pick i) (D.pick k) (g ≫ h)).hom.choose_spec x).trans ?_
      exact (d.change_comp _ (D.pick j) _ g h rfl x).symm.trans
        ((congrArg (d.change (D.pick j) (D.pick k) h)
          ((d.change_base _ _ g).hom.choose_spec x).symm).trans
            ((d.change_base _ _ h).hom.choose_spec _).symm))

/-- Paper: Complete Theorem I.3.4.2.1, p. 93. Effective descent of the
compatible modules on lifted covers, including maps over different orders. -/
theorem effective : ∃ X : Cart A, Nonempty (d.Solution X) := by
  let X : Cart A := ⟨d.system,fun i j g => (base_iff _ _).mp
    ((funext (d.change_base (D.pick i) (D.pick j) g).hom.choose_spec).symm ▸
      d.change_base (D.pick i) (D.pick j) g), fun i => (d.fiber (D.pick i)).fp⟩
  refine ⟨X,⟨⟨d.attach,d.attach_base,d.attach_inj,d.attach_fixed,?_⟩⟩⟩
  intro i j P Q g a x
  exact (d.attach_nat a x).trans (congrArg (d.attach Q)
    ((d.change_base (D.pick i) (D.pick j) g).hom.choose_spec x).symm)

end Datum

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
