module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Invariant

/-! # Independence of the chosen affine lifts on invariant sections -/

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

theorem act_injective {B : Stage D i} (a : Arrow P B (𝟙 i)) :
    Function.Injective (d.act a) := by
  obtain ⟨e,he⟩ := d.act_iso a
  exact (funext he : (fun x => e.hom x) = d.act a) ▸
    (show Function.Injective (fun x => e.hom x) from e.toLinearEquiv.injective)

private theorem inverse_base {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (e : M ≅ N) :
    Base (RingHom.id R) (fun x => e.inv x : N → M) :=
  ⟨(extendScalarsId R).app N ≪≫ e.symm,
    fun x => congrArg e.inv (extendScalarsId_hom_app_one_tmul N x)⟩

private theorem compare_pair {B C : Stage D j} (a : Arrow P B g) (b : Arrow Q B (𝟙 j))
    (a' : Arrow P C g) (b' : Arrow Q C (𝟙 j)) (x y) (w : d.act b y = d.act a x) :
    d.act b' y = d.act a' x := by
  obtain ⟨V,⟨s⟩,⟨t⟩⟩ := Arrow.joint B C (𝟙 _)
  apply d.act_injective t
  exact (d.act_comp b' t (Category.id_comp _) y).trans
    ((d.act_eq _ (b.comp s (Category.id_comp _)) y).trans
      ((d.act_comp b s (Category.id_comp _) y).symm.trans ((congrArg (d.act s) w).trans
        ((d.act_comp a s (Category.comp_id _) x).trans
          ((d.act_eq _ (a'.comp t (Category.comp_id _)) x).trans
            (d.act_comp a' t (Category.comp_id _) x).symm)))))

theorem change_exists (P : Stage D i) (Q : Stage D j) (g : i ⟶ j) :
    ∃ u : (d.fiber P).X → (d.fiber Q).X, Base (A.map g).hom u ∧
      ∀ {B : Stage D j} (a : Arrow P B g) (b : Arrow Q B (𝟙 j)) x,
        d.act b (u x) = d.act a x := by
  obtain ⟨B,⟨a⟩,⟨b⟩⟩ := Arrow.joint P Q g
  obtain ⟨e,he⟩ := d.act_iso b
  refine ⟨_,(d.act_base a).comp (inverse_base e) rfl,?_⟩
  intro C a' b' x
  exact d.compare_pair a b a' b' x _
    ((he _).symm.trans (CategoryTheory.congr_fun e.inv_hom_id _))

def change (P : Stage D i) (Q : Stage D j) (g : i ⟶ j) := (d.change_exists P Q g).choose

theorem change_base (P : Stage D i) (Q : Stage D j) (g : i ⟶ j) :
    Base (A.map g).hom (d.change P Q g) := (d.change_exists P Q g).choose_spec.1

theorem change_app {B : Stage D j} (a : Arrow P B g) (b : Arrow Q B (𝟙 j)) (x) :
    d.act b (d.change P Q g x) = d.act a x :=
  (d.change_exists P Q g).choose_spec.2 a b x

theorem change_act (a : Arrow P Q g) (x) : d.change P Q g x = d.act a x :=
  (d.act_id Q _).symm.trans (d.change_app a (Arrow.refl Q) x)

theorem change_id (P : Stage D i) (x) : d.change P P (𝟙 i) x = x :=
  (d.change_act (Arrow.refl P) x).trans (d.act_id P x)

theorem change_comp (P : Stage D i) (Q : Stage D j) (T : Stage D k)
    (g : i ⟶ j) (h : j ⟶ k) {v : i ⟶ k} (e : g ≫ h = v) (x) :
    d.change Q T h (d.change P Q g x) = d.change P T v x := by
  obtain ⟨B,⟨a⟩,⟨b⟩⟩ := Arrow.joint P Q g
  obtain ⟨C,⟨s⟩,⟨t⟩⟩ := Arrow.joint B T h
  apply d.act_injective t
  rw [d.change_app (b.comp s (Category.id_comp _)) t,d.change_app (a.comp s e) t,
    ← d.act_comp,← d.act_comp,d.change_app a b]

end Datum

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
