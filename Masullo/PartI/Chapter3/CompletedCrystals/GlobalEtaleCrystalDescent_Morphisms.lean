module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Glued

/-! # Gluing homomorphisms over arbitrary covering refinements -/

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
variable {d e : Datum D} {X Z : Cart A}

/-- A compatible family of maps on the lifted affine refinements. -/
structure Map (d e : Datum D) where
  app {i : Kᵒᵖ} (P : Stage D i) : d.M P ⟶ e.M P
  fixed {i : Kᵒᵖ} (P : Stage D i) (x) :
    (d.overlap P).Fixed x → (e.overlap P).Fixed (app P x)
  nat {i j : Kᵒᵖ} {P : Stage D i} {Q : Stage D j} {g : i ⟶ j} (a : Arrow P Q g) (x) :
    app Q (d.send a x) = e.send a (app P x)

@[expose] def identity (d : Datum D) : Map d d :=
  ⟨fun _ => 𝟙 _,fun _ _ h => h,fun _ _ => rfl⟩

namespace Solution
variable (s : d.Solution X) (t : e.Solution Z) (m : Map d e)

private theorem lift_component (P : Stage D i) :
    ∃ u : X.obj.obj i ⟶ Z.obj.obj i, ∀ x, t.app P (u x) = m.app P (s.app P x) := by
  choose f hf using fun x => (t.fixed P _).mpr
    (m.fixed P _ ((s.fixed P _).mp ⟨x,rfl⟩))
  refine ⟨ModuleCat.ofHom (X := X.obj.obj i) (Y := Z.obj.obj i)
    { toFun := f, map_add' := ?_, map_smul' := ?_ },hf⟩
  · intro x y
    apply t.inj P
    rw [hf,Patch.add (s.base P),map_add,Patch.add (t.base P),hf,hf]
  · intro r x
    apply t.inj P
    rw [hf,Patch.smul (s.base P),map_smul,Patch.smul (t.base P),hf]
    rfl

private def component (P : Stage D i) := (s.lift_component t m P).choose

private theorem component_app (P : Stage D i) (x) :
    t.app P (s.component t m P x) = m.app P (s.app P x) := (s.lift_component t m P).choose_spec x

private theorem component_at (a : Arrow P Q g) (x) :
    t.app Q (Z.obj.map g (s.component t m P x)) = m.app Q (s.app Q (X.obj.map g x)) := by
  rw [← t.nat a,component_app,← m.nat,s.nat]

private theorem component_id {B : Stage D i} (a : Arrow P B (𝟙 i)) (x) :
    s.component t m P x = s.component t m B x := by
  apply t.inj B
  have e := s.component_at t m a x
  simp only [PresheafOfModules.map_id] at e
  exact e.trans (s.component_app t m B x).symm

private theorem component_eq (P B : Stage D i) (x) : s.component t m P x = s.component t m B x := by
  obtain ⟨C,⟨a⟩,⟨b⟩⟩ := Arrow.joint P B (𝟙 i)
  exact (s.component_id t m a x).trans (s.component_id t m b x).symm

private theorem component_nat (P : Stage D i) (Q : Stage D j) (g : i ⟶ j) (x) :
    s.component t m Q (X.obj.map g x) = Z.obj.map g (s.component t m P x) := by
  obtain ⟨C,⟨a⟩,_⟩ := Arrow.joint P Q g
  refine (s.component_eq t m Q C _).trans (t.inj C ?_)
  exact (s.component_app t m C _).trans (s.component_at t m a x).symm

theorem descendMap :
    ∃! l : X ⟶ Z, ∀ {i : Kᵒᵖ} (P : Stage D i) x,
      t.app P (l.hom.app i x) = m.app P (s.app P x) := by
  let l : X ⟶ Z := ObjectProperty.homMk {
    app i := s.component t m (D.pick i)
    naturality := fun g => ModuleCat.hom_ext
      (LinearMap.ext (s.component_nat t m (D.pick _) (D.pick _) g)) }
  refine ⟨l,fun {i} P x => (congrArg (t.app P) (s.component_eq t m (D.pick i) P x)).trans
    (s.component_app t m P x),?_⟩
  intro u hu
  exact ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i => ModuleCat.hom_ext
    (LinearMap.ext fun x => t.inj (D.pick i)
      ((hu (D.pick i) x).trans (s.component_app t m (D.pick i) x).symm)))

theorem unique {Z : Cart A} (r : d.Solution Z) :
    ∃ l : X ≅ Z, ∀ {i : Kᵒᵖ} (P : Stage D i) x, r.app P (l.hom.hom.app i x) = s.app P x := by
  obtain ⟨u,hu,_⟩ := s.descendMap r (identity d)
  obtain ⟨v,hv,_⟩ := r.descendMap s (identity d)
  refine ⟨⟨u,v,?_,?_⟩,hu⟩
  · exact ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i => ModuleCat.hom_ext
      (LinearMap.ext fun x => s.inj (D.pick i) ((hv _ (u.hom.app i x)).trans (hu _ x))))
  · exact ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext fun i => ModuleCat.hom_ext
      (LinearMap.ext fun x => r.inj (D.pick i) ((hu _ (v.hom.app i x)).trans (hv _ x))))

end Solution
end Datum

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
