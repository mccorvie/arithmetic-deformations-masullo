module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Morphisms

/-! # Extending a map to lifted coefficient systems -/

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

theorem map_ext {m n : Map d e} (h : ∀ {i} (P : Stage D i), m.app P = n.app P) :
    m = n := by
  have w : @m.app = @n.app := funext fun i => funext fun P => h P
  cases m
  cases n
  cases w
  rfl

@[expose] def Map.comp {c : Datum D} (m : Map d e) (n : Map e c) : Map d c where
  app P := m.app P ≫ n.app P
  fixed P x hx := n.fixed P _ (m.fixed P x hx)
  nat a x := (congrArg (n.app _) (m.nat a x)).trans (n.nat a _)

instance instCategoryDatum : Category (Datum D) where
  Hom := Map
  id := identity
  comp := Map.comp
  id_comp m := map_ext fun P => Category.id_comp (m.app P)
  comp_id m := map_ext fun P => Category.comp_id (m.app P)
  assoc m n t := map_ext fun P => Category.assoc (m.app P) (n.app P) (t.app P)

namespace Solution
variable (s : d.Solution X) (t : e.Solution Z) (l : X ⟶ Z)

private def extendMap (P : Stage D i) : d.M P ⟶ e.M P :=
  (s.base P).choose.inv ≫ (extendScalars P.p.hom).map (l.hom.app i) ≫ (t.base P).choose.hom

private theorem extend_app (P : Stage D i) (x) :
    s.extendMap t l P (s.app P x) = t.app P (l.hom.app i x) := by
  have h : (s.base P).choose.inv (s.app P x) = gen P.p.hom x :=
    (congrArg (s.base P).choose.inv ((s.base P).choose_spec x).symm).trans
      (CategoryTheory.congr_fun (s.base P).choose.hom_inv_id _)
  unfold extendMap
  rw [ModuleCat.comp_apply,h,ModuleCat.comp_apply,Step.map_gen]
  exact (t.base P).choose_spec _

private theorem extend_nat (a : Arrow P Q g) (x) :
    s.extendMap t l Q (d.send a x) = e.send a (s.extendMap t l P x) := by
  obtain ⟨b,hb⟩ := (d.base a).hom
  obtain ⟨c,hc⟩ := (e.base a).hom
  have w (y) : s.extendMap t l Q (d.send a (s.app P y)) =
      e.send a (s.extendMap t l P (s.app P y)) := by
    erw [s.nat,extend_app,extend_app,t.nat]
    exact congrArg (t.app Q) (PresheafOfModules.naturality_apply l.hom g y)
  have h : b ≫ (restrictScalars a.u.hom).map (s.extendMap t l Q) =
      s.extendMap t l P ≫ c := by
    refine base_ext (s.base P) _ _ fun y => ?_
    exact (congrArg (s.extendMap t l Q) (hb _)).trans ((w y).trans (hc _).symm)
  exact (congrArg (s.extendMap t l Q) (hb x).symm).trans
    ((CategoryTheory.congr_fun h x).trans (hc _))

def extend : Map d e where
  app := s.extendMap t l
  nat := s.extend_nat t l
  fixed P x hx := by
    obtain ⟨y,rfl⟩ := (s.fixed P _).mpr hx
    exact (t.fixed P _).mp ⟨_,(s.extend_app t l P y).symm⟩

theorem square (P : Stage D i) (x) :
    t.app P (l.hom.app i x) = (s.extend t l).app P (s.app P x) :=
  (s.extend_app t l P x).symm

end Solution
end Datum

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
