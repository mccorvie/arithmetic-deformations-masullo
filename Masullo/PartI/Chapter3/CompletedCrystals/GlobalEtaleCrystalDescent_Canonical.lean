module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Glued

/-! # The descent datum of a global cartesian system -/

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


namespace Canonical
variable (X : Cart A)

private def extend (P : Stage D i) : ModuleCat.{0} P.S :=
  (extendScalars P.p.hom).obj (X.obj.obj i)

private def put (P : Stage D i) (x : X.obj.obj i) : extend X P := gen P.p.hom x

private theorem scalar (P : Stage D i) : Base P.p.hom (put X P) := ⟨Iso.refl _,fun _ => rfl⟩

private theorem finite (P : Stage D i) : Step.FP (extend X P) :=
  Step.FP.ext P.p.hom (X.property.2 _)

private theorem fixed (P : Stage D i) :
    ∃ c : Coaction P.p.hom (extend X P), Function.Injective (put X P) ∧
      ∀ x, (∃ y, put X P y = x) ↔ c.Fixed x :=
  canonical P.flat (finite X P) (scalar X P)

private theorem transition (a : Arrow P Q g) :
    ∃ t : extend X P → extend X Q, Base a.u.hom t ∧
      ∀ x, t (put X P x) = put X Q (X.obj.map g x) := by
  have h : Base a.u.hom (gen a.u.hom (M := extend X P)) := ⟨Iso.refl _,fun _ => rfl⟩
  obtain ⟨e,he⟩ := ((scalar X P).comp h (congrArg CommRingCat.Hom.hom a.square)).compare
    (((base_iff _ _).mpr (X.property.1 g)).comp (scalar X Q) rfl)
  exact ⟨fun y => e.hom (gen a.u.hom y),⟨e,fun _ => rfl⟩,he⟩

private def push (a : Arrow P Q g) := (transition X a).choose

private theorem base (a : Arrow P Q g) : Base a.u.hom (push X a) :=
  (transition X a).choose_spec.1

private theorem push_put (a : Arrow P Q g) (x) :
    push X a (put X P x) = put X Q (X.obj.map g x) := (transition X a).choose_spec.2 x

private theorem push_id (P : Stage D i) (x) : push X (Arrow.refl P) x = x := by
  refine (scalar X P).unique (base X (Arrow.refl P)) (Datum.identity_base _) ?_ x
  intro y
  rw [push_put]
  simp only [PresheafOfModules.map_id]
  rfl

private theorem push_comp (a : Arrow P Q g) (b : Arrow Q T h) {v : i ⟶ k}
    (e : g ≫ h = v) (x) :
    push X b (push X a x) = push X (a.comp b e) x := by
  subst v
  refine (scalar X P).unique ((base X a).comp (base X b) rfl) (base X (a.comp b rfl)) ?_ x
  intro y
  erw [push_put,push_put,push_put]
  exact congrArg (put X T) (PresheafOfModules.map_comp_apply X.obj g h y).symm

/-- A global system supplies all the lifted modules, with canonical
coactions. Its transition maps agree on invariant sections. -/
def datum (D : Basis A) : Datum D where
  M := extend X
  fp := finite X
  overlap P := (fixed X P).choose
  send := push X
  base := base X
  unit := push_id X
  comp := push_comp X
  along := by
    intro i j P Q g a x hx
    obtain ⟨y,rfl⟩ := ((fixed X P).choose_spec.2 x).mpr hx
    exact ((fixed X Q).choose_spec.2 _).mp ⟨_,(push_put X a y).symm⟩
  agree := by
    intro i j P Q g a b x hx
    obtain ⟨y,rfl⟩ := ((fixed X P).choose_spec.2 x).mpr hx
    exact (push_put X a y).trans (push_put X b y).symm

def solution (D : Basis A) : (datum X D).Solution X where
  app := put X
  base := scalar X
  inj P := (fixed X P).choose_spec.1
  fixed P := (fixed X P).choose_spec.2
  nat := push_put X

end Canonical

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
