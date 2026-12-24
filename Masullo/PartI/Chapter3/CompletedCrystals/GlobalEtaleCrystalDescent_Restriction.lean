module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Glued

/-! # Reading the ordinary systems on the members of a family -/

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

variable {L : Type*} [Category.{0} L] (u : Lᵒᵖ ⥤ Kᵒᵖ)

@[expose] def trivialStage (h : ∀ i, D.accepts (u.obj i) (𝟙 _)) (i : Lᵒᵖ) : Stage D (u.obj i) :=
  ⟨_,𝟙 _,RingHom.FaithfullyFlat.of_bijective Function.bijective_id,h i⟩

@[expose] def trivialArrow (h : ∀ i, D.accepts (u.obj i) (𝟙 _)) {i j : Lᵒᵖ} (f : i ⟶ j) :
    Arrow (trivialStage u h i) (trivialStage u h j) (u.map f) :=
  ⟨A.map (u.map f),(Category.id_comp _).trans (Category.comp_id _).symm⟩

private theorem trivial_id (h : ∀ i, D.accepts (u.obj i) (𝟙 _)) (i : Lᵒᵖ) (x) :
    d.send (trivialArrow u h (𝟙 i)) x = x := by
  have aux {g : u.obj i ⟶ u.obj i} (a : Arrow (trivialStage u h i) (trivialStage u h i) g)
      (e : g = 𝟙 _) : d.send a x = x := by
    subst g
    have eq : a = Arrow.refl _ := by
      obtain ⟨t,ht⟩ := a
      change 𝟙 _ ≫ t = A.map (𝟙 _) ≫ 𝟙 _ at ht
      rw [A.map_id,Category.id_comp,Category.id_comp] at ht
      subst t
      rfl
    rw [eq,d.unit]
  exact aux _ (u.map_id i)

private theorem trivial_comp (h : ∀ i, D.accepts (u.obj i) (𝟙 _)) {i j k : Lᵒᵖ} (f : i ⟶ j) (g : j ⟶ k) (x) :
    d.send (trivialArrow u h (f ≫ g)) x =
      d.send (trivialArrow u h g) (d.send (trivialArrow u h f) x) := by
  rw [d.comp _ _ (u.map_comp f g).symm]
  have e : trivialArrow u h (f ≫ g) =
      (trivialArrow u h f).comp (trivialArrow u h g) (u.map_comp f g).symm := by
    have ext {a b : Arrow (trivialStage u h i) (trivialStage u h k) (u.map (f ≫ g))}
        (e : a.u = b.u) : a = b := by cases a; cases b; cases e; rfl
    exact ext ((congrArg A.map (u.map_comp f g)).trans (A.map_comp _ _))
  rw [e]

private def read (h : ∀ i, D.accepts (u.obj i) (𝟙 _)) : PresheafOfModulesOfCommRing.{0} (u ⋙ A) :=
  PresheafOfModulesOfCommRing.mk
    (fun i => d.M (trivialStage u h i))
    (fun f => (d.base (trivialArrow u h f)).hom.choose)
    (fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
      ((d.base (trivialArrow u h (𝟙 i))).hom.choose_spec x).trans (d.trivial_id u h i x)))
    (fun f g => ModuleCat.hom_ext (LinearMap.ext fun x =>
      ((d.base (trivialArrow u h (f ≫ g))).hom.choose_spec x).trans
        ((d.trivial_comp u h f g x).trans ((congrArg (d.send (trivialArrow u h g))
          ((d.base (trivialArrow u h f)).hom.choose_spec x).symm).trans
            ((d.base (trivialArrow u h g)).hom.choose_spec _).symm))))

/-- The modules of the datum on a subdiagram already factoring through
members of the family, read directly at identity covering rings. -/
def localSystem (h : ∀ i, D.accepts (u.obj i) (𝟙 _)) : Cart (u ⋙ A) :=
  ⟨d.read u h, fun _ _ f => (base_iff _ _).mp
    ((funext (d.base (trivialArrow u h f)).hom.choose_spec).symm ▸
      d.base (trivialArrow u h f)),fun i => d.fp (trivialStage u h i)⟩

variable {d}

/-- The descended object restricts to the originally supplied modules
with all their arrows. -/
theorem Solution.restrict {X : Cart A} (s : d.Solution X) (v : L ⥤ K)
    (hv : ∀ i, D.accepts (v.op.obj i) (𝟙 _)) :
    Nonempty ((TestPull.restrict v A).obj X ≅ d.localSystem v.op hv) := by
  choose e he using fun i =>
    (identity_base (X.obj.obj (v.op.obj i))).compare (s.base (trivialStage v.op hv i))
  refine ⟨(finiteCartesian _).isoMk (PresheafOfModules.isoMk e ?_)⟩
  intro i j g
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => (he j _).trans ?_
  let a := trivialArrow v.op hv g
  exact (s.nat a x).symm.trans ((congrArg (d.send a) (he i x).symm).trans
    ((d.base a).hom.choose_spec _).symm)

end Datum

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
