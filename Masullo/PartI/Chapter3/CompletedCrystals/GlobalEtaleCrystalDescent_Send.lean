module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Cocycle
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Presented

/-! # Test arrows and their principal covers -/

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

namespace Rows
open scoped CategoryTheory.Prod
variable {Y : SmSch} {X Z : Cart (rings Y)} {U V W : Test Y}
local notation "HomAt" U:arg => (Functor.obj (row U) X ⟶ Functor.obj (row U) Z)

@[expose] def IsPrincipal (r : U.pres.ring.obj) (f : U ⟶ V) : Prop :=
  letI := f.val.base.hom.hom.toAlgebra
  IsLocalization.Away r V.pres.ring.obj

/-- A map on one test induces a map on every receiving test. -/
def send (f : U ⟶ V) (l : HomAt U) : HomAt V :=
  ((transition X f).push (transition Z f) l).choose

theorem sends (f : U ⟶ V) (l : HomAt U) :
    Move.Square (transition X f) (transition Z f) l (send f l) :=
  ((transition X f).push (transition Z f) l).choose_spec

theorem send_eq (f : U ⟶ V) (l : HomAt U) (k : HomAt V)
    (h : Move.Square (transition X f) (transition Z f) l k) :
    send f l = k :=
  (transition X f).ext _ _ (fun i x => (sends f l i x).trans (h i x).symm)

theorem transition_comp (X : Cart (rings Y)) (f : U ⟶ V) (g : V ⟶ W) (i x) :
    (transition X (f ≫ g)).app i x = (transition X g).app i ((transition X f).app i x) := by
  let t := i.unop.unop
  have he : (f ≫ g) ×ₘ 𝟙 t = (f ×ₘ 𝟙 t) ≫ (g ×ₘ 𝟙 t) :=
    CategoryTheory.Prod.hom_ext rfl (Category.id_comp _).symm
  refine Eq.trans ?_ (PresheafOfModules.map_comp_apply X.obj
    (f ×ₘ 𝟙 t).op.op (g ×ₘ 𝟙 t).op.op x)
  exact congrArg (fun p : (U,t) ⟶ (W,t) => (X.obj.map p.op.op x :
    X.obj.obj (op (op (W,t))))) he

theorem send_comp (f : U ⟶ V) (g : V ⟶ W) (l : HomAt U) :
    send (f ≫ g) l = send g (send f l) := by
  refine send_eq _ _ _ fun i x => ?_
  rw [transition_comp,transition_comp,sends g,sends f]

private theorem trans_id (X : Cart (rings Y)) (U : Test Y) (i x) :
    (transition X (𝟙 U)).app i x = x := by
  change X.obj.map (𝟙 (op (op (U,i.unop.unop)))) x = _
  simp only [PresheafOfModules.map_id]
  rfl

theorem send_id (l : HomAt U) : send (𝟙 U) l = l := by
  refine send_eq _ _ _ fun i x => ?_
  rw [trans_id,trans_id]

/-- Localization changes the scalar diagram by an effective arrow
after localization in the original list. -/
theorem factor {r : U.pres.ring.obj} {f : U ⟶ V} (hl : IsPrincipal r f) :
    ∃ g : (levelThickening U.pres.ring U.pres.list).openRings r ⟶ levelsAt V,
      (levelThickening U.pres.ring U.pres.list).localize r ≫ g = applyTest f ∧ Effective g := by
  have hu : IsUnit (f.val.base.hom r) := by
    let := f.val.base.hom.hom.toAlgebra
    have : IsLocalization.Away r V.pres.ring.obj := hl
    exact IsLocalization.Away.algebraMap_isUnit (S := V.pres.ring.obj) r
  exact revertIndex _ r (listRings_eq _ _) (applyTest f) (throughOpen f.val r hu)
    (throughOpen_eq f.val r hu) (throughOpen_effective f.val r hu hl)

theorem detect_send (l m : HomAt U) (s : Finset U.pres.ring.obj)
    (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (h : ∀ r ∈ s, ∃ (V : Test Y) (f : U ⟶ V), IsPrincipal r f ∧ send f l = send f m) :
    l = m := by
  let d := levelThickening U.pres.ring U.pres.list
  refine d.detect s hs _ _ fun r => ?_
  obtain ⟨V,f,hl,hV⟩ := h r r.property
  obtain ⟨g,hg,he⟩ := factor (f := f) (r := r.val) hl
  refine ⟨_,g,_,hg,he,_,_,transition X f,transition Z f,fun i x => ?_⟩
  exact (sends f l i x).symm.trans ((congrArg (fun k => k.hom.app i ((transition X f).app i x))
    hV).trans (sends f m i x))

@[expose] def present {r : U.pres.ring.obj} {f : U ⟶ V} (hl : IsPrincipal r f)
    (l : HomAt V) : (levelThickening U.pres.ring U.pres.list).LocalMap
      ((row U).obj X) ((row U).obj Z) r :=
  ⟨_,applyTest f,(factor hl).choose,(factor hl).choose_spec.1,(factor hl).choose_spec.2,
    _,_,transition X f,transition Z f,l⟩

theorem refine_map {r t : U.pres.ring.obj} {f : U ⟶ V} {k : U ⟶ W}
    (hr : IsPrincipal r f) (ht : IsPrincipal t k) (g : V ⟶ W) (w : f ≫ g = k)
    (l : HomAt V) (m : HomAt W) (h : send g l = m) :
    (present hr l).Refines (present ht m) := by
  subst k m
  refine ⟨applyTest g,(applyTest_comp f g).symm,transition Z g,
    fun i y => (transition_comp Z f g i y).symm,fun i x => ?_⟩
  exact (sends g l i _).symm.trans
    (congrArg ((send g l).hom.app i) (transition_comp X f g i x).symm)

end Rows
end Masullo.Complete.Crystals.EtaleDescent
