module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback_Lists
public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Linear

/-! # Restriction and base change for whole charts

A restriction identifies the actual ring diagrams by equality. The scalar
extension map is the adjoint of the transition in the original system.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.TestPull

open CategoryTheory Opposite ModuleCat Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (finiteCartesian)
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section
variable {C I J : Type*} [Category.{0} C] [Category.{0} I] [Category.{0} J]
  (R : Cᵒᵖ ⥤ CommRingCat.{0}) (u : I ⥤ C)
  {A : Iᵒᵖ ⥤ CommRingCat.{0}}

/-- Restrict and reidentify the diagram. -/
@[expose] def along (ha : u.op ⋙ R = A) : Cart R ⥤ Cart A :=
  Eq.ndrec (motive := fun B => Cart R ⥤ Cart B) (restrict u R) ha

instance alongBraided (ha : u.op ⋙ R = A) : (along R u ha).Braided := by
  subst A
  exact restrictBraided u R

/-- Evaluation of a system at an index. -/
@[expose] def ev (A : Iᵒᵖ ⥤ CommRingCat.{0}) (i : Iᵒᵖ) :
    Cart A ⥤ ModuleCat.{0} (A.obj i) :=
  (finiteCartesian A).ι ⋙ PresheafOfModules.evaluation (A ⋙ forget₂ _ RingCat) i

/-- Scalar map of an arrow joining the two families. -/
@[expose] def substAlong (ha : u.op ⋙ R = A)
    (v : J ⥤ C) {B : Jᵒᵖ ⥤ CommRingCat.{0}} (hb : v.op ⋙ R = B)
    {i : Iᵒᵖ} {j : Jᵒᵖ} (p : u.op.obj i ⟶ v.op.obj j) : A.obj i ⟶ B.obj j :=
  eqToHom (congrArg (fun D => D.obj i) ha.symm) ≫ R.map p ≫
    eqToHom (congrArg (fun D => D.obj j) hb)

private def adjointIso {S T : CommRingCat.{0}} (f : S ⟶ T)
    {M : ModuleCat.{0} S} {N : ModuleCat.{0} T} (a : M ⟶ (restrictScalars f.hom).obj N)
    (h : IsIso (((extendRestrictScalarsAdj f.hom).homEquiv M N).symm a)) :
    (extendScalars f.hom).obj M ≅ N :=
  asIso (((extendRestrictScalarsAdj f.hom).homEquiv M N).symm a)

private theorem adjointIso_gen {S T : CommRingCat.{0}} (f : S ⟶ T)
    {M : ModuleCat.{0} S} {N : ModuleCat.{0} T} (a : M ⟶ (restrictScalars f.hom).obj N)
    (h : IsIso (((extendRestrictScalarsAdj f.hom).homEquiv M N).symm a)) (x : M) :
    (adjointIso f a h).hom (gen f.hom x) = a x :=
  congrArg (fun g => g x) (((extendRestrictScalarsAdj f.hom).homEquiv M N).apply_symm_apply a)

/-- Natural scalar extension on any transition of a cartesian system. -/
def transition {s t : Cᵒᵖ} (g : s ⟶ t) :
    ev R s ⋙ extendScalars (R.map g).hom ≅ ev R t :=
  NatIso.ofComponents (fun M => adjointIso (R.map g) (M.obj.map g) (M.property.1 g)) (by
    intro M N f
    refine Step.gen_ext (R.map g).hom fun x => ?_
    exact ((congrArg (adjointIso (R.map g) (N.obj.map g) (N.property.1 g)).hom
      (Step.map_gen (R.map g).hom (f.hom.app s) x)).trans
        (adjointIso_gen (R.map g) (N.obj.map g) (N.property.1 g) _)).trans
      ((PresheafOfModules.naturality_apply f.hom g x).symm.trans
        (congrArg (f.hom.app t) (adjointIso_gen (R.map g) (M.obj.map g) (M.property.1 g) x)).symm))

theorem transition_gen {s t : Cᵒᵖ} (g : s ⟶ t) (M : Cart R) (x : M.obj.obj s) :
    (transition R g).hom.app M (gen (R.map g).hom x) = M.obj.map g x :=
  adjointIso_gen (R.map g) (M.obj.map g) (M.property.1 g) x

end

end Masullo.Complete.Crystals.TestPull
