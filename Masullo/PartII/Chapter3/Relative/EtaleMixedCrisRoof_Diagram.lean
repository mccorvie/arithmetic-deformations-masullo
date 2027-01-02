module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Windows
public import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The crystalline sections diagram and its evaluation
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}
variable {J : Type u} [PartialOrder J]

attribute [local instance] ModuleCat.hasLimitsOfShape
local notation "upN" => ComplexShape.up ℕ

namespace Atlas

variable (D : Atlas g U J)

/-- Direct image to the poset of intersections. -/
@[expose] def charts : Sheaf (topology g U) (ModuleCat.{u+1} A) ⥤ (J ⥤ (ModuleCat.{u+1} A)) :=
  sheafToPresheaf _ _ ⋙ D.label.ran

instance instChartsAdditive : D.charts.Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ (by unfold charts; infer_instance)

instance instChartsInjectives : D.charts.PreservesInjectiveObjects := by
  have : (sheafToPresheaf (topology g U) (ModuleCat.{u+1} A)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (sheafificationAdjunction (topology g U) _)
  have : (D.label.ran (H := (ModuleCat.{u+1} A))).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (D.label.ranAdjunction (ModuleCat.{u+1} A))
  unfold charts
  infer_instance

/-- Taking the limit over the intersections gives sections on the whole basis. -/
@[expose] def sectionsIso : D.charts ⋙ lim ≅ sheafToPresheaf (topology g U) (ModuleCat.{u+1} A) ⋙ lim :=
  Functor.isoWhiskerLeft _ (Functor.ranCompLimIso D.label)

variable (P : Sheaf (topology g U) (ModuleCat.{u+1} A)) {j k : J}

/-- Evaluation of sections at a particular PD thickening. -/
@[expose] def evaluateAt {T : (Object g U)ᵒᵖ} (h : j ⟶ D.label.obj T) :
    (D.charts.obj P).obj j ⟶ P.obj.obj T :=
  (D.label.ran.obj P.obj).map h ≫ (D.label.ranCounit.app P.obj).app T

theorem evaluate_change {T V : (Object g U)ᵒᵖ} (h : j ⟶ D.label.obj T)
    (l : k ⟶ D.label.obj V) (a : j ⟶ k) (f : T ⟶ V) :
    D.evaluateAt P h ≫ P.obj.map f = (D.charts.obj P).map a ≫ D.evaluateAt P l := by
  let K := D.label.ran.obj P.obj
  let c := D.label.ranCounit.app P.obj
  have hc : K.map (D.label.map f) ≫ c.app V = c.app T ≫ P.obj.map f := c.naturality f
  change (K.map h ≫ c.app T) ≫ P.obj.map f = K.map a ≫ K.map l ≫ c.app V
  rw [Category.assoc, ← hc, ← Category.assoc, ← Category.assoc (K.map a),
    ← K.map_comp, ← K.map_comp, Subsingleton.elim (h ≫ _) (a ≫ l)]

theorem evaluate_natural {Q : Sheaf (topology g U) (ModuleCat.{u+1} A)} (a : P ⟶ Q)
    {T : (Object g U)ᵒᵖ} (h : j ⟶ D.label.obj T) :
    (D.charts.map a).app j ≫ D.evaluateAt Q h = D.evaluateAt P h ≫ a.hom.app T := by
  let c := D.label.ranCounit (H := (ModuleCat.{u+1} A))
  have e : (D.label.ran.map a.hom).app (D.label.obj T) ≫ (c.app Q.obj).app T =
      (c.app P.obj).app T ≫ a.hom.app T := congr_app (c.naturality a.hom) T
  change (D.label.ran.map a.hom).app j ≫ _ = _
  unfold evaluateAt
  erw [← Category.assoc, ← NatTrans.naturality, Category.assoc, e, Category.assoc]
  rfl

variable (j)

/-- Pointwise, the right Kan extension takes sections over this affine site. -/
@[expose] def atIso : (D.charts.obj P).obj j ≅ limit ((D.atOpen j).embed.op ⋙ P.obj) :=
  D.label.ranObjObjIsoLimit P.obj j ≪≫
    (Functor.Initial.limitIso (D.fibre j) (StructuredArrow.proj j D.label ⋙ P.obj)).symm

theorem atIso_π (T : (AffineCris (D.atOpen j).base)ᵒᵖ) :
    (D.atIso P j).hom ≫ limit.π _ T = D.evaluateAt P ((D.fibre j).obj T).hom := by
  let L := StructuredArrow.proj j D.label ⋙ P.obj
  exact (Category.assoc _ _ _).trans ((congrArg ((D.label.ranObjObjIsoLimit P.obj j).hom ≫ ·)
    (limit.pre_π L (D.fibre j) T)).trans (D.label.ranObjObjIsoLimit_hom_π P.obj j _))

end Atlas

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
