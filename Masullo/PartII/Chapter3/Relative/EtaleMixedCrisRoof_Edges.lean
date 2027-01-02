module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Evaluate

/-!
# Simultaneous augmentation maps for diagrams of thickenings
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

local notation "Idx" => SimplexCategory × ℕᵒᵖ

variable (I : InjectiveResolution (structureSheaf g U))

/-- Restrict sheaves to a diagram of affine PD thickenings. -/
@[expose] def evalAt (T : Idx ⥤ (Object g U)ᵒᵖ) :
    Sheaf (topology g U) (ModuleCat.{u+1} A) ⥤ (Idx ⥤ (ModuleCat.{u+1} A)) :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj T

instance instEvalZero (T : Idx ⥤ (Object g U)ᵒᵖ) : (evalAt T).PreservesZeroMorphisms where
  map_zero _ _ := by
    apply NatTrans.ext
    exact funext fun _ ↦ rfl

/-- Restrict the injective resolution simultaneously on all the diagrams. -/
@[expose] def evaluated :
    (Idx ⥤ (Object g U)ᵒᵖ) ⥤ CochainComplex (Idx ⥤ (ModuleCat.{u+1} A)) ℕ where
  obj T := ((evalAt T).mapHomologicalComplex upN).obj I.cocomplex
  map t := {
    f := fun p ↦ Functor.whiskerRight t (I.cocomplex.X p).obj
    comm' := fun p q _ ↦ NatTrans.ext (funext fun i ↦ (I.cocomplex.d p q).hom.naturality (t.app i)) }
  map_id T := by
    apply HomologicalComplex.hom_ext
    exact fun p ↦ NatTrans.ext (funext fun i ↦ (I.cocomplex.X p).obj.map_id _)
  map_comp f t := by
    apply HomologicalComplex.hom_ext
    exact fun p ↦ NatTrans.ext (funext fun i ↦ (I.cocomplex.X p).obj.map_comp _ _)

/-- The Čech–Alexander complex of the crystalline structure sheaf. -/
@[expose] def functions (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) :
    (Idx ⥤ (Object g U)ᵒᵖ) ⥤ CochainComplex (ModuleCat.{u+1} A) ℕ :=
  (Functor.whiskeringRight _ _ _).obj (regular g U) ⋙ cechAlexander _

theorem coefficient_zero (T : Idx ⥤ (Object g U)ᵒᵖ) :
    (evalAt T).map (I.ι.f 0) ≫ ((evaluated I).obj T).d 0 1 = 0 :=
  ((evalAt T).map_comp _ _).symm.trans ((congrArg (evalAt T).map I.ι_f_zero_comp_complex_d).trans
    ((evalAt T).map_zero _ _))

/-- Natural inclusion into the resolution totalization. -/
@[expose] def coefficient : functions g U ⟶ evaluated I ⋙ totalAlexander (ModuleCat.{u+1} A) where
  app T := coefficientEdge _ _ ((evalAt T).map (I.ι.f 0)) (coefficient_zero I T)
  naturality {T V} t := by
    symm
    exact coefficientEdge_natural _ _ (coefficient_zero I T) (coefficient_zero I V)
      (Functor.whiskerRight t (regular g U)) ((evaluated I).map t)
      (NatTrans.ext (funext fun i ↦ ((I.ι.f 0).hom.naturality (t.app i)).symm))

namespace Atlas

variable (D : Atlas g U J) (j : J) (T : Idx ⥤ (Object g U)ᵒᵖ)

/-- Restriction of the sections of the resolution to each thickening. -/
@[expose] def restrictTo (h : ∀ i, j ≤ D.label.obj (T.obj i)) :
    ((Functor.const Idx).mapHomologicalComplex upN).obj ((D.chartComplex I).asFunctor.obj j) ⟶
      (evaluated I).obj T where
  f p := {
    app := fun i ↦ D.evaluateAt (I.cocomplex.X p) (homOfLE (h i))
    naturality := fun i k f ↦ by
      have e := D.evaluate_change (I.cocomplex.X p) (homOfLE (h i)) (homOfLE (h k)) (𝟙 j) (T.map f)
      rw [(D.charts.obj _).map_id, Category.id_comp] at e
      exact (Category.id_comp _).trans e.symm }
  comm' p q _ := NatTrans.ext (funext fun i ↦
    (D.evaluate_natural _ (I.cocomplex.d p q) (homOfLE (h i))).symm)

variable (N : J ⥤ Idx ⥤ (Object g U)ᵒᵖ)

/-- The other augmentation, from sections of the single global resolution. -/
@[expose] def sectionsEdge (h : ∀ k i, k ≤ D.label.obj ((N.obj k).obj i)) :
    (D.chartComplex I).asFunctor ⟶ N ⋙ evaluated I ⋙ totalAlexander (ModuleCat.{u+1} A) where
  app k := sectionEdge _ _ (D.restrictTo I k (N.obj k) (h k))
  naturality {l k} t := by
    symm
    exact sectionEdge_natural _ _ ((D.chartComplex I).asFunctor.map t)
      ((evaluated I).map (N.map t)) (HomologicalComplex.hom_ext _ _ fun p ↦
        NatTrans.ext (funext fun i ↦ D.evaluate_change _ (homOfLE (h l i)) (homOfLE (h k i))
          t ((N.map t).app i)))

end Atlas

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
