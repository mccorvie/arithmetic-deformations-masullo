module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Maps
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Edges
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialRoof_Diagrams
public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalTotal_Chart

/-!
# Compatibility of the alternating map with restriction of crystalline thickenings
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

open PolynomialChange JointForms PolynomialRoof HorizontalTotal
open scoped Simplicial

attribute [local instance] ModuleCat.hasLimitsOfShape

local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ

section

variable {K L : Idx ⥤ ModuleCat.{u} A}

private theorem lift_natural (t : K ⟶ L) :
    ((ModuleCat.uliftFunctor.{u+1} A).mapHomologicalComplex upN).map ((cechAlexander _).map t) ≫
      (liftCechIso L).hom =
      (liftCechIso K).hom ≫ (cechAlexander _).map
        (Functor.whiskerRight t (ModuleCat.uliftFunctor.{u+1} A)) := by
  let F := ModuleCat.uliftFunctor.{u+1,u} A
  have : PreservesLimitsOfSize.{0,0} F := preservesSmallestLimits_of_preservesLimits F
  apply HomologicalComplex.hom_ext
  intro n
  exact (preservesLimitNatIso F).hom.naturality ((Functor.curry.map t).app ⦋n⦌)

private theorem cech_linear {σ : A →+* A} (h : σ = RingHom.id A)
    (p : K ⟶ L ⋙ ModuleCat.restrictScalars σ) (t : K ⟶ L)
    (ht : ∀ i x, p.app i x = t.app i x) :
    Action.linearize h (TotalChange.cechMap (ModuleCat.restrictScalars.{u} σ) p) =
      (cechAlexander _).map t := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ Concrete.limit_ext ((Functor.curry.obj L).obj ⦋n⦌) _ _ fun k ↦ ?_
  exact (ConcreteCategory.congr_hom (TotalChange.cechMap_apply (X := K) (Y := L)
    (ModuleCat.restrictScalars.{u} σ) p n k) x).trans
    ((ht _ _).trans (ConcreteCategory.congr_hom
      (limit.map_π ((Functor.curry.map t).app ⦋n⦌) k) x).symm)

end

variable {W V : Window g U} [Algebra.FiniteType A W.base.R] [Algebra.FiniteType A V.base.R]
  {c : BaseMap W.base V.base} {P : CrystalPresentation W.base} {Q : CrystalPresentation V.base}
  (p : Change c P Q)

/-- The chart substitution induces precisely the arrow on lifted complexes
given by evaluating the structure module on the site morphism. -/
theorem lift_square (h : c.σ = RingHom.id A)
    (hj : Spec.map (CommRingCat.ofHom c.closed) ≫ W.j = V.j) :
    ((ModuleCat.uliftFunctor.{u+1} A).mapHomologicalComplex upN).map
      (Action.linearize h (alternatingMap p)) ≫
        (liftCechIso (thickenings Q ⋙ VerticalForms.rings V.base)).hom =
    (liftCechIso (thickenings P ⋙ VerticalForms.rings W.base)).hom ≫
      (functions g U).map (onBasisMap p h hj) := by
  let t : thickenings P ⋙ VerticalForms.rings W.base ⟶
      thickenings Q ⋙ VerticalForms.rings V.base :=
    siteRings p ≫ Functor.whiskerLeft (thickenings Q ⋙ VerticalForms.rings V.base)
      (ModuleCat.restrictScalarsId' c.σ h).hom ≫ (thickenings Q ⋙ VerticalForms.rings V.base).rightUnitor.hom
  unfold alternatingMap
  erw [cech_linear h (siteRings p) t (fun _ _ ↦ rfl)]
  exact lift_natural t

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
