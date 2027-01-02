module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Cofree

/-!
# Limits of product diagrams over posets

On a coinduced diagram a compatible family is uniquely determined by
the diagonal coordinates, one at each vertex.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

variable (M : J → ModuleCat.{u} R)

/-- The product of the modules cones over the coinduced diagram. -/
@[expose] def productCone : Cone (gather M) where
  pt := ∏ᶜ M
  π :=
    { app i := assemble M i fun j _ ↦ Pi.π M j
      naturality := by
        intro i j t
        refine (Category.id_comp _).trans (gather_ext _ fun k h ↦ ?_)
        rw [Category.assoc, map_proj, assemble_proj, assemble_proj] }

theorem cone_proj (i j : J) (h : i ≤ j) :
    (productCone M).π.app i ≫ proj M i j h = Pi.π M j :=
  assemble_proj M i (fun j _ ↦ Pi.π M j) j h

/-- This cone is limiting. -/
@[expose] def productLimit : IsLimit (productCone M) where
  lift s := Pi.lift fun j ↦ s.π.app j ≫ proj M j j le_rfl
  fac s i := by
    refine gather_ext M fun j h ↦ ?_
    erw [Category.assoc, cone_proj, Pi.lift_comp_π]
    exact ((congrArg (· ≫ proj M j j le_rfl) (s.w (homOfLE h))).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (s.π.app i ≫ ·) (map_proj M _ j le_rfl))))
  uniq s a h := by
    apply Pi.hom_ext
    intro j
    rw [Pi.lift_comp_π, ← h j, Category.assoc, cone_proj]
    rfl

/-- Every compatible family over the strict successors extends, with
the diagonal entry of the new vertex free. -/
theorem gather_flasque : ChartCech.Flasque (gather M) := by
  intro i x hx
  let p (j : J) (_ : i ≤ j) := proj M j j le_rfl (x j)
  let a := assemble M i (P := ModuleCat.of R R)
    (fun j h ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R (M j) (p j h)))
  refine ⟨a 1, fun j hj ↦ ?_⟩
  let b := ModuleCat.ofHom (LinearMap.toSpanSingleton R ((gather M).obj j) (x j))
  suffices a ≫ (gather M).map (homOfLE hj.le) = b by
    exact (ConcreteCategory.congr_hom this 1).trans (one_smul R (x j))
  refine gather_ext M fun k hk ↦ ?_
  rw [Category.assoc, map_proj, assemble_proj]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change r • proj M k k le_rfl (x k) = (proj M j k hk).hom (r • x j)
  rw [map_smul, ← hx j hj k (homOfLE hk)]
  exact congrArg (r • ·) (ConcreteCategory.congr_hom (map_proj M (homOfLE hk) k le_rfl) (x j))

theorem gather_acyclic [Finite J] :
    (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic (gather M) :=
  ChartCech.flasque_acyclic _ (gather_flasque M)

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
