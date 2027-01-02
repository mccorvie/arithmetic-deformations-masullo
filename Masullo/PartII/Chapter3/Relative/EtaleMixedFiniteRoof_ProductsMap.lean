module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Product

/-!
# Additive changes of coefficients on the coinduced terms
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

variable [Finite J] (M : J → ModuleCat.{u} R) (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S)
  [F.Additive]

/-- Additive functors commute with these finite products. -/
@[expose] def vertexIso (i : J) :
    F.obj ((gather M).obj i) ≅ (gather (fun j ↦ F.obj (M j))).obj i :=
  PreservesProduct.iso F (fun j : Set.Ici i ↦ M j.val)

theorem vertex_proj (i j : J) (h : i ≤ j) :
    (vertexIso M F i).hom ≫ proj (fun j ↦ F.obj (M j)) i j h = F.map (proj M i j h) :=
  piComparison_comp_π F (fun k : Set.Ici i ↦ M k.val) ⟨j, h⟩

/-- Coinduction commutes with an additive change of coefficients. -/
@[expose] def gatherIso : gather M ⋙ F ≅ gather (fun j ↦ F.obj (M j)) :=
  NatIso.ofComponents (vertexIso M F) (by
    intro i j t
    refine gather_ext _ fun k h ↦ ?_
    erw [Category.assoc, vertex_proj, Category.assoc, map_proj, vertex_proj]
    exact (F.map_comp _ _).symm.trans (congrArg F.map (map_proj M t k h)))

theorem gather_map_acyclic :
    (lim : (J ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S).rightAcyclic (gather M ⋙ F) :=
  (lim : (J ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S).rightAcyclic.prop_of_iso
    (gatherIso M F).symm (gather_acyclic _)

/-- The comparison on limits is the ordinary comparison on the product
of the diagonal factors. -/
theorem preserves_gather : PreservesLimit (gather M) F := by
  apply preservesLimit_of_preserves_limit_cone (productLimit M)
  apply (IsLimit.postcomposeHomEquiv (gatherIso M F) _).toFun
  refine IsLimit.ofIsoLimit (productLimit (fun j ↦ F.obj (M j)))
    (Cone.ext (PreservesProduct.iso F M).symm ?_)
  intro i
  refine gather_ext _ fun j h ↦ ?_
  symm
  change ((PreservesProduct.iso F M).inv ≫ F.map ((productCone M).π.app i) ≫
      (vertexIso M F i).hom) ≫ proj _ i j h = (productCone _).π.app i ≫ proj _ i j h
  rw [Category.assoc, Category.assoc, vertex_proj M F]
  have e : F.map ((productCone M).π.app i) ≫ F.map (proj M i j h) = F.map (Pi.π M j) :=
    (F.map_comp _ _).symm.trans (congrArg F.map (cone_proj M i j h))
  refine (congrArg ((PreservesProduct.iso F M).inv ≫ ·) e).trans ?_
  rw [cone_proj, Iso.inv_comp_eq]
  exact (piComparison_comp_π F M j).symm

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
