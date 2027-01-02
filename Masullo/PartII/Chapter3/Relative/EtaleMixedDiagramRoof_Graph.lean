module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Pull

/-!
# Restriction to the graph of a family of charts

For a diagram on a product category, a simultaneous enlargement can
contract the first factor to a vertex varying with the second factor.
The resulting map of derived limits is restriction to the graph.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v w
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule

section

private theorem retract {D : Type*} [Category* D] {A B C E : D}
    (x : A ⟶ B) (y : B ⟶ C) (z : C ⟶ E) (i : A ⟶ C) (j : B ⟶ E)
    [IsIso i] [IsIso j] (h : x ≫ y = i) (k : y ≫ z = j) (s : i ≫ z = x ≫ j) :
    IsIso x := by
  refine ⟨y ≫ inv i, ?_, ?_⟩
  · rw [← Category.assoc, h, IsIso.hom_inv_id]
  · apply (cancel_mono j).mp
    rw [Category.assoc, ← s, Category.assoc, IsIso.inv_hom_id_assoc, k, Category.id_comp]

end

variable {K : Type v} [Category.{u} K] {J : Type w} [Category.{u} J]
  {R : Type u} [CommRing R]

/-- Check an isomorphism of complexes of diagrams at every degree and object. -/
theorem iso_components {P Q : CochainComplex.Plus (J ⥤ ModuleCat.{u} R)} (f : P ⟶ Q)
    (h : ∀ n j, IsIso ((f.hom.f n).app j)) : IsIso f := by
  have : ∀ n, IsIso (f.hom.f n) := fun n ↦
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (h n)
  have : IsIso f.hom := HomologicalComplex.Hom.isIso_of_components f.hom
  exact ⟨ObjectProperty.homMk (inv f.hom), ObjectProperty.hom_ext _ (IsIso.hom_inv_id _),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id _)⟩

variable [EssentiallySmall.{u} J] [EssentiallySmall.{u} (K × J)] (Z : J ⥤ K)
  {B : K × J ⥤ K × J}

local notation "graph" => Z.prod' (𝟭 J)
local notation "idx" => CategoryTheory.Prod.snd K J
local notation "cx(" F ")" => Functor.mapCochainComplexPlus (pre F R)

/-- The augmentation along the graph is an isomorphism if both maps
to an enlargement agree there and enlargement acts invertibly. -/
theorem pull_graph (a : 𝟭 _ ⟶ B) (b : idx ⋙ graph ⟶ B)
    (e : ∀ j : J, a.app (Z.obj j, j) = b.app (Z.obj j, j))
    (X : CochainComplex.Plus (K × J ⥤ ModuleCat.{u} R))
    (h : IsIso (along a X)) : IsIso (pull graph X) := by
  let i : X ⟶ cx(B).obj X := along a X
  let k : cx(idx).obj (cx(graph).obj X) ⟶ cx(B).obj X := along b X
  have hi : IsIso i := h
  have hi₁ : IsIso (induced i) := (derivedLimit R _).map_isIso (Plus.Q.map i)
  have hi₂ : IsIso (induced (cx(graph).map i)) :=
    (derivedLimit R _).map_isIso (Plus.Q.map (cx(graph).map i))
  have he : cx(graph).map k = cx(graph).map i := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    exact NatTrans.ext (funext fun j ↦ congrArg (X.obj.X n).map (e j).symm)
  refine retract (pull graph X) (pull idx (cx(graph).obj X) ≫ induced k) (pull graph (cx(B).obj X))
    (induced i) (induced (cx(graph).map i)) ?_ ?_ (pull_natural graph i)
  · rw [← Category.assoc, pull_comp]
    exact (pull_along b X).trans (((pull_along a X).symm.trans
      (congrArg (· ≫ induced i) (pull_id X))).trans (Category.id_comp _))
  · rw [Category.assoc, pull_natural, ← Category.assoc, pull_comp, he]
    exact (congrArg (· ≫ induced (cx(graph).map i)) (pull_id (cx(graph).obj X))).trans
      (Category.id_comp _)

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
