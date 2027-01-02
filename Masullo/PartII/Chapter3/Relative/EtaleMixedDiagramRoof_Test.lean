module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Fibres

/-!
# Testing a comparison on each fibre

Evaluate a bounded below resolution over the product category at each
chart. The resulting complex of injectives computes the derived limit
over the faces. The resulting criterion uses the given augmentation.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory Limits DerivedCategory PerfectTower
open Masullo.PartII.Chapter2 (limitRestriction)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K] {J : Type u} [SmallCategory J]

local notation "pr" => CategoryTheory.Prod.fst K J
local notation "cx(" H ")" => Functor.mapCochainComplexPlus H
local notation "slice(" x ")" => DiagramRoof.pre (CategoryTheory.Prod.sectR x J) R

section Strict

variable {X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
  {Y I : CochainComplex.Plus (K × J ⥤ ModuleCat.{u} R)}

/-- The map of complexes into the fibre limits. -/
@[expose] def liftPlus (a : cx(pre pr R).obj X ⟶ Y) :
    X ⟶ cx(fibres R K J).obj Y :=
  ObjectProperty.homMk
    { f := fun n ↦ lift (a.hom.f n)
      comm' := fun i j _ ↦ lift_square _ _ _ _ (a.hom.comm i j) }

/-- Assemble the fibre projections in each degree. -/
@[expose] def projectPlus (Y : CochainComplex.Plus (K × J ⥤ ModuleCat.{u} R)) :
    cx(pre pr R).obj (cx(fibres R K J).obj Y) ⟶ Y :=
  ObjectProperty.homMk
    { f := fun n ↦ project (Y.obj.X n)
      comm' := fun i j _ ↦ NatTrans.ext (funext fun x ↦
        (limMap_π (((Functor.curry.map (Y.obj.d i j)).app x.1)) x.2).symm) }

/-- Projection of the factorization recovers the original family. -/
theorem lift_project (a : cx(pre pr R).obj X ⟶ Y) :
    cx(pre pr R).map (liftPlus a) ≫ projectPlus Y = a :=
  ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n ↦
    NatTrans.ext (funext fun x ↦ limit.lift_π (cone (a.hom.f n) x.1) x.2))

/-- The factorization is natural in the target. -/
theorem lift_comp (a : cx(pre pr R).obj X ⟶ Y) (j : Y ⟶ I) :
    liftPlus (a ≫ j) = liftPlus a ≫ cx(fibres R K J).map j := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
  have h := lift_square (a.hom.f n) ((a ≫ j).hom.f n) (𝟙 _) (j.hom.f n)
    (by rw [(pre pr R).map_id, Category.id_comp]; rfl)
  exact ((Category.id_comp _).symm.trans h.symm)

end Strict

section Test

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} (K × J)]
  {X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
  {Y I : CochainComplex.Plus (K × J ⥤ ModuleCat.{u} R)}

/-- The actual restriction to the product is invertible if a resolution gives
a quasi-isomorphism into the diagram of ordinary fibre limits. -/
theorem pull_of_resolution (a : cx(pre pr R).obj X ⟶ Y)
    (j : Y ⟶ I) (hj : QuasiIso j.hom) (hI : ∀ n, Injective (I.obj.X n))
    (h : QuasiIso (liftPlus (a ≫ j)).hom) : IsIso (pull pr X ≫ induced a) := by
  have hi : (fibres R K J).PreservesInjectiveObjects := fibres_injective
  refine transfer_of_resolutions lim lim (pre pr R) (limitRestriction pr) a (projectPlus I)
    (liftPlus (a ≫ j)) j h hj
    (fun n ↦ (fibres R K J).injective_obj_of_injective (hI n)) hI (lift_project _).symm ?_
  let t := (limitRestriction (V := ModuleCat.{u} R) pr).mapCochainComplexPlus.app
    (cx(fibres R K J).obj I) ≫ cx(lim).map (projectPlus I)
  have : ∀ n, IsIso (t.hom.f n) := fun n ↦ project_isIso (I.obj.X n)
  have : IsIso t.hom := HomologicalComplex.Hom.isIso_of_components t.hom
  exact ⟨ObjectProperty.homMk (inv t.hom), ObjectProperty.hom_ext _ (IsIso.hom_inv_id t.hom),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id t.hom)⟩

/-- At a fixed first index a product injective remains injective. -/
theorem slice_injective (x : K) (I : K × J ⥤ ModuleCat.{u} R) [Injective I] :
    Injective ((slice(x)).obj I) := by
  have : (evaluationLeftAdjoint (J ⥤ ModuleCat.{u} R) x).PreservesMonomorphisms := by
    constructor
    intro M N f hf
    have (y : K) : Mono (((evaluationLeftAdjoint (J ⥤ ModuleCat.{u} R) x).map f).app y) := by
      let D := Discrete (x ⟶ y)
      have : Mono ((Functor.const D).map f) := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := J ⥤ ModuleCat.{u} R)).map
        ((Functor.const D).map f)))
    exact NatTrans.mono_of_mono_app _
  exact (evaluationAdjunctionRight _ x).map_injective _ (Functor.currying.symm.functor.injective_obj I)

/-- The restriction of a compatible family at one chart, followed by the
unit from ordinary limits to derived limits of the face diagram. -/
@[expose] def atChart (a : cx(pre pr R).obj X ⟶ Y) (x : K) :
    Plus.Q.obj (cx((evaluation K (ModuleCat.{u} R)).obj x).obj X) ⟶ sections (cx(slice(x)).obj Y) :=
  Plus.Q.map (cx((evaluation K (ModuleCat.{u} R)).obj x).map (liftPlus a)) ≫
    (lim : (J ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightDerivedFunctorPlusUnit.app
      (cx(slice(x)).obj Y)

end Test

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
