module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Pull
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Resolution
import Mathlib.CategoryTheory.Limits.Fubini

/-!
# Resolving a diagram on charts and faces

For a compatible family over the faces of a cover, the comparison with
the joint derived limit can be tested by taking the ordinary face limit
of an injective resolution at each chart.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory Limits DerivedCategory
open Masullo.PartII.Chapter2 (limitRestriction)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K] {J : Type u} [SmallCategory J]

local notation "pr" => CategoryTheory.Prod.fst K J
local notation "cx(" H ")" => Functor.mapCochainComplexPlus H

section Strict

variable (R K J) in
/-- Take the limit in the second index, retaining the diagram on the first. -/
@[expose] def fibres : (K × J ⥤ ModuleCat.{u} R) ⥤ (K ⥤ ModuleCat.{u} R) :=
  Functor.curry ⋙ (Functor.whiskeringRight K _ _).obj lim

private def fibreAdjunction : pre pr R ⊣ fibres R K J := by
  let a := (constLimAdj (J := J) (C := ModuleCat.{u} R)).whiskerRight K
  let b : (Functor.uncurry : (K ⥤ J ⥤ ModuleCat.{u} R) ⥤ _) ⊣ Functor.curry :=
    Functor.currying.toAdjunction
  have adj : pre pr R ⊣ fibres R K J := by
    refine (a.comp b).ofNatIsoLeft (NatIso.ofComponents (fun M ↦
      NatIso.ofComponents (fun i ↦ Iso.refl (M.obj i.1)) ?_) ?_)
    · intro i j g
      exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · intro M N g
      exact NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  exact adj

instance instFibresAdditive : (fibres R K J).Additive := fibreAdjunction.right_adjoint_additive

/-- The ordinary limit over the second index preserves injective diagrams. -/
theorem fibres_injective : (fibres R K J).PreservesInjectiveObjects := by
  have : (pre pr R).PreservesMonomorphisms := by unfold pre; infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms fibreAdjunction

variable {M N : K ⥤ ModuleCat.{u} R} {E I : K × J ⥤ ModuleCat.{u} R}

/-- The component of a family at a fixed first index. -/
@[expose] def cone (a : (pre pr R).obj M ⟶ E) (x : K) :
    Cone ((Functor.curry.obj E).obj x) where
  pt := M.obj x
  π :=
    { app := fun j ↦ a.app (x, j)
      naturality := fun _ j t ↦ (congrArg (· ≫ a.app (x, j)) (M.map_id x)).symm.trans
        (a.naturality (Prod.mkHom (𝟙 x) t)) }

/-- Factor a family of arrows through the limit in the second variable. -/
@[expose] def lift (a : (pre pr R).obj M ⟶ E) : M ⟶ (fibres R K J).obj E where
  app x := limit.lift _ (cone a x)
  naturality x y t := by
    refine limit.hom_ext fun j ↦ ?_
    have e : ((fibres R K J).obj E).map t ≫ limit.π ((Functor.curry.obj E).obj y) j =
        limit.π ((Functor.curry.obj E).obj x) j ≫ E.map (Prod.mkHom t (𝟙 j)) := limMap_π _ _
    have l := (Category.assoc (M.map t) (limit.lift _ (cone a y)) (limit.π _ j)).trans
      (congrArg (M.map t ≫ ·) (limit.lift_π (cone a y) j))
    have r := (Category.assoc (limit.lift _ (cone a x)) _ (limit.π _ j)).trans
      (congrArg (limit.lift _ (cone a x) ≫ ·) e)
    have k := (Category.assoc (limit.lift _ (cone a x)) (limit.π _ j) _).symm.trans
      (congrArg (· ≫ E.map (Prod.mkHom t (𝟙 j))) (limit.lift_π (cone a x) j))
    exact l.trans ((a.naturality (Prod.mkHom t (𝟙 j))).trans (r.trans k).symm)

/-- Natural dependence of the factorization on both diagrams. -/
theorem lift_square (a : (pre pr R).obj M ⟶ E) (b : (pre pr R).obj N ⟶ I)
    (m : M ⟶ N) (i : E ⟶ I) (h : a ≫ i = (pre pr R).map m ≫ b) :
    lift a ≫ (fibres R K J).map i = m ≫ lift b := by
  refine NatTrans.ext (funext fun x ↦ limit.hom_ext fun j ↦ ?_)
  have e : ((fibres R K J).map i).app x ≫ limit.π ((Functor.curry.obj I).obj x) j =
      limit.π ((Functor.curry.obj E).obj x) j ≫ i.app (x, j) := limMap_π _ _
  have l := (Category.assoc (limit.lift _ (cone a x)) _ (limit.π _ j)).trans
    (congrArg (limit.lift _ (cone a x) ≫ ·) e)
  have k := (Category.assoc (limit.lift _ (cone a x)) (limit.π _ j) _).symm.trans
    (congrArg (· ≫ i.app (x, j)) (limit.lift_π (cone a x) j))
  have r := (Category.assoc (m.app x) (limit.lift _ (cone b x)) (limit.π _ j)).trans
    (congrArg (m.app x ≫ ·) (limit.lift_π (cone b x) j))
  exact (l.trans k).trans ((NatTrans.congr_app h (x, j)).trans r.symm)

/-- The counit on the product diagram, given pointwise by limit projections. -/
@[expose] def project (E : K × J ⥤ ModuleCat.{u} R) :
    (pre pr R).obj ((fibres R K J).obj E) ⟶ E where
  app x := limit.π ((Functor.curry.obj E).obj x.1) x.2
  naturality x y t := by
    let a : x ⟶ (x.1, y.2) := Prod.mkHom (𝟙 x.1) t.2
    let b : (x.1, y.2) ⟶ y := Prod.mkHom t.1 (𝟙 y.2)
    have e : a ≫ b = t := Prod.ext (Category.id_comp _) (Category.comp_id _)
    refine (limMap_π ((Functor.curry.obj E).map t.1) y.2).trans ?_
    refine (congrArg (· ≫ E.map b) (limit.w ((Functor.curry.obj E).obj x.1) t.2).symm).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (limit.π _ x.2 ≫ ·)
      ((E.map_comp a b).symm.trans (congrArg E.map e)))

/-- The map on ordinary limits is the inverse Fubini isomorphism. -/
theorem project_isIso [EssentiallySmall.{u} K] [EssentiallySmall.{u} (K × J)]
    (E : K × J ⥤ ModuleCat.{u} R) :
    IsIso (limit.pre ((fibres R K J).obj E) pr ≫ lim.map (project E)) := by
  suffices h : limit.pre ((fibres R K J).obj E) pr ≫ lim.map (project E) =
      (limitIsoLimitCurryCompLim E).inv by
    rw [h]
    exact inferInstanceAs (IsIso (limitIsoLimitCurryCompLim E).inv)
  refine limit.hom_ext fun x ↦ ?_
  refine (Category.assoc _ _ _).trans ((congrArg (limit.pre ((fibres R K J).obj E) pr ≫ ·)
    (limMap_π (project E) x)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (project E).app x) (limit.pre_π ((fibres R K J).obj E) pr x)).trans
      (limitIsoLimitCurryCompLim_inv_π E (j := x.1) (k := x.2)).symm)

end Strict

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
