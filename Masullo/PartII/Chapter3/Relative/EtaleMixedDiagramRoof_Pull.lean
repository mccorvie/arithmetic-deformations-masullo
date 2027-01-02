module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Compare

/-!
# Changing index categories of different sizes

The face category of a finite cover can be small even when the chart
category is only essentially small. These formulas for restriction of
derived limits allow the two object universes to differ.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof

open CategoryTheory Limits DerivedCategory
open Masullo.PartII.Chapter2 (limitRestriction)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite PerfectTower

universe u v w z
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

variable {K : Type v} [Category.{u} K] {J : Type w} [Category.{u} J] {I : Type z} [Category.{u} I]
  {R : Type u} [CommRing R]

/-- Precomposition of module diagrams. -/
@[expose] def pre (w : J ⥤ K) (R : Type u) [CommRing R] :
    (K ⥤ ModuleCat.{u} R) ⥤ (J ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).obj w

instance instPreAdditive (w : J ⥤ K) : (pre w R).Additive where
  map_add := by intros; rfl

instance instPreLimits (w : J ⥤ K) : PreservesFiniteLimits (pre w R) := by
  unfold pre
  infer_instance

instance instPreColimits (w : J ⥤ K) : PreservesFiniteColimits (pre w R) := by
  unfold pre
  infer_instance

variable {w v : J ⥤ K}

/-- The map of complexes along a natural transformation of indices. -/
@[expose] def along (α : w ⟶ v) (X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    (pre w R).mapCochainComplexPlus.obj X ⟶ (pre v R).mapCochainComplexPlus.obj X :=
  ((Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).map α).mapCochainComplexPlus.app X

/-- Evaluate the map at a degree and a vertex. -/
theorem along_apply (α : w ⟶ v) (X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) (n : ℤ) (j : J) :
    ((along α X).hom.f n).app j = (X.obj.X n).map (α.app j) := rfl

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} J] [EssentiallySmall.{u} I]

/-- The action of derived sections on a chain map. -/
@[expose] def induced {X Y : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)} (i : X ⟶ Y) :
    sections X ⟶ sections Y :=
  (derivedLimit R K).map (Plus.Q.map i)

/-- Restriction of the derived limit. -/
@[expose] def pull (w : J ⥤ K) (X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    sections X ⟶ sections ((pre w R).mapCochainComplexPlus.obj X) :=
  (transfer lim lim (pre w R) (limitRestriction w)).app X

/-- Restriction is natural in the complex. -/
theorem pull_natural (w : J ⥤ K) {X Y : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
    (i : X ⟶ Y) :
    induced i ≫ pull w Y = pull w X ≫ induced ((pre w R).mapCochainComplexPlus.map i) :=
  (transfer lim lim (pre w R) (limitRestriction w)).naturality i

/-- The identity restriction is the identity on derived sections. -/
theorem pull_id (X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) : pull (𝟭 K) X = 𝟙 (sections X) := by
  have e : limitRestriction (V := ModuleCat.{u} R) (𝟭 K) =
      𝟙 (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) := by
    refine NatTrans.ext (funext fun F ↦ limit.hom_ext fun k ↦ ?_)
    exact (limit.pre_π F (𝟭 K) k).trans (Category.id_comp _).symm
  exact (congrArg (fun t ↦ (transfer lim lim (𝟭 _) t).app X) e).trans (transfer_refl lim X)

/-- Compose two restrictions before deriving. -/
theorem pull_comp (w : J ⥤ K) (v : I ⥤ J) (X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    pull w X ≫ pull v ((pre w R).mapCochainComplexPlus.obj X) = pull (v ⋙ w) X := by
  refine (transfer_trans lim lim lim (pre w R) (pre v R) (limitRestriction w)
    (limitRestriction v) X).trans ?_
  refine congrArg (fun t ↦ (transfer lim lim (pre (v ⋙ w) R) t).app X) ?_
  refine NatTrans.ext (funext fun F ↦ limit.hom_ext fun i ↦ ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (limit.pre F w ≫ ·)
    (limit.pre_π (w ⋙ F) v i)).trans ((limit.pre_π F w (v.obj i)).trans
      (limit.pre_π F (v ⋙ w) i).symm))

/-- Restriction is compatible with a natural transformation of index functors. -/
theorem pull_along (α : w ⟶ v) (X : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    pull w X ≫ induced (along α X) = pull v X := by
  refine (transfer_whisker lim lim (pre w R) (pre v R) (limitRestriction w)
    ((Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).map α) X).trans ?_
  refine congrArg (fun t ↦ (transfer lim lim (pre v R) t).app X) ?_
  refine NatTrans.ext (funext fun F ↦ limit.hom_ext fun j ↦ ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (limit.pre F w ≫ ·)
    (limMap_π (Functor.whiskerRight α F) j)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map (α.app j))
    (limit.pre_π F w j)).trans ((limit.w F (α.app j)).trans (limit.pre_π F v j).symm))

end Masullo.PartII.Chapter3.EtaleMixed.DiagramRoof
