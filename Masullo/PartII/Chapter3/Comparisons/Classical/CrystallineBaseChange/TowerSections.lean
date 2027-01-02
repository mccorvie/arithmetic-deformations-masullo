module

public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.CrystalDeRhamLinearDerived07MW
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.CechColumnQuasiIso
public import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Limits of sections along the levels of a simplicial tower, with arbitrary coefficients. -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
open Stacks.CechPushforward

universe v u w w'

namespace Masullo.ADIV.PrimeComparison.LinearCech

variable {C : Type u} [Category.{v} C] (T : SimplicialObject (ℕ ⥤ C))
variable (V : Type*) [Category* V] [HasLimitsOfShape ℕᵒᵖ V]
variable (W : Type*) [Category* W] [HasLimitsOfShape ℕᵒᵖ W]

/-- The inverse systems of sections over a cosimplicial family of towers. -/
@[expose] def towers : (Cᵒᵖ ⥤ V) ⥤ SimplexCategory ⥤ ℕᵒᵖ ⥤ V where
  obj F :=
    { obj n := (T.obj (op n)).op ⋙ F
      map φ := Functor.whiskerRight (NatTrans.op (T.map φ.op)) F
      map_id n := by ext e; simp
      map_comp φ ψ := by ext e; simp }
  map f :=
    { app n := Functor.whiskerLeft _ f
      naturality m n φ := by ext e; simp }

/-- The cosimplicial object of limits of sections over the levels. -/
@[expose] def terms : (Cᵒᵖ ⥤ V) ⥤ CosimplicialObject V :=
  towers T V ⋙ (Functor.whiskeringRight _ _ _).obj lim

variable {V W}

theorem limMap_map (H : V ⥤ W) [PreservesLimitsOfShape ℕᵒᵖ H] {A B : ℕᵒᵖ ⥤ V}
    (a : A ⟶ B) : H.map (limMap a) ≫ (preservesLimitIso H B).hom =
      (preservesLimitIso H A).hom ≫ limMap (Functor.whiskerRight a H) := by
  refine limit.hom_ext fun e ↦ ?_
  rw [Category.assoc, Category.assoc, preservesLimitIso_hom_π, limMap_π, ← H.map_comp, limMap_π,
    preservesLimitIso_hom_π_assoc, H.map_comp]
  rfl

/-- A functor preserving sequential limits commutes with the limits of sections. -/
@[expose] def termsMap (H : V ⥤ W) [PreservesLimitsOfShape ℕᵒᵖ H] :
    terms T V ⋙ (CosimplicialObject.whiskering V W).obj H ≅
      (Functor.whiskeringRight _ _ _).obj H ⋙ terms T W :=
  NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun n ↦ preservesLimitIso H ((T.obj (op n)).op ⋙ F))
      (fun {m n} φ ↦ limMap_map H (Functor.whiskerRight (NatTrans.op (T.map φ.op)) F)))
    (fun {F G} f ↦ by
      ext n : 2
      exact limMap_map H (Functor.whiskerLeft (T.obj (op n)).op f))

/-- The alternating Čech complex commutes with an additive functor preserving sequential limits. -/
@[expose] def complexMap [Preadditive V] [Preadditive W] (H : V ⥤ W) [H.Additive]
    [PreservesLimitsOfShape ℕᵒᵖ H] :
    terms T V ⋙ alternatingCofaceMapComplex V ⋙ H.mapHomologicalComplex _ ≅
      (Functor.whiskeringRight _ _ _).obj H ⋙ terms T W ⋙ alternatingCofaceMapComplex W :=
  Functor.isoWhiskerLeft (terms T V) (alternatingCofaceMapComplexCompMapHomologicalComplexIso H) ≪≫
    Functor.isoWhiskerRight (termsMap T H) (alternatingCofaceMapComplex W)

end Masullo.ADIV.PrimeComparison.LinearCech
