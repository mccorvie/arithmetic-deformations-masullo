module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams

/-!
# Paths of cosimplicial commutative algebras

Paper: Complete II.3.7.1.2, pp. 202–204. Algebra-valued homotopies factor
through an algebra with two evaluations and a common weak inverse.
-/

public section
noncomputable section
namespace Masullo.ADIV.SmallModel.AlgebraPaths

open CategoryTheory SSet Opposite
open Masullo.ADIV.PrimewiseComparisonUncompleted
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] {C D : CosimplicialObject (CommAlgCat.{1} R)}
local notation "c(" i "," a ")" => stdSimplex.const 1 i (op a)

/-- Cosimplicial paths in a commutative algebra. -/
@[expose] def paths (D : CosimplicialObject (CommAlgCat.{1} R)) :
    CosimplicialObject (CommAlgCat.{1} R) where
  obj a := CommAlgCat.of R (((Δ[1] : SSet.{0}).obj (op a)) → D.obj a)
  map {a b} θ := CommAlgCat.ofHom
    { toFun := fun x z => (D.map θ).hom (x ((Δ[1] : SSet.{0}).map θ.op z))
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun r => funext fun _ => AlgHom.commutes _ r }
  map_id a := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun z => ?_)
    change (D.map (𝟙 a)).hom (x ((Δ[1] : SSet.{0}).map (𝟙 (op a)) z)) = x z
    rw [D.map_id, (Δ[1] : SSet.{0}).map_id]
    rfl
  map_comp {a b c} u v := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun z => ?_)
    exact ConcreteCategory.congr_hom (D.map_comp u v)
      (x ((Δ[1] : SSet.{0}).map (u ≫ v).op z))

/-- The constant paths. -/
@[expose] def constPath (D : CosimplicialObject (CommAlgCat.{1} R)) : D ⟶ paths D where
  app _ := CommAlgCat.ofHom
    { toFun := fun x _ => x
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- The two endpoints of a path. -/
@[expose] def evalPath (D : CosimplicialObject (CommAlgCat.{1} R)) (i : Fin 2) :
    paths D ⟶ D where
  app a := CommAlgCat.ofHom
    { toFun := fun x => x c(i,a)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

theorem const_eval (D : CosimplicialObject (CommAlgCat.{1} R)) (i : Fin 2) :
    constPath D ≫ evalPath D i = 𝟙 D := by
  exact NatTrans.ext (funext fun _ => CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

private def meet (a : SimplexCategory) (x y : ((Δ[1] : SSet.{0}).obj (op a))) : ((Δ[1] : SSet.{0}).obj (op a)) :=
  stdSimplex.objMk ((stdSimplex.objEquiv x).toOrderHom ⊓ (stdSimplex.objEquiv y).toOrderHom)

private theorem meet_zero (a : SimplexCategory) (z : ((Δ[1] : SSet.{0}).obj (op a))) :
    meet a c(0,a) z = c(0,a) := by
  apply stdSimplex.objEquiv.injective
  ext j : 3
  change (0 : Fin 2) ⊓ (stdSimplex.objEquiv z).toOrderHom j = 0
  exact inf_eq_left.mpr (Fin.zero_le _)

private theorem meet_one (a : SimplexCategory) (z : ((Δ[1] : SSet.{0}).obj (op a))) :
    meet a c(1,a) z = z := by
  apply stdSimplex.objEquiv.injective
  ext j : 3
  change (1 : Fin 2) ⊓ (stdSimplex.objEquiv z).toOrderHom j = (stdSimplex.objEquiv z).toOrderHom j
  exact inf_eq_right.mpr (Fin.le_last _)

private def contraction (D : CosimplicialObject (CommAlgCat.{1} R)) (a : SimplexCategory)
    (t : ((Δ[1] : SSet.{0}).obj (op a))) : (paths D).obj a ⟶ (paths D).obj a :=
  CommAlgCat.ofHom
    { toFun := fun x z => x (meet a t z)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

private theorem contraction_total (D : CosimplicialObject (CommAlgCat.{1} R)) :
    (total R).map (evalPath D 0 ≫ constPath D) = (total R).map (𝟙 (paths D)) := by
  refine total_eq_of_algebra_homotopy _ _ (contraction D) ?_ ?_ ?_
  · intro a b θ z
    exact CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  · intro a
    exact CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun z => congrArg x (meet_zero a z))
  · intro a
    exact CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun z => congrArg x (meet_one a z))

/-- The two evaluations have a common inverse after totalization. -/
theorem constPath_isIso (D : CosimplicialObject (CommAlgCat.{1} R)) :
    IsIso ((total R).map (constPath D)) := by
  refine ⟨(total R).map (evalPath D 0), ?_, ?_⟩
  · rw [← CategoryTheory.Functor.map_comp, const_eval, CategoryTheory.Functor.map_id]
  · rw [← CategoryTheory.Functor.map_comp, contraction_total, CategoryTheory.Functor.map_id]

/-- A homotopy through genuine algebra maps is a strict algebra map into
the path object. -/
@[expose] def ofHomotopy
    (h : ∀ a : SimplexCategory, (Δ[1] : SSet.{0}).obj (op a) → (C.obj a ⟶ D.obj a))
    (hn : ∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b) (z : (Δ[1] : SSet.{0}).obj (op b)),
      C.map θ ≫ h b z = h a ((Δ[1] : SSet.{0}).map θ.op z) ≫ D.map θ) :
    C ⟶ paths D where
  app a := CommAlgCat.ofHom
    { toFun := fun x z => (h a z).hom x
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun r => funext fun _ => AlgHom.commutes _ r }
  naturality _ _ θ :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun z => ConcreteCategory.congr_hom (hn θ z) x)

theorem ofHomotopy_eval
    (h : ∀ a : SimplexCategory, (Δ[1] : SSet.{0}).obj (op a) → (C.obj a ⟶ D.obj a))
    (hn : ∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b) (z : (Δ[1] : SSet.{0}).obj (op b)),
      C.map θ ≫ h b z = h a ((Δ[1] : SSet.{0}).map θ.op z) ≫ D.map θ)
    {f : C ⟶ D} {i : Fin 2} (hf : ∀ a, h a c(i,a) = f.app a) :
    ofHomotopy h hn ≫ evalPath D i = f :=
  NatTrans.ext (funext fun a => (hf a : h a c(i,a) = f.app a))

end Masullo.ADIV.SmallModel.AlgebraPaths
