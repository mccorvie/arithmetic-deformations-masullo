module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams

import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.CategoryTheory.ComposableArrows.Basic
import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Cosimplicial

/-!
# Comparing changes of test diagrams by a natural transformation

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. A morphism between
labels of tests need not be an isomorphism. The maps on totalizations
agree when the coefficient at the last vertex is transported along this
morphism. The homotopy uses the corresponding map on strings of tests.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.TestNaturality

open CategoryTheory Opposite SSet
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u
variable {R : Type u} [CommRing R] {I J : Type (u+1)} [SmallCategory I] [SmallCategory J]
  (E : J ⥤ CommAlgCat.{u} R) {v w : I ⥤ J} (η : v ⟶ w)

-- A simplex of the interval specifies where to pass from v to w.
-- Use the same arrow of the interval for the map on the last coefficient.
private def mixedString {n : ℕ} (s : Fin (n+1) ⥤ I) (z : Fin (n+1) →o Fin 2) :
    Fin (n+1) ⥤ J :=
  (z.toFunctor.prod' s) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η)

private def toEnd (i : Fin 2) :
    (ComposableArrows.mk₁ η).obj i ⟶ w :=
  (ComposableArrows.mk₁ η).map (homOfLE (Fin.le_last i))

private theorem mixedString_toEnd {n : ℕ} (s : Fin (n+1) ⥤ I) (z : Fin (n+1) →o Fin 2)
    {i j : Fin (n+1)} (h : i ⟶ j) :
    (mixedString η s z).map h ≫ (toEnd η (z j)).app (s.obj j) =
      (toEnd η (z i)).app (s.obj i) ≫ w.map (s.map h) := by
  let K := ComposableArrows.mk₁ η
  change ((K.map (z.toFunctor.map h)).app _ ≫ (K.obj (z j)).map (s.map h)) ≫ _ = _
  rw [Category.assoc, (toEnd η (z j)).naturality, ← Category.assoc]
  have hh : K.map (z.toFunctor.map h) ≫ toEnd η (z j) = toEnd η (z i) :=
    (K.map_comp (z.toFunctor.map h) (homOfLE (Fin.le_last (z j)))).symm
  exact congrArg (· ≫ w.map (s.map h)) (NatTrans.congr_app hh _)

private def slide (a : SimplexCategory) (z : Fin (a.len+1) →o Fin 2) :
    (replacement E).obj a ⟶ (replacement (w ⋙ E)).obj a :=
  CommAlgCat.ofHom
    { toFun := fun x s => (E.map ((toEnd η (z (Fin.last a.len))).app
        (s.obj (Fin.last a.len)))).hom (x (mixedString η s z))
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      commutes' := fun b => funext fun _ => AlgHom.commutes _ b }

private theorem slide_naturality {a b : SimplexCategory} (θ : a ⟶ b)
    (z : Fin (b.len+1) →o Fin 2) :
    (replacement E).map θ ≫ slide E η b z =
      slide E η a (z.comp θ.toOrderHom) ≫ (replacement (w ⋙ E)).map θ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
  let i := θ.toOrderHom (Fin.last a.len)
  let j := Fin.last b.len
  let h : i ⟶ j := homOfLE (Fin.le_last i)
  let t := mixedString η s z
  let y := x (θ.toOrderHom.toFunctor ⋙ t)
  have hm := (E.map_comp (t.map h) ((toEnd η (z j)).app (s.obj j))).symm.trans
    ((congrArg E.map (mixedString_toEnd η s z h)).trans
      (E.map_comp ((toEnd η (z i)).app (s.obj i)) (w.map (s.map h))))
  exact congrArg (fun f : E.obj (t.obj i) ⟶ E.obj (w.obj (s.obj j)) => f.hom y) hm

private theorem mixedString_const {n : ℕ} (s : Fin (n+1) ⥤ I) (i : Fin 2) :
    mixedString η s (OrderHom.const _ i) = s ⋙ (ComposableArrows.mk₁ η).obj i := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro j k h
  let K := ComposableArrows.mk₁ η
  change (K.map (𝟙 i)).app _ ≫ (K.obj i).map (s.map h) =
    𝟙 _ ≫ (K.obj i).map (s.map h) ≫ 𝟙 _
  rw [K.map_id, NatTrans.id_app, Category.comp_id]

private theorem slide_const (a : SimplexCategory) (i : Fin 2)
    (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ I) :
    (slide E η a (OrderHom.const _ i)).hom x s =
      (E.map ((toEnd η i).app (s.obj (Fin.last a.len)))).hom
        (x (s ⋙ (ComposableArrows.mk₁ η).obj i)) := by
  have hx : ∀ t t' : Fin (a.len+1) ⥤ J, t = t' → HEq (x t) (x t') := by
    rintro t _ rfl
    rfl
  exact congrArg (E.map ((toEnd η i).app (s.obj (Fin.last a.len)))).hom
    (eq_of_heq (hx _ _ (mixedString_const η s i)))

/-- A change of test functors gives equal maps on totalizations.
The first map transports the final coefficient. The second one
evaluates directly on the target string. -/
theorem total_eq (g h : replacement E ⟶ replacement (w ⋙ E))
    (hg : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ I),
      (g.app a).hom x s = (E.map (η.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v)))
    (hh : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ I),
      (h.app a).hom x s = x (s ⋙ w)) :
    (total R).map g = (total R).map h := by
  let U := forget₂ (CommAlgCat.{u+1} R) (AlgCat.{u+1} R) ⋙
    forget₂ _ (ModuleCat.{u+1} R)
  refine DerivedCategory.Q_map_eq_of_homotopy _ (Homotopy.extend
    (AlgebraicTopology.homotopic_alternatingCofaceMapComplex_map
      (a := Functor.whiskerRight g U) (b := Functor.whiskerRight h U) ?_).some
      ComplexShape.embeddingUpNat)
  refine Relation.EqvGen.rel _ _ ⟨fun a z => U.map (slide E η a (stdSimplex.objEquiv z).toOrderHom),
    ?_, ?_, ?_⟩
  · intro a b θ z
    exact (U.map_comp _ _).symm.trans ((congrArg U.map
      (slide_naturality E η θ (stdSimplex.objEquiv z).toOrderHom)).trans (U.map_comp _ _))
  · intro a
    refine congrArg U.map (CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_))
    exact (slide_const E η a 0 x s).trans (hg a x s).symm
  · intro a
    refine congrArg U.map (CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_))
    refine (slide_const E η a 1 x s).trans (Eq.trans ?_ (hh a x s).symm)
    exact congrArg (fun f : E.obj (w.obj (s.obj (Fin.last a.len))) ⟶
      E.obj (w.obj (s.obj (Fin.last a.len))) => f.hom (x (s ⋙ w))) (E.map_id _)

end Masullo.ADIV.PrimewiseComparisonUncompleted.TestNaturality
