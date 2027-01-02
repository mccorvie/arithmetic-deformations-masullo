module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Homotopy

/-!
# Natural transformations of test diagrams and derived algebra maps

Paper: Complete Theorem II.3.7.1.2, pp. 202–204. A morphism between two functors of tests, not
necessarily invertible, gives a homotopy of cosimplicial commutative algebras between the two
evaluations of cochains. The induced maps of derived commutative algebras are therefore equal. This
is the multiplicative form of `TestNaturality.total_eq`.
-/

public section
noncomputable section

namespace Masullo.ADIV.SmallModel.NaturalStrings

open CategoryTheory SSet SSet.HomotopyCategory TauCeti Opposite
open Masullo.Complete.EInfinity
open Masullo.Complete.EInfinity.CAlgEndpoint Masullo.Complete.EInfinity.SectionLimit
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.CompletedSupplements
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

section Strings

universe u
variable {R : Type u} [CommRing R] {I J : Type (u+1)} [SmallCategory I] [SmallCategory J]
  (E : J ⥤ CommAlgCat.{u} R) {v w : I ⥤ J} (η : v ⟶ w)

-- A simplex of the interval specifies where to pass from v to w.
private def mixed {n : ℕ} (s : Fin (n+1) ⥤ I) (z : Fin (n+1) →o Fin 2) : Fin (n+1) ⥤ J :=
  (z.toFunctor.prod' s) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ η)

private def toLast (i : Fin 2) : (ComposableArrows.mk₁ η).obj i ⟶ w :=
  (ComposableArrows.mk₁ η).map (homOfLE (Fin.le_last i))

private theorem mixed_toLast {n : ℕ} (s : Fin (n+1) ⥤ I) (z : Fin (n+1) →o Fin 2)
    {i j : Fin (n+1)} (h : i ⟶ j) :
    (mixed η s z).map h ≫ (toLast η (z j)).app (s.obj j) =
      (toLast η (z i)).app (s.obj i) ≫ w.map (s.map h) := by
  let K := ComposableArrows.mk₁ η
  change ((K.map (z.toFunctor.map h)).app _ ≫ (K.obj (z j)).map (s.map h)) ≫ _ = _
  rw [Category.assoc, (toLast η (z j)).naturality, ← Category.assoc]
  have hh : K.map (z.toFunctor.map h) ≫ toLast η (z j) = toLast η (z i) :=
    (K.map_comp (z.toFunctor.map h) (homOfLE (Fin.le_last (z j)))).symm
  exact congrArg (· ≫ w.map (s.map h)) (NatTrans.congr_app hh _)

private def slide (a : SimplexCategory) (z : Fin (a.len+1) →o Fin 2) :
    (replacement E).obj a ⟶ (replacement (w ⋙ E)).obj a :=
  CommAlgCat.ofHom
    { toFun := fun x s => (E.map ((toLast η (z (Fin.last a.len))).app
        (s.obj (Fin.last a.len)))).hom (x (mixed η s z))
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
  let t := mixed η s z
  let y := x (θ.toOrderHom.toFunctor ⋙ t)
  have hm := (E.map_comp (t.map h) ((toLast η (z j)).app (s.obj j))).symm.trans
    ((congrArg E.map (mixed_toLast η s z h)).trans
      (E.map_comp ((toLast η (z i)).app (s.obj i)) (w.map (s.map h))))
  exact congrArg (fun f : E.obj (t.obj i) ⟶ E.obj (w.obj (s.obj j)) => f.hom y) hm

private theorem mixed_const {n : ℕ} (s : Fin (n+1) ⥤ I) (i : Fin 2) :
    mixed η s (OrderHom.const _ i) = s ⋙ (ComposableArrows.mk₁ η).obj i := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro j k h
  let K := ComposableArrows.mk₁ η
  change (K.map (𝟙 i)).app _ ≫ (K.obj i).map (s.map h) =
    𝟙 _ ≫ (K.obj i).map (s.map h) ≫ 𝟙 _
  rw [K.map_id, NatTrans.id_app, Category.comp_id]

private theorem slide_const (a : SimplexCategory) (i : Fin 2)
    (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ I) :
    (slide E η a (OrderHom.const _ i)).hom x s =
      (E.map ((toLast η i).app (s.obj (Fin.last a.len)))).hom
        (x (s ⋙ (ComposableArrows.mk₁ η).obj i)) := by
  have hx : ∀ t t' : Fin (a.len+1) ⥤ J, t = t' → HEq (x t) (x t') := by
    rintro t _ rfl
    rfl
  exact congrArg (E.map ((toLast η i).app (s.obj (Fin.last a.len)))).hom
    (eq_of_heq (hx _ _ (mixed_const η s i)))

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. A natural transformation of test functors gives
a homotopy through homomorphisms of commutative algebras. It starts at the evaluation on `v` with
the last coefficient transported to `w`, and ends at the evaluation on `w`. -/
theorem homotopy (g h : replacement E ⟶ replacement (w ⋙ E))
    (hg : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ I),
      (g.app a).hom x s = (E.map (η.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v)))
    (hh : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ I),
      (h.app a).hom x s = x (s ⋙ w)) :
    ∃ H : ∀ a : SimplexCategory, (Δ[1] : SSet.{0}).obj (op a) →
        ((replacement E).obj a ⟶ (replacement (w ⋙ E)).obj a),
      (∀ ⦃a b : SimplexCategory⦄ (θ : a ⟶ b) (z : (Δ[1] : SSet.{0}).obj (op b)),
        (replacement E).map θ ≫ H b z =
          H a ((Δ[1] : SSet.{0}).map θ.op z) ≫ (replacement (w ⋙ E)).map θ) ∧
      (∀ a, H a (stdSimplex.const 1 0 (op a)) = g.app a) ∧
      ∀ a, H a (stdSimplex.const 1 1 (op a)) = h.app a := by
  refine ⟨fun a z => slide E η a (stdSimplex.objEquiv z).toOrderHom, ?_, ?_, ?_⟩
  · intro a b θ z
    exact slide_naturality E η θ (stdSimplex.objEquiv z).toOrderHom
  · intro a
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    exact (slide_const E η a 0 x s).trans (hg a x s).symm
  · intro a
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_)
    refine (slide_const E η a 1 x s).trans (Eq.trans ?_ (hh a x s).symm)
    exact congrArg (fun f : E.obj (w.obj (s.obj (Fin.last a.len))) ⟶
      E.obj (w.obj (s.obj (Fin.last a.len))) => f.hom (x (s ⋙ w))) (E.map_id _)

end Strings

section Derived

variable {R : Type} [CommRing R] {I J : Type 1} [SmallCategory I] [SmallCategory J]
  (E : J ⥤ CommAlgCat.{0} R) {v w : I ⥤ J} (η : v ⟶ w)
  {D : CosimplicialObject (CommAlgCat.{1} R)}

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The maps of derived commutative algebras
represented by the two evaluations are equal, also after a further map `c` of cosimplicial algebras.
The transformation `η` need not be invertible. -/
theorem represents_eq (g h : replacement E ⟶ replacement (w ⋙ E))
    (hg : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ I),
      (g.app a).hom x s = (E.map (η.app (s.obj (Fin.last a.len)))).hom (x (s ⋙ v)))
    (hh : ∀ a (x : (replacement E).obj a) (s : Fin (a.len+1) ⥤ I),
      (h.app a).hom x s = x (s ⋙ w))
    (c : replacement (w ⋙ E) ⟶ D) {M : Model (replacement E)} {N : Model D}
    {e e' : HomotopyCategory.mk (derivedAlgebra M.alg) ⟶ HomotopyCategory.mk (derivedAlgebra N.alg)}
    (a : Model.Represents M N (g ≫ c) e) (b : Model.Represents M N (h ≫ c) e')
    (hD : HasSmallCohomology ((total R).obj D)) : e = e' := by
  obtain ⟨H, hn, h0, h1⟩ := homotopy E η g h hg hh
  refine a.homotopy b hD (fun a z => H a z ≫ c.app a) ?_ ?_ ?_
  · intro a b θ z
    rw [← Category.assoc, hn θ z, Category.assoc, c.naturality, Category.assoc]
  · intro a
    exact congrArg (· ≫ c.app a) (h0 a)
  · intro a
    exact congrArg (· ≫ c.app a) (h1 a)

end Derived

end Masullo.ADIV.SmallModel.NaturalStrings
