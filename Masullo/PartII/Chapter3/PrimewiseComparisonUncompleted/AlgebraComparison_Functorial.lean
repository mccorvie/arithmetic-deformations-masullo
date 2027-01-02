module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Equivalence

/-!
# Functoriality of commutative algebras on small models

Paper: Complete Theorem II.3.7.1.2, pp. 202–204. To compare the actual
algebra maps on two choices of small models, refine them inside another
small subalgebra of the target. Use injectivity before totalizing.
-/

public section
noncomputable section

namespace Masullo.ADIV.SmallModel

open CategoryTheory SSet SSet.HomotopyCategory TauCeti Opposite
open Masullo.Complete.EInfinity
open Masullo.Complete.EInfinity.CAlgEndpoint Masullo.Complete.EInfinity.SectionLimit
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.CompletedSupplements
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] {C D : CosimplicialObject (CommAlgCat.{1} R)}

local notation "Rc" => CommRingCat.of R

namespace Model

variable {F : CosimplicialObject (CommAlgCat.{1} R)}

local notation "H(" M ")" => HomotopyCategory.mk (derivedAlgebra (Model.alg M))
local notation "φ(" f ")" => homMk (derivedMap f)

/-- An arrow represented by a pair of strict cosimplicial maps into one
small model of the target. -/
@[expose] def Represents (M : Model C) (N : Model D) (f : C ⟶ D) (e : H(M) ⟶ H(N)) : Prop :=
  ∃ (L : Model D) (g : M.alg ⟶ L.alg) (h : N.alg ⟶ L.alg),
    (lift R).map g ≫ L.map = M.map ≫ f ∧ (lift R).map h ≫ L.map = N.map ∧
    e ≫ φ(h) = φ(g)

private theorem realize_comp {A B T : CosimplicialObject (CommAlgCat.{0} R)}
    (f : A ⟶ B) (g : B ⟶ T) : φ(f) ≫ φ(g) = φ(f ≫ g) :=
  homMk_comp_homMk (derivedMap_comp (f := f) (g := g) rfl).some

private theorem strict_ext {A : CosimplicialObject (CommAlgCat.{0} R)}
    (L : Model D) {u v : A ⟶ L.alg}
    (h : (lift R).map u ≫ L.map = (lift R).map v ≫ L.map) : u = v := by
  ext a x
  have hx := ConcreteCategory.congr_hom (congr_app h a) (ULift.up x)
  exact congrArg ULift.down (L.injective a hx)

private theorem invertible {M N : Model D} (h : M.alg ⟶ N.alg)
    (w : (lift R).map h ≫ N.map = M.map) : IsIso φ(h) := by
  apply (model_isEquivalence M N (𝟙 D) h (w.trans (Category.comp_id _).symm) ?_).isIso_homotopyCategoryHomMk
  rw [CategoryTheory.Functor.map_id]
  infer_instance

private theorem refine_models (M : Model C) (N : Model D) (f : C ⟶ D)
    (hD : HasSmallCohomology ((total R).obj D)) :
    ∃ (L : Model D) (g : M.alg ⟶ L.alg) (h : N.alg ⟶ L.alg),
      (lift R).map g ≫ L.map = M.map ≫ f ∧ (lift R).map h ≫ L.map = N.map := by
  obtain ⟨L, j, hj⟩ := exists_model hD (I := Bool)
    (fun b => Bool.rec N.alg M.alg b) (fun b => Bool.rec N.map (M.map ≫ f) b)
  exact ⟨L, j true, j false, hj true, hj false⟩

/-- Every strict map into a target with small cohomology induces an arrow
of commutative algebras on the given small models. -/
theorem represents_exists (M : Model C) (N : Model D) (f : C ⟶ D)
    (hD : HasSmallCohomology ((total R).obj D)) :
    ∃ e : H(M) ⟶ H(N), Represents M N f e := by
  obtain ⟨L, g, h, hg, hh⟩ := refine_models M N f hD
  have := invertible h hh
  refine ⟨φ(g) ≫ inv φ(h), L, g, h, hg, hh, ?_⟩
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable {M : Model C} {N : Model D} {P : Model F}
  {f : C ⟶ D} {g : D ⟶ F} {u v : H(M) ⟶ H(N)} {w : H(N) ⟶ H(P)}

/-- The induced algebra morphism is independent of every small refinement.
The injectivity used here is that of the small subalgebra in each degree. -/
theorem Represents.unique (a : Represents M N f u) (b : Represents M N f v)
    (hD : HasSmallCohomology ((total R).obj D)) : u = v := by
  obtain ⟨L, i, j, hi, hj, hu⟩ := a
  obtain ⟨K, l, m, hl, hm, hv⟩ := b
  obtain ⟨T, r, s, hr, hs⟩ := refine_models L K (𝟙 D) hD
  rw [Category.comp_id] at hr
  have left : i ≫ r = l ≫ s := by
    apply strict_ext T
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hr, hi,
      CategoryTheory.Functor.map_comp, Category.assoc, hs, hl]
  have right : j ≫ r = m ≫ s := by
    apply strict_ext T
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hr, hj,
      CategoryTheory.Functor.map_comp, Category.assoc, hs, hm]
  have := invertible j hj
  have := invertible r hr
  apply (cancel_mono (φ(j) ≫ φ(r))).mp
  rw [← Category.assoc u, hu, realize_comp, left, realize_comp j, right,
    ← realize_comp m, ← Category.assoc v, hv, realize_comp]

/-- Composition is computed before changing the universe, including when
neither of the two morphisms is an equivalence. -/
theorem Represents.comp (a : Represents M N f u) (b : Represents N P g w)
    (hF : HasSmallCohomology ((total R).obj F)) :
    Represents M P (f ≫ g) (u ≫ w) := by
  obtain ⟨L, i, j, hi, hj, hu⟩ := a
  obtain ⟨K, l, m, hl, hm, hw⟩ := b
  obtain ⟨T, r, s, hr, hs⟩ := refine_models L K g hF
  have mid : j ≫ r = l ≫ s := by
    apply strict_ext T
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hr, ← Category.assoc, hj,
      CategoryTheory.Functor.map_comp, Category.assoc, hs, hl]
  refine ⟨T, i ≫ r, m ≫ s, ?_, ?_, ?_⟩
  · rw [CategoryTheory.Functor.map_comp, Category.assoc, hr, ← Category.assoc, hi,
      Category.assoc]
  · rw [CategoryTheory.Functor.map_comp, Category.assoc, hs, hm]
  · rw [← realize_comp m, Category.assoc, ← Category.assoc w, hw, realize_comp, ← mid,
      ← realize_comp j, ← Category.assoc, hu, realize_comp]

/-- Evaluation respects the underlying derived map without any invertibility
hypothesis. -/
theorem Represents.underlying (a : Represents M N f u) :
    (raise R).map ((algebraToDerived Rc).map u) ≫ (modelUnderlying N).hom =
      (modelUnderlying M).hom ≫ (total R).map f := by
  obtain ⟨L, i, j, hi, hj, hu⟩ := a
  have ng := modelUnderlying_natural M L f i hi
  have nh := modelUnderlying_natural N L (𝟙 D) j (hj.trans (Category.comp_id _).symm)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at nh
  rw [← nh, ← ng, ← hu]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (modelUnderlying L).hom) ?_)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

end Model

end Masullo.ADIV.SmallModel
