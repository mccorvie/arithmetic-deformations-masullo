module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Derived
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Equivalences of derived algebras from maps of large cosimplicial algebras

Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). A map of cosimplicial algebras in the next
universe which is an isomorphism on totalizations gives an equivalence of the derived commutative
algebras of any small models. The equivalence is characterised by its underlying map, which is the
given map of totalizations. No flatness is assumed.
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

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The underlying object of the derived algebra
of a small model is the totalization of the given cosimplicial algebra. -/
def modelUnderlying (M : Model C) :
    (raise R).obj ((algebraToDerived Rc).obj (.mk (derivedAlgebra M.alg))) ≅ (total R).obj C :=
  (raise R).mapIso (derivedUnderlying M.alg) ≪≫ M.iso

/-- A map of models has the underlying map of the map that it models. -/
theorem modelUnderlying_natural (M : Model C) (N : Model D) (f : C ⟶ D) (g : M.alg ⟶ N.alg)
    (h : (lift R).map g ≫ N.map = M.map ≫ f) :
    (raise R).map ((algebraToDerived Rc).map (homMk (derivedMap g))) ≫ (modelUnderlying N).hom =
      (modelUnderlying M).hom ≫ (total R).map f := by
  have h₁ := congrArg (raise R).map (derivedUnderlying_natural g)
  rw [Functor.map_comp, Functor.map_comp] at h₁
  have h₂ := M.iso_natural N f g h
  unfold modelUnderlying
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N.iso.hom) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  exact (Category.assoc _ _ _).symm

/-- A map of models is an equivalence of derived algebras when the map that it models is an
isomorphism on totalizations. -/
theorem model_isEquivalence (M : Model C) (N : Model D) (f : C ⟶ D) (g : M.alg ⟶ N.alg)
    (h : (lift R).map g ≫ N.map = M.map ≫ f) (hf : IsIso ((total R).map f)) :
    (derivedMap g).IsEquivalence := by
  rw [derivedMap_isEquivalence_iff]
  have h₂ := M.iso_natural N f g h
  have h₃ : (raise R).map ((smallTotal R).map g) =
      M.iso.hom ≫ (total R).map f ≫ N.iso.inv := by
    rw [← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : IsIso ((raise R).map ((smallTotal R).map g)) := by
    rw [h₃]; infer_instance
  exact isIso_of_reflects_iso _ (raise R)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). A map of large cosimplicial algebras which is
an isomorphism on totalizations induces an equivalence of the derived algebras of any two small
models. It is given by maps of cosimplicial algebras `M → L ← N` into a common model of the target,
and its underlying map is the given map of totalizations. -/
theorem exists_equivalence (M : Model C) (N : Model D) (f : C ⟶ D)
    (hf : IsIso ((total R).map f)) (hD : HasSmallCohomology ((total R).obj D)) :
    ∃ E : Edge (derivedAlgebra M.alg) (derivedAlgebra N.alg), E.IsEquivalence ∧
      (∃ (L : Model D) (g : M.alg ⟶ L.alg) (h : N.alg ⟶ L.alg),
        (lift R).map g ≫ L.map = M.map ≫ f ∧ (lift R).map h ≫ L.map = N.map ∧
        homMk E ≫ homMk (derivedMap h) = homMk (derivedMap g)) ∧
      (raise R).map ((algebraToDerived Rc).map (homMk E)) ≫ (modelUnderlying N).hom =
        (modelUnderlying M).hom ≫ (total R).map f := by
  obtain ⟨L, j, hj⟩ := exists_model hD (I := Bool)
    (fun b => Bool.rec N.alg M.alg b) (fun b => Bool.rec N.map (M.map ≫ f) b)
  let g : M.alg ⟶ L.alg := j true
  let h : N.alg ⟶ L.alg := j false
  have hg : (lift R).map g ≫ L.map = M.map ≫ f := hj true
  have hh : (lift R).map h ≫ L.map = N.map := hj false
  have hh' : (lift R).map h ≫ L.map = N.map ≫ 𝟙 D := hh.trans (Category.comp_id _).symm
  have h1 : IsIso ((total R).map (𝟙 D)) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  have eg := (model_isEquivalence M L f g hg hf).isIso_homotopyCategoryHomMk
  have eh := (model_isEquivalence N L (𝟙 D) h hh' h1).isIso_homotopyCategoryHomMk
  have : Quasicategory (TotalLoc.derivedAlgebras Rc).obj := (TotalLoc.derivedAlgebras Rc).property
  obtain ⟨E, hE⟩ := homMk_surjective (homMk (derivedMap g) ≫ inv (homMk (derivedMap h)))
  have hc : homMk E ≫ homMk (derivedMap h) = homMk (derivedMap g) := by
    rw [hE, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨E, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk E).2 (hE ▸ inferInstance),
    ⟨L, g, h, hg, hh, hc⟩, ?_⟩
  have ng := modelUnderlying_natural M L f g hg
  have nh := modelUnderlying_natural N L (𝟙 D) h hh'
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at nh
  rw [← nh, ← ng, ← hc]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (modelUnderlying L).hom) ?_)
  rw [Functor.map_comp, Functor.map_comp]

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The derived algebra of a model does not depend
on the model, by an equivalence which is the identity of the totalization. -/
theorem model_independent (M N : Model C) (hC : HasSmallCohomology ((total R).obj C)) :
    ∃ E : Edge (derivedAlgebra M.alg) (derivedAlgebra N.alg), E.IsEquivalence ∧
      (raise R).map ((algebraToDerived Rc).map (homMk E)) ≫ (modelUnderlying N).hom =
        (modelUnderlying M).hom := by
  have h1 : IsIso ((total R).map (𝟙 C)) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  obtain ⟨E, hE, -, h⟩ := exists_equivalence M N (𝟙 C) h1 hC
  refine ⟨E, hE, h.trans ?_⟩
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

section

/-- Formula for the underlying equivalence including the chosen small model. -/
theorem modelUnderlying_def (M : Model C) :
    modelUnderlying M = (raise R).mapIso (derivedUnderlying M.alg) ≪≫ M.iso := by rfl

end

end Masullo.ADIV.SmallModel
