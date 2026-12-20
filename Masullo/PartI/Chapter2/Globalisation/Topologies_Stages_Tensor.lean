module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.QCAffineSections
import Masullo.PartI.Chapter2.Globalisation.Topologies_Stages_Tensor_Imports

/-! # Flat base change on the intrinsic complexes

Complete Theorem I.2.3.3.1, p. 66. The cohomology of the termwise
quasi-coherent tensor complex is naturally the tensor of its cohomology.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation.AffineDescent
open CategoryTheory Limits HomologicalComplex MonoidalCategory
open Masullo.ADII.Descent
open scoped TensorProduct

section TensorComplex
variable {A : CommRingCat.{0}}
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "Mod" => (ModuleCat A : Type 1)
local notation "F" => (forget₂ Mod Ab)

@[expose] def underlyingModule (A : CommRingCat.{0}) : Under A ⥤ ModuleCat.{0} A where
  obj U := ModuleCat.of A U
  map g := ModuleCat.ofHom (CommRingCat.toAlgHom g).toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

@[expose] def tensorAt (U : Under A) : Mod ⥤ Ab :=
  tensorLeft ((underlyingModule A).obj U) ⋙ F

@[expose] def tensorAtMap {U V : Under A} (g : U ⟶ V) : tensorAt U ⟶ tensorAt V :=
  Functor.whiskerRight ((curriedTensor Mod).map ((underlyingModule A).map g)) F

instance tensorAt_additive (U : Under A) : (tensorAt U).Additive := by
  unfold tensorAt
  infer_instance

theorem tensorAt_preserves (U : (etaleAlgebras A).FullSubcategory) :
    (tensorAt U.obj).PreservesHomology := by
  have h : U.obj.hom.hom.Flat := (RingHom.Etale.iff_flat_and_formallyUnramified.mp U.property).1
  have : PreservesFiniteLimits (tensorLeft ((underlyingModule A).obj U.obj)) :=
    ModuleCat.preservesFiniteLimits_tensorLeft_of_ringHomFlat h
  unfold tensorAt
  infer_instance

@[expose] def tensorComplex (K : CochainComplex Mod ℕ) :
    Under A ⥤ CochainComplex Ab ℕ where
  obj U := ((tensorAt U).mapHomologicalComplex _).obj K
  map g := (NatTrans.mapHomologicalComplex (tensorAtMap g) _).app K
  map_id U := by
    apply HomologicalComplex.Hom.ext
    funext j
    exact (qcTensorFunctor (K.X j)).map_id U
  map_comp g h := by
    apply HomologicalComplex.Hom.ext
    funext j
    exact (qcTensorFunctor (K.X j)).map_comp g h

/-- The tensor differential fixes the coefficient factor. -/
theorem tensorComplex_d_tmul (K : CochainComplex Mod ℕ) (U : Under A)
    (i j : ℕ) (b : U) (x : K.X i) :
    ((tensorComplex K).obj U).d i j (b ⊗ₜ[A] x) = b ⊗ₜ[A] (K.d i j x) := by rfl

/-- Restriction acts on the first tensor factor. -/
theorem tensorComplex_map_tmul (K : CochainComplex Mod ℕ) {U V : Under A}
    (g : U ⟶ V) (j : ℕ) (b : U) (x : K.X j) :
    ((tensorComplex K).map g).f j (b ⊗ₜ[A] x) = g.right b ⊗ₜ[A] x := by rfl

/-- Additive maps out of a tensor product are determined by pure tensors. -/
theorem tensor_hom_ext {R S M : Type} [CommRing R] [AddCommGroup S] [Module R S]
    [AddCommGroup M] [Module R M] {N : Ab}
    (f g : AddCommGrpCat.of (S ⊗[R] M) ⟶ N)
    (h : ∀ b x, f (b ⊗ₜ[R] x) = g (b ⊗ₜ[R] x)) : f = g := by
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.inductionOn with
  | tmul b m => exact h b m
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem tensorHomology_natural (S : ShortComplex Mod) {U V : Under A}
    [(tensorAt U).PreservesHomology] [(tensorAt V).PreservesHomology] (g : U ⟶ V) :
    ShortComplex.homologyMap (S.mapNatTrans (tensorAtMap g)) ≫ (S.mapHomologyIso (tensorAt V)).hom =
      (S.mapHomologyIso (tensorAt U)).hom ≫ (tensorAtMap g).app S.homology := by
  simp only [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Paper: Complete Theorem I.2.3.3.1 (proof), p. 66. Flat extension on the
étale slice commutes with cohomology, naturally in the algebra. -/
def homologyTensorIso (K : CochainComplex Mod ℕ) (i : ℕ) :
    (etaleAlgebras A).ι ⋙ tensorComplex K ⋙ homologyFunctor Ab (ComplexShape.up ℕ) i ≅
      (etaleAlgebras A).ι ⋙ qcTensorFunctor (K.homology i) := by
  refine NatIso.ofComponents (fun U => ?_) ?_
  · have := tensorAt_preserves U
    exact (K.sc i).mapHomologyIso (tensorAt U.obj)
  · intro U V g
    have := tensorAt_preserves U
    have := tensorAt_preserves V
    exact tensorHomology_natural (K.sc i) g.hom
end TensorComplex

end Masullo.Complete.Globalisation.AffineDescent
