module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorTriangle

/-! Tensor products of Taylor isomorphisms and their connections. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame.TaylorEquivalence
open CategoryTheory Masullo.Complete.Crystals
open scoped Simplicial TensorProduct NewtonTensor

local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "T(" F "," M ")" => B(F,1) ⊗[A(F)] M

variable {F : Frame}

open TensorProduct

section Product
variable {V W : Type} [AddCommGroup V] [Module A(F) V] [AddCommGroup W] [Module A(F) W]

/-- Multiplication of the diagonal factors in the tensor product of sections. -/
def product (x : T(F,V)) (y : T(F,W)) : T(F,(V ⊗[A(F)] W)) :=
  (LinearMap.mul' A(F) B(F,1)).rTensor _ (tensorTensorTensorComm A(F) B(F,1) V B(F,1) W
    (x ⊗ₜ[A(F)] y))

theorem product_tmul (b c : B(F,1)) (v : V) (w : W) :
    product (b ⊗ₜ[A(F)] v) (c ⊗ₜ[A(F)] w) = (b*c) ⊗ₜ[A(F)] (v ⊗ₜ[A(F)] w) := by
  rw [product, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]

theorem product_add_left (x x' : T(F,V)) (y : T(F,W)) :
    product (x+x') y = product x y + product x' y := by
  rw [product, add_tmul, map_add, map_add]; rfl

theorem product_add_right (x : T(F,V)) (y y' : T(F,W)) :
    product x (y+y') = product x y + product x y' := by
  rw [product, tmul_add, map_add, map_add]; rfl

private theorem product_balanced (b : B(F,1)) (x : T(F,V)) (y : T(F,W)) :
    product (b • x) y = product x (b • y) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [smul_add, product_add_left, hx, hy, product_add_left]
  | tmul c v =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [smul_add, product_add_right, hx, hy, product_add_right]
    | tmul d w =>
      rw [smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, product_tmul, product_tmul,
        mul_assoc, mul_left_comm]

private theorem product_smul (b : B(F,1)) (x : T(F,V)) (y : T(F,W)) :
    product (b • x) y = b • product x y := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [smul_add, product_add_left, hx, hy, product_add_left, smul_add]
  | tmul c v =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [product_add_right, hx, hy, product_add_right, smul_add]
    | tmul d w =>
      rw [smul_tmul', smul_eq_mul, product_tmul, product_tmul, smul_tmul', smul_eq_mul, mul_assoc]

private theorem eval_product (x : T(F,V)) (y : T(F,W)) :
    coeff₀ (product x y) 0 = coeff₀ x 0 ⊗ₜ[A(F)] coeff₀ y 0 := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [product_add_left, coeff_add, hx, hy, coeff_add, add_tmul]
  | tmul b v =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [product_add_right, coeff_add, hx, hy, coeff_add, tmul_add]
    | tmul c w =>
      rw [product_tmul, eval_tmul, eval_tmul, eval_tmul, map_mul, smul_tmul_smul]

private theorem diff_product (i : Fin F.dim) (x : T(F,V)) (y : T(F,W)) :
    diff i (product x y) = product (diff i x) y + product x (diff i y) +
      F.pLast 0 (PowerSeries.X * F.x i) • product (diff i x) (diff i y) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    simp only [product_add_left, map_add, hx, hy, smul_add]
    abel
  | tmul b v =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy =>
      simp only [product_add_right, map_add, hx, hy, smul_add]
      abel
    | tmul c w =>
      have hX : F.pLast 0 PowerSeries.X = F.completedDiagonalParameter ⦋1⦌ := by
        rw [pLast_apply, powerEndpoint_X]
      rw [product_tmul, diff_tmul, diff_tmul, diff_tmul, product_tmul, product_tmul,
        product_tmul, smul_tmul', smul_eq_mul, ← add_tmul, ← add_tmul,
        lastD_mul, map_mul, hX, add_mul, mul_assoc, add_assoc]

theorem first_product (i : Fin F.dim) (x : T(F,V)) (y : T(F,W)) :
    coeff₀ (diff i (product x y)) 0 =
      coeff₀ (diff i x) 0 ⊗ₜ[A(F)] coeff₀ y 0 + coeff₀ x 0 ⊗ₜ[A(F)] coeff₀ (diff i y) 0 +
      (PowerSeries.X * F.x i) • (coeff₀ (diff i x) 0 ⊗ₜ[A(F)] coeff₀ (diff i y) 0) := by
  rw [diff_product, coeff_add, coeff_add, eval_smul, eval_product, eval_product, eval_product,
    pLast_apply, ev_endpoint]

end Product
section Tensor
variable (M N : F.Connection)

private def pairSeries : M.M →+ N.M →+ T(F,(M.M ⊗[A(F)] N.M)) :=
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => product (E M v) (E N w))
    (fun w w' => by rw [E_add, product_add_right]))
    (fun v v' => by
      ext w
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, E_add, product_add_left])

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The tensor product of the two
Taylor maps, evaluated on generators. -/
def tensorSeries : M.M ⊗[A(F)] N.M →+ T(F,(M.M ⊗[A(F)] N.M)) :=
  TensorProduct.liftAddHom (pairSeries M N) (fun a v w => by
    change product (E M (a • v)) (E N w) = product (E M v) (E N (a • w))
    rw [E_smul, E_smul, product_balanced])

theorem tensorSeries_tmul (v : M.M) (w : N.M) :
    tensorSeries M N (v ⊗ₜ[A(F)] w) = product (E M v) (E N w) := by rfl

/-- First coefficient of the tensor product stratification. -/
def tensorD (i : Fin F.dim) : M.M ⊗[A(F)] N.M →+ M.M ⊗[A(F)] N.M :=
  AddMonoidHom.mk' (fun x => coeff₀ (diff i (tensorSeries M N x)) 0)
    (fun _ _ => by rw [map_add, map_add, coeff_add])

/-- Paper: Complete Lemma I.3.4.2.3, pp. 94–95. The first coefficient includes
the mixed term h xᵢ Dᵢ ⊗ Dᵢ. -/
theorem tensorD_tmul (v : M.M) (w : N.M) (i : Fin F.dim) :
    tensorD M N i (v ⊗ₜ[A(F)] w) = M.D i v ⊗ₜ[A(F)] w + v ⊗ₜ[A(F)] N.D i w +
      (PowerSeries.X * F.x i) • (M.D i v ⊗ₜ[A(F)] N.D i w) := by
  rw [tensorD, AddMonoidHom.mk'_apply, tensorSeries_tmul, first_product, E_diff, E_diff,
    E_eval, E_eval, E_eval, E_eval]

/-- The dilation determined by the first coefficient on the tensor product. -/
def dilateTensor (i : Fin F.dim) (x : M.M ⊗[A(F)] N.M) : M.M ⊗[A(F)] N.M :=
  x + (PowerSeries.X * F.x i) • tensorD M N i x

/-- Paper: Complete Lemma I.3.4.2.3, pp. 94–95. Tensor compatibility of the
Taylor isomorphism in dilation form. -/
theorem tensor_dilate (v : M.M) (w : N.M) (i : Fin F.dim) :
    dilateTensor M N i (v ⊗ₜ[A(F)] w) = M.dilate i v ⊗ₜ[A(F)] N.dilate i w := by
  rw [dilateTensor, tensorD_tmul, Connection.dilate, Connection.dilate]
  simp only [add_tmul, tmul_add, ← smul_tmul', tmul_smul, smul_add]
  abel

private theorem tensorSeries_smul (a : A(F)) (x : M.M ⊗[A(F)] N.M) :
    tensorSeries M N (a • x) = F.pLast 0 a • tensorSeries M N x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w => rw [smul_tmul', tensorSeries_tmul, tensorSeries_tmul, E_smul, product_smul]
  | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

private theorem tensorSeries_diff (i : Fin F.dim) (x : M.M ⊗[A(F)] N.M) :
    diff i (tensorSeries M N x) = tensorSeries M N (tensorD M N i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tensorSeries_tmul, diff_product, E_diff, E_diff, tensorD_tmul, map_add, map_add,
      tensorSeries_smul, tensorSeries_tmul, tensorSeries_tmul, tensorSeries_tmul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The tensor product stratification in vertex coordinates. -/
def tensorEdge : Edge F (M.M ⊗[A(F)] N.M) :=
  ⟨tensorSeries M N, tensorSeries_smul M N⟩

theorem tensorEdge_normal : (tensorEdge M N).Normal := by
  intro x
  change coeff₀ (tensorSeries M N x) 0 = x
  induction x using TensorProduct.inductionOn with
  | tmul v w => rw [tensorSeries_tmul, eval_product, E_eval, E_eval]
  | add _ _ hx hy => rw [map_add, coeff_add, hx, hy]

theorem tensorEdge_triangle : (tensorEdge M N).Triangle := by
  have := M.finite
  have := N.finite
  have := M.projective
  have := N.projective
  exact (tensorEdge M N).triangle_of_diff (tensorEdge_normal M N) (tensorD M N)
    (tensorSeries_diff M N)

/-- Paper: Complete Lemma I.3.4.2.3, pp. 94–95. The tensor product connection
obtained by differentiating the tensor product stratification. -/
@[expose] def tensorConnection : F.Connection :=
  Edge.connection (M := ModuleCat.of A(F) (M.M ⊗[A(F)] N.M)) (tensorEdge M N)
    (by
      have := M.finite
      have := N.finite
      exact inferInstanceAs (Module.Finite A(F) (M.M ⊗[A(F)] N.M)))
    (by
      have := M.projective
      have := N.projective
      exact inferInstanceAs (Module.Projective A(F) (M.M ⊗[A(F)] N.M)))
    (tensorEdge_normal M N) (tensorEdge_triangle M N)

theorem tensorConnection_D (i : Fin F.dim) (x : M.M ⊗[A(F)] N.M) :
    (tensorConnection M N).D i x = tensorD M N i x :=
  (tensorEdge M N).op_apply i x

theorem tensorConnection_dilate (i : Fin F.dim) (x : M.M ⊗[A(F)] N.M) :
    (tensorConnection M N).dilate i x = dilateTensor M N i x := by
  let g : M.M ⊗[A(F)] N.M → M.M ⊗[A(F)] N.M := fun y => x + (PowerSeries.X * F.x i) • y
  exact congrArg g (tensorConnection_D M N i x)

/-- Paper: Complete Lemma I.3.4.2.3, pp. 94–95. On pure tensors the whole
Taylor map of the tensor connection is the product of the two Taylor maps. -/
theorem E_tensor (v : M.M) (w : N.M) :
    E (tensorConnection M N) (v ⊗ₜ[A(F)] w) = product (E M v) (E N w) := by
  exact (Edge.recover (M := ModuleCat.of A(F) (M.M ⊗[A(F)] N.M)) (tensorEdge M N)
    (tensorConnection M N).finite (tensorConnection M N).projective
    (tensorEdge_normal M N) (tensorEdge_triangle M N) (v ⊗ₜ[A(F)] w)).trans
    (tensorSeries_tmul M N v w)

end Tensor
end Masullo.ADII.Site.Frame.TaylorEquivalence
