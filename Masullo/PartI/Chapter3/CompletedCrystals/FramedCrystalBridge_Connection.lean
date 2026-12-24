module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorEquivalence

/-! The symmetric tensor structure on framed connections. The unit is
obtained from the canonical unit edge by the Taylor coefficient theorem. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FrameChange
open CategoryTheory Masullo.ADII.Site Masullo.ADII.Site.Lifting
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence
open scoped Simplicial TensorProduct NewtonTensor
open MonoidalCategory
local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (CategoryTheory.Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
variable {F : Frame}

section Unit

@[expose] def unitCoord (F : Frame) :
    A(F) ≃ₛₗ[F.vertexIso.symm.toRingHom] B(F,0) where
  toFun := F.vertexIso.symm
  invFun := F.vertexIso
  left_inv := F.vertexIso.apply_symm_apply
  right_inv := F.vertexIso.symm_apply_apply
  map_add' := map_add _
  map_smul' := map_mul _

local notation "U(" F ")" => ModuleCat.of A(F) A(F)
local notation "L(" F ")" => readEdge (F := F) (M := U(F)) (V := ModuleCat.of B(F,0) B(F,0))
  (unitCoord F) (stratUnitEps (completedDiagonal F))

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The connection on the scalar ring. -/
@[expose] def scalarConnection (F : Frame) : F.Connection :=
  let e := unitCoord F
  let s := Stratification.unit F.completedDiagonal
  let h := realizes_read (M := U(F)) e s.ε
  Edge.connection (M := U(F)) L(F) (inferInstanceAs (Module.Finite A(F) A(F)))
    (inferInstanceAs (Module.Projective A(F) A(F)))
    ((normal_iff e h).mp s.normalized) ((triangle_iff e h).mp s.cocycle)

theorem unitEdge_gen {B : SimplexCategory ⥤ CommRingCat.{0}} :
    (stratUnitEps B).hom (gen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
      (M := 𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) (1 : B.obj ⦋0⦌)) =
      gen (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom
        (M := 𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) (1 : B.obj ⦋0⦌) := by
  have he {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) :
      Functor.OplaxMonoidal.η (ModuleCat.extendScalars p)
        (gen p (M := 𝟙_ (ModuleCat.{0} R)) (1 : R)) = (1 : S) := by
    let := p.toAlgebra
    exact (TensorProduct.AlgebraTensorModule.rid_tmul S (1 : R) (1 : S)).trans (one_smul _ _)
  exact congrArg (pullUnit B (0 : Fin 2)).inv (he _)

theorem scalarEdge_one : L(F).val (1 : A(F)) = (1 : B(F,1)) ⊗ₜ[A(F)] (1 : A(F)) := by
  apply (asPull (M := U(F)) (V := 𝟙_ (ModuleCat.{0} B(F,0))) (unitCoord F) 1).injective
  rw [← realizes_read, asPull_tmul, one_smul, pt_eq, pt_eq]
  have h : unitCoord F 1 = 1 := map_one F.vertexIso.symm
  rw [h]
  exact unitEdge_gen

theorem scalarConnection_D (i : Fin F.dim) (a : A(F)) :
    (scalarConnection F).D i a = F.partialOp i a := by
  have h : (scalarConnection F).D i (1 : A(F)) = (0 : A(F)) := by
    have hd : F.lastD 0 i 1 = 0 := by
      simpa only [map_one] using F.lastD_anchor 0 i 1
    change L(F).op i (1 : A(F)) = (0 : A(F))
    rw [Edge.op_apply, scalarEdge_one, diff_tmul, hd, TensorProduct.zero_tmul, coeff_zero]
  have e := (scalarConnection F).leibniz i a (1 : A(F))
  let d : A(F) →+ A(F) := (scalarConnection F).D i
  change d (a * 1) = F.partialOp i a * 1 + F.shift i a * d 1 at e
  have hz : d 1 = 0 := h
  rw [mul_one, mul_one, hz, mul_zero, add_zero] at e
  exact e

end Unit

section Constraints

private theorem map_tensorD {M N P Q : F.Connection} (f : M ⟶ P) (g : N ⟶ Q)
    (i : Fin F.dim) (x : M.M ⊗[A(F)] N.M) :
    TensorProduct.map f.linear.hom g.linear.hom (tensorD M N i x) =
      tensorD P Q i (TensorProduct.map f.linear.hom g.linear.hom x) := by
  have hf : ∀ v, f.linear.hom (M.D i v) = P.D i (f.linear.hom v) := f.horizontal i
  have hg : ∀ v, g.linear.hom (N.D i v) = Q.D i (g.linear.hom v) := g.horizontal i
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [tensorD_tmul, map_add, map_smul, TensorProduct.map_tmul, hf, hg]
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]

private theorem comm_tensorD (M N : F.Connection) (i : Fin F.dim) (x : M.M ⊗[A(F)] N.M) :
    TensorProduct.comm A(F) M.M N.M (tensorD M N i x) =
      tensorD N M i (TensorProduct.comm A(F) M.M N.M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [tensorD_tmul, map_add, map_smul, TensorProduct.comm_tmul]
    rw [add_comm (w ⊗ₜ[A(F)] M.D i v)]
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]

private theorem assoc_tensorD (M N P : F.Connection) (i : Fin F.dim)
    (x : (M.M ⊗[A(F)] N.M) ⊗[A(F)] P.M) :
    TensorProduct.assoc A(F) M.M N.M P.M (tensorD (tensorConnection M N) P i x) =
      tensorD M (tensorConnection N P) i (TensorProduct.assoc A(F) M.M N.M P.M x) := by
  let L : ((M.M ⊗[A(F)] N.M) ⊗[A(F)] P.M) →+ ((M.M ⊗[A(F)] N.M) ⊗[A(F)] P.M) :=
    tensorD (tensorConnection M N) P i
  let R : (M.M ⊗[A(F)] (N.M ⊗[A(F)] P.M)) →+ (M.M ⊗[A(F)] (N.M ⊗[A(F)] P.M)) :=
    tensorD M (tensorConnection N P) i
  let c := PowerSeries.X * F.x i
  have hl (v : M.M ⊗[A(F)] N.M) (w : P.M) :
      L (v ⊗ₜ[A(F)] w) = tensorD M N i v ⊗ₜ[A(F)] w + v ⊗ₜ[A(F)] P.D i w +
        c • (tensorD M N i v ⊗ₜ[A(F)] P.D i w) := by
    have h := tensorD_tmul (tensorConnection M N) P v w i
    erw [tensorConnection_D] at h
    exact h
  have hr (v : M.M) (w : N.M ⊗[A(F)] P.M) :
      R (v ⊗ₜ[A(F)] w) = M.D i v ⊗ₜ[A(F)] w + v ⊗ₜ[A(F)] tensorD N P i w +
        c • (M.D i v ⊗ₜ[A(F)] tensorD N P i w) := by
    have h := tensorD_tmul M (tensorConnection N P) v w i
    erw [tensorConnection_D] at h
    exact h
  change TensorProduct.assoc A(F) M.M N.M P.M (L x) =
    R (TensorProduct.assoc A(F) M.M N.M P.M x)
  induction x using TensorProduct.inductionOn with
  | tmul y u =>
    induction y using TensorProduct.inductionOn with
    | tmul v w =>
      rw [hl, TensorProduct.assoc_tmul, hr, tensorD_tmul, tensorD_tmul]
      simp only [c, TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_add, map_smul, TensorProduct.assoc_tmul, smul_add]
      abel
    | add y z hy hz =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hy, hz]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem lid_tensorD (M : F.Connection) (i : Fin F.dim) (x : A(F) ⊗[A(F)] M.M) :
    TensorProduct.lid A(F) M.M (tensorD (scalarConnection F) M i x) =
      M.D i (TensorProduct.lid A(F) M.M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f v =>
    erw [tensorD_tmul, scalarConnection_D, map_add, map_add, map_smul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, M.leibniz,
      smul_smul, F.partial_spec, sub_smul]
    abel
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]

private theorem rid_tensorD (M : F.Connection) (i : Fin F.dim) (x : M.M ⊗[A(F)] A(F)) :
    TensorProduct.rid A(F) M.M (tensorD M (scalarConnection F) i x) =
      M.D i (TensorProduct.rid A(F) M.M x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v f =>
    erw [tensorD_tmul, scalarConnection_D, map_add, map_add, map_smul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, M.leibniz,
      smul_smul, F.partial_spec, sub_smul]
    abel
  | add x y hx hy => erw [map_add, map_add, map_add, map_add, hx, hy]

end Constraints

@[expose] def connIso {X Y : F.Connection} (e : X.M ≃ₗ[A(F)] Y.M)
    (he : ∀ i v, e (X.D i v) = Y.D i (e v)) : X ≅ Y where
  hom := ⟨ModuleCat.ofHom e.toLinearMap, he⟩
  inv := ⟨ModuleCat.ofHom e.symm.toLinearMap, fun i v => e.injective (by
    change e (e.symm (Y.D i v)) = e (X.D i (e.symm v))
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])⟩
  hom_inv_id := Connection.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun v => e.symm_apply_apply v))
  inv_hom_id := Connection.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun v => e.apply_symm_apply v))

@[expose] def tensorLinear {X Y Z W : F.Connection} (f : X ⟶ Y) (g : Z ⟶ W) :
    tensorConnection X Z ⟶ tensorConnection Y W :=
  ⟨f.linear ⊗ₘ g.linear, by
    intro i v
    erw [tensorConnection_D, tensorConnection_D]
    exact map_tensorD f g i v⟩

instance connectionMonoidalStruct : MonoidalCategoryStruct F.Connection where
  tensorObj := tensorConnection
  whiskerLeft X _ _ f := tensorLinear (𝟙 X) f
  whiskerRight f Z := tensorLinear f (𝟙 Z)
  tensorHom := tensorLinear
  tensorUnit := scalarConnection F
  associator X Y Z := connIso (TensorProduct.assoc A(F) X.M Y.M Z.M) (by
      intro i v
      erw [tensorConnection_D, tensorConnection_D]
      exact assoc_tensorD X Y Z i v)
  leftUnitor X := connIso (TensorProduct.lid A(F) X.M) (by
    intro i v
    erw [tensorConnection_D]
    exact lid_tensorD X i v)
  rightUnitor X := connIso (TensorProduct.rid A(F) X.M) (by
    intro i v
    erw [tensorConnection_D]
    exact rid_tensorD X i v)

instance faithfulConnection : (forgetConnection F).Faithful where
  map_injective h := Connection.Hom.ext h

@[expose] def inducingData (F : Frame) : Monoidal.InducingFunctorData (forgetConnection F) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ {_ _} _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance connectionMonoidal : MonoidalCategory F.Connection :=
  Monoidal.induced (forgetConnection F) (inducingData F)

instance connectionForgetMonoidal : (forgetConnection F).Monoidal :=
  Monoidal.fromInducedMonoidal _ (inducingData F)

instance connectionBraided : BraidedCategory F.Connection :=
  BraidedCategory.ofFaithful (forgetConnection F)
    (fun X Y => connIso (TensorProduct.comm A(F) X.M Y.M) (by
      intro i v
      erw [tensorConnection_D, tensorConnection_D]
      exact comm_tensorD X Y i v))
    (fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

instance connectionForgetBraided : (forgetConnection F).Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance connectionSymmetric : SymmetricCategory F.Connection :=
  SymmetricCategory.ofFaithful (forgetConnection F)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 97. The symmetric tensor
structure has the specified dilation on pure tensors. -/
@[expose] def framedTensor (F : Frame) : TensorStructure F where
  monoidal := connectionMonoidal
  symmetric := connectionSymmetric
  braided := connectionForgetBraided
  on_tensors M N i v w := (tensorConnection_dilate M N i (v ⊗ₜ[A(F)] w)).trans (tensor_dilate M N v w i)

end Masullo.Complete.Crystals.FrameChange
