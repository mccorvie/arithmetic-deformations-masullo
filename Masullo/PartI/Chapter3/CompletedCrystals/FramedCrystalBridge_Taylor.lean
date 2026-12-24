module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalBridge_Coordinates
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalBridge_Strat

/-! The symmetric monoidal Taylor equivalence. The inverse tensor constraint
is checked on the entire Taylor series. We reflect the coherence diagrams on
vertex modules and test them on pure tensors in vertex coordinates. -/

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

open ModuleCat TensorProduct
local notation "T(" F "," M ")" => B(F,1) ⊗[A(F)] M
local notation "P(" F "," i "," V ")" => pull (completedDiagonal F) i V
local notation "p(" F "," i ")" =>
  CommRingCat.Hom.hom (CategoryTheory.Functor.map (completedDiagonal F) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
local notation "V(" M ")" => Strat.M (stratify M)

section Tensor
variable (M N : F.Connection)

/-- Vertex coordinates for the product of two stratifications. -/
def pairCoord : (M.M ⊗[A(F)] N.M) ≃ₛₗ[F.vertexIso.symm.toRingHom]
    (V(M) ⊗[B(F,0)] V(N)) :=
  TensorProduct.congr (coord F M.M) (coord F N.M)

theorem pairCoord_tmul (v : M.M) (w : N.M) :
    pairCoord M N (v ⊗ₜ[A(F)] w) = coord F M.M v ⊗ₜ[B(F,0)] coord F N.M w :=
  TensorProduct.congr_tmul _ _ _ _

/-- Identify the tensor of the restricted modules with restriction of the tensor. -/
def tensorVertex : V(M) ⊗ V(N) ≅ V(tensorConnection M N) :=
  LinearEquiv.toModuleIso (show (V(M) ⊗[B(F,0)] V(N)) ≃ₗ[B(F,0)] V(tensorConnection M N) from
    (pairCoord M N).symm.trans (coord F (tensorConnection M N).M))

theorem tensorVertex_apply (x : M.M ⊗[A(F)] N.M) :
    (tensorVertex M N).hom (pairCoord M N x) = coord F (tensorConnection M N).M x :=
  congrArg (coord F (tensorConnection M N).M) ((pairCoord M N).symm_apply_apply x)

theorem tensorVertex_tmul (v : M.M) (w : N.M) :
    (tensorVertex M N).hom (coord F M.M v ⊗ₜ[B(F,0)] coord F N.M w) =
      coord F (tensorConnection M N).M (v ⊗ₜ[A(F)] w) :=
  (congrArg (tensorVertex M N).hom (pairCoord_tmul M N v w).symm).trans
    (tensorVertex_apply M N _)

private theorem split_pt (i : Fin 2) (v : M.M) (w : N.M) :
    (pullTensor F.completedDiagonal V(M) V(N) i).hom
      (pt (M := (tensorConnection M N).M) (V := V(M) ⊗ V(N)) (pairCoord M N) i
        (v ⊗ₜ[A(F)] w)) =
      pt (coord F M.M) i v ⊗ₜ[B(F,1)] pt (coord F N.M) i w := by
  erw [pt_eq, pt_eq, pt_eq, pairCoord_tmul]
  rfl

private theorem scaled_tmul {R : Type} [CommRing R] {X Y Z : ModuleCat.{0} R}
    (f : X ⊗ Y ⟶ Z) (b c : R) (x : X) (y : Y) :
    f ((b • x) ⊗ₜ[R] (c • y)) = (b * c) • f (x ⊗ₜ[R] y) := by
  rw [← smul_tmul', tmul_smul, map_smul, map_smul, smul_smul]

private theorem pair_product (x : T(F,M.M)) (y : T(F,N.M)) :
    (pullTensor F.completedDiagonal V(M) V(N) (0 : Fin 2)).inv
      (asPull (coord F M.M) 1 x ⊗ₜ[B(F,1)] asPull (coord F N.M) 1 y) =
    asPull (M := (tensorConnection M N).M) (V := V(M) ⊗ V(N)) (pairCoord M N) 1
      (product x y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    erw [map_add, add_tmul, map_add, hx, hx', product_add_left, map_add]
  | tmul b v =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      erw [map_add, tmul_add, map_add, hy, hy', product_add_right, map_add]
    | tmul c w =>
      let e := pullTensor F.completedDiagonal V(M) V(N) (0 : Fin 2)
      have h := (congrArg e.inv (split_pt M N 0 v w).symm).trans (CategoryTheory.congr_fun e.hom_inv_id _)
      erw [product_tmul, asPull_tmul, asPull_tmul, asPull_tmul,
        scaled_tmul, h]
      rfl

private theorem pair_map (i : Fin 2) (x : M.M ⊗[A(F)] N.M) :
    pullMap (B := F.completedDiagonal) i (tensorVertex M N).hom
      (pt (M := (tensorConnection M N).M) (V := V(M) ⊗ V(N)) (pairCoord M N) i x) =
      pt (coord F (tensorConnection M N).M) i x :=
  pt_map (M := (tensorConnection M N).M) (V := V(M) ⊗ V(N))
    (pairCoord M N) (coord F (tensorConnection M N).M) i _ id (tensorVertex_apply M N) x

private theorem pair_pull (x : T(F,(M.M ⊗[A(F)] N.M))) :
    pullMap (B := F.completedDiagonal) (0 : Fin 2) (tensorVertex M N).hom
      (asPull (M := (tensorConnection M N).M) (V := V(M) ⊗ V(N)) (pairCoord M N) 1 x) =
      asPull (coord F (tensorConnection M N).M) 1 x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, map_add, hx, hy]; rfl
  | tmul b v => erw [asPull_tmul, asPull_tmul, map_smul, pair_map]; rfl

private theorem product_edge (v : M.M) (w : N.M) :
    (stratify M ⊗ stratify N).σ.ε.hom
      (pt (M := (tensorConnection M N).M) (V := V(M) ⊗ V(N)) (pairCoord M N) 1
        (v ⊗ₜ[A(F)] w)) =
    asPull (M := (tensorConnection M N).M) (V := V(M) ⊗ V(N)) (pairCoord M N) 1
      (product (E M v) (E N w)) := by
  let a := (stratify M).σ.ε.hom
  let b := (stratify N).σ.ε.hom
  let u := (pullTensor F.completedDiagonal V(M) V(N) (0 : Fin 2)).inv
  refine (congrArg (fun z => u ((a ⊗ₘ b) z)) (split_pt M N 1 v w)).trans ?_
  refine (congrArg u ?_).trans (pair_product M N (E M v) (E N w))
  exact congrArg₂ (fun (x : P(F,(0 : Fin 2),V(M))) (y : P(F,(0 : Fin 2),V(N))) =>
    x ⊗ₜ[B(F,1)] y) (coord_edge M v) (coord_edge N w)

/-- Paper: Complete Lemma I.3.4.2.3, pp. 94–95. The vertex tensor comparison
intertwines the two actual Taylor edges by the full series product rule. -/
@[expose] def taylorTensor :
    stratify M ⊗ stratify N ≅ stratify (tensorConnection M N) :=
  Strat.isoMk (tensorVertex M N) (by
    apply pt_ext (M := (tensorConnection M N).M) (V := V(M) ⊗ V(N)) (pairCoord M N)
    intro x
    change M.M ⊗[A(F)] N.M at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => erw [map_add, map_add, map_add, hx, hy]
    | tmul v w =>
      have e := (congrArg (stratify (tensorConnection M N)).σ.ε.hom
        (pair_map M N 1 (v ⊗ₜ[A(F)] w))).trans (coord_edge (tensorConnection M N) _)
      have h := (congrArg (pullMap (B := F.completedDiagonal) (0 : Fin 2) (tensorVertex M N).hom)
        (product_edge M N v w)).trans (pair_pull M N _)
      exact e.trans ((congrArg (asPull (coord F (tensorConnection M N).M) 1)
        (E_tensor M N v w)).trans h.symm))

end Tensor

section Unit
local notation "U(" F ")" => ModuleCat.of A(F) A(F)
local notation "W(" F ")" => ModuleCat.of B(F,0) B(F,0)

/-- The Taylor series of the unit section is the unit section. -/
theorem scalar_E_one (F : Frame) :
    E (scalarConnection F) (1 : A(F)) = (1 : B(F,1)) ⊗ₜ[A(F)] (1 : A(F)) := by
  let e := unitCoord F
  let s := Stratification.unit F.completedDiagonal
  let h := realizes_read (M := U(F)) e s.ε
  exact (Edge.recover (M := U(F)) (readEdge (M := U(F)) e s.ε)
    (inferInstanceAs (Module.Finite A(F) A(F))) (inferInstanceAs (Module.Projective A(F) A(F)))
    ((normal_iff e h).mp s.normalized) ((triangle_iff e h).mp s.cocycle) (1 : A(F))).trans
      (scalarEdge_one (F := F))

def unitVertex (F : Frame) : W(F) ≅ V(scalarConnection F) :=
  LinearEquiv.toModuleIso (show B(F,0) ≃ₗ[B(F,0)] V(scalarConnection F) from
    (unitCoord F).symm.trans (coord F (scalarConnection F).M))

theorem unitVertex_apply (F : Frame) (a : A(F)) :
    (unitVertex F).hom (unitCoord F a) = coord F (scalarConnection F).M a :=
  congrArg (coord F (scalarConnection F).M) ((unitCoord F).symm_apply_apply a)

private theorem unit_pt (i : Fin 2) :
    pullMap (B := F.completedDiagonal) i (unitVertex F).hom
      (pt (M := U(F)) (V := W(F)) (unitCoord F) i (1 : A(F))) =
    pt (coord F (scalarConnection F).M) i (1 : A(F)) :=
  pt_map (M := U(F)) (V := W(F)) (unitCoord F) (coord F (scalarConnection F).M) i _
    id (unitVertex_apply F) (1 : A(F))

private theorem unit_ext {Z : ModuleCat.{0} B(F,1)}
    {f g : P(F,(1 : Fin 2),W(F)) ⟶ Z}
    (h : f (pt (M := U(F)) (V := W(F)) (unitCoord F) 1 (1 : A(F))) =
         g (pt (M := U(F)) (V := W(F)) (unitCoord F) 1 (1 : A(F)))) : f = g := by
  apply pt_ext (M := U(F)) (V := W(F)) (unitCoord F)
  intro v
  have e : (v : A(F)) • (1 : A(F)) = v := mul_one v
  have he := pt_smul (M := U(F)) (V := W(F)) (unitCoord F) (1 : Fin 2) v (1 : A(F))
  erw [e] at he
  rw [he, map_smul, map_smul, h]

/-- The unit of Taylor expansion identifies the canonical unit edge with
the Taylor edge of the scalar connection. -/
@[expose] def taylorUnit (F : Frame) :
    𝟙_ (Strat F.completedDiagonal) ≅ stratify (scalarConnection F) :=
  Strat.isoMk (unitVertex F) (by
    apply unit_ext
    have h := (congrArg (stratify (scalarConnection F)).σ.ε.hom
      (unit_pt (F := F) 1)).trans (coord_edge (scalarConnection F) _)
    erw [scalar_E_one, asPull_tmul, one_smul] at h
    have he : (stratUnitEps F.completedDiagonal).hom
        (pt (M := U(F)) (V := W(F)) (unitCoord F) 1 (1 : A(F))) =
        pt (M := U(F)) (V := W(F)) (unitCoord F) 0 (1 : A(F)) := by
      have h1 : unitCoord F 1 = 1 := map_one F.vertexIso.symm
      rw [pt_eq, pt_eq, h1]
      exact unitEdge_gen
    exact h.trans ((congrArg (pullMap (B := F.completedDiagonal) (0 : Fin 2) (unitVertex F).hom)
      he).trans (unit_pt 0)).symm)

end Unit

section Coherence

private theorem natural_tensor {M N P Q : F.Connection} (f : M ⟶ P) (g : N ⟶ Q) :
    (stratifyMap f ⊗ₘ stratifyMap g) ≫ (taylorTensor P Q).hom =
    (taylorTensor M N).hom ≫ stratifyMap (tensorLinear f g) := by
  apply Strat.Hom.ext
  apply ModuleCat.MonoidalCategory.tensor_ext (M₁ := V(M)) (M₂ := V(N))
  intro x y
  obtain ⟨v,rfl⟩ := (coord F M.M).surjective x
  obtain ⟨w,rfl⟩ := (coord F N.M).surjective y
  have l := (congrArg (tensorVertex P Q).hom
    (congrArg₂ (fun (x : V(P)) (y : V(Q)) => x ⊗ₜ[B(F,0)] y)
      (coord_natural f v) (coord_natural g w))).trans (tensorVertex_tmul P Q _ _)
  have r := (congrArg (stratifyMap (tensorLinear f g)).hom
    (tensorVertex_tmul M N v w)).trans (coord_natural (tensorLinear f g) _)
  exact l.trans r.symm

private theorem assoc_tensor (M N P : F.Connection) :
    (taylorTensor M N).hom ▷ stratify P ≫ (taylorTensor (M ⊗ N) P).hom ≫
      stratifyMap (α_ M N P).hom =
    (α_ (stratify M) (stratify N) (stratify P)).hom ≫ stratify M ◁ (taylorTensor N P).hom ≫
      (taylorTensor M (N ⊗ P)).hom := by
  apply Strat.Hom.ext
  apply ModuleCat.MonoidalCategory.tensor_ext₃' (M₁ := V(M)) (M₂ := V(N)) (M₃ := V(P))
  intro x y z
  obtain ⟨v,rfl⟩ := (coord F M.M).surjective x
  obtain ⟨w,rfl⟩ := (coord F N.M).surjective y
  obtain ⟨u,rfl⟩ := (coord F P.M).surjective z
  have l := (congrArg (fun t : V(tensorConnection M N) =>
    (tensorVertex (M ⊗ N) P).hom (t ⊗ₜ[B(F,0)] coord F P.M u))
    (tensorVertex_tmul M N v w)).trans (tensorVertex_tmul (M ⊗ N) P _ _)
  have a := (congrArg (stratifyMap (α_ M N P).hom).hom l).trans
    (coord_natural (α_ M N P).hom _)
  have r := (congrArg (fun t : V(tensorConnection N P) =>
    (tensorVertex M (N ⊗ P)).hom (coord F M.M v ⊗ₜ[B(F,0)] t))
    (tensorVertex_tmul N P w u)).trans (tensorVertex_tmul M (N ⊗ P) _ _)
  exact a.trans r.symm

private theorem left_tensor (M : F.Connection) :
    (λ_ (stratify M)).hom = (taylorUnit F).hom ▷ stratify M ≫
      (taylorTensor (scalarConnection F) M).hom ≫ stratifyMap (λ_ M).hom := by
  apply Strat.Hom.ext
  apply ModuleCat.MonoidalCategory.tensor_ext (M₁ := 𝟙_ _) (M₂ := V(M))
  intro x y
  obtain ⟨a,rfl⟩ := (unitCoord F).surjective x
  obtain ⟨v,rfl⟩ := (coord F M.M).surjective y
  have r := (congrArg (fun t : V(scalarConnection F) =>
    (tensorVertex (scalarConnection F) M).hom (t ⊗ₜ[B(F,0)] coord F M.M v))
    (unitVertex_apply F a)).trans (tensorVertex_tmul (scalarConnection F) M _ _)
  exact (map_smulₛₗ (coord F M.M) a v).symm.trans
    ((congrArg (stratifyMap (λ_ M).hom).hom r).trans (coord_natural (λ_ M).hom _)).symm

private theorem right_tensor (M : F.Connection) :
    (ρ_ (stratify M)).hom = stratify M ◁ (taylorUnit F).hom ≫
      (taylorTensor M (scalarConnection F)).hom ≫ stratifyMap (ρ_ M).hom := by
  apply Strat.Hom.ext
  apply ModuleCat.MonoidalCategory.tensor_ext (M₁ := V(M)) (M₂ := 𝟙_ _)
  intro x y
  obtain ⟨v,rfl⟩ := (coord F M.M).surjective x
  obtain ⟨a,rfl⟩ := (unitCoord F).surjective y
  have r := (congrArg (fun t : V(scalarConnection F) =>
    (tensorVertex M (scalarConnection F)).hom (coord F M.M v ⊗ₜ[B(F,0)] t))
    (unitVertex_apply F a)).trans (tensorVertex_tmul M (scalarConnection F) _ _)
  exact (map_smulₛₗ (coord F M.M) a v).symm.trans
    ((congrArg (stratifyMap (ρ_ M).hom).hom r).trans (coord_natural (ρ_ M).hom _)).symm

private theorem comm_tensor (M N : F.Connection) :
    (taylorTensor M N).hom ≫ stratifyMap (β_ M N).hom =
    (β_ (stratify M) (stratify N)).hom ≫ (taylorTensor N M).hom := by
  apply Strat.Hom.ext
  apply ModuleCat.MonoidalCategory.tensor_ext (M₁ := V(M)) (M₂ := V(N))
  intro x y
  obtain ⟨v,rfl⟩ := (coord F M.M).surjective x
  obtain ⟨w,rfl⟩ := (coord F N.M).surjective y
  have h := (congrArg (stratifyMap (β_ M N).hom).hom
    (tensorVertex_tmul M N v w)).trans (coord_natural (β_ M N).hom _)
  exact h.trans (tensorVertex_tmul N M w v).symm

end Coherence

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 97. Taylor expansion
is strong monoidal for the tensor connection and the scalar connection. -/
instance taylorInverseMonoidal (F : Frame) : (taylorEquiv F).inverse.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := taylorUnit F
    μIso := taylorTensor
    μIso_hom_natural_left f X := by exact natural_tensor f (𝟙 X)
    μIso_hom_natural_right X f := by exact natural_tensor (𝟙 X) f
    associativity := by exact FrameChange.assoc_tensor
    left_unitality := by exact left_tensor
    right_unitality := by exact right_tensor }

instance taylorInverseBraided (F : Frame) : (taylorEquiv F).inverse.Braided where
  braided := by exact comm_tensor

instance taylorBraided (F : Frame) : (taylorEquiv F).functor.Braided :=
  forwardBraided (taylorEquiv F)

instance taylorIsMonoidal (F : Frame) : (taylorEquiv F).IsMonoidal :=
  monoidal_of_inverse (taylorEquiv F)

end Masullo.Complete.Crystals.FrameChange
