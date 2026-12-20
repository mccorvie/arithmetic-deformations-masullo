module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_LineBar
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.Homotopy

/-! # Normal vertices and change of tangent coordinates

Complete Proposition I.2.3.3.2, pp. 66–67. The free normal coordinates
at the vertices admit the algebraic prism homotopy. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation.LineDescent.Bar
open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial
open MvPolynomial
open Masullo.ADII.Hab.TangentNerve (path path_zero path_step)

section Vertices
variable {k : Type} [CommRing k] (R : Type) [CommRing R] [Algebra k R]
local notation "P[" n "]" => MvPolynomial (Fin n) R
local notation "N[" n "]" => MvPolynomial (Fin (n+1)) P[n]

/-- The extra normal coordinate is attached to each vertex, whereas the
bar variables belong to edges. -/
@[expose] def normalSelect {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) : N[n] →ₐ[k] N[m] :=
  ((rename α).restrictScalars k).comp (mapAlgHom ((select R α).restrictScalars k))

theorem normalSelect_C {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (a : P[n]) :
    normalSelect (k := k) R α (C a) = C (select R α a) := by
  simp only [normalSelect, AlgHom.comp_apply, mapAlgHom_apply, map_C, AlgHom.restrictScalars_apply,
    AlgHom.coe_toRingHom, rename_C]

theorem normalSelect_X {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (i : Fin (n+1)) :
    normalSelect (k := k) R α (MvPolynomial.X i) = MvPolynomial.X (α i) := by
  simp only [normalSelect, AlgHom.comp_apply, mapAlgHom_apply, map_X, AlgHom.restrictScalars_apply, rename_X]

theorem normalSelect_id (n : ℕ) : normalSelect (k := k) R (id : Fin (n+1) → Fin (n+1)) = AlgHom.id k _ := by
  apply AlgHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => rw [normalSelect_C, select_id, AlgHom.id_apply, AlgHom.id_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, normalSelect_X, ha, id_eq]; rfl

theorem normalSelect_comp {n m l : ℕ} (α : Fin (n+1) → Fin (m+1)) (β : Fin (m+1) → Fin (l+1)) :
    (normalSelect (k := k) R β).comp (normalSelect (k := k) R α) = normalSelect (k := k) R (β ∘ α) := by
  apply AlgHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [AlgHom.comp_apply, normalSelect_C, normalSelect_C, normalSelect_C, ← AlgHom.comp_apply, select_comp]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, ha, AlgHom.comp_apply, normalSelect_X, Function.comp_apply]

/-- The cochains with a free normal coordinate at every vertex. -/
@[expose] def normalDiagram : CosimplicialObject (ModuleCat.{0} k) where
  obj a := ModuleCat.of k (N[a.len])
  map f := ModuleCat.ofHom (normalSelect (k := k) R f.toOrderHom).toLinearMap
  map_id a := ModuleCat.hom_ext (LinearMap.ext fun x => DFunLike.congr_fun (normalSelect_id R a.len) x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => (DFunLike.congr_fun
    (normalSelect_comp R f.toOrderHom g.toOrderHom) x).symm)

/-- Include the cochains that are independent of the normal vertices. -/
@[expose] def normalIncl : diagram k R ⟶ normalDiagram (k := k) R where
  app a := ModuleCat.ofHom (IsScalarTower.toAlgHom k P[a.len] N[a.len]).toLinearMap
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x => (normalSelect_C R f.toOrderHom x).symm)

/-- Set every normal coordinate to zero. -/
@[expose] def normalRetr : normalDiagram (k := k) R ⟶ diagram k R where
  app a := ModuleCat.ofHom (({ constantCoeff with commutes' := fun r => constantCoeff_C _ r } : N[a.len] →ₐ[P[a.len]] P[a.len]).restrictScalars k).toLinearMap
  naturality _ _ f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change constantCoeff (normalSelect (k := k) R f.toOrderHom x) = select R f.toOrderHom (constantCoeff x)
    induction x using MvPolynomial.induction_on with
    | C a => rw [normalSelect_C, constantCoeff_C, constantCoeff_C]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha => simp only [map_mul, normalSelect_X, constantCoeff_X, mul_zero, map_zero]

theorem normalSplit : normalIncl (k := k) R ≫ normalRetr (k := k) R = 𝟙 (diagram k R) := by
  apply NatTrans.ext
  funext a
  exact ModuleCat.hom_ext (LinearMap.ext fun x => constantCoeff_C (Fin (a.len+1)) (show P[a.len] from x))

end Vertices

section Shifts
variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
local notation "P[" R "," n "]" => MvPolynomial (Fin n) R
local notation "N[" n "]" => MvPolynomial (Fin (n+1)) P[S,n]
variable (f : R →ₐ[k] S) (c : S)

private def offset {n : ℕ} (v : Fin (n+1)) (b : Bool) : N[n] :=
  if b then MvPolynomial.X v else 0

/-- The oriented difference after choosing whether to add the normal
coordinate at each of its two endpoints. -/
def mixedEdge {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (ε : Fin (n+1) → Bool) (a b : Fin (n+1)) : N[m] :=
  C (C c * edge S (α a) (α b)) + offset (α b) (ε b) - offset (α a) (ε a)

theorem mixedEdge_self {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (ε : Fin (n+1) → Bool) (a : Fin (n+1)) :
    mixedEdge c α ε a a = 0 := by simp only [mixedEdge, edge_self, mul_zero, map_zero, zero_add, sub_self]

theorem mixedEdge_trans {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (ε : Fin (n+1) → Bool) (a b d : Fin (n+1)) :
    mixedEdge c α ε a b + mixedEdge c α ε b d = mixedEdge c α ε a d := by
  rw [mixedEdge, mixedEdge, mixedEdge, ← edge_trans S (α a) (α b) (α d), mul_add, map_add]
  abel

/-- Substitution with a separate choice of normal offset for every vertex. -/
def mixed (n m : ℕ) (α : Fin (n+1) → Fin (m+1)) (ε : Fin (n+1) → Bool) : P[R,n] →ₐ[k] N[m] :=
  ((aeval (fun i => mixedEdge c α ε i.castSucc i.succ)).restrictScalars k).comp (mapAlgHom f)

theorem mixed_X {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (ε : Fin (n+1) → Bool) (i : Fin n) :
    mixed f c n m α ε (MvPolynomial.X i) = mixedEdge c α ε i.castSucc i.succ := by
  simp only [mixed, AlgHom.comp_apply, mapAlgHom_apply, map_X, AlgHom.restrictScalars_apply, aeval_X]

theorem mixed_C {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (ε : Fin (n+1) → Bool) (a : R) :
    mixed f c n m α ε (C a) = C (C (f a)) := by
  simp only [mixed, AlgHom.comp_apply, mapAlgHom_apply, map_C, AlgHom.restrictScalars_apply, aeval_C,
    AlgHom.coe_toRingHom, IsScalarTower.algebraMap_apply S P[S,m] N[m], MvPolynomial.algebraMap_eq]

theorem mixed_edge {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (ε : Fin (n+1) → Bool) (a b : Fin (n+1)) :
    mixed f c n m α ε (edge R a b) = mixedEdge c α ε a b := by
  have h (a : Fin (n+1)) : mixed f c n m α ε (path 0 MvPolynomial.X a) = mixedEdge c α ε 0 a := by
    induction a using Fin.induction with
    | zero => rw [path_zero, map_zero, mixedEdge_self]
    | succ i ih => rw [path_step, map_add, ih, mixed_X, mixedEdge_trans]
  rw [edge, map_sub, h, h, ← add_sub_cancel_left (mixedEdge c α ε 0 a) (mixedEdge c α ε a b),
    mixedEdge_trans]

private theorem normalSelect_offset {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (v : Fin (n+1)) (b : Bool) :
    normalSelect (k := k) S α (offset v b) = offset (α v) b := by
  cases b <;> simp only [offset, Bool.false_eq_true, ite_false, map_zero, ite_true, normalSelect_X]

theorem mixed_pre {l n m : ℕ} (α : Fin (l+1) → Fin (n+1)) (β : Fin (n+1) → Fin (m+1))
    (ε : Fin (n+1) → Bool) (p : P[R,l]) :
    mixed f c n m β ε (select R α p) = mixed f c l m (β ∘ α) (ε ∘ α) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [select_C, mixed_C, mixed_C]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, select_X, mixed_edge, mixed_X, ha]; rfl

theorem mixed_post {l n m : ℕ} (α : Fin (l+1) → Fin (n+1)) (β : Fin (n+1) → Fin (m+1))
    (ε : Fin (l+1) → Bool) (p : P[R,l]) :
    normalSelect (k := k) S β (mixed f c l n α ε p) = mixed f c l m (β ∘ α) ε p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [mixed_C, normalSelect_C, select_C, mixed_C]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha =>
    simp only [map_mul, mixed_X, ha, mixedEdge, map_sub, map_add, normalSelect_C, select_C,
      select_edge, normalSelect_offset, Function.comp_apply]

private def action {n m : ℕ} (α : Fin (n+1) → Fin (m+1)) (ε : Fin (n+1) → Bool) :
    (diagram k R).obj ⦋n⦌ ⟶ (normalDiagram (k := k) S).obj ⦋m⦌ := ModuleCat.ofHom (mixed f c n m α ε).toLinearMap

/-- Translate the edges by the differences of normal coordinates if requested. -/
def along (b : Bool) : diagram k R ⟶ normalDiagram (k := k) S where
  app _ := action f c id (fun _ => b)
  naturality _ _ θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (mixed_pre f c θ.toOrderHom id (fun _ => b) x).trans
      (mixed_post f c id θ.toOrderHom (fun _ => b) x).symm


private def cut {n : ℕ} (j : Fin (n+1)) (p q : Bool) (i : Fin (n+2)) : Bool :=
  if i ≤ j.castSucc then p else q

private def prismMap {n : ℕ} (p q : Bool) (j : Fin (n+1)) :
    (diagram k R).obj ⦋n+1⦌ ⟶ (normalDiagram (k := k) S).obj ⦋n⦌ :=
  action f c j.predAbove (cut j p q)

private theorem pre_prism {m n : ℕ} (p q : Bool) (j : Fin (n+1))
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n+1⦌) :
    (diagram k R).map θ ≫ prismMap f c p q j =
      action f c (j.predAbove ∘ θ.toOrderHom) (fun i => cut j p q (θ.toOrderHom i)) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => mixed_pre f c θ.toOrderHom j.predAbove (cut j p q) x)

private theorem post_prism {m n : ℕ} (p q : Bool) (j : Fin (n+1))
    (θ : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) :
    prismMap f c p q j ≫ (normalDiagram (k := k) S).map θ =
      action f c (θ.toOrderHom ∘ j.predAbove) (cut j p q) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => mixed_post f c j.predAbove θ.toOrderHom (cut j p q) x)

private theorem pred_val {n : ℕ} (j : Fin (n+1)) (i : Fin (n+2)) :
    (j.predAbove i).val = if j.val < i.val then i.val - 1 else i.val := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred]
  split_ifs <;> omega

private theorem succ_val {n : ℕ} (j : Fin (n+2)) (i : Fin (n+1)) :
    (j.succAbove i).val = if i.val < j.val then i.val else i.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

private theorem delta_val {n : ℕ} (j : Fin (n+2)) (i : Fin (n+1)) :
    ((SimplexCategory.δ j).toOrderHom i).val = if i.val < j.val then i.val else i.val + 1 :=
  succ_val j i

private theorem sigma_val {n : ℕ} (j : Fin (n+1)) (i : Fin (n+2)) :
    ((SimplexCategory.σ j).toOrderHom i).val = if j.val < i.val then i.val - 1 else i.val :=
  pred_val j i

private theorem cut_eq {n : ℕ} (j : Fin (n+1)) (p q : Bool) (i : Fin (n+2)) :
    cut j p q i = if i.val ≤ j.val then p else q := by rfl

/-- The simplicial homotopy on opposite modules. Duplicate the slot indexed by `j`,
applying the first lift through `j` and the second lift afterwards. -/
private def interpolate (p q : Bool) :
    SimplicialObject.Homotopy (NatTrans.op (along f c p)) (NatTrans.op (along f c q)) where
  h j := (prismMap f c p q j).op
  h_zero_comp_δ_zero n := by
    change ((diagram k R).map (SimplexCategory.δ 0) ≫ prismMap f c p q 0).op = ((along f c q).app ⦋n⦌).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism]
    change action f c _ _ = action f c (n := n) (m := n) id (fun _ => q)
    congr 1
  h_last_comp_δ_last n := by
    change ((diagram k R).map (SimplexCategory.δ (Fin.last (n+1))) ≫ prismMap f c p q (Fin.last n)).op =
      ((along f c p).app ⦋n⦌).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism]
    change action f c _ _ = action f c (n := n) (m := n) id (fun _ => p)
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, id_eq, pred_val, delta_val]
      simp only [Fin.val_last] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, delta_val]
      simp only [Fin.val_last] at *
      split_ifs <;> first | rfl | omega
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    change ((diagram k R).map (SimplexCategory.δ i.castSucc) ≫ prismMap f c p q j.succ).op =
      (prismMap f c p q j ≫ (normalDiagram (k := k) S).map (SimplexCategory.δ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> first | rfl | omega
  h_succ_comp_δ_castSucc_succ j := by
    change ((diagram k R).map (SimplexCategory.δ j.castSucc.succ) ≫ prismMap f c p q j.succ).op =
      ((diagram k R).map (SimplexCategory.δ j.castSucc.succ) ≫ prismMap f c p q j.castSucc).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, pre_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      split_ifs <;> first | rfl | omega
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    change ((diagram k R).map (SimplexCategory.δ i.succ) ≫ prismMap f c p q j.castSucc).op =
      (prismMap f c p q j ≫ (normalDiagram (k := k) S).map (SimplexCategory.δ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, delta_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.lt_def] at *
      split_ifs <;> first | rfl | omega
  h_comp_σ_castSucc_of_le i j hij := by
    change ((diagram k R).map (SimplexCategory.σ i.castSucc) ≫ prismMap f c p q j).op =
      (prismMap f c p q j.succ ≫ (normalDiagram (k := k) S).map (SimplexCategory.σ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, sigma_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, sigma_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> first | rfl | omega
  h_comp_σ_succ_of_lt i j hji := by
    change ((diagram k R).map (SimplexCategory.σ i.succ) ≫ prismMap f c p q j).op =
      (prismMap f c p q j.castSucc ≫ (normalDiagram (k := k) S).map (SimplexCategory.σ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    congr 1
    · funext i'
      apply Fin.ext
      simp only [Function.comp_apply, pred_val, sigma_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> omega
    · funext i'
      simp only [cut_eq, sigma_val]
      simp only [Fin.val_castSucc, Fin.val_succ, Fin.le_def] at *
      split_ifs <;> first | rfl | omega

private def unopIso (X : CosimplicialObject (ModuleCat.{0} k)) :
    (alternatingCofaceMapComplex _).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)

section
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat k)

def homotopic (p q : Bool) :
    Homotopy ((Alt).map (along f c p)) ((Alt).map (along f c q)) := by
  let e := unopIso (diagram k R)
  let e' := unopIso (normalDiagram (k := k) S)
  let H := (((interpolate f c p q).toChainHomotopy.unop).compLeft e.hom).compRight e'.inv
  refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
  · ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  · ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

end

theorem along_apply (b : Bool) (n : ℕ) (p : MvPolynomial (Fin n) R) :
    (along f c b).app ⦋n⦌ p = mixed f c n n id (fun _ => b) p := by rfl

theorem mixed_false_X (n : ℕ) (i : Fin n) : mixed f c n n id (fun _ => false) (MvPolynomial.X i) =
    C (C c * MvPolynomial.X i) := by
  simp only [mixed_X, mixedEdge, offset, Bool.false_eq_true, ite_false, add_zero, sub_zero, id_eq, edge_adjacent]

theorem mixed_true_X (n : ℕ) (i : Fin n) : mixed f c n n id (fun _ => true) (MvPolynomial.X i) =
    C (C c * MvPolynomial.X i) + MvPolynomial.X i.succ - MvPolynomial.X i.castSucc := by
  simp only [mixed_X, mixedEdge, offset, ite_true, id_eq, edge_adjacent]

/-- The zero-offset lift is the ordinary pullback followed by inclusion. -/
theorem along_false : along f c false = pullNat f c ≫ normalIncl (k := k) S := by
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change mixed f c a.len a.len id (fun _ => false) x = C (pullAlg f c a.len x)
  induction x using MvPolynomial.induction_on with
  | C r => rw [mixed_C, pullAlg_C]
  | add u v hu hv => simp only [map_add, hu, hv]
  | mul_X u i hu =>
    simp only [map_mul, hu, mixed_X, mixedEdge, offset, Bool.false_eq_true, ite_false,
      add_zero, sub_zero, id_eq, edge_adjacent, pullAlg_X]

end Shifts
end Masullo.Complete.Globalisation.LineDescent.Bar
