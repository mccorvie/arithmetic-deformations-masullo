module
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.Homotopy
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Frobenius_Slots_Imports

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

universe u v

namespace Masullo.PartII.Chapter3.EtaleRestriction.Fractions

/-- Objects with the universal property of finite nonempty coproducts of their degree-zero
object. Only the indicated coproducts are required in the category. -/
public structure SlotSystem (C : Type u) [Category.{v} C] where
  obj : ℕ → C
  slot : ∀ n, Fin (n+1) → (obj 0 ⟶ obj n)
  universal : ∀ n (Z : C) (s : Fin (n+1) → (obj 0 ⟶ Z)),
    ∃! m : obj n ⟶ Z, ∀ j, slot n j ≫ m = s j

namespace SlotSystem
section
variable {C : Type u} [Category.{v} C]
  {F G H : SlotSystem C} {m n l : ℕ}

/-- The slot inclusions jointly determine a morphism out of the coproduct. -/
private theorem hom_ext {Z : C} {a b : F.obj m ⟶ Z}
    (h : ∀ j, F.slot m j ≫ a = F.slot m j ≫ b) : a = b :=
  (F.universal m Z (fun j => F.slot m j ≫ b)).unique h (fun _ => rfl)

/-- Apply one morphism to each slot, with a specified destination slot. -/
public def slots (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → (F.obj 0 ⟶ G.obj 0)) :
    F.obj m ⟶ G.obj n :=
  (F.universal m _ (fun j => p j ≫ G.slot n (u j))).exists.choose

/-- The effect of a substitution on each coproduct inclusion. -/
public theorem slot_slots (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → (F.obj 0 ⟶ G.obj 0))
    (j : Fin (m+1)) : F.slot m j ≫ slots u p = p j ≫ G.slot n (u j) :=
  (F.universal m _ _).exists.choose_spec j

private theorem slots_comp (u : Fin (m+1) → Fin (n+1)) (p : Fin (m+1) → (F.obj 0 ⟶ G.obj 0))
    (v : Fin (n+1) → Fin (l+1)) (q : Fin (n+1) → (G.obj 0 ⟶ H.obj 0)) :
    slots u p ≫ slots v q = slots (v ∘ u) (fun j => p j ≫ q (u j)) := by
  apply hom_ext
  intro j
  rw [← Category.assoc, slot_slots, Category.assoc, slot_slots, slot_slots, Category.assoc]
  rfl

private theorem slots_id (F : SlotSystem C) (m : ℕ) :
    slots (m := m) id (fun _ => 𝟙 (F.obj 0)) = 𝟙 (F.obj m) := by
  apply hom_ext
  intro j
  rw [slot_slots, Category.id_comp, Category.comp_id]
  rfl

section
variable {D : Type*} [Category* D] (T : C ⥤ D)

/-- Form the cosimplicial coproduct diagram and apply the indicated functor. -/
@[expose] public def diagram (F : SlotSystem C) : CosimplicialObject D where
  obj a := T.obj (F.obj a.len)
  map θ := T.map (slots θ.toOrderHom (fun _ => 𝟙 (F.obj 0)))
  map_id a := by exact (congrArg T.map (slots_id F a.len)).trans (T.map_id _)
  map_comp f g := by
    rw [← T.map_comp, slots_comp]
    simp only [Category.id_comp]
    rfl

/-- Apply a single morphism to every slot of the coproduct diagram. -/
@[expose] public def along (p : F.obj 0 ⟶ G.obj 0) : diagram T F ⟶ diagram T G where
  app _ := T.map (slots id (fun _ => p))
  naturality {a b} θ := by
    change T.map (slots θ.toOrderHom _) ≫ T.map (slots id _) =
      T.map (slots id _) ≫ T.map (slots θ.toOrderHom _)
    rw [← T.map_comp, ← T.map_comp, slots_comp, slots_comp]
    simp only [Category.id_comp, Category.comp_id, Function.comp_id, Function.id_comp]

private theorem along_id (F : SlotSystem C) : along T (𝟙 (F.obj 0)) = 𝟙 (diagram T F) :=
  NatTrans.ext (funext fun a => (congrArg T.map (slots_id F a.len)).trans (T.map_id _))

private theorem along_comp (p : F.obj 0 ⟶ G.obj 0) (q : G.obj 0 ⟶ H.obj 0) :
    along T p ≫ along T q = along T (p ≫ q) := by
  apply NatTrans.ext
  funext a
  exact (T.map_comp _ _).symm.trans (congrArg T.map (slots_comp id (fun _ => p) id (fun _ => q)))

private def cut (j : Fin (n+1)) (p q : F.obj 0 ⟶ G.obj 0) (i : Fin (n+2)) :=
  if i ≤ j.castSucc then p else q

private def prismMap (p q : F.obj 0 ⟶ G.obj 0) (j : Fin (n+1)) :
    (diagram T F).obj ⦋n+1⦌ ⟶ (diagram T G).obj ⦋n⦌ :=
  T.map (slots j.predAbove (cut j p q))

private theorem pre_prism (p q : F.obj 0 ⟶ G.obj 0) (j : Fin (n+1))
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n+1⦌) :
    (diagram T F).map θ ≫ prismMap T p q j =
      T.map (slots (j.predAbove ∘ θ.toOrderHom) (fun i => cut j p q (θ.toOrderHom i))) := by
  change T.map _ ≫ T.map _ = _
  rw [← T.map_comp, slots_comp]
  simp only [Category.id_comp]

private theorem post_prism (p q : F.obj 0 ⟶ G.obj 0) (j : Fin (n+1))
    (θ : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) :
    prismMap T p q j ≫ (diagram T G).map θ =
      T.map (slots (θ.toOrderHom ∘ j.predAbove) (cut j p q)) := by
  change T.map _ ≫ T.map _ = _
  rw [← T.map_comp, slots_comp]
  simp only [Category.comp_id]

private theorem pred_val (j : Fin (n+1)) (i : Fin (n+2)) :
    (j.predAbove i).val = if j.val < i.val then i.val - 1 else i.val := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred]
  split_ifs <;> omega

private theorem succ_val (j : Fin (n+2)) (i : Fin (n+1)) :
    (j.succAbove i).val = if i.val < j.val then i.val else i.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

private theorem delta_val (j : Fin (n+2)) (i : Fin (n+1)) :
    ((SimplexCategory.δ j).toOrderHom i).val = if i.val < j.val then i.val else i.val + 1 :=
  succ_val j i

private theorem sigma_val (j : Fin (n+1)) (i : Fin (n+2)) :
    ((SimplexCategory.σ j).toOrderHom i).val = if j.val < i.val then i.val - 1 else i.val :=
  pred_val j i

private theorem cut_eq (j : Fin (n+1)) (p q : F.obj 0 ⟶ G.obj 0) (i : Fin (n+2)) :
    cut j p q i = if i.val ≤ j.val then p else q := by rfl

private def interpolate (p q : F.obj 0 ⟶ G.obj 0) :
    SimplicialObject.Homotopy (NatTrans.op (along T p)) (NatTrans.op (along T q)) where
  h j := (prismMap T p q j).op
  h_zero_comp_δ_zero n := by
    change ((diagram T F).map (SimplexCategory.δ 0) ≫ prismMap T p q 0).op = ((along T q).app ⦋n⦌).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism]
    change T.map (slots _ _) = T.map (slots (m := n) id (fun _ => q))
    apply congrArg T.map
    congr 1
  h_last_comp_δ_last n := by
    change ((diagram T F).map (SimplexCategory.δ (Fin.last (n+1))) ≫ prismMap T p q (Fin.last n)).op =
      ((along T p).app ⦋n⦌).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism]
    change T.map (slots _ _) = T.map (slots (m := n) id (fun _ => p))
    apply congrArg T.map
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
    change ((diagram T F).map (SimplexCategory.δ i.castSucc) ≫ prismMap T p q j.succ).op =
      (prismMap T p q j ≫ (diagram T G).map (SimplexCategory.δ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    apply congrArg T.map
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
    change ((diagram T F).map (SimplexCategory.δ j.castSucc.succ) ≫ prismMap T p q j.succ).op =
      ((diagram T F).map (SimplexCategory.δ j.castSucc.succ) ≫ prismMap T p q j.castSucc).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, pre_prism]
    apply congrArg T.map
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
    change ((diagram T F).map (SimplexCategory.δ i.succ) ≫ prismMap T p q j.castSucc).op =
      (prismMap T p q j ≫ (diagram T G).map (SimplexCategory.δ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    apply congrArg T.map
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
    change ((diagram T F).map (SimplexCategory.σ i.castSucc) ≫ prismMap T p q j).op =
      (prismMap T p q j.succ ≫ (diagram T G).map (SimplexCategory.σ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    apply congrArg T.map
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
    change ((diagram T F).map (SimplexCategory.σ i.succ) ≫ prismMap T p q j).op =
      (prismMap T p q j.castSucc ≫ (diagram T G).map (SimplexCategory.σ i)).op
    apply congrArg Quiver.Hom.op
    rw [pre_prism, post_prism]
    apply congrArg T.map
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

end

section
variable {D : Type*} [Category* D] [Preadditive D] (T : C ⥤ D)

private def unopIso (X : CosimplicialObject D) :
    (alternatingCofaceMapComplex D).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)

local notation "Alt" => alternatingCofaceMapComplex D

private def homotopic (p q : F.obj 0 ⟶ G.obj 0) :
    Homotopy ((Alt).map (along T p)) ((Alt).map (along T q)) := by
  let e := unopIso (diagram T F)
  let e' := unopIso (diagram T G)
  let H := (((interpolate T p q).toChainHomotopy.unop).compLeft e.hom).compRight e'.inv
  refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
  · ext n : 1
    exact ((congrArg (· ≫ 𝟙 _) (Category.id_comp ((along T p).app ⦋n⦌))).trans (Category.comp_id _)).symm
  · ext n : 1
    exact (congrArg (· ≫ 𝟙 _) (Category.id_comp ((along T q).app ⦋n⦌))).trans (Category.comp_id _)

/-- Maps in both directions in degree zero induce a homotopy equivalence on
alternating cochains. The two composites are interpolated with the identity. -/
public def homotopyEquiv (p : F.obj 0 ⟶ G.obj 0) (q : G.obj 0 ⟶ F.obj 0) :
    HomotopyEquiv ((Alt).obj (diagram T F)) ((Alt).obj (diagram T G)) where
  hom := (Alt).map (along T p)
  inv := (Alt).map (along T q)
  homotopyHomInvId := by
    rw [← Functor.map_comp, along_comp]
    exact (homotopic T (p ≫ q) (𝟙 _)).trans (Homotopy.ofEq (by rw [along_id, CategoryTheory.Functor.map_id]))
  homotopyInvHomId := by
    rw [← Functor.map_comp, along_comp]
    exact (homotopic T (q ≫ p) (𝟙 _)).trans (Homotopy.ofEq (by rw [along_id, CategoryTheory.Functor.map_id]))

/-- The forward cochain morphism of the homotopy equivalence is the original substitution. -/
public theorem homotopyEquiv_hom (p : F.obj 0 ⟶ G.obj 0) (q : G.obj 0 ⟶ F.obj 0) :
    (homotopyEquiv T p q).hom = (alternatingCofaceMapComplex D).map (along T p) := by rfl

end
end
end SlotSystem

end Masullo.PartII.Chapter3.EtaleRestriction.Fractions
