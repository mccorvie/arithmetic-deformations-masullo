module

public import TauCeti.CategoryTheory.CategoryOfOperators.SymmetricMonoidal
import Masullo.PartI.Chapter3.EtaleFrames.OperatorRestriction_Group

/-!
# Strong symmetric monoidal functors on categories of operators

For each fibre of a pointed map, first use the iterated tensorator, then
apply the functor to the operation. The empty fibre uses the unit comparison.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AlgebraScalar

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal Functor.Monoidal
open CategoryOfOperators

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D]
  (G : C ⥤ D) [G.Braided] {I J : Type}

/-- Iterated tensorator following the right-associated ordered tensor of operators. -/
@[expose] def tensor (X : I → C) :
    (l : List I) → listTensor (fun i => G.obj (X i)) l ≅ G.obj (listTensor X l)
  | [] => εIso G
  | a :: l => whiskerLeftIso (G.obj (X a)) (tensor X l) ≪≫ μIso G _ _

theorem tensor_nil (X : I → C) : (tensor G X []).hom = ε G := rfl

theorem tensor_cons (X : I → C) (a : I) (l : List I) :
    (tensor G X (a :: l)).hom =
      G.obj (X a) ◁ (tensor G X l).hom ≫ μ G (X a) (listTensor X l) := rfl

section Coherence

private theorem tensor_append (X : I → C) (s t : List I) :
    (tensor G X (s ++ t)).hom ≫ G.map (listTensorAppendIso X s t).hom =
      (listTensorAppendIso (fun i => G.obj (X i)) s t).hom ≫
        ((tensor G X s).hom ⊗ₘ (tensor G X t).hom) ≫
          μ G (listTensor X s) (listTensor X t) := by
  induction s with
  | nil =>
    simp only [List.nil_append, listTensorAppendIso_nil, Iso.symm_hom, tensor_nil]
    erw [ε_tensorHom_comp_μ, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  | cons a s ih =>
    simp only [List.cons_append, tensor_cons, listTensorAppendIso_cons, Iso.trans_hom,
      Iso.symm_hom, whiskerLeftIso_hom, Functor.map_comp, Category.assoc]
    rw [← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Category.assoc, Functor.LaxMonoidal.associativity_inv]
    have e := associator_inv_naturality (𝟙 (G.obj (X a))) (tensor G X s).hom (tensor G X t).hom
    rw [id_tensorHom, id_tensorHom] at e
    rw [reassoc_of% e, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rfl

private theorem exchange (A B T : C) :
    G.obj A ◁ μ G B T ≫ μ G A (B ⊗ T) ≫
      G.map ((α_ A B T).inv ≫ (β_ A B).hom ▷ T ≫ (α_ B A T).hom) =
    (α_ (G.obj A) (G.obj B) (G.obj T)).inv ≫ (β_ (G.obj A) (G.obj B)).hom ▷ G.obj T ≫
      (α_ (G.obj B) (G.obj A) (G.obj T)).hom ≫ G.obj B ◁ μ G A T ≫ μ G B (A ⊗ T) := by
  rw [Functor.map_comp, Functor.map_comp, Functor.LaxMonoidal.associativity_inv_assoc,
    ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, Functor.LaxBraided.braided,
    comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.associativity]

private theorem tensor_swap (X : I → C) (a b : I) (t : List I) :
    (tensor G X (a :: b :: t)).hom ≫ G.map (listTensorSwapIso X a b t).hom =
      (listTensorSwapIso (fun i => G.obj (X i)) a b t).hom ≫ (tensor G X (b :: a :: t)).hom := by
  simp only [tensor_cons, listTensorSwapIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  erw [exchange, whiskerLeft_whiskerLeft_comp_associator_inv_braiding_associator_hom_assoc]
  rfl

private theorem tensor_perm (X : I → C) {s t : List I} (h : s.Perm t) :
    (tensor G X s).hom ≫ G.map (listTensorPermIso X h).hom =
      (listTensorPermIso (fun i => G.obj (X i)) h).hom ≫ (tensor G X t).hom := by
  induction h with
  | nil => simp only [listTensorPermIso_self, Iso.refl_hom, G.map_id, Category.comp_id, Category.id_comp]
  | cons a h ih =>
    rw [listTensorPermIso_cons _ _ h, listTensorPermIso_cons _ _ h, whiskerLeftIso_hom, whiskerLeftIso_hom,
      tensor_cons, tensor_cons, Category.assoc, ← μ_natural_right,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ih, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  | swap a b t =>
    by_cases e : b = a
    · subst b
      simp only [listTensorPermIso_self, Iso.refl_hom, G.map_id, Category.comp_id, Category.id_comp]
    rw [listTensorPermIso_swap _ e, listTensorPermIso_swap _ e]
    exact tensor_swap G X b a t
  | trans h k ih ik =>
    rw [← listTensorPermIso_hom_listTensorPermIso_hom _ h k,
      ← listTensorPermIso_hom_listTensorPermIso_hom _ h k, G.map_comp,
      ← Category.assoc, ih, Category.assoc, ik, Category.assoc]

private theorem tensor_groups (X : I → C) (L : J → List I) (Y : J → C)
    (a : ∀ j, listTensor X (L j) ⟶ Y j) (t : List J) :
    (tensor G X (t.flatMap L)).hom ≫ G.map ((listTensorFlatMapIso X L t).hom ≫ listTensorMap a t) =
      (listTensorFlatMapIso (fun i => G.obj (X i)) L t).hom ≫
        listTensorMap (fun j => (tensor G X (L j)).hom ≫ G.map (a j)) t ≫ (tensor G Y t).hom := by
  induction t with
  | nil =>
    erw [listTensorFlatMapIso_nil, listTensorFlatMapIso_nil, listTensorMap_nil, listTensorMap_nil,
      Category.id_comp, Category.id_comp, Category.id_comp, G.map_id, Category.comp_id]
    rfl
  | cons j t ih =>
    erw [OperatorRestriction.act_cons, ← Category.assoc _ (listTensorMap _ _),
      OperatorRestriction.act_cons, Functor.map_comp, ← Category.assoc,
      tensor_append G X (L j) (t.flatMap L), Category.assoc, Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, ih,
      tensor_cons, Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc]

end Coherence

/-- The action on each operation, over the original pointed map. -/
@[expose] def applyOp {X Y : CategoryOfOperators.{1} C} (f : X ⟶ Y) :
    (⟨X.base, fun i => G.obj (X.obj i)⟩ : CategoryOfOperators.{1} D) ⟶
      ⟨Y.base, fun j => G.obj (Y.obj j)⟩ :=
  ⟨f.base, fun j => (tensor G X.obj (f.base.fiber j)).hom ≫ G.map (f.app j)⟩

theorem applyOp_family {m : FinPointed.{1}} {X Y : Fin m.len → C} (f : X ⟶ Y) :
    applyOp G ((ι C m).map f) = (ι D m).map (X := fun i => G.obj (X i))
      (Y := fun i => G.obj (Y i)) (fun i => G.map (f i)) := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp]
  dsimp only [applyOp]
  erw [ι_map_app, ι_map_app,
    Functor.map_comp, Functor.map_comp, ← Category.assoc,
    tensor_perm G X (.of_eq (FinPointed.fiber_id j)), Category.assoc,
    tensor_cons, tensor_nil, Category.assoc, ← right_unitality_assoc]

private theorem applyOp_comp {X Y Z : CategoryOfOperators.{1} C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    applyOp G (f ≫ g) = applyOp G f ≫ applyOp G g := by
  refine CategoryOfOperators.hom_ext rfl fun j => ?_
  erw [listTensorPermIso_self, Iso.refl_hom, Category.id_comp, comp_app (applyOp G f) (applyOp G g)]
  dsimp only [applyOp]
  erw [comp_app, Functor.map_comp, ← Category.assoc _ _ (g.app _), Functor.map_comp,
    ← Category.assoc, tensor_perm G X.obj (FinPointed.perm_fiber_comp f.base g.base j), Category.assoc,
    ← Category.assoc _ _ (G.map (g.app j)), tensor_groups]
  simp only [Category.assoc]

/-- Strong symmetric monoidal functors act on the full category of operators. -/
@[expose] def operators : CategoryOfOperators.{1} C ⥤ CategoryOfOperators.{1} D where
  obj X := ⟨X.base, fun i => G.obj (X.obj i)⟩
  map f := applyOp G f
  map_id X := by
    have h := applyOp_family G (𝟙 X.obj)
    erw [CategoryTheory.Functor.map_id, show (fun i => G.map ((𝟙 X.obj) i)) = 𝟙 (fun i => G.obj (X.obj i)) from
      funext (fun i => G.map_id _), CategoryTheory.Functor.map_id] at h
    exact h
  map_comp f g := by exact applyOp_comp G f g

theorem operators_over : operators G ⋙ toFinPointed D = toFinPointed C := rfl

end Masullo.Complete.EInfinity.AlgebraScalar
