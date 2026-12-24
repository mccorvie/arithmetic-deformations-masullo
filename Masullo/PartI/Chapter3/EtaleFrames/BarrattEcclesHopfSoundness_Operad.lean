module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_TensorLaws
import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Operad_Imports

/-!
# The tensor square of a dg operad

The tensor square has paired operations in each arity. Its substitution
first separates the pairs and then applies the two substitution maps.
The signed regrouping calculation is independent of the operad.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity
open CategoryTheory MonoidalCategory BarrattEccles SimplicialShuffle
  ShuffleCut.ChainTensor Parity Equiv
open Homogeneous

namespace Hopf

variable {r m n : ℕ} {k : Fin r → ℕ} {l : Fin m → ℕ} {p : Fin r → ℕ}
local notation "F" => ZMod 2

private theorem perm_sign (ρ : Perm (Fin r)) (w : F) (p q : Fin r → F) :
    perm ρ (fun i => p i + q i) +
      (w * (∑ i, p (ρ i)) + sep (fun i => p (ρ i)) (fun i => q (ρ i))) =
    w * (∑ i, p i) + sep p q + (perm ρ p + perm ρ q) := by
  rw [Equiv.sum_comp ρ p, add_left_comm, add_assoc, ← perm_sep]
  rfl

private theorem assoc_sign (b : (Σ i, Fin (k i)) ≃ Fin m) (w : F)
    (p q : Fin r → F) (u v : Fin m → F) :
    w * (∑ i, p i) + sep p q +
      ((w + ∑ i, q i) * (∑ i, u i) + sep u v +
        (cross b p u + cross b q v)) =
    cross b (fun i => p i + q i) (fun a => u a + v a) +
      ((∑ i, (q i * (∑ j, u (b ⟨i,j⟩)) +
        sep (fun j => u (b ⟨i,j⟩)) (fun j => v (b ⟨i,j⟩)))) +
      (w * (∑ i, (p i + ∑ j, u (b ⟨i,j⟩))) +
        sep (fun i => p i + ∑ j, u (b ⟨i,j⟩)) (fun i => q i + ∑ j, v (b ⟨i,j⟩)))) := by
  have h := cross_sep b p q u v
  have g := block_sum b u
  change cross b (fun i => p i + q i) (fun a => u a + v a) +
      (∑ i, (q i * block b u i + sep (fun j => u (b ⟨i,j⟩)) (fun j => v (b ⟨i,j⟩)))) +
      sep (fun i => p i + block b u i) (fun i => q i + block b v i) = _ at h
  simp only [block] at h g
  rw [Finset.sum_add_distrib (f := p), g]
  linear_combination -h

variable {R : Type} [CommRing R] {T : TensorSymmetry R} (P : DGOperad T)
local notation "Ch" => ChainComplex (ModuleCat R : Type 1) ℕ
local notation "H" a:max => Homogeneous (DGOperad.obj P a)
local notation "D" a:max => (DGOperad.obj P a ⊗ DGOperad.obj P a)

/-- Unit of the tensor square. -/
@[expose] def bothUnit : 𝟙_ Ch ⟶ D 1 :=
  (λ_ (𝟙_ Ch)).inv ≫ (P.unit ⊗ₘ P.unit)

private theorem bothUnit_one :
    map (bothUnit P) (oneH R) = pair (map P.unit (oneH R)) (map P.unit (oneH R)) := by
  have h : map (λ_ (𝟙_ Ch)).inv (oneH R) = pair (oneH R) (oneH R) := by
    rw [← map_left (oneH R), ← map_comp, Iso.hom_inv_id, map_id, map_left]
  rw [bothUnit, map_comp, h, map_tensor]

private theorem left (x y : H r) :
    map (bothSub P (singleBlock r))
      (pair (map (bothUnit P) (oneH R)) (pack (fun _ : Fin 1 => pair x y))) =
      pair x y := by
  rw [bothUnit_one, bothSub_pair, eval_left, eval_left, wt_map, sep,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, ite_eq_right (lt_irrefl _)]
  rw [show wt (oneH R) = 0 from Nat.cast_zero, zero_mul, add_zero, pm_zero]

private theorem right (x y : H r) :
    map (bothSub P (singleSlots r))
      (pair (pair x y) (pack (fun _ : Fin r => map (bothUnit P) (oneH R)))) =
      pair x y := by
  simp only [bothUnit_one, bothSub_pair, eval_right, wt_map, show wt (oneH R) = 0 from Nat.cast_zero,
    sep, ite_self, Finset.sum_const_zero, mul_zero, add_zero, pm_zero]

private theorem eqv (b : (Σ i, Fin (k i)) ≃ Fin m) (ρ : Perm (Fin r))
    (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m) (u : ∀ i, Perm (Fin (k (ρ i))))
    (x x' : H r) (y y' : ∀ i, H (k i)) :
    map ((𝟙 _ ⊗ₘ (T.reindex ρ (fun i => D (k i))).hom) ≫
        ((P.action ρ ⊗ₘ P.action ρ) ⊗ₘ manyMap (fun i => P.action (u i) ⊗ₘ P.action (u i))) ≫
        bothSub P b') (pair (pair x x') (pack (fun i => pair (y i) (y' i)))) =
    map (bothSub P b ≫ (P.action (inputPerm b ρ b' u) ⊗ₘ P.action (inputPerm b ρ b' u)))
      (pair (pair x x') (pack (fun i => pair (y i) (y' i)))) := by
  rw [map_comp, map_tensor, map_id, reindex, pair_pm, pm_map,
    map_comp, map_tensor, map_tensor, pack_map]
  rw [funext (fun i => map_tensor (P.action (u i)) (P.action (u i)) (y (ρ i)) (y' (ρ i))),
    bothSub_pair, wt_map, pm_add, map_comp, bothSub_pair, pm_map, map_tensor]
  simp only [wt_pair, wt_map]
  rw [← eval_equivariant, ← eval_equivariant, pm_pair, pair_pm, pm_add, pm_add, add_assoc _ (perm ρ _)]
  exact congrArg (fun e => pm e _) (perm_sign ρ (wt x') (fun i => wt (y i)) (fun i => wt (y' i)))

private theorem ass (b : (Σ i, Fin (k i)) ≃ Fin m)
    (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
    (d : (Σ a, Fin (l a)) ≃ Fin n) (x x' : H r) (y y' : ∀ i, H (k i))
    (z z' : ∀ a, H (l a)) :
    let a := pair (pair (pair x x') (pack (fun i => pair (y i) (y' i))))
      (pack (fun j => pair (z j) (z' j)))
    map ((bothSub P b ⊗ₘ 𝟙 _) ≫ bothSub P d) a =
    map ((T.regroup b (D r) (fun i => D (k i)) (fun j => D (l j))).hom ≫
      (𝟙 _ ⊗ₘ manyMap (fun i => bothSub P (c i))) ≫ bothSub P (flatten b c d)) a := by
  dsimp only
  rw [map_comp, map_tensor, map_id, bothSub_pair, pm_pair, pm_map, bothSub_pair,
    map_comp, regroup, pm_map, map_comp, map_tensor, map_id, pack_map]
  rw [funext (fun i => bothSub_pair P (c i) (y i) (y' i) (fun j => z (b ⟨i,j⟩))
    (fun j => z' (b ⟨i,j⟩))), pack_pm, pair_pm, pm_map, bothSub_pair]
  simp only [wt_pair, wt_eval]
  rw [eval_assoc P b c d, eval_assoc P b c d, pm_pair, pair_pm]
  simp only [pm_add]
  exact congrArg (fun e => pm e _) (assoc_sign b (wt x') (fun i => wt (y i)) (fun i => wt (y' i))
    (fun j => wt (z j)) (fun j => wt (z' j)))

private theorem pairGen (r : ℕ) : Generates (X := D r)
    (fun x : H r × H r => pair x.1 x.2) :=
  (Generates.all _).pair (Generates.all _)

private theorem left_map (r : ℕ) :
    (bothUnit P ⊗ₘ 𝟙 _) ≫ bothSub P (singleBlock r) =
      (λ_ _).hom ≫ (ρ_ (D r)).hom := by
  refine ((Generates.unit R).pair ((pairGen P r).pair (Generates.unit R))).ext ?_
  rintro ⟨_, ⟨x,y⟩, _⟩
  dsimp only
  rw [map_comp (λ_ _).hom, map_left, map_right]
  have h := map_tensor (bothUnit P) (𝟙 ((D r) ⊗ 𝟙_ Ch)) (oneH R) (pair (pair x y) (oneH R))
  rw [map_id] at h
  exact (congrArg (map (bothSub P (singleBlock r))) h).trans (left P x y)

private theorem right_map (r : ℕ) :
    (𝟙 _ ⊗ₘ manyMap (fun _ : Fin r => bothUnit P)) ≫ bothSub P (singleSlots r) =
      (𝟙 _ ⊗ₘ (collapse _ r).hom) ≫ (ρ_ _).hom := by
  refine ((pairGen P r).pair (Generates.many (fun _ : Fin r => Generates.unit R))).ext ?_
  rintro ⟨⟨x,y⟩, z⟩
  dsimp only
  rw [map_comp, map_tensor, map_id, pack_map, map_comp, map_tensor, map_id,
    collapse_one, map_right]
  exact right P x y

private theorem eqv_map (b : (Σ i, Fin (k i)) ≃ Fin m) (ρ : Perm (Fin r))
    (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m) (u : ∀ i, Perm (Fin (k (ρ i)))) :
    (𝟙 _ ⊗ₘ (T.reindex ρ (fun i => D (k i))).hom) ≫
        ((P.action ρ ⊗ₘ P.action ρ) ⊗ₘ manyMap (fun i => P.action (u i) ⊗ₘ P.action (u i))) ≫
        bothSub P b' = bothSub P b ≫
          (P.action (inputPerm b ρ b' u) ⊗ₘ P.action (inputPerm b ρ b' u)) := by
  refine ((pairGen P r).pair (Generates.many (fun i => pairGen P (k i)))).ext ?_
  rintro ⟨⟨x,x'⟩,y⟩
  exact eqv P b ρ b' u x x' (fun i => (y i).1) (fun i => (y i).2)

private theorem assoc_map (b : (Σ i, Fin (k i)) ≃ Fin m)
    (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
    (d : (Σ a, Fin (l a)) ≃ Fin n) :
    (bothSub P b ⊗ₘ 𝟙 _) ≫ bothSub P d =
    (T.regroup b (D r) (fun i => D (k i)) (fun j => D (l j))).hom ≫
      (𝟙 _ ⊗ₘ manyMap (fun i => bothSub P (c i))) ≫ bothSub P (flatten b c d) := by
  refine (((pairGen P r).pair (Generates.many (fun i => pairGen P (k i)))).pair
    (Generates.many (fun i => pairGen P (l i)))).ext ?_
  rintro ⟨⟨⟨x,x'⟩,y⟩,z⟩
  exact ass P b c d x x' (fun i => (y i).1) (fun i => (y i).2)
    (fun j => (z j).1) (fun j => (z j).2)

/-- The aritywise tensor square, a dg operad with the original tensor symmetry. -/
@[expose] def square : DGOperad T where
  obj r := D r
  unit := bothUnit P
  action g := P.action g ⊗ₘ P.action g
  sub b := bothSub P b
  action_one := by intro r; rw [P.action_one, id_tensorHom_id]
  action_mul g h := by rw [tensorHom_comp_tensorHom, P.action_mul]
  unit_left := by exact left_map P
  unit_right := by exact right_map P
  equivariant := by exact eqv_map P
  assoc := by exact assoc_map P

end Hopf

/-- The Alexander–Whitney diagonal, bundled as a morphism of dg operads. -/
@[expose] def BE_Hopf (R : CommRingCat.{0}) : DGOperad.Hom (BE R) (Hopf.square (BE R)) where
  app r := BE_diagonal R r
  unit := BE_diagonal_unit R
  action g := BE_diagonal_action R g
  sub b := BE_diagonal_sub R b

end Masullo.Complete.EInfinity
