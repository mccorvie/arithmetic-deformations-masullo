module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Pure
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Hopf

/-!
# Evaluation of the operad diagrams on pure tensors
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Hopf
open CategoryTheory MonoidalCategory BarrattEccles SimplicialShuffle
  ShuffleCut.ChainTensor Parity Equiv
open Homogeneous

variable {R : Type} [CommRing R] {T : TensorSymmetry R} (P : DGOperad T)
  {r m n : ℕ} {k : Fin r → ℕ} {l : Fin m → ℕ} {p : Fin r → ℕ}
  {X : ChainComplex (ModuleCat.{0} R) ℕ} {Y : Fin r → ChainComplex (ModuleCat.{0} R) ℕ}
  {Z : Fin m → ChainComplex (ModuleCat.{0} R) ℕ}

local notation "Ch" => ChainComplex (ModuleCat R : Type 1) ℕ
local notation "F" => ZMod 2
local notation "H" a:max => Homogeneous (DGOperad.obj P a)

theorem collect (x y : ∀ i, Homogeneous (Y i)) :
    map (gather Y) (pack (fun i => pair (x i) (y i))) =
      pm (sep (fun i => wt (x i)) (fun i => wt (y i))) (pair (pack x) (pack y)) := by
  induction r with
  | zero =>
    have h (z : Homogeneous (𝟙_ Ch)) :
        map (λ_ _).inv z = pair (oneH R) z := by
      rw [← map_left z, ← map_comp, Iso.hom_inv_id, map_id, map_left]
    rw [sep, Fin.sum_univ_zero, pm_zero]
    exact h (oneH R)
  | succ r ih =>
    change map ((𝟙 _ ⊗ₘ gather (fun i => Y i.succ)) ≫ tensorμ _ _ _ _)
        (pair (pair (x 0) (y 0)) (pack (fun i => pair (x i.succ) (y i.succ)))) = _
    erw [map_comp, map_tensor, map_id,
      ih (fun i => x i.succ) (fun i => y i.succ), pair_pm, pm_map,
      middle_pair, pm_add, wt_pack, sep_succ, add_comm (sep _ _)]
    rfl

theorem reindex (T : TensorSymmetry R) (ρ : Perm (Fin r)) (x : ∀ i, Homogeneous (Y i)) :
    map (T.reindex ρ Y).hom (pack x) =
      pm (perm ρ (fun i => wt (x i))) (pack (fun i => x (ρ i))) := by
  rw [T.reindex_pure, pm_nat, perm_cast]
  rfl

theorem regroup (T : TensorSymmetry R) (b : (Σ i, Fin (k i)) ≃ Fin m)
    (x : Homogeneous X) (y : ∀ i, Homogeneous (Y i)) (z : ∀ a, Homogeneous (Z a)) :
    map (T.regroup b X Y Z).hom (pair (pair x (pack y)) (pack z)) =
      pm (cross b (fun i => wt (y i)) (fun a => wt (z a)))
        (pair x (pack (fun i => pair (y i) (pack (fun j => z (b ⟨i,j⟩)))))) := by
  rw [T.regroup_pure, pm_nat, cross_cast]
  rfl

theorem collapse_one (r : ℕ) :
    map (collapse Ch r).hom (pack (fun _ : Fin r => oneH R)) = oneH R := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change map ((λ_ (many (fun _ : Fin r => 𝟙_ Ch))).hom ≫ (collapse Ch r).hom)
        (pair (oneH R) (pack (fun _ : Fin r => oneH R))) = oneH R
    erw [map_comp, map_left, ih]

/-- Operadic substitution on homogeneous elements. -/
@[expose] def eval (b : (Σ i, Fin (k i)) ≃ Fin m) (x : H r) (y : ∀ i, H (k i)) : H m :=
  map (P.sub b) (pair x (pack y))

theorem wt_eval (b : (Σ i, Fin (k i)) ≃ Fin m) (x : H r) (y : ∀ i, H (k i)) :
    wt (eval P b x y) = wt x + ∑ i, wt (y i) := by
  rw [eval, wt_map, wt_pair, wt_pack]

theorem eval_left (x : H r) :
    eval P (singleBlock r) (map P.unit (oneH R)) (fun _ => x) = x := by
  have h := congrArg (fun f => map f (pair (oneH R) (pair x (oneH R)))) (P.unit_left r)
  erw [map_comp, map_tensor, map_id, map_comp, map_left, map_right] at h
  exact h

theorem eval_right (x : H r) :
    eval P (singleSlots r) x (fun _ => map P.unit (oneH R)) = x := by
  have h := congrArg (fun f => map f (pair x (pack (fun _ : Fin r => oneH R)))) (P.unit_right r)
  rw [map_comp, map_tensor, map_id, pack_map, map_comp, map_tensor, map_id,
    collapse_one, map_right] at h
  exact h

theorem eval_equivariant (b : (Σ i, Fin (k i)) ≃ Fin m)
    (ρ : Perm (Fin r)) (b' : (Σ i, Fin (k (ρ i))) ≃ Fin m)
    (u : ∀ i, Perm (Fin (k (ρ i)))) (x : H r) (y : ∀ i, H (k i)) :
    pm (perm ρ (fun i => wt (y i)))
      (eval P b' (map (P.action ρ) x) (fun i => map (P.action (u i)) (y (ρ i)))) =
        map (P.action (inputPerm b ρ b' u)) (eval P b x y) := by
  have h := congrArg (fun f => map f (pair x (pack y))) (P.equivariant b ρ b' u)
  rw [map_comp, map_tensor, map_id, reindex, pair_pm, pm_map,
    map_comp, map_tensor, pack_map, map_comp] at h
  exact h

theorem eval_assoc (b : (Σ i, Fin (k i)) ≃ Fin m)
    (c : ∀ i, (Σ j : Fin (k i), Fin (l (b ⟨i, j⟩))) ≃ Fin (p i))
    (d : (Σ a, Fin (l a)) ≃ Fin n)
    (x : H r) (y : ∀ i, H (k i)) (z : ∀ a, H (l a)) :
    eval P d (eval P b x y) z =
      pm (cross b (fun i => wt (y i)) (fun a => wt (z a)))
        (eval P (flatten b c d) x (fun i => eval P (c i) (y i) (fun j => z (b ⟨i,j⟩)))) := by
  have h := congrArg (fun f => map f (pair (pair x (pack y)) (pack z))) (P.assoc b c d)
  rw [map_comp, map_tensor, map_id, map_comp, regroup, pm_map, map_comp, map_tensor,
    map_id, pack_map] at h
  exact h

/-- Substitution on the tensor square, using the middle interchange. -/
@[expose] def bothSub (b : (Σ i, Fin (k i)) ≃ Fin m) :
    (P.obj r ⊗ P.obj r) ⊗ many (fun i => P.obj (k i) ⊗ P.obj (k i)) ⟶ P.obj m ⊗ P.obj m :=
  (𝟙 _ ⊗ₘ gather (fun i => P.obj (k i))) ≫ tensorμ _ _ _ _ ≫ (P.sub b ⊗ₘ P.sub b)

theorem bothSub_pair (b : (Σ i, Fin (k i)) ≃ Fin m)
    (x x' : H r) (y y' : ∀ i, H (k i)) :
    map (bothSub P b) (pair (pair x x') (pack (fun i => pair (y i) (y' i)))) =
      pm (wt x' * (∑ i, wt (y i)) + sep (fun i => wt (y i)) (fun i => wt (y' i)))
        (pair (eval P b x y) (eval P b x' y')) := by
  rw [bothSub, map_comp, map_tensor, map_id, collect, pair_pm, pm_map,
    map_comp, middle_pair, pm_map, map_tensor, wt_pack, pm_add, add_comm]
  rfl

end Masullo.Complete.EInfinity.Hopf
