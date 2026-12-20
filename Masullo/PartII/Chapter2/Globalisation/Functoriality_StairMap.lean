module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Rows

/-! # The last-vertex staircase as a cochain map

The last coface consists of vertical constants. Removing that coface gives
a horizontal differential intertwining the vertical ones. After a merger,
the last remaining coface contributes an identity, which is killed by the
next vertical differential.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory HomologicalComplex exteriorPower ADIV.PrimeComparison.Poincare
open scoped TensorProduct Classical

universe u
variable {S ι : Type u} [CommRing S] [Fintype ι]
    {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module S (M n)]
    (f : ∀ n, Fin (n+2) → M n →ₗ[S] M (n+1))
    (r : ∀ n, M (n+1) →ₗ[S] M n)
    {K Y : CochainComplex (ModuleCat.{u} S) ℕ} (e : (n : ℕ) → K.X n ≃ₗ[S] M n)
    (D : (n : ℕ) → ι → M n →ₗ[S] M n)
    (c : ∀ n i j x, D n i (D n j x) = D n j (D n i x))
    (a : column (D 0) (c 0) ⟶ Y)

local notation "Ω" q:arg => (⋀[S]^(q) (ι →₀ S))
local notation "u₀" => ιMulti S 0 (Fin.elim0 : Fin 0 → ι →₀ S)
local notation "C" => fun k => column (D k) (c k)
local notation "F" => staircase (C) (fun k q => LinearMap.rTensor (Ω q) (r k)) a
local notation:max "v" n:arg q:arg => slotD (D n) q

/-- The staircase with explicit source tensor product. -/
@[expose] public def walk (t n q : ℕ) (h : q+n = t) : M n ⊗[S] Ω q →ₗ[S] Y.X t :=
  F t n q h

/-- First differentiate and then merge. -/
public theorem walk_step (t n q : ℕ) (h : q+(n+1) = t) (x : M (n+1) ⊗[S] Ω q) :
    walk r D c a t (n+1) q h x =
      walk r D c a t n (q+1) (by omega) ((r n).rTensor _ (slotD (D (n+1)) q x)) := by
  unfold walk
  erw [staircase.eq_2, column_d]
  rfl

/-- The single-vertex step evaluates forms. -/
public theorem walk_zero (q : ℕ) (x : M 0 ⊗[S] Ω q) :
    walk r D c a q 0 q rfl x = a.f q x := by
  unfold walk
  erw [staircase.eq_1]
  rfl

local notation "L" => walk r D c a

private def faces (n : ℕ) : M n →ₗ[S] M (n+1) :=
  ∑ i : Fin (n+1), (-1 : ℤ)^i.val • f n i.castSucc

private theorem faces_apply (n : ℕ) (x : M n) :
    faces f n x = ∑ i : Fin (n+1), (-1 : ℤ)^i.val • f n i.castSucc x := by
  simp only [faces, LinearMap.smul_apply, LinearMap.sum_apply]

private theorem merge_faces
    (hr : ∀ n x, r n (f n (Fin.last n).castSucc x) = x)
    (hs : ∀ n (i : Fin (n+1)) x,
      r (n+1) (f (n+1) i.castSucc.castSucc x) = f n i.castSucc (r n x))
    (n q : ℕ) (x : M (n+1) ⊗[S] Ω q) :
    (r (n+1)).rTensor _ ((faces f (n+1)).rTensor _ x) =
      (faces f n).rTensor _ ((r n).rTensor _ x) + (-1 : ℤ)^(n+1) • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, smul_add, hx, hy, add_add_add_comm]
  | tmul x w =>
    simp only [LinearMap.rTensor_tmul, faces_apply]
    rw [Fin.sum_univ_castSucc, map_add, map_sum]
    simp only [map_zsmul, Fin.val_castSucc, Fin.val_last, hr, hs]
    rw [TensorProduct.add_tmul, TensorProduct.smul_tmul']

local notation:max "H" n:arg q:arg => LinearMap.rTensor (Ω q) (faces f n)

private theorem stair_comm
    (hr : ∀ n x, r n (f n (Fin.last n).castSucc x) = x)
    (hs : ∀ n (i : Fin (n+1)) x,
      r (n+1) (f (n+1) i.castSucc.castSucc x) = f n i.castSucc (r n x))
    (hc : ∀ n (i : Fin (n+1)) j x, D (n+1) j (f n i.castSucc x) = f n i.castSucc (D n j x))
    (t n q : ℕ) (h : q+n = t) (x : M n ⊗[S] Ω q) :
    L (t+1) (n+1) q (by omega) (H n q x) = Y.d t (t+1) (L t n q h x) := by
  have hd (k p : ℕ) (z : M k ⊗[S] Ω p) :
      v (k+1) p (H k p z) = H k (p+1) (v k p z) := by
    apply slotD_map
    intro i y
    simp only [faces_apply, map_sum, map_zsmul, hc]
  induction n generalizing q with
  | zero =>
    rw [Nat.add_zero] at h
    subst t
    have he (z : M 0 ⊗[S] Ω (q+1)) : (r 0).rTensor _ (H 0 (q+1) z) = z := by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul x w =>
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, faces_apply, Fin.sum_univ_one,
          Fin.val_zero, pow_zero, one_zsmul]
        exact congrArg (fun z => z ⊗ₜ[S] w) (hr 0 x)
    rw [walk_step, hd, he]
    change L (q+1) 0 (q+1) rfl (v 0 q x) = Y.d q (q+1) (L q 0 q rfl x)
    rw [walk_zero, walk_zero]
    exact (congrArg (a.f (q+1)) (LinearMap.congr_fun (column_d _ _ q).symm x)).trans
      (ConcreteCategory.congr_hom (a.comm q (q+1)) x).symm
  | succ n ih =>
    rw [walk_step, hd,
      merge_faces f r hr hs, map_add, map_zsmul, ih (q+1) (by omega)]
    have hz : L (t+1) (n+1) (q+1) (by omega) (v (n+1) q x) = 0 := by
      rw [walk_step,
        slotD_sq _ (c (n+1)), map_zero, map_zero]
    rw [hz, smul_zero, add_zero]
    congr 1
    rw [walk_step]

/-- The explicit cochain comparison and its quasi-isomorphism property. -/
public theorem stair_map
    (hr : ∀ n x, r n (f n (Fin.last n).castSucc x) = x)
    (hs : ∀ n (i : Fin (n+1)) x,
      r (n+1) (f (n+1) i.castSucc.castSucc x) = f n i.castSucc (r n x))
    (hj : ∀ n i x, f (n+1) (Fin.castSucc i) (f n (Fin.last (n+1)) x) =
      f (n+1) (Fin.last (n+2)) (f n i x))
    (hd : ∀ n x, e (n+1) (K.d n (n+1) x) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • f n i (e n x))
    (hc : ∀ n (i : Fin (n+1)) j x, D (n+1) j (f n i.castSucc x) = f n i.castSucc (D n j x))
    (hz : ∀ n x, (∀ i, D (n+1) i x = 0) ↔ ∃ y, f n (Fin.last (n+1)) y = x)
    (hm : ∀ n x, r n (f n (Fin.last (n+1)) x) = x)
    (hp : ∀ n i, ∃ I : M (n+1) →ₗ[S] M (n+1), (∀ x, D (n+1) i (I x) = x) ∧
      ∀ j, i ≠ j → ∀ x, D (n+1) j (I x) = I (D (n+1) j x))
    (ha : QuasiIso a) :
    ∃ g : K ⟶ Y, QuasiIso g ∧ ∀ n x,
      g.f n x = L n n 0 (Nat.zero_add n) (e n x ⊗ₜ[S] u₀) := by
  let b (n : ℕ) := (L n n 0 (Nat.zero_add n)).comp
    (((TensorProduct.mk S (M n) (Ω 0)).flip u₀).comp (e n).toLinearMap)
  have Hc (n : ℕ) (x : K.X n) : Y.d n (n+1) (b n x) = b (n+1) (K.d n (n+1) x) := by
    have h := stair_comm f r D c a hr hs hc n n 0 (Nat.zero_add n) (e n x ⊗ₜ[S] u₀)
    refine h.symm.trans ?_
    change _ = L (n+1) (n+1) 0 (Nat.zero_add _) (e (n+1) (K.d n (n+1) x) ⊗ₜ[S] u₀)
    rw [hd, Fin.sum_univ_castSucc, TensorProduct.add_tmul, map_add, LinearMap.rTensor_tmul,
      faces_apply]
    have hv := (hz n _).mpr ⟨e n x,rfl⟩
    rw [← TensorProduct.smul_tmul', map_zsmul]
    have ht : L (n+1) (n+1) 0 (Nat.zero_add _) (f n (Fin.last (n+1)) (e n x) ⊗ₜ[S] u₀) = 0 := by
      rw [walk_step, slotD_apply]
      simp only [hv, TensorProduct.zero_tmul, Finset.sum_const_zero, map_zero]
    rw [ht, smul_zero, add_zero]
    rfl
  let g : K ⟶ Y :=
    { f n := ModuleCat.ofHom (b n)
      comm' n k h := by
        obtain rfl : n+1 = k := h
        exact ModuleCat.hom_ext (LinearMap.ext (Hc n)) }
  exact ⟨g, vertex_quasi f r e D hr hs hj hd c hc hz hm hp a ha g (fun _ _ => rfl),
    fun _ _ => rfl⟩

end Masullo.PartII.Chapter2.FactorialNerve
