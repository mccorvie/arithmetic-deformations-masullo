module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Simplex
import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Cuts

/-!
# The Alexander–Whitney and shuffle interchange law

The bijection of cuts proves the identity on two words. Extending along
the canonical coproducts gives the identity on normalized chains.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.ShuffleCut

open CategoryTheory MonoidalCategory AlgebraicTopology SimplicialShuffle
  HomologicalComplex BarrattEccles AlexanderWhitney
open scoped Simplicial TensorProduct

variable (R : CommRingCat.{0}) {p q n : ℕ} {A B : Type}

local notation "M" => ModuleCat.of R R
local notation "N₀" A:max => BarrattEccles.N R A
local notation "μ" => Functor.LaxMonoidal.μ
local notation "tr" => translationChains R

private theorem cut_as (x : Fin (n+1) → A) (e : p+q = n)
    (u : Fin (p+1) → A) (v : Fin (q+1) → A)
    (hu : ∀ a, x ⟨a.val,by omega⟩ = u a) (hv : ∀ a, x ⟨a.val+p,by omega⟩ = v a) :
    cut R x ⟨p,by omega⟩ = box e (gen R u) (gen R v) := by
  obtain rfl : q = n-p := by omega
  rw [← funext hu, ← funext hv]
  rfl

private theorem term (x : Fin (p+1) → A) (y : Fin (q+1) → B)
    (i : Fin (p+1)) (j : Fin (q+1))
    (u : Path i j (i.val+j.val)) (v : Path (p-i) (q-j) (p-i+(q-j))) :
    cut R (mix x y (join i j u v)) ⟨i.val+j.val, by omega⟩ =
    box (by omega : i.val+j.val+(p-i+(q-j)) = p+q)
      (gen R (mix (frontWord x i) (frontWord y j) u))
      (gen R (mix (backWord x i) (backWord y j) v)) := by
  apply cut_as
  · intro k
    obtain ⟨h,g⟩ := front i j u v k
    exact Prod.ext (congrArg x (Fin.ext h)) (congrArg y (Fin.ext g))
  · intro k
    obtain ⟨h,g⟩ := back i j u v k
    exact Prod.ext (congrArg x (Fin.ext h)) (congrArg y (Fin.ext g))

section
variable {X Y : ChainComplex (ModuleCat.{0} R) ℕ} {I J : Type} [Fintype I] [Fintype J]

private theorem box_sum (e : p+q = n) (f : I → X.X p) (g : J → Y.X q) :
    box e (∑ i, f i) (∑ j, g j) = ∑ i, ∑ j, box e (f i) (g j) := by
  simp only [box, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_comm

private theorem box_smul (e : p+q = n) (x : X.X p) (y : Y.X q) (a b : ℤ) :
    box e (a • x) (b • y) = (a*b) • box e x y := by
  rw [box, box, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_zsmul,
    map_zsmul, mul_smul]

end

@[expose] def sh (A B : Type) : N₀ A ⊗ N₀ B ⟶ N₀ (A × B) :=
  letI := translationLax R
  μ tr A B

@[expose] def diag (A : Type) : N₀ A ⟶ N₀ A ⊗ N₀ A := normalized R (E A)

private theorem sh_gen (x : Fin (p+1) → A) (y : Fin (q+1) → B) :
    (sh R A B).f (p+q) (box rfl (gen R x) (gen R y)) =
      ∑ s : Path p q (p+q), s.sign • gen R (mix x y s) := shuffle_gen R x y

private theorem diag_gen (x : Fin (n+1) → A) :
    (diag R A).f n (gen R x) = ∑ i : Fin (n+1), cut R x i := diagonal_gen R x

private theorem two_cuts (x : Fin (p+1) → A) (y : Fin (q+1) → B)
    (i : Fin (p+1)) (j : Fin (q+1)) :
    (sh R A B ⊗ₘ sh R A B).f (p+q)
      ((tensorμ (N₀ A) (N₀ A) (N₀ B) (N₀ B)).f (p+q)
        (box rfl (cut R x i) (cut R y j))) =
    ∑ u : Path i j (i.val+j.val), ∑ v : Path (p-i) (q-j) (p-i+(q-j)),
      (join i j u v).sign • cut R (mix x y (join i j u v)) ⟨i.val+j.val,by omega⟩ := by
  rw [cut, cut, box_middle _ _ _ rfl rfl (by omega), map_zsmul, box_map]
  rw [sh_gen, sh_gen, box_sum R, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [box_smul, term, sign, mul_smul _ (u.sign * v.sign)]

private theorem reindex {D : Type} [AddCommMonoid D]
    (f : Path p q (p+q) → Fin (p+q+1) → D) :
    (∑ s, ∑ k, f s k) =
      ∑ i : Fin (p+1), ∑ j : Fin (q+1), ∑ u : Path i j (i.val+j.val),
        ∑ v : Path (p-i) (q-j) (p-i+(q-j)), f (join i j u v) ⟨i.val+j.val,by omega⟩ := by
  let : Fintype (Pieces p q) := by unfold Pieces; infer_instance
  rw [← Fintype.sum_prod_type', ← (equiv p q).sum_comp]
  simp only [Pieces, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  erw [equiv_apply]
  rfl

private theorem gen_ext {D : ModuleCat.{0} R} {f g : (N₀ A).X n ⟶ D}
    (h : ∀ x : Fin (n+1) → A, f (gen R x) = g (gen R x)) : f = g := by
  apply SSet.normalizedChainComplex_hom_ext (X := E A) (R := M)
  intro x _
  ext : 2
  have hx := h (word _ _ x)
  rw [gen, Equiv.symm_apply_apply] at hx
  exact hx

private theorem tensor_ext {Z : ChainComplex (ModuleCat.{0} R) ℕ}
    {f g : N₀ A ⊗ N₀ B ⟶ Z}
    (h : ∀ {p q : ℕ} (x : Fin (p+1) → A) (y : Fin (q+1) → B),
      f.f (p+q) (box rfl (gen R x) (gen R y)) = g.f (p+q) (box rfl (gen R x) (gen R y))) :
    f = g := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q (e : p+q = n) => ?_
  subst n
  refine ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
  let l := ModuleCat.ofHom ((TensorProduct.mk R ((N₀ A).X p) ((N₀ B).X q)).flip b) ≫
    ιTensorObj (N₀ A) (N₀ B) p q _ rfl
  suffices l ≫ f.f (p+q) = l ≫ g.f (p+q) from ConcreteCategory.congr_hom this a
  apply gen_ext R (A := A) (n := p)
  intro x
  let k := ModuleCat.ofHom (TensorProduct.mk R ((N₀ A).X p) ((N₀ B).X q) (gen R x)) ≫
    ιTensorObj (N₀ A) (N₀ B) p q _ rfl
  suffices k ≫ f.f (p+q) = k ≫ g.f (p+q) from ConcreteCategory.congr_hom this b
  exact gen_ext R (A := B) (n := q) (fun y => h x y)

/-- The binary shuffle preserves the normalized diagonals, with the
middle two factors interchanged by the chain braiding. -/
theorem interchange (A B : Type) :
    sh R A B ≫ diag R (A × B) =
      (diag R A ⊗ₘ diag R B) ≫
        tensorμ (N₀ A) (N₀ A) (N₀ B) (N₀ B) ≫ (sh R A B ⊗ₘ sh R A B) := by
  apply tensor_ext R (A := A) (B := B)
  intro p q x y
  rw [comp_f, ModuleCat.comp_apply, sh_gen, map_sum, comp_f, comp_f,
    ModuleCat.comp_apply, ModuleCat.comp_apply, box_map, diag_gen, diag_gen, box_sum R]
  simp only [map_zsmul, diag_gen, Finset.smul_sum, map_sum]
  rw [reindex]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (two_cuts R x y i j).symm

end Masullo.Complete.EInfinity.ShuffleCut
