module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Realization

/-! # The signed differential in every argument of the Barratt–Eccles operation -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory MonoidalPreadditive HomologicalComplex
  BarrattEccles Masullo.ADII.Higher
open scoped Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} {r : ℕ}

section

variable (X Y : CochainComplex (ModuleCat.{0} R) ℤ)

/-- Differentiate the first input of a tensor. -/
def firstD (n : ℤ) : (X ⊗ Y).X n ⟶ (X ⊗ Y).X (n+1) :=
  mapBifunctorDesc fun p q (e : p+q = n) ↦
    (X.d p (p+1) ▷ Y.X q) ≫ ιTensorObj X Y (p+1) q (n+1) (by omega)

/-- Pass the differential through one input of degree p, contributing (-1)^p. -/
def laterD (d : ∀ q, Y.X q ⟶ Y.X (q+1)) (n : ℤ) :
    (X ⊗ Y).X n ⟶ (X ⊗ Y).X (n+1) :=
  mapBifunctorDesc fun p q (e : p+q = n) ↦
    p.negOnePow • ((X.X p ◁ d q) ≫ ιTensorObj X Y p (q+1) (n+1) (by omega))

theorem ι_firstD (p q n : ℤ) (e : p+q = n) :
    ιTensorObj X Y p q n e ≫ firstD X Y n =
      (X.d p (p+1) ▷ Y.X q) ≫ ιTensorObj X Y (p+1) q (n+1) (by omega) :=
  ι_mapBifunctorDesc _ _ _ _

theorem ι_laterD (d : ∀ q, Y.X q ⟶ Y.X (q+1)) (p q n : ℤ) (e : p+q = n) :
    ιTensorObj X Y p q n e ≫ laterD X Y d n =
      p.negOnePow • ((X.X p ◁ d q) ≫ ιTensorObj X Y p (q+1) (n+1) (by omega)) :=
  ι_mapBifunctorDesc _ _ _ _

private theorem tensorD_sum (d : Fin r → ∀ q, Y.X q ⟶ Y.X (q+1))
    (h : ∀ q, Y.d q (q+1) = ∑ i, d i q) (n : ℤ) :
    (X ⊗ Y).d n (n+1) = firstD X Y n + ∑ i, laterD X Y (d i) n := by
  refine mapBifunctor.hom_ext fun p q (e : p+q = n) ↦ ?_
  rw [ιTensorObj_tensor_d, h, whiskerLeft_sum, Preadditive.sum_comp, Finset.smul_sum,
    Preadditive.comp_add, ι_firstD, Preadditive.comp_sum]
  simp only [ι_laterD]

end

/-- The i-th summand in the differential on the right-associated tensor.
Every preceding homogeneous degree contributes its Koszul sign. -/
@[expose] def inputD :
    {r : ℕ} → (K : Fin r → CochainComplex (ModuleCat.{0} R) ℤ) →
      Fin r → ∀ n, (many K).X n ⟶ (many K).X (n+1)
  | 0, _, i => Fin.elim0 i
  | r+1, K, i =>
    let L := fun j : Fin r ↦ K j.succ
    Fin.cases (firstD (K 0) (many L)) (fun j ↦ laterD (K 0) (many L) (inputD L j)) i

theorem many_d (K : Fin r → CochainComplex (ModuleCat.{0} R) ℤ) (n : ℤ) :
    (many K).d n (n+1) = ∑ i, inputD K i n := by
  induction r generalizing n with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact single_obj_d (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} R)) n (n+1)
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    let L := fun j : Fin r ↦ K j.succ
    exact tensorD_sum (K 0) (many L) (inputD L) (ih L) n

variable (A : ChainAlgebra R) (r : ℕ)
local notation "X" => Functor.obj (realization R) A
local notation "K" => (fun _ : Fin r ↦ X)
local notation "Y" => many K
local notation "P" => beCochains R r

/-- Full Leibniz formula. The first summand takes the boundary of the
operation. In the finite sum, the differential passes through the parameter
of degree p, then through all inputs strictly preceding i. -/
theorem dgAction_leibniz_all (p q n : ℤ) (e : p+q = n) :
    ιTensorObj P Y p q n e ≫ (dgAction A r).f n ≫ (X).d n (n+1) =
      ((P).d p (p+1) ▷ (Y).X q) ≫ ιTensorObj P Y (p+1) q (n+1) (by omega) ≫
        (dgAction A r).f (n+1) +
      ∑ i, p.negOnePow • (((P).X p ◁ inputD K i q) ≫
        ιTensorObj P Y p (q+1) (n+1) (by omega) ≫ (dgAction A r).f (n+1)) := by
  rw [dgAction_leibniz, many_d, whiskerLeft_sum, Preadditive.sum_comp, Finset.smul_sum]

end Masullo.Complete.EInfinity.InjectionBar
