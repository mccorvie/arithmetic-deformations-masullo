module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Scalars

/-! # Restriction along the augmentation on arbitrary strict commutative dg algebras -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.StrictBE

open CategoryTheory MonoidalCategory HomologicalComplex Equiv BarrattEccles InjectionBar Element
open RealizationBE (elem elem_injective)
open scoped MonObj Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} {r m : ℕ} {k : Fin r → ℕ}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "Op" i:max => Homogeneous (DGOperad.obj (BE R) i)
variable (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ))
local notation "E₀" => Element (R := R) (CommMon.X A)
local notation "X₀" => CommMon.X A
local notation "O" => BEChainAction.ops (family A)

section
open Labelled

private theorem order_sign (b : (Σ i, Fin (k i)) ≃ Fin m) (p : Fin m → ℤ) :
    (inversionDegree p (leafOrder b)).negOnePow =
      (BarrattEccles.crossings b (fun _ ↦ 0) (fun i ↦ (p i).natAbs) : ℤ).negOnePow := by
  have hm : ∑ i, k i = m := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr b
  subst m
  let g := (slots k).symm.trans b
  have he : (List.finRange (∑ i, k i)).map g = leafOrder b := by
    rw [← slotOrder k]
    simp only [leafOrder, List.map_flatMap, List.map_map, Function.comp_def, g,
      Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [← he]
  have h := RealizationBE.permutation_sign g (fun i ↦ p (g i))
  simp only [apply_symm_apply] at h
  rw [h]
  simp only [inversions, BarrattEccles.crossings, apply_symm_apply, zero_mul, ite_self,
    Finset.sum_const_zero, zero_add]
  rfl

private theorem prod_deg (d : ∀ i, Op (k i)) :
    (scalarProd (fun i ↦ coeff (d i))).deg = ∑ i, (d i).deg := by
  induction r with
  | zero => rw [Fin.sum_univ_zero]; rfl
  | succ r ih =>
    rw [scalarProd, Fin.sum_univ_succ]
    exact congrArg ((d 0).deg + ·) (ih (k := fun i ↦ k i.succ) (fun i ↦ d i.succ))

private theorem subst_sign (b : (Σ i, Fin (k i)) ≃ Fin m)
    (a : Op r) (d : ∀ i, Op (k i)) (p : Fin m → ℤ) (v : E₀) :
    let s := times (coeff a) (scalarProd (fun i ↦ coeff (d i)))
    (scale s v).sign (inversionDegree p (leafOrder b)).negOnePow =
      (scale s v).sign (BarrattEccles.crossings b (fun i ↦ (d i).deg)
        (fun i ↦ (p i).natAbs) : ℤ).negOnePow := by
  dsimp only
  by_cases h : ∀ i, (d i).deg = 0
  · rw [order_sign, funext h]
  · have hn : (times (coeff a) (scalarProd (fun i ↦ coeff (d i)))).deg ≠ 0 := by
      change (coeff a).deg + (scalarProd (fun i ↦ coeff (d i))).deg ≠ 0
      rw [prod_deg]
      exact fun e ↦ h (fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp
        (Nat.add_eq_zero_iff.mp e).2 i (Finset.mem_univ i))
    rw [scale_pos _ hn]
    apply congrArg (Element.mk _)
    exact (smul_zero _).trans (smul_zero _).symm

private theorem eval_sub (b : (Σ i, Fin (k i)) ≃ Fin m)
    (a : Op r) (d : ∀ i, Op (k i)) (x : Fin m → E₀) :
    (family A).eval ((a.pair (Homogeneous.pack d)).map ((BE R).sub b)) x =
      ((family A).eval a (fun i ↦ (family A).eval (d i) (fun j ↦ x (b ⟨i,j⟩)))).sign
        (BarrattEccles.crossings b (fun i ↦ (d i).deg) (fun j ↦ (x j).deg.natAbs) : ℤ).negOnePow := by
  simp only [eval_eq, coeff_sub]
  rw [product_sub A b, scale_sign, scale_product, ← scale_times]
  exact subst_sign A b a d _ _

end

theorem run (a : Op r) (x : Fin r → (Σ i : ℤ, ↥((X₀).X i))) :
    elem (K := X₀) ((O).run a x) =
      scale (coeff a) (product A (fun i ↦ elem (K := X₀) (x i)) (List.finRange r)) :=
  ((family A).run _ _).trans (eval_eq _ _ _)

section

private theorem sign_cast (n : ℕ) (y : Σ i : ℤ, ↥((X₀).X i)) :
    elem (K := X₀) ⟨y.1,(-1 : R)^n • y.2⟩ =
      (elem (K := X₀) y).sign (n : ℤ).negOnePow := by
  unfold elem Element.sign
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_negOnePow_natCast]

private theorem unit_eval (x : Σ i : ℤ, ↥((X₀).X i)) :
    (O).run (r := 1) ⟨0,(BE R).unit.f 0 (1 : R)⟩ (fun _ ↦ x) = x := by
  have h : (⟨0,(BE R).unit.f 0 (1 : R)⟩ : Op 1) = BEOperations.identityVertex R 1 := by
    change (⟨0,(includeVertex R (1 : Perm (Fin 1))).f 0 (1 : R)⟩ : Op 1) = _
    rw [includeVertex, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
    rfl
  apply elem_injective (K := X₀)
  rw [h, run, coeff_vertex, scale_one]
  exact right A _

private theorem equivariant (g : Perm (Fin r)) (a : Op r)
    (x : Fin r → (Σ i : ℤ, ↥((X₀).X i))) :
    let y := (O).run a (x ∘ g.symm)
    (O).run (a.map ((BE R).action g)) x =
      ⟨y.1,(-1 : R)^inversions g.symm (fun i ↦ (x i).1.natAbs) • y.2⟩ := by
  apply elem_injective (K := X₀)
  erw [sign_cast, run, run, coeff_action, product_permute A g, scale_sign]
  rfl

private theorem substitution (b : (Σ i, Fin (k i)) ≃ Fin m)
    (a : Op r) (d : ∀ i, Op (k i)) (x : Fin m → (Σ i : ℤ, ↥((X₀).X i))) :
    let y := (O).run a (fun i ↦ (O).run (d i) (fun j ↦ x (b ⟨i,j⟩)))
    let e := BarrattEccles.crossings b (fun i ↦ (d i).deg) (fun j ↦ (x j).1.natAbs)
    (O).run ((a.pair (Homogeneous.pack d)).map ((BE R).sub b)) x =
      ⟨y.1,(-1 : R)^e • y.2⟩ := by
  apply elem_injective (K := X₀)
  erw [sign_cast, BEChainAction.run, BEChainAction.run]
  have he (i : Fin r) := (family A).run (d i) (fun j ↦ x (b ⟨i,j⟩))
  erw [funext he]
  exact eval_sub A b a d _

end

/-- The augmented operations satisfy all six laws in the homogeneous convention. -/
theorem laws : (O).Laws where
  unit := unit_eval A
  equivariant := equivariant A
  substitute := substitution A
  differential := (family A).differential
  nullary := (family A).nullary_run
  binary := (family A).binary_run

/-- The strict algebra regarded as a Barratt–Eccles algebra. -/
@[expose] def algebra : BEAlgebra R := ⟨O, laws A⟩

theorem algebra_one : (algebra A).one = η[A.X].f 0 (1 : R) := by
  have h := run A (BEOperations.identityVertex R 0) Fin.elim0
  erw [(family A).nullary_run, coeff_vertex, scale_one] at h
  exact eq_of_heq (Element.mk.inj h).2

theorem algebra_mul (p q : ℤ) (x : A.X.X p) (y : A.X.X q) :
    (algebra A).mul p q x y = μ[A.X].f (p+q) (ιTensorObj A.X A.X p q _ rfl (x ⊗ₜ[R] y)) := by
  have h := run A (BEOperations.identityVertex R 2) ![⟨p,x⟩,⟨q,y⟩]
  erw [(family A).binary_run, coeff_vertex, scale_one] at h
  change (⟨p+q,(algebra A).mul p q x y⟩ : E₀) =
    multiply A ⟨p,x⟩ (multiply A ⟨q,y⟩ (neutral A)) at h
  rw [right] at h
  exact eq_of_heq (Element.mk.inj h).2

section
variable {A} {B : CommMon (CochainComplex (ModuleCat.{0} R) ℤ)} (f : A ⟶ B)

private theorem natural (r : ℕ) :
    (family A).action r ≫ f.hom.hom =
      (𝟙 _ ⊗ₘ manyMap (fun _ : Fin r ↦ f.hom.hom)) ≫ (family B).action r := by
  dsimp only [family]
  erw [Category.assoc, ← leftUnitor_naturality, tensorHom_comp_whiskerLeft_assoc,
    iterated_natural A f, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rfl

private theorem eval_map (a : Op r) (x : Fin r → E₀) :
    ((family A).eval a x).map f.hom.hom =
      (family B).eval a (fun i ↦ (x i).map f.hom.hom) := by
  unfold BEChainAction.eval
  erw [← Element.map_comp, natural, Element.map_comp, Element.tensor, Element.map_id, pack_map]
  rfl

/-- Strict algebra maps respect every operation. -/
@[expose] def map : algebra A ⟶ algebra B where
  map := f.hom.hom
  action := by
    intro r n p a x
    let w := fun i ↦ (⟨p i,x i⟩ : E₀)
    have h := eval_map f (r := r) ⟨n,a⟩ w
    have hx := (family A).run (r := r) ⟨n,a⟩ (fun i ↦ ⟨p i,x i⟩)
    have hy := (family B).run (r := r) ⟨n,a⟩ (fun i ↦ ⟨p i,f.hom.hom.f _ (x i)⟩)
    exact eq_of_heq (Element.mk.inj (((congrArg (Element.map f.hom.hom) hx).trans h).trans
      hy.symm)).2

end

/-- Restriction of scalars works even without K-flatness. -/
@[expose] def restrict (R : CommRingCat.{0}) :
    CommMon (CochainComplex (ModuleCat.{0} R) ℤ) ⥤ BEAlgebra R where
  obj := algebra
  map := map
  map_id _ := BEAlgebra.Hom.ext rfl
  map_comp _ _ := BEAlgebra.Hom.ext rfl

end Masullo.Complete.EInfinity.StrictBE
