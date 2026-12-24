module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Augmentation
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Products

/-! # Scalar restriction of the strict multiplication -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.StrictBE

open CategoryTheory MonoidalCategory HomologicalComplex Equiv BarrattEccles InjectionBar Element
open scoped MonObj Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} {r : ℕ}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "U" => (𝟙_ (ChainComplex (ModuleCat R : Type 1) ℕ))
local notation "S" => Homogeneous U
local notation "dn" => ComplexShape.embeddingDownNat
local notation "Op" i:max => Homogeneous (DGOperad.obj (BE R) i)

/-- Reindex the augmentation as a map of cochain complexes. -/
@[expose] def cochainCounit (R : CommRingCat.{0}) (r : ℕ) :
    beCochains R r ⟶ 𝟙_ (CochainComplex (ModuleCat.{0} R) ℤ) :=
  extendMap (BE_counit R r) dn ≫
    (extendSingleIso dn (ModuleCat.of R R) 0 0 (ComplexShape.embeddingDownNat_f 0)).hom

section
variable {X : CochainComplex (ModuleCat.{0} R) ℤ}

/-- A scalar acts by zero in positive homological degree, landing in
the shifted target even when its value is zero. -/
@[expose] def scale : S → Element (R := R) X → Element (R := R) X
  | ⟨0,c⟩, x => ⟨x.deg,id (α := R) c • x.val⟩
  | ⟨n+1,_⟩, x => ⟨-↑(n+1 : ℕ) + x.deg,0⟩

theorem scale_one (x : Element (R := R) X) : scale (scalar R) x = x := by
  exact congrArg (Element.mk x.deg) (one_smul R x.val)

theorem scale_sign (a : S) (x : Element (R := R) X) (z : ℤˣ) :
    scale a (x.sign z) = (scale a x).sign z := by
  rcases a with ⟨_|n,c⟩
  · exact congrArg (Element.mk _) (smul_comm (id (α := R) c) (z : ℤ) x.val)
  · exact congrArg (Element.mk _) (smul_zero (z : ℤ)).symm

theorem scale_pos (a : S) (h : a.deg ≠ 0) (x : Element (R := R) X) :
    scale a x = ⟨-↑a.deg + x.deg,0⟩ := by
  rcases a with ⟨_|n,c⟩
  · exact (h rfl).elim
  · rfl

private lemma mk_zero {i j : ℤ} (h : i = j) :
    (⟨i,0⟩ : Element (R := R) X) = ⟨j,0⟩ := by subst j; rfl

private theorem times_zero (a b : R) :
    times (R := R) ⟨0,a⟩ ⟨0,b⟩ = ⟨0,a*b⟩ := by
  apply congrArg (Homogeneous.mk 0)
  exact (ConcreteCategory.congr_hom (ι_rightUnitor_hom_f U 0) (a ⊗ₜ[R] b)).trans (mul_comm b a)

theorem scale_times (a b : S) (x : Element (R := R) X) :
    scale (times a b) x = scale a (scale b x) := by
  rcases a with ⟨_|i,a⟩ <;> rcases b with ⟨_|j,b⟩
  · rw [times_zero]
    exact congrArg (Element.mk _) (mul_smul (id (α := R) a) (id (α := R) b) x.val)
  · rw [scale_pos _ (show 0 + (j+1) ≠ 0 by omega)]
    simp only [scale]
    refine Eq.trans (mk_zero ?_) (congrArg (Element.mk _) (smul_zero (id (α := R) a))).symm
    dsimp only [times, Homogeneous.map, Homogeneous.pair]
    omega
  · rw [scale_pos _ (show i+1+0 ≠ 0 by omega), scale, scale]
    rfl
  · rw [scale_pos _ (show i+1+(j+1) ≠ 0 by omega), scale, scale]
    apply mk_zero
    dsimp only [times, Homogeneous.map, Homogeneous.pair]
    omega

private theorem parameter_zero (a : ((BE R).obj r).X 0) :
    (RealizationBE.parameter (R := R) (r := r) ⟨0,a⟩).map (cochainCounit R r) =
      ⟨0,(BE_counit R r).f 0 a⟩ := by
  apply congrArg (Element.mk 0)
  let e := ComplexShape.embeddingDownNat_f 0
  let B := (BE R).obj r
  change (cochainCounit R r).f 0 ((B.extendXIso dn e).inv a) = _
  erw [cochainCounit, comp_f, extendMap_f _ dn e, extendSingleIso_hom_f,
    ← ModuleCat.comp_apply, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem from_parameter (a : Op r) (x : Element (R := R) X) :
    (((RealizationBE.parameter a).map (cochainCounit R r)).pair x).map (λ_ X).hom =
      scale (coeff a) x := by
  rcases a with ⟨_|i,a⟩
  · rw [parameter_zero, pair_eq _ x (zero_add x.deg)]
    exact congrArg (Element.mk x.deg) (ConcreteCategory.congr_hom
      (ι_leftUnitor_hom_f X x.deg) ((BE_counit R r).f 0 a ⊗ₜ[R] x.val))
  · let z := (RealizationBE.parameter (R := R) (r := r) ⟨i+1,a⟩).map (cochainCounit R r)
    have h : z.val = 0 := by
      have hz : Limits.IsZero ((𝟙_ Ch).X z.deg) :=
        isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) z.deg
          (by change -↑(i+1 : ℕ) ≠ (0:ℤ); omega)
      exact (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) z.val)
    change (z.pair x).map (λ_ X).hom = ⟨z.deg+x.deg,0⟩
    unfold Element.map Element.pair
    dsimp only
    rw [h, TensorProduct.zero_tmul, map_zero, map_zero]

end

variable (A : CommMon (CochainComplex (ModuleCat.{0} R) ℤ))
local notation "E₀" => Element (R := R) (CommMon.X A)

section

private theorem scale_left (a : S) (x y : E₀) :
    multiply A (scale a x) y = scale a (multiply A x y) := by
  rcases a with ⟨_|i,a⟩
  · apply congrArg (Element.mk (x.deg+y.deg))
    dsimp only [multiply, Element.map, Element.pair, scale]
    erw [← TensorProduct.smul_tmul', map_smul, map_smul]
    rfl
  · dsimp only [scale, multiply, Element.map, Element.pair]
    erw [TensorProduct.zero_tmul, map_zero, map_zero]
    exact mk_zero (add_assoc _ _ _)

private theorem scale_right (a : S) (x y : E₀) :
    multiply A x (scale a y) = scale a (multiply A x y) := by
  rcases a with ⟨_|i,a⟩
  · apply congrArg (Element.mk (x.deg+y.deg))
    dsimp only [multiply, Element.map, Element.pair, scale]
    erw [TensorProduct.tmul_smul, map_smul, map_smul]
    rfl
  · dsimp only [scale, multiply, Element.map, Element.pair]
    erw [TensorProduct.tmul_zero, map_zero, map_zero]
    exact mk_zero (add_left_comm _ _ _)

theorem scale_product (a : Fin r → S) (x : Fin r → E₀) :
    product A (fun i ↦ scale (a i) (x i)) (List.finRange r) =
      scale (scalarProd a) (product A x (List.finRange r)) := by
  induction r with
  | zero => exact (scale_one _).symm
  | succ r ih =>
    rw [List.finRange_succ, product, product_map, product, product_map,
      scalarProd, scale_times, scale_left, ih (fun i ↦ a i.succ) (fun i ↦ x i.succ),
      scale_right]

end

/-- Restriction of the strict operations along the augmentation. -/
@[expose] def family : BEChainAction R where
  X := A.X
  action n := (cochainCounit R n ⊗ₘ iterated A n) ≫ (λ_ A.X).hom

theorem eval_eq (a : Op r) (x : Fin r → E₀) :
    (family A).eval a x = scale (coeff a) (product A x (List.finRange r)) := by
  change ((RealizationBE.parameter a).pair (Element.pack x)).map
    ((cochainCounit R r ⊗ₘ iterated A r) ≫ (λ_ A.X).hom) = _
  rw [Element.map_comp, Element.tensor, iterated_pack, from_parameter]

end Masullo.Complete.EInfinity.StrictBE
