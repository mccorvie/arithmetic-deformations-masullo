module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialModuleShuffleBraided

/-!
# Totalization of nonnegative bicomplexes

We use the horizontal degree first. In a tensor the vertical degree of the
first factor crosses the horizontal degree of the second. This gives the sign
in Richter–Sagave, Proposition 2.17.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂

namespace Masullo.Complete.SimplicialShuffle
namespace Total

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "c" => ComplexShape.down ℕ
local notation "Ch" E:max => ChainComplex E ℕ
local notation "T" X:max => HomologicalComplex₂.total X c

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C] [MonoidalCategory C] [MonoidalPreadditive C]
  (X Y : HomologicalComplex₂ C c c)

section Summands

private def mappedCofan (F : C ⥤ C) [F.Additive] (i : ℕ) :
    IsColimit (Cofan.mk (F.obj ((T X).X i))
      (fun a : {a : ℕ × ℕ // a.1 + a.2 = i} =>
        F.map (X.ιTotal c a.val.1 a.val.2 i a.property))) := by
  have : Finite {a : ℕ × ℕ // a.1 + a.2 = i} :=
    inferInstanceAs (Finite ((fun a : ℕ × ℕ => a.1 + a.2) ⁻¹' {i}))
  exact isColimitCofanMkObjOfIsColimit F _ _
      (X.toGradedObject.isColimitCofanMapObj (ComplexShape.π c c c) i)

variable {X Y} {M : C} {i j : ℕ}

theorem mapped_ext (F : C ⥤ C) [F.Additive] {f g : F.obj ((T X).X i) ⟶ M}
    (h : ∀ p q (e : p+q = i), F.map (X.ιTotal c p q i e) ≫ f =
      F.map (X.ιTotal c p q i e) ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (mappedCofan X F i) _ _ fun a => h _ _ a.property

private def mappedDesc (F : C ⥤ C) [F.Additive]
    (f : ∀ p q (_ : p+q = i), F.obj ((X.X p).X q) ⟶ M) : F.obj ((T X).X i) ⟶ M :=
  Cofan.IsColimit.desc (mappedCofan X F i) fun a => f _ _ a.property

private theorem ι_mappedDesc (F : C ⥤ C) [F.Additive]
    (f : ∀ p q (_ : p+q = i), F.obj ((X.X p).X q) ⟶ M) (p q : ℕ) (e : p+q = i) :
    F.map (X.ιTotal c p q i e) ≫ mappedDesc (X := X) F f = f p q e :=
  Cofan.IsColimit.fac (mappedCofan X F i) (fun a => f _ _ a.property) ⟨(p, q), e⟩

theorem pair_ext {f g : (T X).X i ⊗ (T Y).X j ⟶ M}
    (h : ∀ p q r s (e : p+q = i) (d : r+s = j),
      (X.ιTotal c p q i e ⊗ₘ Y.ιTotal c r s j d) ≫ f =
      (X.ιTotal c p q i e ⊗ₘ Y.ιTotal c r s j d) ≫ g) : f = g := by
  refine mapped_ext (X := X) (i := i) (tensorRight ((T Y).X j)) fun p q e => ?_
  refine mapped_ext (X := Y) (i := j) (tensorLeft ((X.X p).X q)) fun r s d => ?_
  simpa only [tensorHom_def', Category.assoc] using! h p q r s e d

private def pairDesc
    (f : ∀ p q r s (_ : p+q = i) (_ : r+s = j), (X.X p).X q ⊗ (Y.X r).X s ⟶ M) :
    (T X).X i ⊗ (T Y).X j ⟶ M :=
  mappedDesc (X := X) (tensorRight _) fun p q e =>
    mappedDesc (X := Y) (tensorLeft _) fun r s d => f p q r s e d

private theorem ι_pairDesc
    (f : ∀ p q r s (_ : p+q = i) (_ : r+s = j), (X.X p).X q ⊗ (Y.X r).X s ⟶ M)
    (p q r s : ℕ) (e : p+q = i) (d : r+s = j) :
    (X.ιTotal c p q i e ⊗ₘ Y.ιTotal c r s j d) ≫ pairDesc (X := X) (Y := Y) f =
      f p q r s e d := by
  rw [tensorHom_def', Category.assoc, pairDesc]
  erw [ι_mappedDesc (X := X) (tensorRight ((T Y).X j)) _ p q e,
    ι_mappedDesc (X := Y) (tensorLeft ((X.X p).X q)) _ r s d]

end Summands

/-- The summand of the tensor of totals with bidegrees `(p,q)` and `(r,s)`. -/
@[expose] def src (p q r s i j n : ℕ) (a : p+q = i) (b : r+s = j) (e : i+j = n) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T X ⊗ T Y).X n :=
  (X.ιTotal c p q i a ⊗ₘ Y.ιTotal c r s j b) ≫ ιTensorObj (T X) (T Y) i j n e

/-- The same summand of the total of the tensor. -/
@[expose] def dst (p q r s i j n : ℕ) (a : p+r = i) (b : q+s = j) (e : i+j = n) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  ιTensorObj (X.X p) (Y.X r) q s j b ≫ (ιTensorObj X Y p r i a).f j ≫
    ιTotal (X ⊗ Y) c i j n e

variable {X Y} in
theorem src_ext {n : ℕ} {M : C} {f g : (T X ⊗ T Y).X n ⟶ M}
    (h : ∀ p q r s i j (a : p+q = i) (b : r+s = j) (e : i+j = n),
      src X Y p q r s i j n a b e ≫ f = src X Y p q r s i j n a b e ≫ g) : f = g := by
  refine mapBifunctor.hom_ext fun i j e => pair_ext fun p q r s a b => ?_
  simpa only [src, Category.assoc] using h p q r s i j a b e

private def comparisonX (n : ℕ) : (T X ⊗ T Y).X n ⟶ (T (X ⊗ Y)).X n :=
  mapBifunctorDesc fun i j (e : i+j = n) =>
    pairDesc (X := X) (Y := Y) (i := i) (j := j) fun p q r s a b =>
      (-1 : ℤ)^(q*r) • dst X Y p q r s (p+r) (q+s) n rfl rfl (by omega)

@[reassoc]
private theorem src_comparisonX (p q r s i j n : ℕ) (a : p+q = i) (b : r+s = j) (e : i+j = n) :
    src X Y p q r s i j n a b e ≫ comparisonX X Y n =
      (-1 : ℤ)^(q*r) • dst X Y p q r s (p+r) (q+s) n rfl rfl (by omega) := by
  rw [src, Category.assoc, comparisonX, ι_mapBifunctorDesc, ι_pairDesc]

section Differential

private lemma horizontal (p q i : ℕ) (a : p+q = i) :
    X.d₁ c (p+1) q i = (X.d (p+1) p).f q ≫ X.ιTotal c p q i a := by
  rw [X.d₁_eq c (show (c).Rel (p+1) p by simp) q i a]
  exact one_smul ℤˣ _

private lemma vertical (p q i : ℕ) (a : p+q = i) :
    X.d₂ c p (q+1) i = (-1 : ℤ)^p • ((X.X p).d (q+1) q ≫ X.ιTotal c p q i a) := by
  rw [X.d₂_eq c p (show (c).Rel (q+1) q by simp) i a, Units.smul_def]
  rfl

private lemma horizontal_zero (q i : ℕ) : X.d₁ c 0 q i = 0 :=
  X.d₁_eq_zero c _ _ _ (by simp)

private lemma vertical_zero (p i : ℕ) : X.d₂ c p 0 i = 0 :=
  X.d₂_eq_zero c _ _ _ (by simp)

-- Four terms in the differential of the unsigned target inclusion.
private def dP (p q r s n : ℕ) (h : p+q+(r+s) = n+1) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  if hp : p = 0 then 0 else
    ((X.d p (p-1)).f q ▷ (Y.X r).X s) ≫
      dst X Y (p-1) q r s _ _ n rfl rfl (by omega)

private def dQ (p q r s n : ℕ) (h : p+q+(r+s) = n+1) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  if hq : q = 0 then 0 else
    (-1 : ℤ)^(p+r) • (((X.X p).d q (q-1) ▷ (Y.X r).X s) ≫
      dst X Y p (q-1) r s _ _ n rfl rfl (by omega))

private def dR (p q r s n : ℕ) (h : p+q+(r+s) = n+1) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  if hr : r = 0 then 0 else
    (-1 : ℤ)^p • (((X.X p).X q ◁ (Y.d r (r-1)).f s) ≫
      dst X Y p q (r-1) s _ _ n rfl rfl (by omega))

private def dS (p q r s n : ℕ) (h : p+q+(r+s) = n+1) :
    (X.X p).X q ⊗ (Y.X r).X s ⟶ (T (X ⊗ Y)).X n :=
  if hs : s = 0 then 0 else
    (-1 : ℤ)^(p+r) • (-1 : ℤ)^q • (((X.X p).X q ◁ (Y.X r).d s (s-1)) ≫
      dst X Y p q r (s-1) _ _ n rfl rfl (by omega))

private lemma signQ (p q r : ℕ) :
    (-1 : ℤ)^p * (-1)^(q*r) = (-1)^((q+1)*r) * (-1)^(p+r) := by
  have e : (-1 : ℤ)^r * (-1)^r = 1 := by rw [← mul_pow]; simp
  rw [Nat.succ_mul, pow_add, pow_add, mul_mul_mul_comm, e, mul_one, mul_comm]

private lemma srcP (p q r s i j n : ℕ) (a : p+q = i+1) (b : r+s = j) (e : i+j = n) :
    (X.d₁ c p q i ⊗ₘ Y.ιTotal c r s j b) ≫ ιTensorObj (T X) (T Y) i j n e ≫
      comparisonX X Y n = (-1 : ℤ)^(q*r) • dP X Y p q r s n (by omega) := by
  cases p with
  | zero => simp [horizontal_zero, dP]
  | succ p =>
    rw [horizontal X p q i (by omega), ← whiskerRight_comp_tensorHom_assoc,
      ← Category.assoc (X.ιTotal _ _ _ _ _ ⊗ₘ _), ← src, src_comparisonX, Preadditive.comp_zsmul]
    simp only [dP, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one]

private lemma srcQ (p q r s i j n : ℕ) (a : p+q = i+1) (b : r+s = j) (e : i+j = n) :
    (X.d₂ c p q i ⊗ₘ Y.ιTotal c r s j b) ≫ ιTensorObj (T X) (T Y) i j n e ≫
      comparisonX X Y n = (-1 : ℤ)^(q*r) • dQ X Y p q r s n (by omega) := by
  cases q with
  | zero => simp [vertical_zero, dQ]
  | succ q =>
    rw [vertical X p q i (by omega), zsmul_tensorHom, Preadditive.zsmul_comp,
      ← whiskerRight_comp_tensorHom_assoc,
      ← Category.assoc (X.ιTotal _ _ _ _ _ ⊗ₘ _), ← src, src_comparisonX, Preadditive.comp_zsmul]
    simp only [dQ, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, smul_smul, signQ]

private lemma srcR (p q r s i j n : ℕ) (a : p+q = i) (b : r+s = j+1) (e : i+j = n) :
    (-1 : ℤ)^i • ((X.ιTotal c p q i a ⊗ₘ Y.d₁ c r s j) ≫
      ιTensorObj (T X) (T Y) i j n e ≫ comparisonX X Y n) =
      (-1 : ℤ)^(q*r) • dR X Y p q r s n (by omega) := by
  cases r with
  | zero => simp [horizontal_zero, dR]
  | succ r =>
    rw [horizontal Y r s j (by omega), ← whiskerLeft_comp_tensorHom_assoc,
      ← Category.assoc (X.ιTotal _ _ _ _ _ ⊗ₘ _), ← src, src_comparisonX, Preadditive.comp_zsmul]
    simp only [dR, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, smul_smul,
      Nat.mul_succ, ← a, pow_add]
    congr 1
    ac_rfl

private lemma srcS (p q r s i j n : ℕ) (a : p+q = i) (b : r+s = j+1) (e : i+j = n) :
    (-1 : ℤ)^i • ((X.ιTotal c p q i a ⊗ₘ Y.d₂ c r s j) ≫
      ιTensorObj (T X) (T Y) i j n e ≫ comparisonX X Y n) =
      (-1 : ℤ)^(q*r) • dS X Y p q r s n (by omega) := by
  cases s with
  | zero => simp [vertical_zero, dS]
  | succ s =>
    rw [vertical Y r s j (by omega), tensorHom_zsmul, Preadditive.zsmul_comp,
      ← whiskerLeft_comp_tensorHom_assoc,
      ← Category.assoc (X.ιTotal _ _ _ _ _ ⊗ₘ _), ← src, src_comparisonX, Preadditive.comp_zsmul]
    simp only [dS, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, smul_smul, ← a, pow_add]
    congr 1
    ac_rfl

private lemma srcD₁ (p q r s i j n : ℕ) (a : p+q = i) (b : r+s = j) (e : i+j = n+1) :
    src X Y p q r s i j (n+1) a b e ≫
      mapBifunctor.D₁ (T X) (T Y) (curriedTensor C) c (n+1) n ≫ comparisonX X Y n =
      (-1 : ℤ)^(q*r) • (dP X Y p q r s n (by omega) + dQ X Y p q r s n (by omega)) := by
  rw [src, Category.assoc]
  cases i with
  | zero =>
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    obtain rfl : j = n+1 := by omega
    rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, comp_zero]
    simp [dP, dQ]
  | succ i =>
    rw [ChainComplex.ιTensorObj_D₁_succ_assoc, tensorHom_comp_whiskerRight_assoc,
      total_d, Preadditive.comp_add, ι_D₁, ι_D₂, MonoidalPreadditive.add_tensor,
      Preadditive.add_comp, srcP X Y _ _ _ _ _ _ _ a, srcQ X Y _ _ _ _ _ _ _ a, smul_add]

private lemma srcD₂ (p q r s i j n : ℕ) (a : p+q = i) (b : r+s = j) (e : i+j = n+1) :
    src X Y p q r s i j (n+1) a b e ≫
      mapBifunctor.D₂ (T X) (T Y) (curriedTensor C) c (n+1) n ≫ comparisonX X Y n =
      (-1 : ℤ)^(q*r) • (dR X Y p q r s n (by omega) + dS X Y p q r s n (by omega)) := by
  rw [src, Category.assoc]
  cases j with
  | zero =>
    obtain rfl : r = 0 := by omega
    obtain rfl : s = 0 := by omega
    obtain rfl : i = n+1 := by omega
    rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, comp_zero]
    simp [dR, dS]
  | succ j =>
    rw [ChainComplex.ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp, Category.assoc,
      Preadditive.comp_zsmul, tensorHom_comp_whiskerLeft_assoc, total_d, Preadditive.comp_add,
      ι_D₁, ι_D₂, MonoidalPreadditive.tensor_add, Preadditive.add_comp, smul_add,
      srcR X Y _ _ _ _ _ _ _ a b, srcS X Y _ _ _ _ _ _ _ a b, smul_add]

private lemma dstP (p q r s i j n : ℕ) (a : p+r = i+1) (b : q+s = j) (e : i+j = n) :
    ιTensorObj (X.X p) (Y.X r) q s j b ≫
      (ιTensorObj X Y p r (i+1) a ≫
        mapBifunctor.D₁ X Y (curriedTensor (Ch C)) c (i+1) i).f j ≫
      ιTotal (X ⊗ Y) c i j n e = dP X Y p q r s n (by omega) := by
  cases p with
  | zero =>
    obtain rfl : r = i+1 := by omega
    rw [ChainComplex.ιTensorObj_D₁_zero, zero_f_apply, zero_comp, comp_zero]
    simp [dP]
  | succ p =>
    rw [ChainComplex.ιTensorObj_D₁_succ, comp_f, Category.assoc, ι_whiskerRight_assoc]
    obtain rfl : i = p+r := by omega
    subst j
    simp only [dP, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, dst]

private lemma dstR (p q r s i j n : ℕ) (a : p+r = i+1) (b : q+s = j) (e : i+j = n) :
    ιTensorObj (X.X p) (Y.X r) q s j b ≫
      (ιTensorObj X Y p r (i+1) a ≫
        mapBifunctor.D₂ X Y (curriedTensor (Ch C)) c (i+1) i).f j ≫
      ιTotal (X ⊗ Y) c i j n e = dR X Y p q r s n (by omega) := by
  cases r with
  | zero =>
    obtain rfl : p = i+1 := by omega
    rw [ChainComplex.ιTensorObj_D₂_zero, zero_f_apply, zero_comp, comp_zero]
    simp [dR]
  | succ r =>
    rw [ChainComplex.ιTensorObj_D₂_succ, zsmul_f_apply, comp_f, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.assoc, ι_whiskerLeft_assoc]
    obtain rfl : i = p+r := by omega
    subst j
    simp only [dR, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, dst]

private lemma dstQ (p q r s i j n : ℕ) (a : p+r = i) (b : q+s = j+1) (e : i+j = n) :
    (-1 : ℤ)^i • (ιTensorObj (X.X p) (Y.X r) q s (j+1) b ≫
      mapBifunctor.D₁ (X.X p) (Y.X r) (curriedTensor C) c (j+1) j ≫
      (ιTensorObj X Y p r i a).f j ≫ ιTotal (X ⊗ Y) c i j n e) =
      dQ X Y p q r s n (by omega) := by
  cases q with
  | zero =>
    obtain rfl : s = j+1 := by omega
    rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, smul_zero]
    simp [dQ]
  | succ q =>
    rw [ChainComplex.ιTensorObj_D₁_succ_assoc]
    obtain rfl : j = q+s := by omega
    subst i
    simp only [dQ, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, dst]

private lemma dstS (p q r s i j n : ℕ) (a : p+r = i) (b : q+s = j+1) (e : i+j = n) :
    (-1 : ℤ)^i • (ιTensorObj (X.X p) (Y.X r) q s (j+1) b ≫
      mapBifunctor.D₂ (X.X p) (Y.X r) (curriedTensor C) c (j+1) j ≫
      (ιTensorObj X Y p r i a).f j ≫ ιTotal (X ⊗ Y) c i j n e) =
      dS X Y p q r s n (by omega) := by
  cases s with
  | zero =>
    obtain rfl : q = j+1 := by omega
    rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, smul_zero]
    simp [dS]
  | succ s =>
    rw [ChainComplex.ιTensorObj_D₂_succ_assoc, Preadditive.zsmul_comp, Category.assoc]
    obtain rfl : j = q+s := by omega
    subst i
    simp only [dS, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one, dst]

private lemma tensor_d_eq {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    [MonoidalPreadditive D] (U V : Ch D) (i : ℕ) :
    (U ⊗ V).d (i+1) i =
      mapBifunctor.D₁ U V (curriedTensor D) c (i+1) i +
      mapBifunctor.D₂ U V (curriedTensor D) c (i+1) i :=
  mapBifunctor.d_eq _ _ _ _ _ _

private lemma dstD₁ (p q r s i j n : ℕ) (a : p+r = i) (b : q+s = j) (e : i+j = n+1) :
    dst X Y p q r s i j (n+1) a b e ≫ D₁ (X ⊗ Y) c (n+1) n =
      dP X Y p q r s n (by omega) + dR X Y p q r s n (by omega) := by
  rw [dst, Category.assoc, Category.assoc, ι_D₁]
  cases i with
  | zero =>
    obtain rfl : p = 0 := by omega
    obtain rfl : r = 0 := by omega
    rw [horizontal_zero]
    simp [dP, dR]
  | succ i =>
    have e' : i+j = n := by omega
    rw [horizontal _ i j n e', ← Category.assoc ((ιTensorObj X Y _ _ _ _).f _), ← comp_f,
      tensor_d_eq, Preadditive.comp_add, add_f_apply, Preadditive.add_comp,
      Preadditive.comp_add, dstP, dstR]

private lemma dstD₂ (p q r s i j n : ℕ) (a : p+r = i) (b : q+s = j) (e : i+j = n+1) :
    dst X Y p q r s i j (n+1) a b e ≫ D₂ (X ⊗ Y) c (n+1) n =
      dQ X Y p q r s n (by omega) + dS X Y p q r s n (by omega) := by
  rw [dst, Category.assoc, Category.assoc, ι_D₂]
  cases j with
  | zero =>
    obtain rfl : q = 0 := by omega
    obtain rfl : s = 0 := by omega
    rw [vertical_zero]
    simp [dQ, dS]
  | succ j =>
    have e' : i+j = n := by omega
    erw [vertical _ i j n e', Preadditive.comp_zsmul, Preadditive.comp_zsmul,
      (ιTensorObj X Y p r i a).comm_assoc]
    erw [tensor_d_eq (X.X p) (Y.X r), Preadditive.add_comp, Preadditive.comp_add,
      smul_add, dstQ, dstS]

private lemma comparison_comm (n : ℕ) :
    comparisonX X Y (n+1) ≫ (T (X ⊗ Y)).d (n+1) n =
      (T X ⊗ T Y).d (n+1) n ≫ comparisonX X Y n := by
  refine src_ext fun p q r s i j a b e => ?_
  rw [src_comparisonX_assoc, Preadditive.zsmul_comp, total_d, Preadditive.comp_add,
    dstD₁, dstD₂, tensor_d_eq, Preadditive.add_comp, Preadditive.comp_add,
    srcD₁, srcD₂, ← smul_add, add_add_add_comm]

end Differential

/-- Paper: RS Proposition 2.17, p. 9. The signed comparison from the tensor
of two totals to the total of the tensor, as a chain map. -/
def comparison : T X ⊗ T Y ⟶ T (X ⊗ Y) where
  f := comparisonX X Y
  comm' := by rintro _ n rfl; exact comparison_comm X Y n

/-- Paper: RS Proposition 2.17, p. 9. The sign is the product of the first
vertical and second horizontal degrees in the exponent. -/
@[reassoc]
theorem src_comparison (p q r s i j n : ℕ) (a : p+q = i) (b : r+s = j) (e : i+j = n) :
    src X Y p q r s i j n a b e ≫ (comparison X Y).f n =
      (-1 : ℤ)^(q*r) • dst X Y p q r s (p+r) (q+s) n rfl rfl (by omega) :=
  src_comparisonX X Y p q r s i j n a b e

end Total
end Masullo.Complete.SimplicialShuffle
