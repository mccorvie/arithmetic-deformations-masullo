module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Total

/-! # Associativity, symmetry and unit of the mixed shuffle -/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂
  AlgebraicTopology

namespace Masullo.Complete.EInfinity.Mixed
open SimplicialShuffle
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "c" => ComplexShape.up ℤ
local notation "horiz" => ComplexShape.down ℕ
local notation "dn" => ComplexShape.embeddingDownNat
local notation "Ch" E:max => CochainComplex E ℤ
local notation "T" X:max => HomologicalComplex₂.total (HomologicalComplex.extend X dn) c
local notation "Bic" E:max => HomologicalComplex₂ E horiz c

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] [MonoidalClosed C]

local notation "sg" x:max => (Int.negOnePow x : ℤ)
local notation "ι" => ιTensorObj
variable {X Y X' Y' : Bic C}

section Components

variable {p r : ℕ} {q s i j n : ℤ}
@[reassoc]
private lemma adjusted (a : q-p = i) (b : s-r = j) (e : i+j = n)
    (l : ℕ) (m : ℤ) (hl : p+r = l) (hm : q+s = m) :
    src X Y p q r s i j n a b e ≫ (comparison X Y).f n =
      sg (q*r) • dst X Y p q r s l m n hl hm (by omega) := by
  subst l m
  exact src_comparison X Y _ _ _ _ _ _ _ a b e


@[reassoc]
private lemma src_map (f : X ⟶ X') (g : Y ⟶ Y') (a : q-p = i) (b : s-r = j) (e : i+j = n) :
    src X Y p q r s i j n a b e ≫ (total.map (extendMap f dn) c ⊗ₘ total.map (extendMap g dn) c).f n =
      ((f.f p).f q ⊗ₘ (g.f r).f s) ≫ src X' Y' p q r s i j n a b e := by
  rw [src, src, Category.assoc, ι_tensorHom_f, tensorHom_comp_tensorHom_assoc,
    incl_map, incl_map, tensorHom_comp_tensorHom_assoc]

@[reassoc]
private lemma dst_map {i : ℕ} (f : X ⟶ X') (g : Y ⟶ Y') (a : p+r = i) (b : q+s = j) (e : j-i = n) :
    dst X Y p q r s i j n a b e ≫ (total.map (extendMap (f ⊗ₘ g) dn) c).f n =
      ((f.f p).f q ⊗ₘ (g.f r).f s) ≫ dst X' Y' p q r s i j n a b e := by
  rw [dst, dst, Category.assoc, Category.assoc, incl_map, ← Category.assoc ((ι X Y _ _ _ _).f _),
    ← comp_f, ι_tensorHom_f, comp_f, Category.assoc, ι_tensorHom_f_assoc]

theorem naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (total.map (extendMap f dn) c ⊗ₘ total.map (extendMap g dn) c) ≫ comparison X' Y' =
      comparison X Y ≫ total.map (extendMap (f ⊗ₘ g) dn) c := by
  ext n : 1
  refine src_ext fun p q r s i j a b e => ?_
  rw [comp_f, comp_f, src_map_assoc, src_comparison, Preadditive.comp_zsmul,
    src_comparison_assoc, Preadditive.zsmul_comp, dst_map]



@[reassoc]
private lemma src_swap (a : q-p = i) (b : s-r = j) (e : i+j = n) :
    src X Y p q r s i j n a b e ≫ (β_ (T X) (T Y)).hom.f n =
      sg (i*j) • ((β_ ((X.X p).X q) ((Y.X r).X s)).hom ≫
        src Y X r s p q j i n b a (by omega)) := by
  rw [src, src, Category.assoc, ι_braiding, Preadditive.comp_zsmul,
    BraidedCategory.braiding_naturality_assoc]

private lemma dst_swap {i : ℕ} (a : p+r = i) (b : q+s = j) (e : j-i = n) :
    dst X Y p q r s i j n a b e ≫ (total.map (extendMap (β_ X Y).hom dn) c).f n =
      sg ((p:ℤ)*r+q*s) • ((β_ ((X.X p).X q) ((Y.X r).X s)).hom ≫
        dst Y X r s p q i j n (by omega) (by omega) e) := by
  rw [dst, dst, Category.assoc, Category.assoc, incl_map, ← Category.assoc ((ι X Y _ _ _ _).f _),
    ← comp_f, SimplicialShuffle.ι_braiding, zsmul_f_apply, comp_f, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.assoc, ι_braiding_assoc, Preadditive.zsmul_comp, Category.assoc, smul_smul, Int.negOnePow_add, Units.val_mul, ← Nat.cast_mul, Int.coe_negOnePow_natCast]

private lemma swap_exp (p r : ℕ) (q s : ℤ) :
    sg (q*r) * sg ((p:ℤ)*r+q*s) = sg ((q-p)*(s-r)) * sg (s*p) := by
  rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
    show (q-↑p)*(s-↑r)+s*↑p = q*↑r+(↑p*↑r+q*s)-2*(q*↑r) by ring,
    Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]

theorem symmetry (X Y : Bic C) :
    comparison X Y ≫ total.map (extendMap (β_ X Y).hom dn) c =
      (β_ (T X) (T Y)).hom ≫ comparison Y X := by
  ext n : 1
  refine src_ext fun p q r s i j a b e => ?_
  subst i j
  rw [comp_f, comp_f, src_comparison_assoc, Preadditive.zsmul_comp, dst_swap,
    src_swap_assoc, Preadditive.zsmul_comp, Category.assoc,
    adjusted (p := r) (q := s) (r := p) (s := q) (n := n) rfl rfl (by omega) (p+r) (q+s) (by omega) (by omega),
    Preadditive.comp_zsmul, smul_smul, smul_smul, swap_exp]

end Components

section Associativity

variable (X Y Z : Bic C)

private lemma triple_ext {n : ℤ} {M : C} {f g : ((T X ⊗ T Y) ⊗ T Z).X n ⟶ M}
    (h : ∀ (p : ℕ) (q : ℤ) (r : ℕ) (s : ℤ) (t : ℕ) (u i j k : ℤ) (a : q-p = i) (b : s-r = j) (d : u-t = k) (e : i+j+k = n),
      (src X Y p q r s i j (i+j) a b rfl ⊗ₘ incl Z t u k d) ≫
        ι (T X ⊗ T Y) (T Z) (i+j) k n e ≫ f =
      (src X Y p q r s i j (i+j) a b rfl ⊗ₘ incl Z t u k d) ≫
        ι (T X ⊗ T Y) (T Z) (i+j) k n e ≫ g) : f = g := by
  apply mapBifunctor₁₂.hom_ext
  intro i j k e
  change i+j+k = n at e
  rw [mapBifunctor₁₂.ι_eq_whiskerRight _ _ _ i j k (i+j) n rfl e]
  refine mapped_ext (X := X) (i := i)
    (tensorRight ((T Y).X j) ⋙ tensorRight ((T Z).X k)) fun p q a => ?_
  refine mapped_ext (X := Y) (i := j)
    (tensorLeft ((X.X p).X q) ⋙ tensorRight ((T Z).X k)) fun r s b => ?_
  refine mapped_ext (X := Z) (i := k)
    (tensorLeft ((X.X p).X q ⊗ (Y.X r).X s)) fun t u d => ?_
  simpa only [src, tensorHom_def', comp_whiskerRight, Category.assoc] using!
    h p q r s t u i j k a b d e

variable {p r t : ℕ} {q s u i j k n : ℤ}

@[reassoc]
private lemma src_assoc (a : q-p = i) (b : s-r = j) (d : u-t = k) (e : i+j+k = n) :
    (src X Y p q r s i j (i+j) a b rfl ⊗ₘ incl Z t u k d) ≫
      ι (T X ⊗ T Y) (T Z) (i+j) k n e ≫ (α_ (T X) (T Y) (T Z)).hom.f n =
    (α_ ((X.X p).X q) ((Y.X r).X s) ((Z.X t).X u)).hom ≫
      (incl X p q i a ⊗ₘ src Y Z r s t u j k (j+k) b d rfl) ≫
        ι (T X) (T Y ⊗ T Z) i (j+k) n (by omega) := by
  rw [src, src, ← tensorHom_comp_whiskerRight_assoc, ι_ι_associator_hom _ _ _ i j k _ _
    n rfl rfl e (by omega), associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]

@[reassoc]
private lemma assoc_f (p r t : ℕ) (m : ℤ) :
    (ι X Y p r (p+r) rfl ▷ Z.X t).f m ≫
      (ι (X ⊗ Y) Z (p+r) t (p+(r+t)) (Nat.add_assoc _ _ _)).f m ≫
      ((α_ X Y Z).hom.f (p+(r+t))).f m =
    (α_ (X.X p) (Y.X r) (Z.X t)).hom.f m ≫
      (X.X p ◁ ι Y Z r t (r+t) rfl).f m ≫
      (ι X (Y ⊗ Z) p (r+t) (p+(r+t)) rfl).f m := by
  have h := ι_ι_associator_hom X Y Z p r t (p+r) (r+t) (p+(r+t)) rfl rfl
    (Nat.add_assoc _ _ _) rfl
  simpa only [comp_f] using congrArg (fun f => f.f m) h

private lemma dst_assoc (e : q-p+(s-r)+(u-t) = n) :
    (dst X Y p q r s _ _ (q-p+(s-r)) rfl rfl (by omega) ⊗ₘ incl Z t u (u-t) rfl) ≫
      ι (T (X ⊗ Y)) (T Z) (q-p+(s-r)) (u-t) n (by omega) ≫
      (comparison (X ⊗ Y) Z).f n ≫ (total.map (extendMap (α_ X Y Z).hom dn) c).f n =
    sg ((q+s)*t) • ((α_ ((X.X p).X q) ((Y.X r).X s) ((Z.X t).X u)).hom ≫
      ((X.X p).X q ◁ (ι (Y.X r) (Z.X t) s u (s+u) rfl ≫
        (ι Y Z r t (r+t) rfl).f (s+u))) ≫
      dst X (Y ⊗ Z) p q (r+t) (s+u) (p+(r+t)) (q+(s+u)) n rfl rfl (by omega)) := by
  rw [dst, ← whiskerRight_comp_tensorHom_assoc, ← whiskerRight_comp_tensorHom_assoc,
    ← Category.assoc (_ ⊗ₘ _), ← src,
    adjusted_assoc (p := p+r) (q := q+s) (r := t) (s := u) (i := q-p+(s-r))
      (n := n) (by omega) rfl e (p+(r+t)) (q+(s+u)) (by omega) (by omega),
    Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Preadditive.comp_zsmul, dst, dst]
  congr 1
  rw [Category.assoc, Category.assoc, incl_map]
  erw [← ι_whiskerRight_assoc (ι X Y p r (p+r) rfl) (Z.X t), assoc_f_assoc,
    ι_ι_associator_hom_assoc (X.X p) (Y.X r) (Z.X t) q s u (q+s) (s+u) (q+(s+u))
      rfl rfl (add_assoc _ _ _) rfl, ι_whiskerLeft_assoc, whiskerLeft_comp, Category.assoc]
  rfl

private lemma dst_right (e : q-p+(s-r)+(u-t) = n) :
    (incl X p q (q-p) rfl ⊗ₘ dst Y Z r s t u _ _ (s-r+(u-t)) rfl rfl (by omega)) ≫
      ι (T X) (T (Y ⊗ Z)) (q-p) (s-r+(u-t)) n (by omega) ≫
        (comparison X (Y ⊗ Z)).f n =
    sg (q*↑(r+t)) • (((X.X p).X q ◁ (ι (Y.X r) (Z.X t) s u (s+u) rfl ≫
        (ι Y Z r t (r+t) rfl).f (s+u))) ≫
      dst X (Y ⊗ Z) p q (r+t) (s+u) (p+(r+t)) (q+(s+u)) n rfl rfl (by omega)) := by
  rw [dst, ← Category.assoc (ι (Y.X r) (Z.X t) _ _ _ _), ← whiskerLeft_comp_tensorHom_assoc,
    ← Category.assoc (_ ⊗ₘ _), ← src, src_comparison, Preadditive.comp_zsmul]

private lemma assoc_exp (q s : ℤ) (r t : ℕ) :
    sg (q*r) * sg ((q+s)*t) = sg (s*t) * sg (q*↑(r+t)) := by
  rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add,
    Nat.cast_add, show q*↑r+(q+s)*↑t = s*↑t+q*(↑r+↑t) by ring]

theorem associativity :
    (comparison X Y ▷ T Z) ≫ comparison (X ⊗ Y) Z ≫ total.map (extendMap (α_ X Y Z).hom dn) c =
      (α_ (T X) (T Y) (T Z)).hom ≫ (T X ◁ comparison Y Z) ≫ comparison X (Y ⊗ Z) := by
  ext n : 1
  refine triple_ext X Y Z fun p q r s t u i j k a b d e => ?_
  subst i j k
  simp only [comp_f]
  rw [src_assoc_assoc, ι_whiskerRight_assoc, tensorHom_comp_whiskerRight_assoc,
    src_comparison, zsmul_tensorHom, Preadditive.zsmul_comp, dst_assoc X Y Z e,
    ι_whiskerLeft_assoc, tensorHom_comp_whiskerLeft_assoc, src_comparison,
    tensorHom_zsmul, Preadditive.zsmul_comp, dst_right X Y Z e, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, smul_smul, smul_smul, assoc_exp]

end Associativity

section Unit

local notation "I₂" => 𝟙_ (Bic C)
local notation "I₁" => 𝟙_ (Ch C)

private lemma closed : incl I₂ 0 0 0 rfl ≫ (T I₂).d 0 1 = 0 := by
  erw [incl, Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    d₁_eq _ c (show (c).Rel (-↑(0:ℕ)) 1 by rfl) 0 1 (by rfl),
    extend_d_from_eq_zero I₂ dn _ _ 0 (ComplexShape.embeddingDownNat_f 0) (by simp),
    zero_f_apply, zero_comp, smul_zero, zero_add,
    d₂_eq _ c _ (show (c).Rel 0 1 by rfl) 1 (by rfl), Units.smul_def,
    Preadditive.comp_zsmul, Hom.comm_assoc]
  have h : ((I₂).X 0).d 0 1 = 0 := rfl
  rw [h, zero_comp, smul_zero]

variable (C) in
/-- The inclusion of the unit from bidegree (0,0). -/
def unit : I₁ ⟶ T I₂ :=
  mkHomFromSingle (incl I₂ 0 0 0 rfl) (by rintro _ rfl; exact closed)

lemma unit_zero :
    (singleObjXSelf c 0 (𝟙_ C)).inv ≫ (unit C).f 0 = incl I₂ 0 0 0 rfl := by
  erw [unit, mkHomFromSingle_f, Iso.inv_hom_id_assoc]

variable (X : Bic C)

private lemma dst_left (p : ℕ) (q n : ℤ) (a : q-p = n) :
    dst I₂ X 0 0 p q p q n (zero_add _) (zero_add _) a ≫ (total.map (extendMap (λ_ X).hom dn) c).f n =
      (λ_ ((X.X p).X q)).hom ≫ incl X p q n a := by
  rw [dst, Category.assoc, Category.assoc, incl_map,
    ← Category.assoc ((ι I₂ X 0 p p _).f _), ← comp_f, ι_leftUnitor_hom_f]
  change ι I₁ (X.X p) 0 q q _ ≫ (𝟙 _ ▷ X.X p ≫ (λ_ (X.X p)).hom).f q ≫ _ = _
  rw [id_whiskerRight, Category.id_comp, ι_leftUnitor_hom_f_assoc]
  change (𝟙 _ ▷ (X.X p).X q) ≫ _ = _
  rw [id_whiskerRight, Category.id_comp]

private lemma dst_right_unit (p : ℕ) (q n : ℤ) (a : q-p = n) :
    dst X I₂ p q 0 0 p q n rfl (add_zero _) a ≫ (total.map (extendMap (ρ_ X).hom dn) c).f n =
      (ρ_ ((X.X p).X q)).hom ≫ incl X p q n a := by
  rw [dst, Category.assoc, Category.assoc, incl_map,
    ← Category.assoc ((ι X I₂ p 0 p _).f _), ← comp_f, ι_rightUnitor_hom_f]
  change ι (X.X p) I₁ q 0 q _ ≫ (X.X p ◁ 𝟙 _ ≫ (ρ_ (X.X p)).hom).f q ≫ _ = _
  rw [whiskerLeft_id, Category.id_comp, ι_rightUnitor_hom_f_assoc]
  change ((X.X p).X q ◁ 𝟙 _) ≫ _ = _
  rw [whiskerLeft_id, Category.id_comp]

theorem left_unit :
    (λ_ (T X)).hom = (unit C ▷ T X) ≫ comparison I₂ X ≫ total.map (extendMap (λ_ X).hom dn) c := by
  apply (cancel_epi (λ_ (T X)).inv).mp
  rw [Iso.inv_hom_id]
  ext n : 1
  refine incl_ext fun p q (a : q-p = n) => ?_
  simp only [id_f, comp_f, Category.comp_id, leftUnitor_inv_f, Category.assoc]
  erw [ι_whiskerRight_assoc, ← comp_whiskerRight_assoc, unit_zero,
    leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, ← Category.assoc (_ ⊗ₘ _),
    ← src, adjusted_assoc (X := I₂) (Y := X) (p := 0) (q := 0) rfl a (zero_add n)
      p q (zero_add _) (zero_add _), zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, dst_left, Iso.inv_hom_id_assoc]

theorem right_unit :
    (ρ_ (T X)).hom = (T X ◁ unit C) ≫ comparison X I₂ ≫ total.map (extendMap (ρ_ X).hom dn) c := by
  apply (cancel_epi (ρ_ (T X)).inv).mp
  rw [Iso.inv_hom_id]
  ext n : 1
  refine incl_ext fun p q (a : q-p = n) => ?_
  simp only [id_f, comp_f, Category.comp_id, rightUnitor_inv_f, Category.assoc]
  erw [ι_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, unit_zero,
    rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← Category.assoc (_ ⊗ₘ _),
    ← src, adjusted_assoc (X := X) (Y := I₂) (r := 0) (s := 0) a rfl (add_zero n) p q rfl (add_zero _),
    show q*↑(0:ℕ) = 0 by simp, Int.negOnePow_zero, Units.val_one, one_smul, dst_right_unit,
    Iso.inv_hom_id_assoc]

end Unit

/-- Signed direct-sum total as a lax symmetric monoidal functor.
The two gradings need not be bounded in the same direction. -/
scoped instance totalLax (C : Type*) [Category* C] [Abelian C] [HasCoproducts.{0} C]
    [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] [MonoidalClosed C] :
    ((dn).extendFunctor (Ch C) ⋙ totalFunctor C c c c).LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom (unit C) comparison naturality
    (fun X Y Z => by erw [tensorHom_id, id_tensorHom]; exact associativity X Y Z)
    (fun X => by erw [tensorHom_id]; exact left_unit X)
    (fun X => by erw [id_tensorHom]; exact right_unit X)
  braided := symmetry

end Masullo.Complete.EInfinity.Mixed
