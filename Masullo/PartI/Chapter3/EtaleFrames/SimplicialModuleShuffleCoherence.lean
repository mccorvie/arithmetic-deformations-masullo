module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialModuleShuffleTotal

/-! # Coherence of the totalization comparison -/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂

namespace Masullo.Complete.SimplicialShuffle.Total

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

local notation "c" => ComplexShape.down ℕ
local notation "T" X:max => HomologicalComplex₂.total X c
local notation "ι" => ιTensorObj

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{0} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {X Y X' Y' : HomologicalComplex₂ C c c}

section Components

variable {p q r s i j n : ℕ}
@[reassoc]
private lemma adjusted (a : p+q = i) (b : r+s = j) (e : i+j = n)
    (l m : ℕ) (hl : p+r = l) (hm : q+s = m) :
    src X Y p q r s i j n a b e ≫ (comparison X Y).f n =
      (-1 : ℤ)^(q*r) • dst X Y p q r s l m n hl hm (by omega) := by
  subst l m
  exact src_comparison X Y _ _ _ _ _ _ _ a b e


@[reassoc]
private lemma src_map (f : X ⟶ X') (g : Y ⟶ Y') (a : p+q = i) (b : r+s = j) (e : i+j = n) :
    src X Y p q r s i j n a b e ≫ (total.map f c ⊗ₘ total.map g c).f n =
      ((f.f p).f q ⊗ₘ (g.f r).f s) ≫ src X' Y' p q r s i j n a b e := by
  rw [src, src, Category.assoc, ι_tensorHom_f, tensorHom_comp_tensorHom_assoc,
    ιTotal_map, ιTotal_map, tensorHom_comp_tensorHom_assoc]

@[reassoc]
private lemma dst_map (f : X ⟶ X') (g : Y ⟶ Y') (a : p+r = i) (b : q+s = j) (e : i+j = n) :
    dst X Y p q r s i j n a b e ≫ (total.map (f ⊗ₘ g) c).f n =
      ((f.f p).f q ⊗ₘ (g.f r).f s) ≫ dst X' Y' p q r s i j n a b e := by
  rw [dst, dst, Category.assoc, Category.assoc, ιTotal_map, ← Category.assoc ((ι X Y _ _ _ _).f _),
    ← comp_f, ι_tensorHom_f, comp_f, Category.assoc, ι_tensorHom_f_assoc]

theorem naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    (total.map f c ⊗ₘ total.map g c) ≫ comparison X' Y' =
      comparison X Y ≫ total.map (f ⊗ₘ g) c := by
  ext n : 1
  refine src_ext fun p q r s i j a b e => ?_
  rw [comp_f, comp_f, src_map_assoc, src_comparison, Preadditive.comp_zsmul,
    src_comparison_assoc, Preadditive.zsmul_comp, dst_map]

variable [SymmetricCategory C]

@[reassoc]
private lemma src_swap (a : p+q = i) (b : r+s = j) (e : i+j = n) :
    src X Y p q r s i j n a b e ≫ (β_ (T X) (T Y)).hom.f n =
      (-1 : ℤ)^(i*j) • ((β_ ((X.X p).X q) ((Y.X r).X s)).hom ≫
        src Y X r s p q j i n b a (by omega)) := by
  rw [src, src, Category.assoc, ι_braiding, Preadditive.comp_zsmul,
    BraidedCategory.braiding_naturality_assoc]

private lemma dst_swap (a : p+r = i) (b : q+s = j) (e : i+j = n) :
    dst X Y p q r s i j n a b e ≫ (total.map (β_ X Y).hom c).f n =
      (-1 : ℤ)^(p*r+q*s) • ((β_ ((X.X p).X q) ((Y.X r).X s)).hom ≫
        dst Y X r s p q i j n (by omega) (by omega) e) := by
  rw [dst, dst, Category.assoc, Category.assoc, ιTotal_map, ← Category.assoc ((ι X Y _ _ _ _).f _),
    ← comp_f, ι_braiding, zsmul_f_apply, comp_f, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.assoc, ι_braiding_assoc, Preadditive.zsmul_comp, Category.assoc, smul_smul, pow_add]

private lemma swap_exp (p q r s : ℕ) :
    (-1 : ℤ)^(q*r) * (-1)^(p*r+q*s) = (-1)^((p+q)*(r+s)) * (-1)^(s*p) := by
  have h : (p+q)*(r+s)+s*p = q*r+(p*r+q*s)+(s*p+s*p) := by ring
  rw [← pow_add, ← pow_add, h, pow_add _ _ (s*p+s*p), pow_add _ (s*p), ← mul_pow]
  simp

theorem symmetry (X Y : HomologicalComplex₂ C c c) :
    comparison X Y ≫ total.map (β_ X Y).hom c =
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

variable (X Y Z : HomologicalComplex₂ C c c)

private lemma triple_ext {n : ℕ} {M : C} {f g : ((T X ⊗ T Y) ⊗ T Z).X n ⟶ M}
    (h : ∀ p q r s t u i j k (a : p+q = i) (b : r+s = j) (d : t+u = k) (e : i+j+k = n),
      (src X Y p q r s i j (i+j) a b rfl ⊗ₘ Z.ιTotal c t u k d) ≫
        ι (T X ⊗ T Y) (T Z) (i+j) k n e ≫ f =
      (src X Y p q r s i j (i+j) a b rfl ⊗ₘ Z.ιTotal c t u k d) ≫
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

variable {p q r s t u i j k n : ℕ}

@[reassoc]
private lemma src_assoc (a : p+q = i) (b : r+s = j) (d : t+u = k) (e : i+j+k = n) :
    (src X Y p q r s i j (i+j) a b rfl ⊗ₘ Z.ιTotal c t u k d) ≫
      ι (T X ⊗ T Y) (T Z) (i+j) k n e ≫ (α_ (T X) (T Y) (T Z)).hom.f n =
    (α_ ((X.X p).X q) ((Y.X r).X s) ((Z.X t).X u)).hom ≫
      (X.ιTotal c p q i a ⊗ₘ src Y Z r s t u j k (j+k) b d rfl) ≫
        ι (T X) (T Y ⊗ T Z) i (j+k) n (by omega) := by
  rw [src, src, ← tensorHom_comp_whiskerRight_assoc, ι_ι_associator_hom _ _ _ i j k _ _
    n rfl rfl e (by omega), associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]

@[reassoc]
private lemma assoc_f (p r t m : ℕ) :
    (ι X Y p r (p+r) rfl ▷ Z.X t).f m ≫
      (ι (X ⊗ Y) Z (p+r) t (p+(r+t)) (Nat.add_assoc _ _ _)).f m ≫
      ((α_ X Y Z).hom.f (p+(r+t))).f m =
    (α_ (X.X p) (Y.X r) (Z.X t)).hom.f m ≫
      (X.X p ◁ ι Y Z r t (r+t) rfl).f m ≫
      (ι X (Y ⊗ Z) p (r+t) (p+(r+t)) rfl).f m := by
  have h := ι_ι_associator_hom X Y Z p r t (p+r) (r+t) (p+(r+t)) rfl rfl
    (Nat.add_assoc _ _ _) rfl
  simpa only [comp_f] using congrArg (fun f => f.f m) h

private lemma dst_assoc (e : p+q+(r+s)+(t+u) = n) :
    (dst X Y p q r s _ _ (p+q+(r+s)) rfl rfl (by omega) ⊗ₘ Z.ιTotal c t u (t+u) rfl) ≫
      ι (T (X ⊗ Y)) (T Z) (p+q+(r+s)) (t+u) n (by omega) ≫
      (comparison (X ⊗ Y) Z).f n ≫ (total.map (α_ X Y Z).hom c).f n =
    (-1 : ℤ)^((q+s)*t) • ((α_ ((X.X p).X q) ((Y.X r).X s) ((Z.X t).X u)).hom ≫
      ((X.X p).X q ◁ (ι (Y.X r) (Z.X t) s u (s+u) rfl ≫
        (ι Y Z r t (r+t) rfl).f (s+u))) ≫
      dst X (Y ⊗ Z) p q (r+t) (s+u) (p+(r+t)) (q+(s+u)) n rfl rfl (by omega)) := by
  rw [dst, ← whiskerRight_comp_tensorHom_assoc, ← whiskerRight_comp_tensorHom_assoc,
    ← Category.assoc (_ ⊗ₘ _), ← src,
    adjusted_assoc (p := p+r) (q := q+s) (r := t) (s := u) (i := p+q+(r+s))
      (n := n) (by omega) rfl e (p+(r+t)) (q+(s+u)) (by omega) (by omega),
    Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Preadditive.comp_zsmul, dst, dst]
  congr 1
  rw [Category.assoc, Category.assoc, ιTotal_map]
  erw [← ι_whiskerRight_assoc (ι X Y p r (p+r) rfl) (Z.X t), assoc_f_assoc,
    ι_ι_associator_hom_assoc (X.X p) (Y.X r) (Z.X t) q s u (q+s) (s+u) (q+(s+u))
      rfl rfl (Nat.add_assoc _ _ _) rfl, ι_whiskerLeft_assoc, whiskerLeft_comp, Category.assoc]
  rfl

private lemma dst_right (e : p+q+(r+s)+(t+u) = n) :
    (X.ιTotal c p q (p+q) rfl ⊗ₘ dst Y Z r s t u _ _ (r+s+(t+u)) rfl rfl (by omega)) ≫
      ι (T X) (T (Y ⊗ Z)) (p+q) (r+s+(t+u)) n (by omega) ≫
        (comparison X (Y ⊗ Z)).f n =
    (-1 : ℤ)^(q*(r+t)) • (((X.X p).X q ◁ (ι (Y.X r) (Z.X t) s u (s+u) rfl ≫
        (ι Y Z r t (r+t) rfl).f (s+u))) ≫
      dst X (Y ⊗ Z) p q (r+t) (s+u) (p+(r+t)) (q+(s+u)) n rfl rfl (by omega)) := by
  rw [dst, ← Category.assoc (ι (Y.X r) (Z.X t) _ _ _ _), ← whiskerLeft_comp_tensorHom_assoc,
    ← Category.assoc (_ ⊗ₘ _), ← src, src_comparison, Preadditive.comp_zsmul]

private lemma assoc_exp (q r s t : ℕ) :
    (-1 : ℤ)^(q*r) * (-1)^((q+s)*t) = (-1)^(s*t) * (-1)^(q*(r+t)) := by
  rw [← pow_add, ← pow_add, Nat.mul_add, Nat.add_mul]
  congr 1
  ac_rfl

theorem associativity :
    (comparison X Y ▷ T Z) ≫ comparison (X ⊗ Y) Z ≫ total.map (α_ X Y Z).hom c =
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

local notation "I₂" => 𝟙_ (HomologicalComplex₂ C c c)
local notation "I₁" => 𝟙_ (ChainComplex C ℕ)

variable (C) in
/-- Paper: RS Proposition 2.17, p. 9. The unit is the inclusion of bidegree (0,0). -/
def unit : I₁ ⟶ T I₂ :=
  (ChainComplex.fromSingle₀Equiv _ _).symm (ιTotal I₂ c 0 0 0 rfl)

private lemma unit_zero :
    (singleObjXSelf c 0 (𝟙_ C)).inv ≫ (unit C).f 0 = ιTotal I₂ c 0 0 0 rfl := by
  erw [unit, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  exact Category.id_comp _

variable (X : HomologicalComplex₂ C c c)

private lemma dst_left (p q n : ℕ) (a : p+q = n) :
    dst I₂ X 0 0 p q p q n (zero_add _) (zero_add _) a ≫ (total.map (λ_ X).hom c).f n =
      (λ_ ((X.X p).X q)).hom ≫ X.ιTotal c p q n a := by
  rw [dst, Category.assoc, Category.assoc, ιTotal_map,
    ← Category.assoc ((ι I₂ X 0 p p _).f _), ← comp_f, ι_leftUnitor_hom_f]
  change ι I₁ (X.X p) 0 q q _ ≫ (𝟙 _ ▷ X.X p ≫ (λ_ (X.X p)).hom).f q ≫ _ = _
  rw [id_whiskerRight, Category.id_comp, ι_leftUnitor_hom_f_assoc]
  change (𝟙 _ ▷ (X.X p).X q) ≫ _ = _
  rw [id_whiskerRight, Category.id_comp]

private lemma dst_right_unit (p q n : ℕ) (a : p+q = n) :
    dst X I₂ p q 0 0 p q n rfl rfl a ≫ (total.map (ρ_ X).hom c).f n =
      (ρ_ ((X.X p).X q)).hom ≫ X.ιTotal c p q n a := by
  rw [dst, Category.assoc, Category.assoc, ιTotal_map,
    ← Category.assoc ((ι X I₂ p 0 p _).f _), ← comp_f, ι_rightUnitor_hom_f]
  change ι (X.X p) I₁ q 0 q _ ≫ (X.X p ◁ 𝟙 _ ≫ (ρ_ (X.X p)).hom).f q ≫ _ = _
  rw [whiskerLeft_id, Category.id_comp, ι_rightUnitor_hom_f_assoc]
  change ((X.X p).X q ◁ 𝟙 _) ≫ _ = _
  rw [whiskerLeft_id, Category.id_comp]

theorem left_unit :
    (λ_ (T X)).hom = (unit C ▷ T X) ≫ comparison I₂ X ≫ total.map (λ_ X).hom c := by
  apply (cancel_epi (λ_ (T X)).inv).mp
  rw [Iso.inv_hom_id]
  ext n : 1
  refine total.hom_ext c fun p q (a : p+q = n) => ?_
  simp only [id_f, comp_f, Category.comp_id, leftUnitor_inv_f, Category.assoc]
  erw [ι_whiskerRight_assoc, ← comp_whiskerRight_assoc, unit_zero,
    leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, ← Category.assoc (_ ⊗ₘ _),
    ← src, adjusted_assoc (X := I₂) (Y := X) (p := 0) (q := 0) rfl a (zero_add n)
      p q (zero_add _) (zero_add _), Nat.zero_mul, pow_zero, one_smul, dst_left, Iso.inv_hom_id_assoc]

theorem right_unit :
    (ρ_ (T X)).hom = (T X ◁ unit C) ≫ comparison X I₂ ≫ total.map (ρ_ X).hom c := by
  apply (cancel_epi (ρ_ (T X)).inv).mp
  rw [Iso.inv_hom_id]
  ext n : 1
  refine total.hom_ext c fun p q (a : p+q = n) => ?_
  simp only [id_f, comp_f, Category.comp_id, rightUnitor_inv_f, Category.assoc]
  erw [ι_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, unit_zero,
    rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← Category.assoc (_ ⊗ₘ _),
    ← src, src_comparison_assoc, Nat.mul_zero, pow_zero, one_smul, dst_right_unit,
    Iso.inv_hom_id_assoc]

end Unit

/-- Paper: RS Proposition 2.17, p. 9. The lax symmetric monoidal interface
of the signed totalization functor. -/
scoped instance totalLax (C : Type*) [Category* C] [Abelian C] [HasCoproducts.{0} C]
    [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] :
    (totalFunctor C c c c).LaxBraided where
  toLaxMonoidal := Functor.LaxMonoidal.ofTensorHom (unit C) comparison naturality
    (fun X Y Z => by erw [tensorHom_id, id_tensorHom]; exact associativity X Y Z)
    (fun X => by erw [tensorHom_id]; exact left_unit X)
    (fun X => by erw [id_tensorHom]; exact right_unit X)
  braided := symmetry

end Masullo.Complete.SimplicialShuffle.Total
