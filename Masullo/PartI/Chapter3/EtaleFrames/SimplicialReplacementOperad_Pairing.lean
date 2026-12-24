module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Unit

/-! # Parameter chains and the binary shuffle of translation nerves -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂
  AlgebraicTopology AlgebraicTopology.DoldKan Opposite SimplicialShuffle
  BarrattEccles Equiv
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable (R : CommRingCat.{0})
local notation "C" => CochainComplex (ModuleCat R) ℤ
local notation "U" => 𝟙_ C
local notation "c" => ComplexShape.up ℤ
local notation "dn" => ComplexShape.embeddingDownNat
local notation "M" => ModuleCat.of R R
local notation "πₙ" => PInftyToNormalizedMooreComplex
local notation "T" => simplicialTotal R
local notation "P" A:max => parameters R (E A)
local notation "F" A:max => FreeModule R (E A)
local notation "V" => HomologicalComplex.eval (ModuleCat R) c (0 : ℤ)

variable (A B : Type)

@[expose] def zipWord {s : SimplexCategoryᵒᵖ} (x : (E A).obj s) (y : (E B).obj s) :
    (E (A × B)).obj s := (word _ _).symm fun i ↦ (word _ _ x i,word _ _ y i)

private def zipRow (s : SimplexCategoryᵒᵖ) :
    (P A).obj s ⊗ (P B).obj s ⟶ (P (A × B)).obj s :=
  Cofan.IsColimit.desc (Distribution.pair (fun x : (E A).obj s ↦ parameter R (E A) x)
    (coproductIsCoproduct _) (fun y : (E B).obj s ↦ parameter R (E B) y) (coproductIsCoproduct _))
    fun t ↦ (λ_ U).hom ≫ parameter R _ (zipWord A B t.1 t.2)

@[reassoc]
private lemma zipRow_ι {s : SimplexCategoryᵒᵖ} (x : (E A).obj s) (y : (E B).obj s) :
    (parameter R (E A) x ⊗ₘ parameter R (E B) y) ≫ zipRow R A B s =
      (λ_ U).hom ≫ parameter R _ (zipWord A B x y) :=
  Cofan.IsColimit.fac (Distribution.pair (fun x : (E A).obj s ↦ parameter R (E A) x)
    (coproductIsCoproduct _) (fun y : (E B).obj s ↦ parameter R (E B) y) (coproductIsCoproduct _))
    (fun t ↦ (λ_ U).hom ≫ parameter R _ (zipWord A B t.1 t.2)) (x,y)

/-- Zip two words and multiply their unit coefficients. -/
def zipParameter : P A ⊗ P B ⟶ P (A × B) where
  app := zipRow R A B
  naturality s t f := by
    refine Cofan.IsColimit.hom_ext (Distribution.pair (fun x : (E A).obj s ↦ parameter R (E A) x)
      (coproductIsCoproduct _) (fun y : (E B).obj s ↦ parameter R (E B) y)
      (coproductIsCoproduct _)) _ _ ?_
    rintro ⟨x,y⟩
    change (parameter R (E A) x ⊗ₘ parameter R (E B) y) ≫
      ((P A).map f ⊗ₘ (P B).map f) ≫ _ = (parameter R (E A) x ⊗ₘ parameter R (E B) y) ≫ _
    rw [tensorHom_comp_tensorHom_assoc, parameter_map, parameter_map, zipRow_ι,
      zipRow_ι_assoc, parameter_map]
    rfl

theorem zipParameter_ι {s : SimplexCategoryᵒᵖ} (x : (E A).obj s) (y : (E B).obj s) :
    (parameter R (E A) x ⊗ₘ parameter R (E B) y) ≫ (zipParameter R A B).app s =
      (λ_ U).hom ≫ parameter R _ (zipWord A B x y) := zipRow_ι R A B x y

section

variable (S : SSet.{0})

/-- The comparison of the two copowers in internal degree zero
commutes with each simplicial operator. -/
def zeroMap : FreeModule R S ⟶ parameters R S ⋙ V where
  app s := atZero R S s.unop.len
  naturality s t f := by
    apply SSet.chainComplex_hom_ext
    intro a
    have h : S.ιChainComplex (R := M) a ≫ (FreeModule R S).map f =
        S.ιChainComplex (R := M) (S.map f a) := by
      simp [FreeModule, SSet.ιChainComplex, Sigma.map']
    erw [← Category.assoc, h, ι_atZero, ι_atZero_assoc]
    change _ = (parameter R S a).f 0 ≫ ((parameters R S).map f).f 0
    rw [← comp_f, parameter_map]
    rfl

@[reassoc]
theorem atZero_P (p : ℕ) :
    (PInfty : K[FreeModule R S] ⟶ _).f p ≫ atZero R S p =
      atZero R S p ≫ ((PInfty : K[parameters R S] ⟶ _).f p).f 0 := by
  have h := (PInfty_f_naturality p (zeroMap R S)).symm
  erw [map_PInfty_f (V) (parameters R S)] at h
  exact h

/-- Send a degree p chain to its representative in total degree -p. -/
@[expose] def embedParameter (p : ℕ) :
    (S.normalizedChainComplex M).X p ⟶ ((T).obj (parameters R S)).X (-↑p) :=
  ((S.normalizedChainComplex M).extendXIso dn (ComplexShape.embeddingDownNat_f p)).inv ≫
    (parameterChain R S).f (-↑p)

@[reassoc]
theorem embedParameter_projection (p : ℕ) :
    (S.toNormalizedChainComplex M).f p ≫ embedParameter R S p =
      atZero R S p ≫ ((πₙ (parameters R S)).f p).f 0 ≫
        summand (parameters R S) p 0 (-↑p) (by omega) := by
  erw [embedParameter, parameterChain_component, ← Category.assoc,
    SSet.toNormalizedChainComplex_f_fromNormalizedChainComplex_f, ← Category.assoc, atZero_P R S p, Category.assoc,
    ← Category.assoc (((PInfty : K[parameters R S] ⟶ _).f p).f 0), ← comp_f, ← comp_f,
    PInfty_comp_PInftyToNormalizedMooreComplex]
  rfl

end

section

private lemma scalar_pair {n : ℕ} (x : (E A) _⦋n⦌) (y : (E B) _⦋n⦌) :
    (λ_ M).hom ≫ (E (A × B)).ιChainComplex (zipWord A B x y) =
      ((E A).ιChainComplex x ⊗ₘ (E B).ιChainComplex y) ≫ (pairWords R A B).app (op ⦋n⦌) := by
  apply (cancel_epi (λ_ M).inv).mp
  rw [Iso.inv_hom_id_assoc]
  ext : 2
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    pairWords_ι]
  rfl

private lemma scalar_zip {n : ℕ} (x : (E A) _⦋n⦌) (y : (E B) _⦋n⦌) :
    ((parameter R (E A) x).f 0 ⊗ₘ (parameter R (E B) y).f 0) ≫
      ιTensorObj ((P A) _⦋n⦌) ((P B) _⦋n⦌) 0 0 0 rfl ≫
        ((zipParameter R A B).app (op ⦋n⦌)).f 0 =
      (λ_ M).hom ≫ (parameter R _ (zipWord A B x y)).f 0 := by
  erw [← ι_tensorHom_f_assoc, ← comp_f, zipParameter_ι R A B x y,
    comp_f, ι_leftUnitor_hom_f_assoc, id_whiskerRight, Category.id_comp]

private lemma base_ext {X Y Z : ModuleCat.{0} R} {D D' : Type}
    (i : D → (M ⟶ X)) (j : D' → (M ⟶ Y)) (hi : IsColimit (Cofan.mk X i))
    (hj : IsColimit (Cofan.mk Y j)) {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x y, (i x ⊗ₘ j y) ≫ f = (i x ⊗ₘ j y) ≫ g) : f = g := by
  refine Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (tensorRight Y) _ i hi) _ _ fun x ↦ ?_
  refine Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit (tensorLeft M) _ j hj) _ _ fun y ↦ ?_
  change M ◁ j y ≫ i x ▷ Y ≫ _ = M ◁ j y ≫ i x ▷ Y ≫ _
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc]
  exact h x y

private lemma square {D : Type*} [Category* D] [MonoidalCategory D]
    {W X Y Z X' Y' Z' : D} {a : W ⟶ X} {b : W ⟶ Y} {e : W ⊗ W ⟶ W} {d : W ⟶ Z}
    {i : X ⟶ X'} {j : Y ⟶ Y'} {k : Z ⟶ Z'} {m : X ⊗ Y ⟶ Z} {m' : X' ⊗ Y' ⟶ Z'}
    {a' : W ⟶ X'} {b' : W ⟶ Y'} {d' : W ⟶ Z'}
    (ha : a ≫ i = a') (hb : b ≫ j = b') (hd : d ≫ k = d')
    (u : e ≫ d = (a ⊗ₘ b) ≫ m) (v : (a' ⊗ₘ b') ≫ m' = e ≫ d') :
    (a ⊗ₘ b) ≫ (i ⊗ₘ j) ≫ m' = (a ⊗ₘ b) ≫ m ≫ k := by
  rw [tensorHom_comp_tensorHom_assoc, ha, hb, v, ← Category.assoc (a ⊗ₘ b), ← u, Category.assoc, hd]

private theorem base_pair (n : ℕ) :
    (atZero R (E A) n ⊗ₘ atZero R (E B) n) ≫
      ιTensorObj ((P A) _⦋n⦌) ((P B) _⦋n⦌) 0 0 0 rfl ≫
        ((zipParameter R A B).app (op ⦋n⦌)).f 0 =
      (pairWords R A B).app (op ⦋n⦌) ≫ atZero R (E (A × B)) n := by
  refine base_ext R (fun x ↦ (E A).ιChainComplex x) (fun y ↦ (E B).ιChainComplex y)
    ((E A).isColimitChainComplexXCofan M n) ((E B).isColimitChainComplexXCofan M n) fun x y ↦ ?_
  exact square (ι_atZero R (E A) x) (ι_atZero R (E B) y)
    (ι_atZero R _ (zipWord A B x y)) (scalar_pair R A B x y) (scalar_zip R A B x y)

local notation "π₀" X:max p:max => HomologicalComplex.Hom.f (HomologicalComplex.Hom.f
  (PInftyToNormalizedMooreComplex X) p) (0 : ℤ)

private lemma shuffle_zero (X Y : SimplicialObject C) (p q n : ℕ) (e : p+q = n) :
    (π₀ X p ⊗ₘ π₀ Y q) ≫
      ιTensorObj (N[X].X p) (N[Y].X q) 0 0 0 rfl ≫
        (ιTensorObj N[X] N[Y] p q n e).f 0 ≫ ((normShuffle X Y).f n).f 0 =
      ιTensorObj (X _⦋p⦌) (Y _⦋q⦌) 0 0 0 rfl ≫
        (∑ s : Path p q n, s.sign • (X.map s.fst.op ⊗ₘ Y.map s.snd.op)).f 0 ≫ π₀ (X ⊗ Y) n := by
  have h := congrArg (fun f ↦ ιTensorObj K[X] K[Y] p q n e ≫ f.f n) (normShuffle_desc X Y)
  rw [comp_f, ι_tensorHom_f_assoc, comp_f, ι_modShuffle_assoc] at h
  erw [← ι_tensorHom_f_assoc, ← comp_f, ← comp_f, h, comp_f]
  rfl

private lemma move_pair {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t)
    {s' : SimplexCategoryᵒᵖ} (b : s' ⟶ t) :
    (atZero R (E A) s.unop.len ⊗ₘ atZero R (E B) s'.unop.len) ≫
      ιTensorObj ((P A).obj s) ((P B).obj s') 0 0 0 rfl ≫
        ((P A).map a ⊗ₘ (P B).map b).f 0 ≫ ((zipParameter R A B).app t).f 0 =
      ((F A).map a ⊗ₘ (F B).map b) ≫
        (pairWords R A B).app t ≫ atZero R (E (A × B)) t.unop.len := by
  have h := (zeroMap R (E A)).naturality a
  have k := (zeroMap R (E B)).naturality b
  change (F A).map a ≫ atZero R (E A) t.unop.len =
    atZero R (E A) s.unop.len ≫ ((P A).map a).f 0 at h
  change (F B).map b ≫ atZero R (E B) t.unop.len =
    atZero R (E B) s'.unop.len ≫ ((P B).map b).f 0 at k
  erw [ι_tensorHom_f_assoc, tensorHom_comp_tensorHom_assoc, ← h, ← k,
    ← tensorHom_comp_tensorHom_assoc, base_pair R A B t.unop.len]
  rfl

private lemma sum_zero {X Y : C} {I : Type} [Fintype I] (f : I → (X ⟶ Y)) :
    (∑ i, f i).f 0 = ∑ i, (f i).f 0 :=
  (V).map_sum f Finset.univ

private lemma alternating_pair (p q n : ℕ) (e : p+q = n) :
    (atZero R (E A) p ⊗ₘ atZero R (E B) q) ≫
      ιTensorObj ((P A) _⦋p⦌) ((P B) _⦋q⦌) 0 0 0 rfl ≫
        (∑ s : Path p q n, s.sign • ((P A).map s.fst.op ⊗ₘ (P B).map s.snd.op)).f 0 ≫
          ((zipParameter R A B).app (op ⦋n⦌)).f 0 =
    ιTensorObj K[F A] K[F B] p q n e ≫ (modShuffle (F A) (F B)).f n ≫
      (pairWords R A B).app (op ⦋n⦌) ≫ atZero R (E (A × B)) n := by
  erw [ι_modShuffle_assoc, sum_zero, Preadditive.sum_comp, Preadditive.comp_sum,
    Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  erw [zsmul_f_apply, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, move_pair]
  rfl

private lemma projection_map_zero {X Y : SimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    π₀ X n ≫ (((normalizedMooreComplex C).map f).f n).f 0 =
      (f.app (op ⦋n⦌)).f 0 ≫ π₀ Y n := by
  have h := congrArg (fun u : K[X] ⟶ N[Y] ↦ (u.f n).f 0)
    (PInftyToNormalizedMooreComplex_naturality f)
  simp only [comp_f] at h
  exact h.symm

private lemma normalized_pair (p q n : ℕ) (e : p+q = n) :
    ((atZero R (E A) p ≫ π₀ (P A) p) ⊗ₘ (atZero R (E B) q ≫ π₀ (P B) q)) ≫
      ιTensorObj (N[P A].X p) (N[P B].X q) 0 0 0 rfl ≫
        (ιTensorObj N[P A] N[P B] p q n e).f 0 ≫
          ((normShuffle (P A) (P B)).f n).f 0 ≫
            (((normalizedMooreComplex C).map (zipParameter R A B)).f n).f 0 =
    ιTensorObj K[F A] K[F B] p q n e ≫ (modShuffle (F A) (F B)).f n ≫
      (pairWords R A B).app (op ⦋n⦌) ≫ atZero R (E (A × B)) n ≫ π₀ (P (A × B)) n := by
  have h := shuffle_zero R (P A) (P B) p q n e
  erw [← tensorHom_comp_tensorHom_assoc, reassoc_of% h, projection_map_zero,
    reassoc_of% alternating_pair R A B p q n e]
  erw [Category.assoc (ιTensorObj K[F A] K[F B] p q n e), Category.assoc ((modShuffle (F A) (F B)).f n),
    Category.assoc ((pairWords R A B).app (op ⦋n⦌))]

end

section

local notation "proj" A:max => SSet.toNormalizedChainComplex (E A) M
local notation "N₀" A:max => BarrattEccles.N R A
local notation "μ" => Functor.LaxMonoidal.μ
local notation "tr" => translationChains R

private lemma translation_project :
    letI := translationLax R
    ((proj A) ⊗ₘ (proj B)) ≫ μ tr A B =
      modShuffle (F A) (F B) ≫ AlternatingFaceMapComplex.map (pairWords R A B) ≫
        proj (A × B) := by
  have := translationLax R
  apply (cancel_mono (normalizedChainIso R (E (A × B))).hom).mp
  erw [Category.assoc, translation_μ R A B, tensorHom_comp_tensorHom_assoc,
    toNormalized_iso, toNormalized_iso, normShuffle_desc_assoc, Category.assoc, Category.assoc,
    toNormalized_iso, PInftyToNormalizedMooreComplex_naturality]
  rfl

private lemma translation_project_f (p q : ℕ) :
    letI := translationLax R
    ((proj A).f p ⊗ₘ (proj B).f q) ≫
      ιTensorObj (N₀ A) (N₀ B) p q (p+q) rfl ≫ (μ tr A B).f (p+q) =
      ιTensorObj K[F A] K[F B] p q (p+q) rfl ≫ (modShuffle (F A) (F B)).f (p+q) ≫
        (pairWords R A B).app (op ⦋p+q⦌) ≫ (proj (A × B)).f (p+q) := by
  have := translationLax R
  have h := congrArg (fun f : (E A).chainComplex M ⊗ (E B).chainComplex M ⟶ N₀ (A × B) ↦
    ιTensorObj _ _ p q (p+q) rfl ≫ f.f (p+q)) (translation_project R A B)
  erw [comp_f, ι_tensorHom_f_assoc, comp_f, comp_f] at h
  exact h

local notation "T₀" A:max => Functor.obj T (P A)
local notation "j" A:max p:max => embedParameter R (E A) p

private theorem zip_project (p q : ℕ) :
    ((proj A).f p ⊗ₘ (proj B).f q) ≫ (j A p ⊗ₘ j B q) ≫
      ιTensorObj (T₀ A) (T₀ B) (-↑p) (-↑q) (-↑(p+q : ℕ)) (by omega) ≫
        (μ T (P A) (P B)).f (-↑(p+q : ℕ)) ≫ ((T).map (zipParameter R A B)).f (-↑(p+q : ℕ)) =
    ιTensorObj K[F A] K[F B] p q (p+q) rfl ≫ (modShuffle (F A) (F B)).f (p+q) ≫
      (pairWords R A B).app (op ⦋p+q⦌) ≫ (proj (A × B)).f (p+q) ≫ j (A × B) (p+q) := by
  erw [tensorHom_comp_tensorHom_assoc, embedParameter_projection, embedParameter_projection,
    embedParameter_projection, ← Category.assoc (atZero R (E A) p),
    ← Category.assoc (atZero R (E B) q), ← tensorHom_comp_tensorHom_assoc, simplicialTotal_μ,
    reassoc_of% realizationShuffle_summand (P A) (P B) p 0 q 0 (-↑p) (-↑q) (-↑(p+q : ℕ))
      (by omega) (by omega) (by omega), zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  erw [Category.assoc (ιTensorObj (N[P A].X p) (N[P B].X q) 0 0 _ _),
    Category.assoc ((ιTensorObj N[P A] N[P B] p q _ rfl).f _),
    Category.assoc (((normShuffle (P A) (P B)).f (p+q)).f _), summand_natural,
    ← Category.assoc (((normShuffle (P A) (P B)).f (p+q)).f (0+0)),
    reassoc_of% normalized_pair R A B p q (p+q) rfl]
  erw [Category.assoc (ιTensorObj K[F A] K[F B] p q _ rfl),
    Category.assoc ((modShuffle (F A) (F B)).f (p+q)),
    Category.assoc ((pairWords R A B).app (op ⦋p+q⦌)), Category.assoc (atZero R (E (A × B)) _)]

/-- The binary shuffle of the concrete operad agrees, on every
bidegree, with shuffling the parameters in the mixed total. -/
theorem embedParameter_pair (p q : ℕ) :
    letI := translationLax R
    ιTensorObj (N₀ A) (N₀ B) p q (p+q) rfl ≫ (μ tr A B).f (p+q) ≫ j (A × B) (p+q) =
    (j A p ⊗ₘ j B q) ≫ ιTensorObj (T₀ A) (T₀ B) (-↑p) (-↑q) (-↑(p+q : ℕ)) (by omega) ≫
      (μ T (P A) (P B)).f (-↑(p+q : ℕ)) ≫ ((T).map (zipParameter R A B)).f (-↑(p+q : ℕ)) := by
  have := translationLax R
  have h : Epi ((proj A).f p ⊗ₘ (proj B).f q) := by
    let g := ((E A).fromNormalizedChainComplex M).f p ⊗ₘ ((E B).fromNormalizedChainComplex M).f q
    have e : g ≫ ((proj A).f p ⊗ₘ (proj B).f q) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, SSet.fromNormalizedChainComplex_f_toNormalizedChainComplex_f,
        SSet.fromNormalizedChainComplex_f_toNormalizedChainComplex_f, id_tensorHom_id]
    exact ⟨fun _ _ k ↦ by
      have t := congrArg (fun z ↦ g ≫ z) k
      simpa only [← Category.assoc, e, Category.id_comp] using t⟩
  apply (cancel_epi ((proj A).f p ⊗ₘ (proj B).f q)).mp
  erw [zip_project, ← Category.assoc (ιTensorObj (N₀ A) (N₀ B) p q (p+q) rfl),
    ← Category.assoc, translation_project_f R A B p q,
    Category.assoc (ιTensorObj K[F A] K[F B] p q _ rfl),
    Category.assoc ((modShuffle (F A) (F B)).f (p+q)),
    Category.assoc ((pairWords R A B).app (op ⦋p+q⦌))]

end

end Masullo.Complete.EInfinity.InjectionBar
