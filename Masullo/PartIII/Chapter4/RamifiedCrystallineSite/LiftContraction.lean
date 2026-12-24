module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Augmentation

/-! Complete III.4.2.3.4, p. 319. Contracting normalized cochains by
prepending a lift on each test object. -/

public section
noncomputable section
namespace Masullo.ADIII.LiftContraction

open CategoryTheory Limits Opposite HomologicalComplex ComplexShape
open scoped Simplicial

variable {R : Type 1} [CommRing R]

section Tuples

variable {Z : Type 1} (U L : Z → Type) (I : Z → ModuleCat.{1} R)
    (X : ℕᵒᵖ ⥤ CosimplicialObject (ModuleCat.{1} R))

/-- Compatibility of unnormalized sections as the bound varies. -/
@[expose] def Compatible (n : ℕ) (x : ∀ r, (X.obj r).obj ⦋n⦌) :=
  ∀ {r s} (g : r ⟶ s), (X.map g).app ⦋n⦌ (x r) = x s

/-- Evaluate at tuples of lifts on the tests, then retract from the
product. Only the composite on compatible families must be the identity. -/
structure Splitting (P : ModuleCat.{1} R) (u : ∀ r, P ⟶ (X.obj r).obj ⦋0⦌) where
  read : ∀ n : ℕ, (∀ r, (X.obj r).obj ⦋n⦌) →ₗ[R]
    ∀ z, U z → (Fin (n+1) → L z) → I z
  back : ∀ n : ℕ, (∀ z, U z → (Fin (n+1) → L z) → I z) →ₗ[R]
    ∀ r, (X.obj r).obj ⦋n⦌
  back_compatible : ∀ n v, Compatible X n (back n v)
  back_read : ∀ n x, Compatible X n x → back n (read n x) = x
  read_map : ∀ {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) x z b v,
    read m (fun r ↦ (X.obj r).map f (x r)) z b v = read n x z b (v ∘ f.toOrderHom)
  back_map : ∀ {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) v r,
    (X.obj r).map f (back n v r) = back m (fun z b l ↦ v z b (l ∘ f.toOrderHom)) r
  descend : ∀ v : ∀ z, U z → I z, ∃ y, ∀ r,
    u r y = back 0 (fun z b _ ↦ v z b) r
  separate : ∀ x y, (∀ r, u r x = u r y) → x = y

variable {U L I X} {P : ModuleCat.{1} R} {u : ∀ r, P ⟶ (X.obj r).obj ⦋0⦌}
    (S : Splitting U L I X P u) (l : ∀ z, L z)

private theorem drop_zero {A : Type} {n : ℕ} (a : A) (v : Fin (n+1) → A) :
    (Fin.cons a v : Fin (n+2) → A) ∘ (SimplexCategory.δ 0).toOrderHom = v := by
  funext i
  change Fin.cons (α := fun _ ↦ A) a v (Fin.succAbove 0 i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

private theorem drop_succ {A : Type} {n : ℕ} (i : Fin (n+2)) (a : A) (v : Fin (n+2) → A) :
    (Fin.cons a v : Fin (n+3) → A) ∘ (SimplexCategory.δ i.succ).toOrderHom =
      Fin.cons a (v ∘ (SimplexCategory.δ i).toOrderHom) := by
  funext k
  change Fin.cons (α := fun _ ↦ A) a v (i.succ.succAbove k) = _
  cases k using Fin.cases with
  | zero => simp
  | succ k => rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]; rfl

private theorem repeat_succ {A : Type} {n : ℕ} (i : Fin (n+1)) (a : A) (v : Fin (n+1) → A) :
    (Fin.cons a v : Fin (n+2) → A) ∘ (SimplexCategory.σ i.succ).toOrderHom =
      Fin.cons a (v ∘ (SimplexCategory.σ i).toOrderHom) := by
  funext k
  change Fin.cons (α := fun _ ↦ A) a v (i.succ.predAbove k) = _
  cases k using Fin.cases with
  | zero => simp
  | succ k => rw [Fin.succ_predAbove_succ, Fin.cons_succ, Fin.cons_succ]; rfl

include S l in
private theorem degree_zero (x : ∀ r, (X.obj r).obj ⦋0⦌) (h : Compatible X 0 x)
    (hc : ∀ r, (X.obj r).map (SimplexCategory.δ 0) (x r) =
      (X.obj r).map (SimplexCategory.δ 1) (x r)) :
    ∃! y, ∀ r, u r y = x r := by
  obtain ⟨y, hy⟩ := S.descend (fun z b ↦ S.read 0 x z b (fun _ ↦ l z))
  have he : (fun z b (_ : Fin 1 → L z) ↦ S.read 0 x z b (fun _ ↦ l z)) = S.read 0 x := by
    funext z b v
    let w : Fin 2 → L z := Fin.cons (l z) v
    have ha := S.read_map (SimplexCategory.δ 0) x z b w
    have hb := S.read_map (SimplexCategory.δ 1) x z b w
    rw [funext hc] at ha
    have h₁ : w ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom = fun _ ↦ l z := by
      funext i
      rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
      rfl
    rw [h₁] at hb
    exact hb.symm.trans (ha.trans (congrArg (S.read 0 x z b) (drop_zero (l z) v)))
  have hy' (r) : u r y = x r := by rw [hy, he, S.back_read _ _ h]
  exact ⟨y, hy', fun t ht ↦ S.separate t y fun r ↦ (ht r).trans (hy' r).symm⟩

include S l in
private theorem positive (n : ℕ) (x : ∀ r, (X.obj r).obj ⦋n+1⦌)
    (h : Compatible X (n+1) x) (hn : ∀ r, x r ∈ cosimplicialNormSubmodule (X.obj r) (n+1))
    (hc : ∀ r, cosimplicialCofaceSum (X.obj r) (n+1) (x r) = 0) :
    ∃ y : ∀ r, (X.obj r).obj ⦋n⦌, Compatible X n y ∧
      (∀ r, y r ∈ cosimplicialNormSubmodule (X.obj r) n) ∧
      ∀ r, cosimplicialCofaceSum (X.obj r) n (y r) = x r := by
  let v := fun z b (w : Fin (n+1) → L z) ↦ S.read (n+1) x z b (Fin.cons (l z) w)
  refine ⟨S.back n v, S.back_compatible _ _, ?_, ?_⟩
  · intro r
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hn ⊢
      intro i
      have hz : (fun r ↦ (X.obj r).map (SimplexCategory.σ i.succ) (x r)) = 0 :=
        funext fun r ↦ hn r i.succ
      have he : (fun z b (w : Fin (n+1) → L z) ↦
          v z b (w ∘ (SimplexCategory.σ i).toOrderHom)) = 0 := by
        funext z b w
        have he := S.read_map (SimplexCategory.σ i.succ) x z b (Fin.cons (l z) w)
        rw [hz, map_zero, repeat_succ] at he
        exact he.symm
      change (X.obj r).map (SimplexCategory.σ i) _ = 0
      rw [S.back_map, he, map_zero]
      rfl
  · let f := fun i : Fin (n+3) ↦ fun r ↦ (X.obj r).map (SimplexCategory.δ i) (x r)
    have hz : ∑ i, (-1 : ℤ) ^ i.val • f i = 0 := by
      funext r
      simpa only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, f,
        Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using hc r
    let k := fun i : Fin (n+2) ↦ fun z b (w : Fin (n+2) → L z) ↦
      v z b (w ∘ (SimplexCategory.δ i).toOrderHom)
    have hs : ∑ i, (-1 : ℤ) ^ i.val • k i = S.read (n+1) x := by
      funext z b w
      rw [Fin.sum_univ_succ] at hz
      have he := congrArg (fun p ↦ S.read (n+2) p z b (Fin.cons (l z) w)) hz
      simp only [map_add, Pi.add_apply, map_sum, map_zsmul, map_zero, Finset.sum_apply,
        Pi.smul_apply, Pi.zero_apply] at he
      simp only [f, S.read_map, Fin.val_zero, pow_zero, one_smul, drop_zero,
        Fin.val_succ, pow_succ, mul_neg_one, neg_smul, drop_succ, Finset.sum_neg_distrib,
        ← sub_eq_add_neg, sub_eq_zero] at he
      simpa only [k, v, Finset.sum_apply, Pi.smul_apply] using he.symm
    intro r
    have he := congrFun (congrArg (S.back (n+1)) hs) r
    rw [S.back_read _ _ h, map_sum] at he
    simpa only [cosimplicialCofaceSum, LinearMap.sum_apply, LinearMap.smul_apply, k,
      Finset.sum_apply, map_zsmul, Pi.smul_apply, S.back_map] using he

end Tuples

section Normalization

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    [HasSheafify J (ModuleCat.{1} R)]
local notation "B" => Sheaf J (ModuleCat R : Type 2)
local notation "N" => normalizedCosimplicialSheafFunctor (J := J) (Λ := R)
local notation "K" => (N) ⋙ embeddingUpNat.extendFunctor B
local notation "E" W => sheafToPresheaf J (ModuleCat R : Type 2) ⋙ Functor.obj (evaluation _ _) W

private theorem extend_equiv (W : Cᵒᵖ) :
    ∃ w : ∀ (n : ℕ) (A : CosimplicialObject B),
      (E W).obj (((K).obj A).X (n : ℤ)) ≃ₗ[R] cosimplicialNormSubmodule (A ⋙ E W) n,
      (∀ (n : ℕ) {A A' : CosimplicialObject B} (g : A ⟶ A') x,
        (w n A' ((E W).map (((K).map g).f (n : ℤ)) x)).val =
          (E W).map (g.app ⦋n⦌) (w n A x).val) ∧
      ∀ (n : ℕ) (A : CosimplicialObject B) x,
        (w (n+1) A ((E W).map (((K).obj A).d (n : ℤ) (n+1)) x)).val =
          cosimplicialCofaceSum (A ⋙ E W) n (w n A x).val := by
  obtain ⟨e, he, _, hd⟩ := normalized_section_equiv (J := J) (Λ := R)
  have h (n : ℕ) : embeddingUpNat.f n = (n : ℤ) := rfl
  let i (n : ℕ) (A : CosimplicialObject B) := ((N).obj A).extendXIso _ (h n)
  refine ⟨fun n A ↦ ((E W).mapIso (i n A)).toLinearEquiv.trans (e n W A), ?_, ?_⟩
  · intro n A A' g x
    have hh : ((K).map g).f (n : ℤ) ≫ (i n A').hom = (i n A).hom ≫ ((N).map g).f n := by
      change (extendMap ((N).map g) _).f _ ≫ _ = _
      unfold i
      rw [extendMap_f _ _ (h n), Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change (e n W A' ((E W).map (i n A').hom ((E W).map _ x))).val = _
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, hh, Functor.map_comp, ModuleCat.comp_apply]
    exact he n W g _
  · intro n A x
    have hh : ((K).obj A).d (n : ℤ) (n+1) ≫ (i (n+1) A).hom =
        (i n A).hom ≫ ((N).obj A).d n (n+1) := by
      change (((N).obj A).extend embeddingUpNat).d (n : ℤ) ((n+1 : ℕ) : ℤ) ≫ _ = _
      unfold i
      rw [extend_d_eq _ _ (h n) (h (n+1)), Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    change (e (n+1) W A ((E W).map (i (n+1) A).hom ((E W).map _ x))).val = _
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, hh, Functor.map_comp, ModuleCat.comp_apply]
    exact hd n W A _

/-- Paper: Complete III.4.2.3.4, p. 319. The product contraction gives
exactness after normalization and extension by zero. Naturality on the
constant augmentation makes the choice of degree-zero isomorphism harmless. -/
theorem exact_of_splitting (W : Cᵒᵖ) (T : ℕᵒᵖ ⥤ CosimplicialObject B)
    (P : B) (u : ∀ r, P ⟶ (T.obj r).obj ⦋0⦌)
    (α : ∀ r, (Functor.const SimplexCategory).obj P ⟶ T.obj r)
    (hα : ∀ r, (α r).app ⦋0⦌ = u r)
    {Z : Type 1} {U L : Z → Type} {I : Z → ModuleCat.{1} R} (l : ∀ z, L z)
    (S : Splitting U L I (T ⋙ (Functor.whiskeringRight _ _ _).obj (E W))
      ((E W).obj P) (fun r ↦ (E W).map (u r)))
    (e : (K) ⋙ eval B (.up ℤ) 0 ≅ (evaluation _ _).obj ⦋0⦌) :
    CompatibleSectionsExact (T ⋙ (K)) (E W) P (fun r ↦ u r ≫ e.inv.app (T.obj r)) := by
  obtain ⟨w, hw, hd⟩ := extend_equiv (J := J) (R := R) W
  let X := T ⋙ (Functor.whiskeringRight _ _ _).obj (E W)
  have inj (n : ℕ) (r) : Function.Injective (fun x ↦ (w n (T.obj r) x).val) :=
    Subtype.val_injective.comp (w n (T.obj r)).injective
  constructor
  · intro x hx hc
    let A := (Functor.const SimplexCategory).obj P
    let b : (E W).obj P ≃ₗ[R] (E W).obj P :=
      ((E W).mapIso (e.app A).symm).toLinearEquiv.trans ((w 0 A).trans Submodule.topEquiv)
    have hu (r) (y : (E W).obj P) :
        (w 0 (T.obj r) ((E W).map (u r ≫ e.inv.app (T.obj r)) y)).val =
          (E W).map (u r) (b y) := by
      have he : u r ≫ e.inv.app (T.obj r) = e.inv.app A ≫ ((K).map (α r)).f 0 := by
        rw [← hα r]
        exact e.inv.naturality (α r)
      erw [he, Functor.map_comp, ModuleCat.comp_apply, hw 0, hα]
      rfl
    let v := fun r ↦ (w 0 (T.obj r) (x r)).val
    have hv : Compatible X 0 v := by
      intro r s g
      exact (hw 0 (T.map g) (x r)).symm.trans
        (congrArg (fun y ↦ (w 0 (T.obj s) y).val) (hx g))
    have hδ (r) : (X.obj r).map (SimplexCategory.δ 0) (v r) =
        (X.obj r).map (SimplexCategory.δ 1) (v r) := by
      have he := (hd 0 (T.obj r) (x r)).symm.trans
        (congrArg (fun y ↦ (w 1 (T.obj r) y).val) (hc r))
      rw [map_zero, cosimplicialCofaceSum, LinearMap.sum_apply, Fin.sum_univ_two,
        LinearMap.smul_apply, LinearMap.smul_apply, Fin.val_zero, pow_zero, one_smul,
        Fin.val_one, pow_one, neg_one_smul, ← sub_eq_add_neg] at he
      exact sub_eq_zero.mp he
    obtain ⟨z, hz, uq⟩ := degree_zero S l v hv hδ
    refine ⟨b.symm z, fun r ↦ inj 0 r ?_, fun y hy ↦ b.injective ?_⟩
    · exact (hu r _).trans (by rw [b.apply_symm_apply]; exact hz r)
    · rw [b.apply_symm_apply]
      exact uq (b y) fun r ↦ (hu r _).symm.trans
        (congrArg (fun t ↦ (w 0 (T.obj r) t).val) (hy r))
  · intro n x hx hc
    let v := fun r ↦ (w (n+1) (T.obj r) (x r)).val
    have hv : Compatible X (n+1) v := by
      intro r s g
      exact (hw _ (T.map g) (x r)).symm.trans
        (congrArg (fun y ↦ (w (n+1) (T.obj s) y).val) (hx g))
    have hδ (r) : cosimplicialCofaceSum (X.obj r) (n+1) (v r) = 0 := by
      refine (hd (n+1) (T.obj r) (x r)).symm.trans ?_
      exact congrArg Subtype.val ((congrArg (w (n+2) (T.obj r)) (hc r)).trans (map_zero _))
    obtain ⟨z, hz, hn, he⟩ := positive S l n v hv (fun r ↦ (w _ _ (x r)).property) hδ
    let y := fun r ↦ (w n (T.obj r)).symm ⟨z r, hn r⟩
    have hy (r) : (w n (T.obj r) (y r)).val = z r :=
      congrArg Subtype.val ((w n (T.obj r)).apply_symm_apply _)
    refine ⟨y, fun {r s} g ↦ inj n s ?_, fun r ↦ inj (n+1) r ?_⟩
    · exact (hw n (T.map g) (y r)).trans (by simp only [hy]; exact hz g)
    · exact (hd n (T.obj r) (y r)).trans (by rw [hy]; exact he r)

end Normalization

section Tests

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (p : D ⥤ C) (I : D ⥤ ModuleCat.{1} R)
    {Z : Type 1} (d : Z → D) (W : C)

/-- Restricting to all arrows into the chosen tests detects sections. -/
@[expose] def Separates : Prop :=
  ∀ (A : D) (x y : I.obj A), (∀ z (f : A ⟶ d z), I.map f x = I.map f y) → x = y

private theorem retraction [Injective I] (h : Separates I d) :
    ∃ ρ : ∀ A, (∀ z, (A ⟶ d z) → I.obj (d z)) →ₗ[R] I.obj A,
      (∀ A x, ρ A (fun _ f ↦ I.map f x) = x) ∧
      (∀ {A B} (g : A ⟶ B) x, I.map g (ρ A x) = ρ B (fun z f ↦ x z (g ≫ f))) := by
  let F : D ⥤ ModuleCat.{1} R :=
    { obj := fun A ↦ ModuleCat.of R (∀ z, (A ⟶ d z) → I.obj (d z))
      map := fun {A B} g ↦ ModuleCat.ofHom
        { toFun := fun x z f ↦ x z (g ≫ f)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_id := fun A ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun z ↦
        funext fun f ↦ congrArg (x z) (Category.id_comp f))
      map_comp := fun g k ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun z ↦
        funext fun f ↦ congrArg (x z) (Category.assoc g k f)) }
  let i : I ⟶ F :=
    { app := fun A ↦ ModuleCat.ofHom
        { toFun := fun x _ f ↦ I.map f x
          map_add' := fun x y ↦ funext fun _ ↦ funext fun f ↦ map_add (I.map f).hom x y
          map_smul' := fun b x ↦ funext fun _ ↦ funext fun f ↦ map_smul (I.map f).hom b x }
      naturality := fun _ _ g ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun _ ↦
        funext fun f ↦ ConcreteCategory.congr_hom (I.map_comp g f).symm x) }
  have : ∀ A, Mono (i.app A) := fun A ↦ (ModuleCat.mono_iff_injective _).mpr
    fun x y e ↦ h A x y fun z f ↦ congrFun (congrFun e z) f
  have := NatTrans.mono_of_mono_app i
  obtain ⟨s, hs⟩ := Injective.factors (𝟙 I) i
  exact ⟨fun A ↦ (s.app A).hom, fun A x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hs A) x,
    fun g x ↦ ConcreteCategory.congr_hom (s.naturality g).symm x⟩

variable [∀ F : D ⥤ ModuleCat.{1} R, p.HasPointwiseRightKanExtension F]

private def projection (A : D) (f : W ⟶ p.obj A) :=
  (p.ran.obj I).map f ≫ (p.ranCounit.app I).app A

private theorem project_comp {A B : D} (f : W ⟶ p.obj A) (g : A ⟶ B)
    (x : (p.ran.obj I).obj W) :
    I.map g (projection p I W A f x) = projection p I W B (f ≫ p.map g) x := by
  have he : projection p I W A f ≫ I.map g = projection p I W B (f ≫ p.map g) := by
    unfold projection
    erw [Category.assoc, ← (p.ranCounit.app I).naturality g, Functor.map_comp, Category.assoc]
    rfl
  exact ConcreteCategory.congr_hom he x

private theorem ran_sections (x : ∀ A, (W ⟶ p.obj A) → I.obj A)
    (hx : ∀ {A B} (f : W ⟶ p.obj A) (g : A ⟶ B), I.map g (x A f) = x B (f ≫ p.map g)) :
    ∃! y : (p.ran.obj I).obj W, ∀ A f, projection p I W A f y = x A f := by
  let L := isLimitOfPreserves (forget _) (p.isPointwiseRightKanExtensionRanCounit I W)
  obtain ⟨y, hy, hu⟩ := (Types.isLimit_iff _).mp ⟨L⟩
    (fun a : StructuredArrow W p ↦ x a.right a.hom)
    (fun {a b} f ↦ (hx a.hom f.right).trans (congrArg (x b.right) (StructuredArrow.w f)))
  exact ⟨y, fun A f ↦ hy (StructuredArrow.mk f), fun z hz ↦ hu z (fun a ↦ hz a.right a.hom)⟩

private theorem projection_ext (h : Separates I d) (x y : (p.ran.obj I).obj W)
    (he : ∀ z f, projection p I W (d z) f x = projection p I W (d z) f y) : x = y := by
  have hh := ran_sections p I W (fun A f ↦ projection p I W A f y)
    (fun f g ↦ project_comp p I W f g y)
  refine hh.unique (fun A f ↦ h A _ _ ?_) (fun _ _ ↦ rfl)
  intro z g
  rw [project_comp, project_comp]
  exact he z _

/-- A diagram of tuples, represented on a test once its bound has been
reached. Here the site categories are already opposite. -/
structure Charts (L : Z → Type) (b : Z → ℕᵒᵖ) where
  obj : ℕᵒᵖ → ℕ → D
  base : ∀ r n, W ⟶ p.obj (obj r n)
  vertices : ∀ r n z, (obj r n ⟶ d z) → Fin (n+1) → L z
  map : ∀ {r s} {n m : ℕ}, (r ⟶ s) → (⦋n⦌ ⟶ ⦋m⦌) → (obj r n ⟶ obj s m)
  map_base : ∀ {r s} {n m : ℕ} (g : r ⟶ s) (f : ⦋n⦌ ⟶ ⦋m⦌),
    base r n ≫ p.map (map g f) = base s m
  map_vertices : ∀ {r s} {n m : ℕ} (g : r ⟶ s) (f : ⦋n⦌ ⟶ ⦋m⦌) z (a : obj s m ⟶ d z),
    vertices r n z (map g f ≫ a) = vertices s m z a ∘ f.toOrderHom
  universal : ∀ z r n, (r ⟶ b z) → ∀ u : W ⟶ p.obj (d z), ∀ v : Fin (n+1) → L z,
    ∃! a : obj r n ⟶ d z, base r n ≫ p.map a = u ∧ vertices r n z a = v

variable {p d W} {L : Z → Type} {b : Z → ℕᵒᵖ}
    (A : Charts p d W L b) (X : ℕᵒᵖ ⥤ CosimplicialObject (ModuleCat.{1} R))

/-- Identifications of the sections on each chart with presheaf values. -/
structure Values where
  e : ∀ r n, I.obj (A.obj r n) ≅ (X.obj r).obj ⦋n⦌
  level : ∀ {r s} (g : r ⟶ s) (n : ℕ),
    I.map (A.map g (𝟙 ⦋n⦌)) ≫ (e s n).hom = (e r n).hom ≫ (X.map g).app ⦋n⦌
  simplex : ∀ r {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌),
    I.map (A.map (𝟙 r) f) ≫ (e r m).hom = (e r n).hom ≫ (X.obj r).map f

variable {I X A} (E : Values I A X)

private theorem pull_level {r s} (g : r ⟶ s) (n : ℕ) (x : ∀ k, (X.obj k).obj ⦋n⦌)
    (hx : Compatible X n x) :
    I.map (A.map g (𝟙 ⦋n⦌)) ((E.e r n).inv (x r)) = (E.e s n).inv (x s) := by
  apply (ConcreteCategory.bijective_of_isIso (E.e s n).hom).injective
  rw [← ModuleCat.comp_apply, E.level, ModuleCat.comp_apply]
  exact (congrArg ((X.map g).app ⦋n⦌) (ConcreteCategory.congr_hom (E.e r n).inv_hom_id (x r))).trans
    ((hx g).trans (ConcreteCategory.congr_hom (E.e s n).inv_hom_id (x s)).symm)

private theorem pull_base {r s} (g : r ⟶ s) {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (z : Z)
    (a : A.obj s m ⟶ d z) :
    A.base r n ≫ p.map (A.map g f ≫ a) = A.base s m ≫ p.map a := by
  rw [p.map_comp, ← Category.assoc, A.map_base]

/-- At any two bounds, restrictions along arrows with matching data agree.
Compare them at the maximum of the two bounds, where uniqueness holds. -/
private theorem same_values (n : ℕ) (x : ∀ r, (X.obj r).obj ⦋n⦌)
    (hx : Compatible X n x) (z : Z) (r : ℕᵒᵖ) (a : A.obj r n ⟶ d z) (c : A.obj (b z) n ⟶ d z)
    (h : A.base (b z) n ≫ p.map c = A.base r n ≫ p.map a)
    (hv : A.vertices (b z) n z c = A.vertices r n z a) :
    I.map c ((E.e (b z) n).inv (x (b z))) = I.map a ((E.e r n).inv (x r)) := by
  let k := op (max (b z).unop r.unop)
  let g : k ⟶ b z := (homOfLE (le_max_left _ _)).op
  let f : k ⟶ r := (homOfLE (le_max_right _ _)).op
  have he : A.map g (𝟙 ⦋n⦌) ≫ c = A.map f (𝟙 ⦋n⦌) ≫ a := by
    apply (A.universal z k n g (A.base r n ≫ p.map a) (A.vertices r n z a)).unique
    · exact ⟨(pull_base _ _ _ _).trans h, (A.map_vertices _ _ _ _).trans hv⟩
    · exact ⟨pull_base _ _ _ _, A.map_vertices _ _ _ _⟩
  rw [← pull_level E g _ _ hx, ← pull_level E f _ _ hx, ← ModuleCat.comp_apply,
    ← I.map_comp, he, I.map_comp, ModuleCat.comp_apply]

private theorem read_simplex {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (r : ℕᵒᵖ) (x : (X.obj r).obj ⦋n⦌) :
    (E.e r m).inv ((X.obj r).map f x) = I.map (A.map (𝟙 r) f) ((E.e r n).inv x) := by
  apply (ConcreteCategory.bijective_of_isIso (E.e r m).hom).injective
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply, ← ModuleCat.comp_apply,
    E.simplex, ModuleCat.comp_apply]
  exact congrArg ((X.obj r).map f) (ConcreteCategory.congr_hom (E.e r n).inv_hom_id x).symm

/-- Paper: Complete III.4.2.3.4, p. 319. Restriction to the product of
tests splits by presheaf injectivity. Reading a tuple uses the representing
object at the test's own bound. The reverse map uses only the arrows that
exist at the requested bound. -/
theorem splitting [Injective I] (h : Separates I d)
    (l : ∀ z, L z) (u : ∀ r, (p.ran.obj I).obj W ⟶ (X.obj r).obj ⦋0⦌)
    (hu : ∀ r, u r = (p.ran.obj I).map (A.base r 0) ≫
      (p.ranCounit.app I).app (A.obj r 0) ≫ (E.e r 0).hom) :
    Nonempty (Splitting (fun z ↦ W ⟶ p.obj (d z)) L (fun z ↦ I.obj (d z)) X
      ((p.ran.obj I).obj W) u) := by
  obtain ⟨ρ, hρ, nat⟩ := retraction I d h
  choose c hc uq using fun n z ↦ A.universal z (b z) n (𝟙 _)
  let read (n : ℕ) : (∀ r, (X.obj r).obj ⦋n⦌) →ₗ[R]
      ∀ z, (W ⟶ p.obj (d z)) → (Fin (n+1) → L z) → I.obj (d z) :=
    LinearMap.pi fun z ↦ LinearMap.pi fun a ↦ LinearMap.pi fun v ↦
      ((I.map (c n z a v)).hom.comp (E.e (b z) n).inv.hom).comp (LinearMap.proj (b z))
  let back (n : ℕ) : (∀ z, (W ⟶ p.obj (d z)) → (Fin (n+1) → L z) → I.obj (d z)) →ₗ[R]
      ∀ r, (X.obj r).obj ⦋n⦌ :=
    LinearMap.pi fun r ↦ ((E.e r n).hom.hom.comp (ρ (A.obj r n))).comp
      (LinearMap.pi fun z ↦ LinearMap.pi fun f ↦
        { toFun := fun v ↦ v z (A.base r n ≫ p.map f) (A.vertices r n z f)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
  have hb (n) (v) (r) : back n v r = (E.e r n).hom (ρ (A.obj r n)
      (fun z f ↦ v z (A.base r n ≫ p.map f) (A.vertices r n z f))) := rfl
  have hu' (r) (x) : u r x = (E.e r 0).hom (projection p I W _ (A.base r 0) x) := by
    rw [hu]
    rfl
  refine ⟨⟨read, back, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n v r s g
    rw [hb, hb, ← ModuleCat.comp_apply, ← E.level, ModuleCat.comp_apply, nat]
    apply congrArg (E.e s n).hom
    apply congrArg (ρ _)
    funext z f
    rw [pull_base, A.map_vertices]
    rfl
  · intro n x hx
    funext r
    have he (z) (a : A.obj r n ⟶ d z) :
        read n x z (A.base r n ≫ p.map a) (A.vertices r n z a) =
          I.map a ((E.e r n).inv (x r)) :=
      same_values E n x hx z r a _ (hc _ _ _ _).1 (hc _ _ _ _).2
    rw [hb]
    simp only [he, hρ]
    exact ConcreteCategory.congr_hom (E.e r n).inv_hom_id (x r)
  · intro n m f x z a v
    have he : A.map (𝟙 (b z)) f ≫ c m z a v = c n z a (v ∘ f.toOrderHom) := by
      apply uq
      exact ⟨(pull_base _ _ _ _).trans (hc _ _ _ _).1,
        (A.map_vertices _ _ _ _).trans (congrArg (· ∘ f.toOrderHom) (hc _ _ _ _).2)⟩
    change I.map (c m z a v) ((E.e (b z) m).inv ((X.obj (b z)).map f (x (b z)))) = _
    rw [read_simplex E, ← ModuleCat.comp_apply, ← I.map_comp, he]
    rfl
  · intro n m f v r
    rw [hb, hb, ← ModuleCat.comp_apply, ← E.simplex, ModuleCat.comp_apply, nat]
    apply congrArg (E.e r m).hom
    apply congrArg (ρ _)
    funext z a
    rw [pull_base, A.map_vertices]
  · intro v
    let t := fun B (a : W ⟶ p.obj B) ↦ ρ B (fun z f ↦ v z (a ≫ p.map f))
    have ht {B B'} (a : W ⟶ p.obj B) (g : B ⟶ B') :
        I.map g (t B a) = t B' (a ≫ p.map g) := by
      unfold t
      rw [nat]
      simp only [Functor.map_comp, Category.assoc]
    obtain ⟨y, hy, _⟩ := ran_sections p I W t ht
    exact ⟨y, fun r ↦ by rw [hu', hy, hb]⟩
  · intro x y hxy
    apply projection_ext p I d W h
    intro z a
    let f := c 0 z a (fun _ ↦ l z)
    have he := hxy (b z)
    rw [hu', hu'] at he
    have hf := congrArg (I.map f)
      ((ConcreteCategory.bijective_of_isIso (E.e (b z) 0).hom).injective he)
    rw [project_comp, project_comp, (hc 0 z a (fun _ ↦ l z)).1] at hf
    exact hf

end Tests
end Masullo.ADIII.LiftContraction
