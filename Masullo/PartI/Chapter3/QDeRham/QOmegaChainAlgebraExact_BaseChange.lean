module

public import Masullo.PartI.Chapter3.EtaleDescent.Global.Coherence
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeTotal.Towers
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_ScalarQuotient
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_BaseChange_Imports

/-!
# Passing a strict scalar extension through localization

A strict map from the coefficient object gives an object of the under category.
Only essential surjectivity and fullness of its comparison with the under
category after localization are needed. In particular, homotopies relative
to the coefficients need not be detected by the forgetful functor.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.BaseChange
open CategoryTheory Limits Masullo.ADII.Descent.Coherent Localization.Construction

section
variable {C : Type*} [Category* C] (W : MorphismProperty C) (B : C)

local notation "U" => Under.forget B
local notation "Vu" => W.inverseImage (Under.forget B)

/-- Every coefficient map can be represented strictly up to isomorphism of
the target, and a commuting triangle lifts to the localized under category. -/
@[expose] public def PresentsUnder : Prop :=
  (∀ (X : W.Localization) (g : W.Q.obj B ⟶ X),
    ∃ (Y : Under B) (e : W.Q.obj Y.right ≅ X), W.Q.map Y.hom ≫ e.hom = g) ∧
  ∀ (Y Z : Under B) (g : W.Q.obj Y.right ⟶ W.Q.obj Z.right),
    W.Q.map Y.hom ≫ g = W.Q.map Z.hom →
      ∃ f : (Vu).Q.obj Y ⟶ (Vu).Q.obj Z,
        push (U) (W := Vu) (V := W) le_rfl f = g

private theorem under_map {X Y : Under B} (f : (Vu).Q.obj X ⟶ (Vu).Q.obj Y) :
    W.Q.map X.hom ≫ push (U) (W := Vu) (V := W) le_rfl f = W.Q.map Y.hom := by
  induction f using hom_induction_fixed_source with
  | id => erw [← (Vu).Q.map_id X, push_map, (U).map_id, W.Q.map_id, Category.comp_id]
  | comp_map g f h =>
    rw [push_comp, push_map, ← Category.assoc, h, ← W.Q.map_comp, Under.forget_map, Under.w]
  | comp_wInv g hg f h =>
    have := W.Q_inverts ((U).map g) hg
    apply (cancel_mono (W.Q.map ((U).map g))).mp
    erw [← push_map (U) (W := Vu) (V := W) le_rfl, Category.assoc, ← push_comp,
      Category.assoc, ← wIso_hom g hg, wInv, Iso.inv_hom_id, Category.comp_id, h]
    rw [wIso_hom, push_map, ← W.Q.map_comp, Under.forget_map, Under.w]

variable {B} {R : C ⥤ C} (r : R ⟶ 𝟭 C)
  {T : C → C} (p : ∀ A, R.obj A ⟶ T A) (s : ∀ A, B ⟶ T A)
  (ht : ∀ A, IsColimit (BinaryCofan.mk (p A) (s A)))

private def extension : C ⥤ Under B where
  obj A := Under.mk (s A)
  map {A D} f := Under.homMk (BinaryCofan.IsColimit.desc (ht A) (R.map f ≫ p D) (s D))
    (BinaryCofan.IsColimit.inr_desc (ht A) _ _)
  map_id A := by
    apply (Under.forget B).map_injective
    apply BinaryCofan.IsColimit.hom_ext (ht A)
    · erw [BinaryCofan.IsColimit.inl_desc, R.map_id, Category.id_comp, Category.comp_id]
      rfl
    · erw [BinaryCofan.IsColimit.inr_desc, Category.comp_id]
      rfl
  map_comp {A D E} f g := by
    apply (Under.forget B).map_injective
    apply BinaryCofan.IsColimit.hom_ext (ht A)
    · erw [BinaryCofan.IsColimit.inl_desc, ← Category.assoc, BinaryCofan.IsColimit.inl_desc,
        Category.assoc, BinaryCofan.IsColimit.inl_desc (ht D), R.map_comp, Category.assoc]
    · erw [BinaryCofan.IsColimit.inr_desc, ← Category.assoc, BinaryCofan.IsColimit.inr_desc,
        BinaryCofan.IsColimit.inr_desc (ht D)]

local notation "L" => extension p s ht

private def unit : R ⟶ L ⋙ U where
  app := p
  naturality A D f := (BinaryCofan.IsColimit.inl_desc (ht A) (R.map f ≫ p D) (s D)).symm

private def counit : U ⋙ L ⟶ 𝟭 (Under B) where
  app X := Under.homMk (BinaryCofan.IsColimit.desc (ht X.right) (r.app X.right) X.hom)
    (BinaryCofan.IsColimit.inr_desc (ht X.right) _ _)
  naturality X Y f := by
    apply (Under.forget B).map_injective
    apply BinaryCofan.IsColimit.hom_ext (ht X.right)
    · erw [← Category.assoc, BinaryCofan.IsColimit.inl_desc, Category.assoc,
        BinaryCofan.IsColimit.inl_desc (ht Y.right), ← Category.assoc, BinaryCofan.IsColimit.inl_desc]
      exact r.naturality f.right
    · erw [← Category.assoc, BinaryCofan.IsColimit.inr_desc, BinaryCofan.IsColimit.inr_desc (ht Y.right),
        ← Category.assoc, BinaryCofan.IsColimit.inr_desc, Under.w]
      rfl

private theorem lift_equations (hL : W ≤ (Vu).inverseImage L)
    (hR : W ≤ W.inverseImage R)
    {A : C} {Y : Under B} (f : W.Q.obj A ⟶ W.Q.obj Y.right) :
    let d := push (U) (W := Vu) (V := W) le_rfl
      (push (L) hL f ≫ (Vu).Q.map ((counit r p s ht).app Y))
    W.Q.map (p A) ≫ d = W.Q.map (r.app A) ≫ f ∧
      W.Q.map (s A) ≫ d = W.Q.map Y.hom := by
  refine ⟨?_, under_map W B (X := (L).obj A) (Y := Y)
    (push (L) hL f ≫ (Vu).Q.map ((counit r p s ht).app Y))⟩
  have h := push_nat hR (show W ≤ W.inverseImage (L ⋙ U) from hL) (unit p s ht) f
  have k := push_nat hR (show W ≤ W.inverseImage (𝟭 _) from le_rfl) r f
  erw [push_identity] at k
  erw [push_comp, push_push, push_map, ← Category.assoc, ← h, Category.assoc,
    ← W.Q.map_comp, BinaryCofan.IsColimit.inl_desc (ht Y.right)]
  exact k

private theorem lift_unique (hu : PresentsUnder W B) (hL : W ≤ (Vu).inverseImage L)
    {A D : C} (z : A ⟶ D) (t : B ⟶ D) {Y : Under B} (m : W.Q.obj D ⟶ W.Q.obj Y.right)
    (hm : W.Q.map t ≫ m = W.Q.map Y.hom) :
    push (U) (W := Vu) (V := W) le_rfl
      (push (L) hL (W.Q.map z ≫ m) ≫ (Vu).Q.map ((counit r p s ht).app Y)) =
      W.Q.map (BinaryCofan.IsColimit.desc (ht A) (r.app A ≫ z) t) ≫ m := by
  obtain ⟨g, rfl⟩ := hu.2 (Under.mk t) Y m hm
  have hn := push_nat (show (Vu) ≤ (Vu).inverseImage (U ⋙ L) from fun _ _ f hf =>
    hL ((U).map f) hf) (show (Vu) ≤ (Vu).inverseImage (𝟭 _) from le_rfl)
    (counit r p s ht) g
  erw [push_identity] at hn
  have he : (U).map ((L).map z ≫ (counit r p s ht).app (Under.mk t)) =
      BinaryCofan.IsColimit.desc (ht A) (r.app A ≫ z) t := by
    apply BinaryCofan.IsColimit.hom_ext (ht A)
    · erw [← Category.assoc, BinaryCofan.IsColimit.inl_desc, Category.assoc,
        BinaryCofan.IsColimit.inl_desc (ht D), BinaryCofan.IsColimit.inl_desc]
      exact r.naturality z
    · erw [← Category.assoc, BinaryCofan.IsColimit.inr_desc, BinaryCofan.IsColimit.inr_desc (ht D),
        BinaryCofan.IsColimit.inr_desc]
      rfl
  erw [push_comp (L) hL, push_map (L) hL, push_push (U) (L), Category.assoc, hn, ← Category.assoc,
    ← (Vu).Q.map_comp, push_comp, push_map, he]
  rfl

/-- A comparison with a strict coproduct on resolved inputs suffices.
The counit on strict objects under B is natural for maps preserving the
coefficients after localization by fullness. This gives uniqueness even
when the original maps cannot be represented by strict maps. -/
private theorem of_resolution (hu : PresentsUnder W B)
    (hr : ∀ A, W (r.app A)) (hR : W ≤ W.inverseImage R)
    (hl : ∀ {A D} (f : A ⟶ D), W f →
      W (BinaryCofan.IsColimit.desc (ht A) (R.map f ≫ p D) (s D)))
    {A D : C} (z : A ⟶ D) (t : B ⟶ D)
    (hz : W (BinaryCofan.IsColimit.desc (ht A) (r.app A ≫ z) t)) :
    Nonempty (IsColimit (BinaryCofan.mk (W.Q.map z) (W.Q.map t))) := by
  have hL : W ≤ (Vu).inverseImage L := fun _ _ f hf => hl f hf
  let d : T A ⟶ D := BinaryCofan.IsColimit.desc (ht A) (r.app A ≫ z) t
  have hd : IsIso (W.Q.map d) := W.Q_inverts _ hz
  have fac (Y : Under B) (f : W.Q.obj A ⟶ W.Q.obj Y.right) :
      ∃! m : W.Q.obj D ⟶ W.Q.obj Y.right, W.Q.map z ≫ m = f ∧ W.Q.map t ≫ m = W.Q.map Y.hom := by
    let v : W.Q.obj (T A) ⟶ W.Q.obj Y.right := push (U) (W := Vu) (V := W) le_rfl
      (push (L) hL f ≫ (Vu).Q.map ((counit r p s ht).app Y))
    obtain ⟨h₁, h₂⟩ := lift_equations W r p s ht hL hR f
    have hp : W.Q.map (p A) ≫ W.Q.map d = W.Q.map (r.app A) ≫ W.Q.map z := by
      erw [← W.Q.map_comp, BinaryCofan.IsColimit.inl_desc (ht A), W.Q.map_comp]
    have hs : W.Q.map (s A) ≫ W.Q.map d = W.Q.map t := by
      erw [← W.Q.map_comp, BinaryCofan.IsColimit.inr_desc (ht A)]
    refine ⟨inv (W.Q.map d) ≫ v, ⟨?_, ?_⟩, ?_⟩
    · have := W.Q_inverts _ (hr A)
      apply (cancel_epi (W.Q.map (r.app A))).mp
      rw [← Category.assoc, ← hp, Category.assoc, IsIso.hom_inv_id_assoc]
      exact h₁
    · rw [← hs, Category.assoc, IsIso.hom_inv_id_assoc]
      exact h₂
    · rintro m ⟨rfl, hm⟩
      apply (cancel_epi (W.Q.map d)).mp
      rw [IsIso.hom_inv_id_assoc]
      exact (lift_unique W r p s ht hu hL z t m hm).symm
  have h {X : W.Localization} (f : W.Q.obj A ⟶ X) (g : W.Q.obj B ⟶ X) :
      ∃! m : W.Q.obj D ⟶ X, W.Q.map z ≫ m = f ∧ W.Q.map t ≫ m = g := by
    obtain ⟨Y, e, rfl⟩ := hu.1 X g
    obtain ⟨m, ⟨hm, hn⟩, he⟩ := fac Y (f ≫ e.inv)
    refine ⟨m ≫ e.hom, ⟨?_, ?_⟩, ?_⟩
    · rw [← Category.assoc, hm, Category.assoc, e.inv_hom_id, Category.comp_id]
    · rw [← Category.assoc, hn]
    · rintro k ⟨hk, hj⟩
      apply (cancel_mono e.inv).mp
      rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      apply he
      rw [← Category.assoc, hk, ← Category.assoc, hj, Category.assoc, e.hom_inv_id,
        Category.comp_id]
      exact ⟨rfl, rfl⟩
  exact ⟨BinaryCofan.IsColimit.mk _ (fun f g => (h f g).choose)
    (fun f g => (h f g).choose_spec.1.1) (fun f g => (h f g).choose_spec.1.2)
    (fun f g m h₁ h₂ => (h f g).choose_spec.2 _ ⟨h₁, h₂⟩)⟩

end

section Towers

open Opposite HomologicalComplex CochainComplex Masullo.ADII Masullo.ADII.Hab
  Masullo.ADII.Scholze Masullo.ADII.Higher IAlgebra Masullo.Complete.Globalisation

attribute [local instance] HasDerivedCategory.standard

local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "Poly" => RelativeTotal.tensorTower RelativeTotal.polynomialTower

/-- The sequence for multiplication by the modulus and projection. -/
@[expose] public def ExactQuotient (t : Habiro) {K L : Cx} (p : K ⟶ L) : Prop :=
  ∃ e : (t • 𝟙 K) ≫ p = 0, (ShortComplex.mk _ _ e).ShortExact

/-- Injectivity on the source terms, and the representatives and kernel
conditions for the projection, give a short exact sequence of complexes. -/
public theorem exact_of_quotient (t : Habiro) {K L : Cx} (p : K ⟶ L)
    (hr : ∀ i, IsSMulRegular (K.X i) t)
    (hq : ∀ i, Function.Surjective (p.f i) ∧
      ∀ x, p.f i x = 0 ↔ ∃ y, x = t • y) : ExactQuotient t p := by
  have e : (t • 𝟙 K) ≫ p = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    exact ModuleCat.hom_ext (LinearMap.ext fun x => ((hq i).2 _).mpr ⟨x, rfl⟩)
  refine ⟨e, shortExact_of_degreewise_shortExact _ fun i =>
    ModuleCat.shortComplex_shortExact _ ?_ (hr i) (hq i).1⟩
  exact fun x => ((hq i).2 x).trans (exists_congr fun _ => eq_comm)

private theorem cone_comparison {t : Habiro} {K L M N : Cx} {p : K ⟶ M} {q : L ⟶ N}
    (hp : ExactQuotient t p) (hq : ExactQuotient t q)
    (f : K ⟶ L) (g : M ⟶ N) (he : p ≫ g = f ≫ q)
    (hf : QuasiIso (scalarConeMap t f)) : QuasiIso g := by
  obtain ⟨e, h⟩ := hp
  obtain ⟨e', h'⟩ := hq
  let u : ShortComplex.mk _ _ e ⟶ ShortComplex.mk _ _ e' :=
    { τ₁ := f
      τ₂ := f
      τ₃ := g
      comm₁₂ := by
        change f ≫ (t • 𝟙 L) = (t • 𝟙 K) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := he.symm }
  have := mappingCone.quasiIso_descShortComplex h
  have := mappingCone.quasiIso_descShortComplex h'
  rw [← quasiIso_iff_comp_left (mappingCone.descShortComplex (ShortComplex.mk _ _ e)) g]
  erw [← mappingCone.descShortComplex_naturality u]
  exact quasiIso_comp _ _ (hφ := hf)

private theorem cone_iso (n : ℕ) {K L : Cx} (f : K ⟶ L)
    (hf : IsIso ((Poly).map (DerivedCategory.Q.map f))) :
    QuasiIso (scalarConeMap ((H)^n) f) := by
  have hi : IsIso (((RelativeTotal.tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ))).map
      (DerivedCategory.Q.map f)) := by
    rw [← isIso_comp_right_iff _ (RelativeTotal.tensorTowerIso.hom.app _),
      RelativeTotal.tensorTowerIso.hom.naturality]
    infer_instance
  have hu : IsIso ((derivedReduction (algebraMap (Polynomial ℤ) Habiro (h ^ n))).map
      (DerivedCategory.Q.map f)) := NatIso.isIso_app_of_isIso
        ((RelativeTotal.tensorTower (quotientTower (h ^ ·) h_pow_dvd_succ)).map
          (DerivedCategory.Q.map f)) (op n)
  rw [map_pow] at hu
  exact AffineDescent.scalarCone_of_reduction
    ((isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left.pow n) _ hu

variable {J : Type 1} [Category.{0} J]
local notation "Tw" => (ℕᵒᵖ ⥤ J ⥤ CA)
local notation "W" => diagramEquivalences (diagramEquivalences (WH) J) ℕᵒᵖ
local notation "at₀(" n "," j ")" =>
  (Functor.obj (evaluation ℕᵒᵖ (J ⥤ CA)) n ⋙ Functor.obj (evaluation J CA) j ⋙ Ev)

/-- Ordinary scalar extension on resolved inputs. The coproduct here is
in the strict category and the exactness condition only concerns complexes. -/
@[expose] public def HasQuotientModels (B : Tw) : Prop :=
  ∃ (R : Tw ⥤ Tw) (r : R ⟶ 𝟭 _), (∀ A, (W) (r.app A)) ∧
    ∀ A, ∃ (D : Tw) (p : R.obj A ⟶ D) (s : B ⟶ D),
      Nonempty (IsColimit (BinaryCofan.mk p s)) ∧
      ∀ n : ℕᵒᵖ, ∀ j : J, ExactQuotient ((H)^n.unop) (at₀(n,j).map p)

private theorem weak_of_square {A A' D D' : Tw} (p : A ⟶ D) (q : A' ⟶ D')
    (hp : ∀ n : ℕᵒᵖ, ∀ j : J, ExactQuotient ((H)^n.unop) (at₀(n,j).map p))
    (hq : ∀ n : ℕᵒᵖ, ∀ j : J, ExactQuotient ((H)^n.unop) (at₀(n,j).map q))
    (f : A ⟶ A') (g : D ⟶ D') (he : p ≫ g = f ≫ q)
    (hf : ∀ n : ℕᵒᵖ, ∀ j : J, IsIso ((Poly).map (DerivedCategory.Q.map (at₀(n,j).map f)))) :
    (W) g := by
  intro n j
  exact cone_comparison (hp n j) (hq n j) (at₀(n,j).map f) (at₀(n,j).map g)
    (by rw [← at₀(n,j).map_comp, he, at₀(n,j).map_comp]) (cone_iso _ _ (hf n j))

private theorem weak_map (R : Tw ⥤ Tw) (r : R ⟶ 𝟭 _) (hr : ∀ A, (W) (r.app A)) :
    (W) ≤ (W).inverseImage R := by
  intro A D f hf n j
  let E := at₀(n,j)
  have h : QuasiIso (E.map (r.app D)) := hr D n j
  change QuasiIso (E.map (R.map f))
  rw [← quasiIso_iff_comp_right _ (E.map (r.app D)), ← E.map_comp, r.naturality, E.map_comp]
  exact quasiIso_comp _ _ (hφ := hr A n j) (hφ' := hf n j)

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. The coefficient tower computes
derived scalar extension on the given map if the scalar sequences are exact
and the map before projection induces an isomorphism on polynomial reductions. -/
public theorem tower {A B D Z : Tw} (hu : PresentsUnder (W) B) (hm : HasQuotientModels B)
    (z : A ⟶ D) (t : B ⟶ D) (f : A ⟶ Z) (π : Z ⟶ D) (he : z = f ≫ π)
    (hf : ∀ n : ℕᵒᵖ, ∀ j : J, IsIso ((Poly).map (DerivedCategory.Q.map (at₀(n,j).map f))))
    (hπ : ∀ n : ℕᵒᵖ, ∀ j : J, ExactQuotient ((H)^n.unop) (at₀(n,j).map π)) :
    Nonempty (IsColimit (BinaryCofan.mk ((W).Q.map z) ((W).Q.map t))) := by
  obtain ⟨R, r, hr, h⟩ := hm
  choose T p s ht hp using h
  let l X := (ht X).some
  have hR := weak_map R r hr
  have hi {X Y : Tw} {u : X ⟶ Y} (h : (W) u) (n : ℕᵒᵖ) (j : J) :
      IsIso (DerivedCategory.Q.map (at₀(n,j).map u)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (h n j)
  refine of_resolution (W) r p s l hu hr hR ?_ z t ?_
  · intro X Y u h
    refine weak_of_square _ _ (hp X) (hp Y) (R.map u) _
      (BinaryCofan.IsColimit.inl_desc (l X) (R.map u ≫ p Y) (s Y)) fun n j => ?_
    have := hi (hR u h) n j
    exact (Poly).map_isIso _
  · refine weak_of_square _ _ (hp A) hπ (r.app A ≫ f) _ ?_ fun n j => ?_
    · erw [BinaryCofan.IsColimit.inl_desc (l A), he, Category.assoc]
    rw [at₀(n,j).map_comp, DerivedCategory.Q.map_comp, (Poly).map_comp]
    have := hi (hr A) n j
    exact IsIso.comp_isIso' ((Poly).map_isIso _) (hf n j)

local notation "S" => Polynomial ℤ

private theorem taylor_zero (n : ℕ) (x : Habiro) :
    taylorLevel n x = 0 ↔ (H)^n ∣ x := by
  rw [← RingHom.mem_ker, taylorLevel_ker, Ideal.mem_span_singleton, map_pow]

private theorem kills_h : ∀ a ∈ Ideal.span (Set.singleton h) ^ 1,
    (Polynomial.evalRingHom (1 : ℤ)) a = 0 := by
  change Ideal.span {h} ^ 1 ≤ RingHom.ker (Polynomial.evalRingHom (1 : ℤ))
  rw [pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, Polynomial.coe_evalRingHom]
  simp [h]

private def constant : Habiro →+* ℤ :=
  (Ideal.Quotient.lift _ _ kills_h).comp (taylorLevel 1)

private theorem difference (x : Habiro) : H ∣ x - (constant x : Habiro) := by
  have hz : (H)^1 ∣ x - (constant x : Habiro) := by
    rw [← taylor_zero, map_sub, map_intCast, sub_eq_zero]
    change taylorLevel 1 x = ((Ideal.Quotient.lift _ (Polynomial.evalRingHom (1 : ℤ)) kills_h
      (taylorLevel 1 x) : ℤ) : S ⧸ Ideal.span {h} ^ 1)
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (taylorLevel 1 x)
    rw [← hs, Ideal.Quotient.lift_mk,
      ← map_intCast (Ideal.Quotient.mk (R := S) (Ideal.span (Set.singleton h) ^ 1)),
      Ideal.Quotient.eq, pow_one]
    apply Ideal.mem_span_singleton.mpr
    have he := Polynomial.C_eq_intCast (R := ℤ) (s.eval 1)
    rw [Int.cast_id] at he
    simpa only [h, map_one, Polynomial.coe_evalRingHom, he] using
      (Polynomial.X_sub_C_dvd_sub_C_eval (p := s) (a := 1))
  rwa [pow_one] at hz

private theorem habiro_left_inverse :
    ∃ d : Habiro →+ Habiro, ∀ a, d ((H) * a) = a := by
  choose d hd using difference
  have hi := (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left
  have hz : constant (H) = 0 := by
    have e := (taylor_zero 1 (H)).mpr (by rw [pow_one])
    unfold constant
    rw [RingHom.comp_apply, e, map_zero]
  refine ⟨{ toFun := d
            map_zero' := hi (by
              change (H) * d 0 = (H) * 0
              rw [← hd, map_zero, Int.cast_zero, sub_zero, mul_zero])
            map_add' := fun x y => hi (by
              change (H) * d (x + y) = (H) * (d x + d y)
              rw [mul_add, ← hd, ← hd, ← hd, map_add, Int.cast_add]
              abel) }, fun x => ?_⟩
  apply hi
  change (H) * d ((H) * x) = (H) * x
  rw [← hd, map_mul, hz, zero_mul, Int.cast_zero, sub_zero]

/-- An arbitrary tower of discrete quotients by the specified powers of h
admits strict coproducts on a functorial regular replacement. -/
public theorem models (B : Tw)
    (hb : ∀ n : ℕᵒᵖ, ∀ j : J, ScalarQuotient.IsScalar ((H)^n.unop) ((B.obj n).obj j)) :
    HasQuotientModels B := by
  obtain ⟨d, hd⟩ := habiro_left_inverse
  obtain ⟨F, ε, hε, hf⟩ := RegularReplacement.exists_resolution (CommRingCat.of Habiro) (H) d hd
  let U := Functor.whiskeringRight J CA CA
  let V := Functor.whiskeringRight ℕᵒᵖ (J ⥤ CA) (J ⥤ CA)
  let R := V.obj (U.obj F)
  let r : R ⟶ 𝟭 _ := V.map (U.map ε)
  refine ⟨R, r, ?_, ?_⟩
  · intro A n j
    exact hε ((A.obj n).obj j) (FintypeCat.of (Fin 1))
  intro A
  apply ScalarQuotient.of_pointwise (R.obj A) B
    (fun n _ u => ∀ j, ExactQuotient ((H)^n.unop) ((Ev).map (u.app j)))
  intro n
  apply ScalarQuotient.of_pointwise ((R.obj A).obj n) (B.obj n)
    (fun _ _ u => ExactQuotient ((H)^n.unop) ((Ev).map u))
  intro j
  let a := (A.obj n).obj j
  have hr (I i) : IsSMulRegular (((F.obj a).level I).X i) ((H)^n.unop) := (hf a I i).pow _
  obtain ⟨Z, p, s, hl, hp⟩ := ScalarQuotient.coproduct (hb n j) (F.obj a) hr
  exact ⟨Z, p, s, hl, exact_of_quotient _ ((Ev).map p) (hr _) (hp _)⟩

/-- A regular replacement functor for Habiro algebras, before taking
any quotient. This also applies to algebras without a coefficient action. -/
public theorem regular :
    ∃ (F : CA ⥤ CA) (ε : F ⟶ 𝟭 _), (∀ A, (WH) (ε.app A)) ∧
      ∀ A I n, IsSMulRegular (((F.obj A).level I).X n) (H) := by
  obtain ⟨d, hd⟩ := habiro_left_inverse
  obtain ⟨F, ε, he, hr⟩ := RegularReplacement.exists_resolution (CommRingCat.of Habiro) (H) d hd
  exact ⟨F, ε, fun A => he A (FintypeCat.of (Fin 1)), hr⟩

end Towers

end Masullo.Complete.CrystallineSite.QOmegaAlgebra.BaseChange
