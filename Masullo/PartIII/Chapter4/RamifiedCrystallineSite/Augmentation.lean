module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Normalization
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Complete III.4.2.3.4. Augmenting a tower of normalized complexes. -/

public section

noncomputable section

namespace Masullo.ADIII

/-! Pointwise evaluation of the right Kan extension on a diagram over the chart site. -/

open CategoryTheory Limits Opposite

variable {C D I : Type*} [Category* C] [Category* D] [Category* I]
    {A : Type*} [Category* A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (p : D ⥤ C) [p.IsCocontinuous K J]
    [∀ F : Dᵒᵖ ⥤ A, p.op.HasPointwiseRightKanExtension F]
    [HasSheafify J A]

/-- The right Kan counit evaluated on the objects of a diagram over the
chart site gives a compatible family of sheaf maps, natural in coefficients. -/
theorem ran_chart_maps (L : I × Cᵒᵖ ⥤ Dᵒᵖ) (b : ∀ i : I × Cᵒᵖ, i.2 ⟶ p.op.obj (L.obj i))
    (hb : ∀ {i j : I × Cᵒᵖ} (f : i ⟶ j), f.2 ≫ b j = b i ≫ p.op.map (L.map f)) :
    let P := p.sheafPushforwardCocontinuous A K J
    let S := presheafToSheaf J A
    let F := sheafToPresheaf K A ⋙ (Functor.whiskeringLeft _ _ _).obj L ⋙ Functor.curry ⋙
      (Functor.whiskeringRight _ _ _).obj S
    ∃ u : ∀ (X : Sheaf K A) i, P.obj X ⟶ (F.obj X).obj i,
      (∀ {X Y} (f : X ⟶ Y) i, P.map f ≫ u Y i = u X i ≫ (F.map f).app i) ∧
      (∀ X {i j} (g : i ⟶ j), u X i ≫ (F.obj X).map g = u X j) ∧
      ∀ X i U, (u X i).hom.app U =
        (p.op.ran.obj X.obj).map (b (i,U)) ≫ (p.op.ranCounit.app X.obj).app (L.obj (i,U)) ≫
          (toSheafify J ((Functor.curry.obj (L ⋙ X.obj)).obj i)).app U := by
  intro P S F
  let R := p.op.ran (H := A)
  let Q (X : Sheaf K A) := Functor.curry.obj (L ⋙ X.obj)
  let a (X : Sheaf K A) (i : I × Cᵒᵖ) :=
    (R.obj X.obj).map (b i) ≫ (p.op.ranCounit.app X.obj).app (L.obj i)
  have ha (X : Sheaf K A) {i j : I × Cᵒᵖ} (f : i ⟶ j) :
      (R.obj X.obj).map f.2 ≫ a X j = a X i ≫ X.obj.map (L.map f) := by
    dsimp only [a]
    rw [← Category.assoc, ← Functor.map_comp, hb, Functor.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg ((R.obj X.obj).map (b i) ≫ ·)
      ((p.op.ranCounit.app X.obj).naturality (L.map f))
  let r (X : Sheaf K A) (i : I) : (P.obj X).obj ⟶ (Q X).obj i :=
    { app := fun U ↦ a X (i,U)
      naturality := fun U V g ↦ ha X (show (i,U) ⟶ (i,V) from (𝟙 i,g)) }
  let u (X : Sheaf K A) (i : I) : P.obj X ⟶ (F.obj X).obj i :=
    ⟨r X i ≫ toSheafify J ((Q X).obj i)⟩
  refine ⟨u, ?_, ?_, fun X i U ↦ Category.assoc _ _ _⟩
  · intro X Y f i
    let v := (Functor.curry.map (Functor.whiskerLeft L f.hom)).app i
    have h : (P.map f).hom ≫ r Y i = r X i ≫ v := by
      apply NatTrans.ext
      funext U
      let j := (i,U)
      change (R.map f.hom).app U ≫ a Y j = a X j ≫ f.hom.app (L.obj j)
      dsimp only [a]
      rw [← Category.assoc, ← (R.map f.hom).naturality, Category.assoc, Category.assoc]
      exact congrArg ((R.obj X.obj).map (b j) ≫ ·)
        (NatTrans.congr_app (p.op.ranCounit.naturality f.hom) (L.obj j))
    apply Sheaf.hom_ext
    change (P.map f).hom ≫ r Y i ≫ _ = (r X i ≫ _) ≫ (S.map v).hom
    rw [← Category.assoc, h, Category.assoc, Category.assoc]
    exact congrArg (r X i ≫ ·) (toSheafify_naturality J v)
  · intro X i j g
    have h : r X i ≫ (Q X).map g = r X j := by
      apply NatTrans.ext
      funext U
      have hh := ha X (show (i,U) ⟶ (j,U) from (g,𝟙 U))
      change (R.obj X.obj).map (𝟙 U) ≫ _ = _ at hh
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at hh
      exact hh.symm
    apply Sheaf.hom_ext
    change (r X i ≫ toSheafify J _) ≫ (S.map ((Q X).map g)).hom = r X j ≫ _
    erw [Category.assoc, ← toSheafify_naturality, ← Category.assoc, h]

end Masullo.ADIII

namespace Masullo.ADIII

open CategoryTheory Limits Opposite HomologicalComplex ComplexShape
open scoped Simplicial

section Augmentation

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type 1} [CommRing R]
    [HasSheafify J (ModuleCat.{1} R)]
local notation "B" => Sheaf J (ModuleCat R : Type 2)
local notation "N" => normalizedCosimplicialSheafFunctor (J := J) (Λ := R)
local notation "E" U => sheafToPresheaf J (ModuleCat R : Type 2) ⋙ Functor.obj (evaluation _ _) U

private theorem norm_zero :
    ∃ p : (N) ⋙ eval B (.up ℕ) 0 ≅ (evaluation SimplexCategory B).obj ⦋0⦌,
      ∀ (X : CosimplicialObject B) (P : B) (u : P ⟶ X.obj ⦋0⦌),
        u ≫ X.map (SimplexCategory.δ 0) = u ≫ X.map (SimplexCategory.δ 1) →
        (u ≫ p.inv.app X) ≫ ((N).obj X).d 0 1 = 0 := by
  obtain ⟨e, he, hr, hd⟩ := normalized_section_equiv (J := J) (Λ := R)
  let q (X : CosimplicialObject B) : ((N).obj X).X 0 ≅ X.obj ⦋0⦌ :=
    (fullyFaithfulSheafToPresheaf J _).preimageIso
      (NatIso.ofComponents (fun U ↦ ((e 0 U X).trans Submodule.topEquiv).toModuleIso)
        (fun f ↦ ModuleCat.hom_ext (LinearMap.ext (hr 0 X f))))
  let p : (N) ⋙ eval B (.up ℕ) 0 ≅ (evaluation SimplexCategory B).obj ⦋0⦌ :=
    NatIso.ofComponents q (by
      intro X Y f
      apply Sheaf.hom_ext
      apply NatTrans.ext
      exact funext fun U ↦ ModuleCat.hom_ext (LinearMap.ext (he 0 U f)))
  refine ⟨p, fun X P u hu ↦ ?_⟩
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let G := E U
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ (e 1 U X).injective (Subtype.ext ?_))
  let y := G.map (u ≫ p.inv.app X) x
  have hy : (e 0 U X y).val = G.map u x := by
    change G.map (p.hom.app X) (G.map (u ≫ p.inv.app X) x) = _
    erw [← ModuleCat.comp_apply, ← G.map_comp, Category.assoc, p.inv_hom_id_app, Category.comp_id]
  change (e 1 U X (G.map (((N).obj X).d 0 1) y)).val = (e 1 U X 0).val
  erw [hd, hy, map_zero]
  have h := ConcreteCategory.congr_hom (congrArg G.map hu) x
  rw [G.map_comp, G.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply] at h
  rw [cosimplicialCofaceSum, LinearMap.sum_apply, Fin.sum_univ_two, LinearMap.smul_apply,
    LinearMap.smul_apply, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    ← sub_eq_add_neg]
  exact sub_eq_zero.mpr h

private theorem augment_degree :
    let T := (N) ⋙ embeddingUpNat.extendFunctor B
    ∃ p : T ⋙ eval B (.up ℤ) 0 ≅ (evaluation SimplexCategory B).obj ⦋0⦌,
      ∀ (X : CosimplicialObject B) (P : B) (u : P ⟶ X.obj ⦋0⦌),
        u ≫ X.map (SimplexCategory.δ 0) = u ≫ X.map (SimplexCategory.δ 1) →
        (u ≫ p.inv.app X) ≫ (T.obj X).d 0 1 = 0 := by
  intro T
  have h : embeddingUpNat.f 0 = (0 : ℤ) := rfl
  obtain ⟨p,hp⟩ := norm_zero (J := J) (R := R)
  let q : T ⋙ eval B (.up ℤ) 0 ≅ (N) ⋙ eval B (.up ℕ) 0 :=
    NatIso.ofComponents (fun A ↦ ((N).obj A).extendXIso _ h) (by
      intro X Y f
      change (extendMap ((N).map f) _).f 0 ≫ _ = _
      rw [extendMap_f _ _ h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl)
  refine ⟨q ≪≫ p, fun X P u hu ↦ ?_⟩
  let K := (N).obj X
  change (u ≫ p.inv.app X ≫ (K.extendXIso embeddingUpNat h).inv) ≫
    (K.extend embeddingUpNat).d 0 1 = 0
  rw [extend_d_eq K embeddingUpNat h (show embeddingUpNat.f 1 = (1 : ℤ) from rfl),
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (p.inv.app _),
    ← Category.assoc, ← Category.assoc, hp X P u hu, zero_comp]

variable {A : Type*} [Category* A]

/-- Augment a tower of normalized complexes by a compatible family of
maps to its vertices. Each pair of cofaces must agree on these maps. -/
theorem augment_normalized_tower (F : A ⥤ ℕᵒᵖ ⥤ CosimplicialObject B) (P : A ⥤ B)
    (u : ∀ X r, P.obj X ⟶ ((F.obj X).obj r).obj ⦋0⦌)
    (hn : ∀ {X Y} (f : X ⟶ Y) r,
      P.map f ≫ u Y r = u X r ≫ ((F.map f).app r).app ⦋0⦌)
    (ht : ∀ X {r s} (g : r ⟶ s),
      u X r ≫ ((F.obj X).map g).app ⦋0⦌ = u X s)
    (hc : ∀ X r, u X r ≫ ((F.obj X).obj r).map (SimplexCategory.δ 0) =
      u X r ≫ ((F.obj X).obj r).map (SimplexCategory.δ 1)) :
    let T := (N) ⋙ embeddingUpNat.extendFunctor B
    let K := F ⋙ (Functor.whiskeringRight _ _ _).obj T
    ∃ (p : T ⋙ eval B (.up ℤ) 0 ≅ (evaluation SimplexCategory B).obj ⦋0⦌)
      (ε : P ⋙ single B (.up ℤ) 0 ⟶ K ⋙ lim), ∀ X r,
        (ε.app X ≫ limit.π (K.obj X) r).f 0 =
          (singleObjXSelf (.up ℤ) 0 (P.obj X)).hom ≫ u X r ≫ p.inv.app ((F.obj X).obj r) := by
  intro T K
  obtain ⟨p,hp⟩ := augment_degree (J := J) (R := R)
  let b (X : A) (r : ℕᵒᵖ) :
      (single B (.up ℤ) 0).obj (P.obj X) ⟶ (K.obj X).obj r :=
    mkHomFromSingle (u X r ≫ p.inv.app ((F.obj X).obj r)) (by
      intro k hk
      have h : k = 1 := by change (0 : ℤ) + 1 = k at hk; omega
      subst k
      exact hp _ _ _ (hc X r))
  have hb (X r) : (b X r).f 0 =
      (singleObjXSelf (.up ℤ) 0 (P.obj X)).hom ≫ u X r ≫ p.inv.app ((F.obj X).obj r) :=
    mkHomFromSingle_f _ _
  have h (X : A) {r s} (g : r ⟶ s) : b X r ≫ (K.obj X).map g = b X s := by
    apply from_single_hom_ext
    rw [comp_f, hb, hb, Category.assoc, Category.assoc]
    erw [← p.inv.naturality ((F.obj X).map g), ← Category.assoc (u X r), ht]
    exact (Category.id_comp _).symm
  let a (X) := limit.lift (K.obj X)
    (Cone.mk _ (NatTrans.mk (b X) (fun r s g ↦ (Category.id_comp _).trans (h X g).symm)))
  have ha (X r) : a X ≫ limit.π (K.obj X) r = b X r := limit.lift_π _ _
  refine ⟨p, ⟨a, ?_⟩, fun X r ↦ (congrArg (fun f ↦ f.f 0) (ha X r)).trans (hb X r)⟩
  intro X Y f
  apply limit.hom_ext
  intro r
  change ((_ : _ ⟶ _) ≫ a Y) ≫ _ = (a X ≫ lim.map (K.map f)) ≫ _
  rw [Category.assoc, ha, Category.assoc, limit.map_π, ← Category.assoc, ha]
  apply from_single_hom_ext
  change ((single B (.up ℤ) 0).map (P.map f) ≫ b Y r).f 0 = _
  rw [comp_f, comp_f, hb, hb, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [← p.inv.naturality ((F.map f).app r), ← Category.assoc (u X r), ← hn, Category.assoc]
  exact Category.id_comp _

end Augmentation
end Masullo.ADIII

namespace Masullo.ADIII

open CategoryTheory Limits HomologicalComplex

variable {R : Type 1} [CommRing R]
local notation "B" => (ModuleCat R : Type 2)

private theorem zero_criterion {S T : ShortComplex B} (φ : S ⟶ T)
    (hf : S.f = 0) (hg : S.g = 0) (ht : T.f = 0)
    (h : ∀ y : T.X₂, T.g y = 0 → ∃! x, φ.τ₂ x = y) :
    ShortComplex.QuasiIso φ := by
  rw [ShortComplex.quasiIso_iff_isIso_liftCycles φ hf hg ht]
  let w : φ.τ₂ ≫ T.g = 0 := by rw [φ.comm₂₃, hg, zero_comp]
  let a := T.liftCycles φ.τ₂ w
  have ha (x) : T.iCycles (a x) = φ.τ₂ x := ConcreteCategory.congr_hom (T.liftCycles_i φ.τ₂ w) x
  change IsIso a
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y he
    have hx : T.g (φ.τ₂ y) = 0 := ConcreteCategory.congr_hom w y
    exact (h _ hx).unique ((ha x).symm.trans ((congrArg T.iCycles he).trans (ha y))) rfl
  · intro y
    have hy : T.g (T.iCycles y) = 0 := ConcreteCategory.congr_hom T.iCycles_g y
    obtain ⟨x,hx,_⟩ := h _ hy
    exact ⟨x, (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance ((ha x).trans hx)⟩

/-- Detection for a complex of modules augmented in degree zero. -/
theorem quasiIso_of_augmented_exact {K L : CochainComplex B ℤ} (f : K ⟶ L)
    (hK : ∀ i, i ≠ 0 → IsZero (K.X i)) (hL : ∀ i, i < 0 → IsZero (L.X i))
    (h0 : ∀ y : L.X 0, L.d 0 1 y = 0 → ∃! x, f.f 0 x = y)
    (hp : ∀ n : ℕ, ∀ y : L.X (n+1), L.d (n+1) (n+2) y = 0 → ∃ x, L.d n (n+1) x = y) :
    QuasiIso f := by
  constructor
  intro i
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · rw [quasiIsoAt_iff_exactAt _ _
      (ShortComplex.exact_of_isZero_X₂ _ (hK _ hi.ne))]
    exact ShortComplex.exact_of_isZero_X₂ _ (hL _ hi)
  · rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
    exact zero_criterion _ ((hK (-1) (by decide)).eq_of_src _ _)
      ((hK 1 (by decide)).eq_of_tgt _ _) ((hL (-1) (by decide)).eq_of_src _ _) h0
  · rw [quasiIsoAt_iff_exactAt _ _ (ShortComplex.exact_of_isZero_X₂ _ (hK _ hi.ne'))]
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨(i-1).toNat, by omega⟩
    rw [exactAt_iff' L (n : ℤ) (n+1) (n+2) (by simp) (by simp; omega)]
    exact (ShortComplex.moduleCat_exact_iff _).mpr (hp n)

end Masullo.ADIII

namespace Masullo.ADIII

/-! Compatible families in the columns of an augmented tower. -/

open CategoryTheory Limits Opposite HomologicalComplex

variable {R : Type 1} [CommRing R] {B : Type*} [Category* B] [Abelian B]
    [HasLimitsOfShape ℕᵒᵖ B]
    (T : ℕᵒᵖ ⥤ CochainComplex B ℤ) (E : B ⥤ ModuleCat.{1} R)
    [E.PreservesZeroMorphisms] [PreservesLimitsOfShape ℕᵒᵖ E]

/-- Exactness of the augmented system on compatible families of sections.
This test involves only sections at the individual levels. -/
@[expose] def CompatibleSectionsExact (P : B) (a : ∀ r, P ⟶ (T.obj r).X 0) : Prop :=
  (∀ x : ∀ r, E.obj ((T.obj r).X 0),
    (∀ {r s} (g : r ⟶ s), E.map ((T.map g).f 0) (x r) = x s) →
    (∀ r, E.map ((T.obj r).d 0 1) (x r) = 0) →
    ∃! y, ∀ r, E.map (a r) y = x r) ∧
  ∀ (n : ℕ) (x : ∀ r, E.obj ((T.obj r).X (n+1))),
    (∀ {r s} (g : r ⟶ s), E.map ((T.map g).f (n+1)) (x r) = x s) →
    (∀ r, E.map ((T.obj r).d (n+1) (n+2)) (x r) = 0) →
    ∃ y : ∀ r, E.obj ((T.obj r).X n),
      (∀ {r s} (g : r ⟶ s), E.map ((T.map g).f n) (y r) = y s) ∧
      ∀ r, E.map ((T.obj r).d n (n+1)) (y r) = x r

private theorem families (i : ℤ) (y : ∀ r, E.obj ((T.obj r).X i))
    (h : ∀ {r s} (g : r ⟶ s), E.map ((T.map g).f i) (y r) = y s) :
    ∃! x : E.obj ((limit T).X i), ∀ r, E.map ((limit.π T r).f i) x = y r := by
  let G := eval B (.up ℤ) i ⋙ E ⋙ forget _
  let L := isLimitOfPreserves G (limit.isLimit T)
  exact (Types.isLimit_iff _).mp ⟨L⟩ y (fun g ↦ h g)

private theorem compatible (i : ℤ) (x : E.obj ((limit T).X i)) {r s} (g : r ⟶ s) :
    E.map ((T.map g).f i) (E.map ((limit.π T r).f i) x) = E.map ((limit.π T s).f i) x := by
  rw [← ModuleCat.comp_apply, ← E.map_comp, ← comp_f, limit.w]

private theorem section_ext (i : ℤ) (x y : E.obj ((limit T).X i))
    (h : ∀ r, E.map ((limit.π T r).f i) x = E.map ((limit.π T r).f i) y) : x = y :=
  (families T E i _ (compatible T E i y)).unique h (fun _ ↦ rfl)

private theorem closed (i j : ℤ) (x : E.obj ((limit T).X i))
    (h : E.map ((limit T).d i j) x = 0) (r) :
    E.map ((T.obj r).d i j) (E.map ((limit.π T r).f i) x) = 0 := by
  rw [← ModuleCat.comp_apply, ← E.map_comp, (limit.π T r).comm, E.map_comp,
    ModuleCat.comp_apply, h, map_zero]

/-- An augmentation of an ordinary tower limit is a quasi-isomorphism
on sections if the compatible families satisfy the two exactness tests. -/
theorem quasiIso_of_compatible_sections {P : B} (a : ∀ r, P ⟶ (T.obj r).X 0)
    (f : (single B (.up ℤ) 0).obj P ⟶ limit T)
    (hf : ∀ r, (f ≫ limit.π T r).f 0 = (singleObjXSelf (.up ℤ) 0 P).hom ≫ a r)
    (hL : ∀ i, i < 0 → IsZero ((limit T).X i)) (h : CompatibleSectionsExact T E P a) :
    QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map f) := by
  refine quasiIso_of_augmented_exact _
    (fun i hi ↦ E.map_isZero (isZero_single_obj_X (.up ℤ) 0 P i hi))
    (fun i hi ↦ E.map_isZero (hL i hi)) ?_ ?_
  · intro x hx
    let e := E.mapIso (singleObjXSelf (.up ℤ) 0 P)
    have he (r) (z) : E.map ((limit.π T r).f 0) (E.map (f.f 0) z) = E.map (a r) (e.hom z) := by
      rw [← ModuleCat.comp_apply, ← E.map_comp, ← comp_f, hf, E.map_comp]
      rfl
    obtain ⟨y,hy,hu⟩ := h.1 _ (compatible T E 0 x) (closed T E 0 1 x hx)
    refine ⟨e.inv y, section_ext T E 0 _ x ?_, ?_⟩
    · intro r
      exact (he r _).trans ((congrArg (E.map (a r)) (ConcreteCategory.congr_hom e.inv_hom_id y)).trans (hy r))
    · intro z hz
      have hzy : e.hom z = y := hu _ (fun r ↦ (he r z).symm.trans
        (congrArg (E.map ((limit.π T r).f 0)) hz))
      rw [← hzy, ← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply]
  · intro n x hx
    obtain ⟨y,hy,hdy⟩ := h.2 n _ (compatible T E _ x) (closed T E _ _ x hx)
    obtain ⟨z,hz,_⟩ := families T E _ y hy
    refine ⟨z, section_ext T E _ _ x ?_⟩
    intro r
    change E.map ((limit.π T r).f _) (E.map ((limit T).d _ _) z) = _
    rw [← ModuleCat.comp_apply, ← E.map_comp, ← (limit.π T r).comm, E.map_comp,
      ModuleCat.comp_apply, hz, hdy]

end Masullo.ADIII
