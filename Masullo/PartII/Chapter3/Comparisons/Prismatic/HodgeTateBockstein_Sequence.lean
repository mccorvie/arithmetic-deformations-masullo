module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Connecting maps of derived functors from resolutions

Complete, Theorem II.3.8.3.1, pp. 209–210. A `DerivedSequence` consists of three functors on a
derived category which are computed by the terms of a short exact sequence of complexes on a class
of regular complexes, and such that every complex has a regular resolution. The connecting maps of
the short exact sequences then define one natural transformation `conn` on the derived category. It
does not depend on the resolutions, and `conn_app` computes it on every complex whose sequence is
exact. The three terms form a distinguished triangle, functorially.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits Pretriangulated

section Models

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {E : Type*} [Category* E]

/-- Every complex admits a quasi-isomorphism from a complex in the given class. -/
@[expose] def HasModels (Reg : CochainComplex A ℤ → Prop) : Prop :=
  ∀ K : CochainComplex A ℤ, ∃ (W : CochainComplex A ℤ) (s : W ⟶ K), QuasiIso s ∧ Reg W

variable {Reg : CochainComplex A ℤ → Prop}

/-- A map in the derived category is a fraction with source in the class. -/
theorem models_roof (h : HasModels Reg) {K L : CochainComplex A ℤ}
    (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ (W : CochainComplex A ℤ) (s : W ⟶ K) (g : W ⟶ L), Reg W ∧ QuasiIso s ∧
      DerivedCategory.Q.map s ≫ f = DerivedCategory.Q.map g := by
  obtain ⟨W, s, hs, g, rfl⟩ := DerivedCategory.right_fac f
  have hq : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hs
  obtain ⟨W', t, ht, hW⟩ := h W
  refine ⟨W', t ≫ s, t ≫ g, hW, inferInstance, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]

/-- Every object of the derived category is represented by a complex in the class. -/
theorem models_exists (h : HasModels Reg) (K : DerivedCategory A) :
    ∃ W : CochainComplex A ℤ, Reg W ∧ Nonempty (DerivedCategory.Q.obj W ≅ K) := by
  obtain ⟨W, s, hs, hW⟩ := h (DerivedCategory.Q.objPreimage K)
  exact ⟨W, hW, ⟨asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso K⟩⟩

/-- Two transformations on the derived category agree if they agree on the class. -/
theorem models_ext (h : HasModels Reg) {F G : DerivedCategory A ⥤ E} {α β : F ⟶ G}
    (hαβ : ∀ W, Reg W → α.app (DerivedCategory.Q.obj W) = β.app (DerivedCategory.Q.obj W)) :
    α = β := by
  ext K
  obtain ⟨W, hW, ⟨e⟩⟩ := models_exists h K
  rw [← cancel_epi (F.map e.hom), α.naturality, β.naturality, hαβ W hW]

private theorem models_square (h : HasModels Reg) {F G : DerivedCategory A ⥤ E}
    (φ : ∀ W, Reg W → (F.obj (DerivedCategory.Q.obj W) ⟶ G.obj (DerivedCategory.Q.obj W)))
    (hφ : ∀ (W W' : CochainComplex A ℤ) (hW : Reg W) (hW' : Reg W') (f : W ⟶ W'),
      F.map (DerivedCategory.Q.map f) ≫ φ W' hW' = φ W hW ≫ G.map (DerivedCategory.Q.map f))
    {W W' : CochainComplex A ℤ} (hW : Reg W) (hW' : Reg W')
    (f : DerivedCategory.Q.obj W ⟶ DerivedCategory.Q.obj W') :
    F.map f ≫ φ W' hW' = φ W hW ≫ G.map f := by
  obtain ⟨V, s, g, hV, hs, e⟩ := models_roof h f
  rw [← cancel_epi (F.map (DerivedCategory.Q.map s)), ← Category.assoc, ← F.map_comp, e,
    hφ _ _ hV hW' g, ← Category.assoc, hφ _ _ hV hW s, Category.assoc, ← G.map_comp, e]

/-- A transformation defined on the complexes of the class, natural for maps of complexes, extends
to the derived category. -/
def extendModels (h : HasModels Reg) {F G : DerivedCategory A ⥤ E}
    (φ : ∀ W, Reg W → (F.obj (DerivedCategory.Q.obj W) ⟶ G.obj (DerivedCategory.Q.obj W)))
    (hφ : ∀ (W W' : CochainComplex A ℤ) (hW : Reg W) (hW' : Reg W') (f : W ⟶ W'),
      F.map (DerivedCategory.Q.map f) ≫ φ W' hW' = φ W hW ≫ G.map (DerivedCategory.Q.map f)) :
    F ⟶ G where
  app K := F.map (models_exists h K).choose_spec.2.some.inv ≫
    φ _ (models_exists h K).choose_spec.1 ≫ G.map (models_exists h K).choose_spec.2.some.hom
  naturality K K' f := by
    let e := (models_exists h K).choose_spec.2.some
    let e' := (models_exists h K').choose_spec.2.some
    have := models_square h φ hφ (models_exists h K).choose_spec.1
      (models_exists h K').choose_spec.1 (e.hom ≫ f ≫ e'.inv)
    rw [← cancel_epi (F.map e.hom), ← cancel_mono (G.map e'.inv)]
    simp only [Functor.map_comp, Category.assoc] at this
    simp only [Category.assoc]
    rw [← F.map_comp_assoc e.hom e.inv, e.hom_inv_id, F.map_id, Category.id_comp,
      ← G.map_comp e'.hom e'.inv, e'.hom_inv_id, G.map_id, Category.comp_id]
    exact this

theorem extendModels_app (h : HasModels Reg) {F G : DerivedCategory A ⥤ E}
    (φ : ∀ W, Reg W → (F.obj (DerivedCategory.Q.obj W) ⟶ G.obj (DerivedCategory.Q.obj W)))
    (hφ : ∀ (W W' : CochainComplex A ℤ) (hW : Reg W) (hW' : Reg W') (f : W ⟶ W'),
      F.map (DerivedCategory.Q.map f) ≫ φ W' hW' = φ W hW ≫ G.map (DerivedCategory.Q.map f))
    (W : CochainComplex A ℤ) (hW : Reg W) :
    (extendModels h φ hφ).app (DerivedCategory.Q.obj W) = φ W hW := by
  let e := (models_exists h (DerivedCategory.Q.obj W)).choose_spec.2.some
  have := models_square h φ hφ (models_exists h (DerivedCategory.Q.obj W)).choose_spec.1 hW e.hom
  change F.map e.inv ≫ φ _ _ ≫ G.map e.hom = _
  rw [← this, ← F.map_comp_assoc, e.inv_hom_id, F.map_id, Category.id_comp]

end Models

section Sequence

variable (A B : Type*) [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- Three functors on a derived category, computed on a class of regular complexes by the terms of
functorial short exact sequences of complexes. -/
structure DerivedSequence where
  /-- The functorial sequence of complexes. -/
  seq : CochainComplex A ℤ ⥤ ShortComplex (CochainComplex B ℤ)
  /-- The regular complexes. -/
  Reg : CochainComplex A ℤ → Prop
  models : HasModels Reg
  exact : ∀ K, Reg K → (seq.obj K).ShortExact
  /-- The derived first term. -/
  fst : DerivedCategory A ⥤ DerivedCategory B
  /-- The derived middle term. -/
  mid : DerivedCategory A ⥤ DerivedCategory B
  /-- The derived third term. -/
  thd : DerivedCategory A ⥤ DerivedCategory B
  /-- The comparison of the first term. -/
  c₁ : DerivedCategory.Q ⋙ fst ⟶ (seq ⋙ ShortComplex.π₁) ⋙ DerivedCategory.Q
  /-- The comparison of the middle term. -/
  c₂ : DerivedCategory.Q ⋙ mid ⟶ (seq ⋙ ShortComplex.π₂) ⋙ DerivedCategory.Q
  /-- The comparison of the third term. -/
  c₃ : DerivedCategory.Q ⋙ thd ⟶ (seq ⋙ ShortComplex.π₃) ⋙ DerivedCategory.Q
  iso₁ : ∀ K, Reg K → IsIso (c₁.app K)
  iso₂ : ∀ K, Reg K → IsIso (c₂.app K)
  iso₃ : ∀ K, Reg K → IsIso (c₃.app K)

end Sequence

namespace DerivedSequence

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] (𝒟 : DerivedSequence A B)

section Squares

variable {C : Type*} [Category* C]

private theorem square_of_isos {a a' b b' x x' y y' : C} {f : a ⟶ a'} {g : b ⟶ b'} {u : a ⟶ x}
    {u' : a' ⟶ x'} {v : b ⟶ y} {v' : b' ⟶ y'} {m : x ⟶ x'} {n : y ⟶ y'} {k : x ⟶ y} {k' : x' ⟶ y'}
    (hv : IsIso v) (hv' : IsIso v') (hu : f ≫ u' = u ≫ m) (hw : g ≫ v' = v ≫ n)
    (h : m ≫ k' = k ≫ n) : f ≫ u' ≫ k' ≫ inv v' = (u ≫ k ≫ inv v) ≫ g := by
  rw [← cancel_mono v']
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, hw, IsIso.inv_hom_id_assoc]
  rw [reassoc_of% hu, h]

private theorem descend {a a' b b' x x' y y' : C} {f : a ⟶ a'} {g : b ⟶ b'} {u : a ⟶ x}
    {u' : a' ⟶ x'} {v : b ⟶ y} {v' : b' ⟶ y'} {m : x ⟶ x'} {n : y ⟶ y'} {k : x ⟶ y} {k' : x' ⟶ y'}
    {t : a ⟶ b} {t' : a' ⟶ b'} (hf : IsIso f) (hu : f ≫ u' = u ≫ m) (hw : g ≫ v' = v ≫ n)
    (h : m ≫ k' = k ≫ n) (ht : t ≫ v = u ≫ k) (hn : f ≫ t' = t ≫ g) : t' ≫ v' = u' ≫ k' := by
  rw [← cancel_epi f, reassoc_of% hn, hw, reassoc_of% ht, reassoc_of% hu, h]

end Squares

/-- The derived inclusion of the first term. -/
def incl : 𝒟.fst ⟶ 𝒟.mid :=
  extendModels 𝒟.models (fun W hW => 𝒟.c₁.app W ≫ DerivedCategory.Q.map (𝒟.seq.obj W).f ≫
      @inv _ _ _ _ (𝒟.c₂.app W) (𝒟.iso₂ W hW))
    (fun W W' hW hW' f => square_of_isos (𝒟.iso₂ W hW) (𝒟.iso₂ W' hW') (𝒟.c₁.naturality f)
      (𝒟.c₂.naturality f) (((DerivedCategory.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Q.map (𝒟.seq.map f).comm₁₂)).trans
          (DerivedCategory.Q.map_comp _ _)))

/-- The derived projection to the third term. -/
def proj : 𝒟.mid ⟶ 𝒟.thd :=
  extendModels 𝒟.models (fun W hW => 𝒟.c₂.app W ≫ DerivedCategory.Q.map (𝒟.seq.obj W).g ≫
      @inv _ _ _ _ (𝒟.c₃.app W) (𝒟.iso₃ W hW))
    (fun W W' hW hW' f => square_of_isos (𝒟.iso₃ W hW) (𝒟.iso₃ W' hW') (𝒟.c₂.naturality f)
      (𝒟.c₃.naturality f) (((DerivedCategory.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Q.map (𝒟.seq.map f).comm₂₃)).trans
          (DerivedCategory.Q.map_comp _ _)))

/-- The derived connecting map. -/
def conn : 𝒟.thd ⟶ 𝒟.fst ⋙ shiftFunctor (DerivedCategory B) (1 : ℤ) :=
  extendModels 𝒟.models (fun W hW => 𝒟.c₃.app W ≫
      DerivedCategory.triangleOfSESδ (𝒟.exact W hW) ≫
      @inv _ _ _ _ ((shiftFunctor (DerivedCategory B) (1 : ℤ)).map (𝒟.c₁.app W))
        (@Functor.map_isIso _ _ _ _ _ _ _ _ (𝒟.iso₁ W hW)))
    (fun W W' hW hW' f => square_of_isos (@Functor.map_isIso _ _ _ _ _ _ _ _ (𝒟.iso₁ W hW))
      (@Functor.map_isIso _ _ _ _ _ _ _ _ (𝒟.iso₁ W' hW')) (𝒟.c₃.naturality f)
      ((Functor.map_comp _ _ _).symm.trans ((congrArg (shiftFunctor (DerivedCategory B) (1 : ℤ)).map
        (𝒟.c₁.naturality f)).trans (Functor.map_comp _ _ _)))
      (DerivedCategory.triangleOfSESδ_naturality (𝒟.exact W hW) (𝒟.exact W' hW')
        (𝒟.seq.map f)).symm)

private theorem resolve (K : CochainComplex A ℤ) : ∃ (W : CochainComplex A ℤ) (s : W ⟶ K),
    𝒟.Reg W ∧ IsIso (DerivedCategory.Q.map s) := by
  obtain ⟨W, s, hs, hW⟩ := 𝒟.models K
  exact ⟨W, s, hW, inferInstance⟩

/-- On every complex the derived inclusion is induced by the first map of the sequence. -/
theorem incl_app (K : CochainComplex A ℤ) :
    𝒟.incl.app (DerivedCategory.Q.obj K) ≫ 𝒟.c₂.app K =
      𝒟.c₁.app K ≫ DerivedCategory.Q.map (𝒟.seq.obj K).f := by
  obtain ⟨W, s, hW, hs⟩ := 𝒟.resolve K
  have := 𝒟.iso₂ W hW
  refine descend (𝒟.fst.map_isIso (DerivedCategory.Q.map s)) (𝒟.c₁.naturality s)
    (𝒟.c₂.naturality s) (((DerivedCategory.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Q.map (𝒟.seq.map s).comm₁₂)).trans
          (DerivedCategory.Q.map_comp _ _))
    ?_ (𝒟.incl.naturality (DerivedCategory.Q.map s))
  rw [incl, extendModels_app _ _ _ W hW, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))

/-- On every complex the derived projection is induced by the second map of the sequence. -/
theorem proj_app (K : CochainComplex A ℤ) :
    𝒟.proj.app (DerivedCategory.Q.obj K) ≫ 𝒟.c₃.app K =
      𝒟.c₂.app K ≫ DerivedCategory.Q.map (𝒟.seq.obj K).g := by
  obtain ⟨W, s, hW, hs⟩ := 𝒟.resolve K
  have := 𝒟.iso₃ W hW
  refine descend (𝒟.mid.map_isIso (DerivedCategory.Q.map s)) (𝒟.c₂.naturality s)
    (𝒟.c₃.naturality s) (((DerivedCategory.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Q.map (𝒟.seq.map s).comm₂₃)).trans
          (DerivedCategory.Q.map_comp _ _))
    ?_ (𝒟.proj.naturality (DerivedCategory.Q.map s))
  rw [proj, extendModels_app _ _ _ W hW, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))

/-- On every complex whose sequence is exact, the derived connecting map is the connecting map of
the short exact sequence. The complex need not be regular. -/
theorem conn_app (K : CochainComplex A ℤ) (h : (𝒟.seq.obj K).ShortExact) :
    𝒟.conn.app (DerivedCategory.Q.obj K) ≫
        (shiftFunctor (DerivedCategory B) (1 : ℤ)).map (𝒟.c₁.app K) =
      𝒟.c₃.app K ≫ DerivedCategory.triangleOfSESδ h := by
  obtain ⟨W, s, hW, hs⟩ := 𝒟.resolve K
  have := 𝒟.iso₁ W hW
  refine descend (𝒟.thd.map_isIso (DerivedCategory.Q.map s)) (𝒟.c₃.naturality s)
    ((Functor.map_comp _ _ _).symm.trans ((congrArg (shiftFunctor (DerivedCategory B) (1 : ℤ)).map
        (𝒟.c₁.naturality s)).trans (Functor.map_comp _ _ _)))
    (DerivedCategory.triangleOfSESδ_naturality (𝒟.exact W hW) h (𝒟.seq.map s)).symm
    ?_ (𝒟.conn.naturality (DerivedCategory.Q.map s))
  rw [conn, extendModels_app _ _ _ W hW, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))

/-- The triangle of the three derived terms. -/
@[expose] def triangle (K : DerivedCategory A) : Triangle (DerivedCategory B) :=
  Triangle.mk (𝒟.incl.app K) (𝒟.proj.app K) (𝒟.conn.app K)

/-- The derived terms form a distinguished triangle. -/
theorem triangle_distinguished (K : DerivedCategory A) :
    𝒟.triangle K ∈ distTriang (DerivedCategory B) := by
  obtain ⟨W, hW, ⟨e⟩⟩ := models_exists 𝒟.models K
  have h₁ := 𝒟.iso₁ W hW
  have h₂ := 𝒟.iso₂ W hW
  have h₃ := 𝒟.iso₃ W hW
  have hW' : 𝒟.triangle (DerivedCategory.Q.obj W) ∈ distTriang (DerivedCategory B) :=
    isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished (𝒟.exact W hW)) _
      (Triangle.isoMk _ _ (@asIso _ _ _ _ _ h₁) (@asIso _ _ _ _ _ h₂) (@asIso _ _ _ _ _ h₃)
        (𝒟.incl_app W) (𝒟.proj_app W) (𝒟.conn_app W (𝒟.exact W hW)))
  exact isomorphic_distinguished _ hW' _ (Triangle.isoMk _ _ (𝒟.fst.mapIso e.symm)
    (𝒟.mid.mapIso e.symm) (𝒟.thd.mapIso e.symm) (𝒟.incl.naturality e.inv).symm
    (𝒟.proj.naturality e.inv).symm (𝒟.conn.naturality e.inv).symm)

section Change

variable {A' B' : Type*} [Category* A'] [Category* B'] [Abelian A'] [Abelian B']
  [HasDerivedCategory A'] [HasDerivedCategory B'] (𝒟' : DerivedSequence A' B')
  (P : A ⥤ A') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (R : B ⥤ B') [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- A comparison of two derived sequences along exact functors `P` and `R`. The data are maps of the
sequences of complexes and maps of the derived terms, which agree on every complex. -/
structure Change where
  /-- The comparison on complexes. -/
  σ : ∀ K : CochainComplex A ℤ,
    (𝒟.seq.obj K).map (R.mapHomologicalComplex (.up ℤ)) ⟶
      𝒟'.seq.obj ((P.mapHomologicalComplex (.up ℤ)).obj K)
  /-- The comparison of the first derived terms. -/
  e₁ : 𝒟.fst ⋙ R.mapDerivedCategory ⟶ P.mapDerivedCategory ⋙ 𝒟'.fst
  /-- The comparison of the middle derived terms. -/
  e₂ : 𝒟.mid ⋙ R.mapDerivedCategory ⟶ P.mapDerivedCategory ⋙ 𝒟'.mid
  /-- The comparison of the third derived terms. -/
  e₃ : 𝒟.thd ⋙ R.mapDerivedCategory ⟶ P.mapDerivedCategory ⋙ 𝒟'.thd
  reg : ∀ K, 𝒟.Reg K → 𝒟'.Reg ((P.mapHomologicalComplex (.up ℤ)).obj K)
  h₁ : ∀ K, 𝒟.Reg K → e₁.app (DerivedCategory.Q.obj K) ≫
      𝒟'.fst.map (P.mapDerivedCategoryFactors.hom.app K) ≫ 𝒟'.c₁.app _ =
    R.mapDerivedCategory.map (𝒟.c₁.app K) ≫ R.mapDerivedCategoryFactors.hom.app _ ≫
      DerivedCategory.Q.map (σ K).τ₁
  h₂ : ∀ K, 𝒟.Reg K → e₂.app (DerivedCategory.Q.obj K) ≫
      𝒟'.mid.map (P.mapDerivedCategoryFactors.hom.app K) ≫ 𝒟'.c₂.app _ =
    R.mapDerivedCategory.map (𝒟.c₂.app K) ≫ R.mapDerivedCategoryFactors.hom.app _ ≫
      DerivedCategory.Q.map (σ K).τ₂
  h₃ : ∀ K, 𝒟.Reg K → e₃.app (DerivedCategory.Q.obj K) ≫
      𝒟'.thd.map (P.mapDerivedCategoryFactors.hom.app K) ≫ 𝒟'.c₃.app _ =
    R.mapDerivedCategory.map (𝒟.c₃.app K) ≫ R.mapDerivedCategoryFactors.hom.app _ ≫
      DerivedCategory.Q.map (σ K).τ₃

variable {𝒟 𝒟' P R} (χ : Change 𝒟 𝒟' P R)

private theorem hexagon {C : Type*} [Category* C] {a b c d a' b' c' d' x y : C}
    {t : a ⟶ a'} {t' : x ⟶ y} {e : a ⟶ x} {e' : a' ⟶ y} {p : x ⟶ b} {p' : y ⟶ b'}
    {q : b ⟶ c} {q' : b' ⟶ c'} {s : b ⟶ b'} {r : a ⟶ d} {r' : a' ⟶ d'} {m : d ⟶ d'}
    {z : d ⟶ c} {z' : d' ⟶ c'} {k : c ⟶ c'} (hp' : IsIso p') (hq' : IsIso q')
    (h : e ≫ p ≫ q = r ≫ z) (h' : e' ≫ p' ≫ q' = r' ≫ z') (ht : t' ≫ p' = p ≫ s)
    (hs : s ≫ q' = q ≫ k) (hr : t ≫ r' = r ≫ m) (hm : m ≫ z' = z ≫ k) :
    t ≫ e' = e ≫ t' := by
  rw [← cancel_mono p', ← cancel_mono q']
  simp only [Category.assoc]
  rw [h', reassoc_of% hr, hm, reassoc_of% ht, hs, reassoc_of% h]

include χ in
/-- A change of sequences respects the derived inclusions. -/
theorem Change.incl (K : DerivedCategory A) :
    R.mapDerivedCategory.map (𝒟.incl.app K) ≫ χ.e₂.app K =
      χ.e₁.app K ≫ 𝒟'.incl.app (P.mapDerivedCategory.obj K) := by
  have key : Functor.whiskerRight 𝒟.incl R.mapDerivedCategory ≫ χ.e₂ =
      χ.e₁ ≫ Functor.whiskerLeft P.mapDerivedCategory 𝒟'.incl := by
    refine models_ext 𝒟.models fun W hW => ?_
    refine hexagon (𝒟'.mid.map_isIso (P.mapDerivedCategoryFactors.hom.app W))
      (𝒟'.iso₂ _ (χ.reg W hW)) (χ.h₁ W hW) (χ.h₂ W hW) (𝒟'.incl.naturality _).symm
      (𝒟'.incl_app _) ((R.mapDerivedCategory.map_comp _ _).symm.trans
        ((congrArg R.mapDerivedCategory.map (𝒟.incl_app W)).trans
          (R.mapDerivedCategory.map_comp _ _))) ?_
    have n := R.mapDerivedCategoryFactors.hom.naturality (𝒟.seq.obj W).f
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) ((DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map (χ.σ W).comm₁₂.symm).trans (DerivedCategory.Q.map_comp _ _)))
  exact NatTrans.congr_app key K

include χ in
/-- A change of sequences respects the derived projections. -/
theorem Change.proj (K : DerivedCategory A) :
    R.mapDerivedCategory.map (𝒟.proj.app K) ≫ χ.e₃.app K =
      χ.e₂.app K ≫ 𝒟'.proj.app (P.mapDerivedCategory.obj K) := by
  have key : Functor.whiskerRight 𝒟.proj R.mapDerivedCategory ≫ χ.e₃ =
      χ.e₂ ≫ Functor.whiskerLeft P.mapDerivedCategory 𝒟'.proj := by
    refine models_ext 𝒟.models fun W hW => ?_
    refine hexagon (𝒟'.thd.map_isIso (P.mapDerivedCategoryFactors.hom.app W))
      (𝒟'.iso₃ _ (χ.reg W hW)) (χ.h₂ W hW) (χ.h₃ W hW) (𝒟'.proj.naturality _).symm
      (𝒟'.proj_app _) ((R.mapDerivedCategory.map_comp _ _).symm.trans
        ((congrArg R.mapDerivedCategory.map (𝒟.proj_app W)).trans
          (R.mapDerivedCategory.map_comp _ _))) ?_
    have n := R.mapDerivedCategoryFactors.hom.naturality (𝒟.seq.obj W).g
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) ((DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map (χ.σ W).comm₂₃.symm).trans (DerivedCategory.Q.map_comp _ _)))
  exact NatTrans.congr_app key K

private theorem map_paste {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b c d e f : C} {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d} {x' : a ⟶ e} {y' : e ⟶ f} {z' : f ⟶ d}
    (h : x ≫ y ≫ z = x' ≫ y' ≫ z') :
    F.map x ≫ F.map y ≫ F.map z = F.map x' ≫ F.map (y' ≫ z') := by
  rw [← F.map_comp, ← F.map_comp, h, F.map_comp]

private theorem shift_cancel {C : Type*} [Category* C] {a b c d e f g : C} {x : a ⟶ b} {y : b ⟶ c}
    {i : c ⟶ d} {j : d ⟶ e} {k : e ⟶ d} {l : d ⟶ c} {m : c ⟶ f} {n : b ⟶ g} {o : g ⟶ f} {w : a ⟶ e}
    (hw : w = x ≫ y ≫ i ≫ j) (hj : j ≫ k = 𝟙 d) (hi : i ≫ l = 𝟙 c) (h : y ≫ m = n ≫ o) :
    (w ≫ k) ≫ l ≫ m = (x ≫ n) ≫ o := by
  subst hw
  simp only [Category.assoc, reassoc_of% hj, reassoc_of% hi, h]

private theorem conn_model (F : B ⥤ B') [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {S : ShortComplex (CochainComplex B ℤ)} (hS : S.ShortExact)
    {S' : ShortComplex (CochainComplex B' ℤ)} (hS' : S'.ShortExact)
    (σ : S.map (F.mapHomologicalComplex (.up ℤ)) ⟶ S') :
    ShiftedHom.map (DerivedCategory.triangleOfSESδ hS) F.mapDerivedCategory ≫
        (shiftFunctor (DerivedCategory B') (1 : ℤ)).map
          (F.mapDerivedCategoryFactors.hom.app S.X₁ ≫ DerivedCategory.Q.map σ.τ₁) =
      (F.mapDerivedCategoryFactors.hom.app S.X₃ ≫ DerivedCategory.Q.map σ.τ₃) ≫
        DerivedCategory.triangleOfSESδ hS' := by
  refine (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans ?_
  refine shift_cancel (DerivedCategory.map_triangleOfSESδ F hS) (Iso.inv_hom_id_app _ _)
    ((Functor.map_comp _ _ _).symm.trans ((congrArg (shiftFunctor (DerivedCategory B') (1 : ℤ)).map
      (Iso.inv_hom_id_app _ _)).trans (CategoryTheory.Functor.map_id _ _)))
    (DerivedCategory.triangleOfSESδ_naturality _ hS' σ)

private theorem shiftedMap_post {a b c : DerivedCategory B} (F : B ⥤ B') [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {n : ℤ} (f : ShiftedHom a b n)
    (g : b ⟶ c) :
    ShiftedHom.map (show ShiftedHom a c n from f ≫ (shiftFunctor (DerivedCategory B) n).map g)
      F.mapDerivedCategory = ShiftedHom.map f F.mapDerivedCategory ≫
        (shiftFunctor (DerivedCategory B') n).map (F.mapDerivedCategory.map g) := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality]

private theorem shiftedMap_pre {a b c : DerivedCategory B} (F : B ⥤ B') [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {n : ℤ} (g : a ⟶ b)
    (f : ShiftedHom b c n) :
    ShiftedHom.map (show ShiftedHom a c n from g ≫ f) F.mapDerivedCategory =
      F.mapDerivedCategory.map g ≫ ShiftedHom.map f F.mapDerivedCategory := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

include χ in
/-- A change of sequences respects the derived connecting maps, with no sign. -/
theorem Change.conn (K : DerivedCategory A) :
    ShiftedHom.map (𝒟.conn.app K) R.mapDerivedCategory ≫
        (shiftFunctor (DerivedCategory B') (1 : ℤ)).map (χ.e₁.app K) =
      χ.e₃.app K ≫ 𝒟'.conn.app (P.mapDerivedCategory.obj K) := by
  have key : Functor.whiskerRight 𝒟.conn R.mapDerivedCategory ≫
      Functor.whiskerLeft 𝒟.fst (R.mapDerivedCategory.commShiftIso (1 : ℤ)).hom ≫
        Functor.whiskerRight χ.e₁ (shiftFunctor (DerivedCategory B') (1 : ℤ)) =
      χ.e₃ ≫ Functor.whiskerLeft P.mapDerivedCategory 𝒟'.conn := by
    refine models_ext 𝒟.models fun W hW => ?_
    let sh := shiftFunctor (DerivedCategory B') (1 : ℤ)
    refine (Category.assoc _ _ _).symm.trans (hexagon
      (sh.map_isIso (𝒟'.fst.map (P.mapDerivedCategoryFactors.hom.app W)))
      (@Functor.map_isIso _ _ _ _ _ _ sh _ (𝒟'.iso₁ _ (χ.reg W hW))) (χ.h₃ W hW)
      (r' := sh.map (R.mapDerivedCategory.map (𝒟.c₁.app W)))
      (z' := sh.map (R.mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map (χ.σ W).τ₁))
      ?_ (𝒟'.conn.naturality _).symm (𝒟'.conn_app _ (𝒟'.exact _ (χ.reg W hW)))
      (m := ShiftedHom.map (DerivedCategory.triangleOfSESδ (𝒟.exact W hW)) R.mapDerivedCategory)
      ?_ (conn_model R (𝒟.exact W hW) (𝒟'.exact _ (χ.reg W hW)) (χ.σ W)))
    · exact map_paste sh (χ.h₁ W hW)
    · exact (shiftedMap_post R _ _).symm.trans ((congrArg (fun t => ShiftedHom.map
        (show ShiftedHom _ _ (1 : ℤ) from t) R.mapDerivedCategory)
          (𝒟.conn_app W (𝒟.exact W hW))).trans (shiftedMap_pre R _ _))
  exact (Category.assoc _ _ _).trans (NatTrans.congr_app key K)

end Change

end DerivedSequence

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
