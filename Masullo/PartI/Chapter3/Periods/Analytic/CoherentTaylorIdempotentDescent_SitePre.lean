module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_Reindex
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationEval
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_SitePre_Imports

/-!
# Arrow posets, injective-preserving reindexing, and q-site comparison reindexing

Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.

Given any monotone functor `u : J ⥤ I` between posets, we form the comma/arrow poset
`ArrowPoset u := J ⊕ I` with inclusions `ιI : I ↪ ArrowPoset u` (`inr`),
`ιJ : J ↪ ArrowPoset u` (`inl`), projection `projI : ArrowPoset u ⥤ I`, and canonical
arrow `arrowNat : u ⋙ ιI ⟶ ιJ`.

Crucially, both `pre(ιI)` and `pre(ιJ)` have exact left adjoints (`pre(projI)` and extension
by zero `lanJ`), so their whiskerings by `Δ₁` preserve injective objects. This allows
`CoherentLimit.genericCompare_transport` to apply directly to `pre(ιI)` and `pre(ιJ)`, and
then naturality along `arrowNat` on `P.reindex (projI u)` yields reindexing commutation for
arbitrary monotone `u : J ⥤ I`!

-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory HomologicalComplex AlgebraicTopology
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit PointResolution
open Masullo.Foundations.PrismaticSite.CoherentLimit
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

/-! ### Arrow poset `ArrowPoset u := J ⊕ I` and exact left adjoints -/

section ArrowPosetDef

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104.
The comma/arrow poset `J ⊕ I` associated to a monotone functor `u : J ⥤ I` between posets:
`inr i₁ ≤ inr i₂ ↔ i₁ ≤ i₂`, `inl j₁ ≤ inl j₂ ↔ j₁ ≤ j₂`,
`inr i ≤ inl j ↔ i ≤ u.obj j`, and never `inl j ≤ inr i`. -/
@[expose] def ArrowPoset {J I : Type} [PartialOrder J] [PartialOrder I] (_u : J ⥤ I) : Type :=
  J ⊕ I

namespace ArrowPoset

variable {J I : Type} [PartialOrder J] [PartialOrder I] (u : J ⥤ I)

/-- The arrow partial order on `ArrowPoset u = J ⊕ I`. -/
instance instArrowPosetPartialOrder : PartialOrder (ArrowPoset u) where
  le x y :=
    match x, y with
    | Sum.inr i₁, Sum.inr i₂ => i₁ ≤ i₂
    | Sum.inl j₁, Sum.inl j₂ => j₁ ≤ j₂
    | Sum.inr i, Sum.inl j => i ≤ u.obj j
    | Sum.inl _, Sum.inr _ => False
  le_refl x := by
    cases x <;> exact le_refl _
  le_trans x y z h₁ h₂ := by
    cases x <;> cases y <;> cases z
    · exact le_trans h₁ h₂
    · exact False.elim h₂
    · exact False.elim h₁
    · exact False.elim h₁
    · exact le_trans h₁ (leOfHom (u.map (homOfLE h₂)))
    · exact False.elim h₂
    · exact le_trans h₁ h₂
    · exact le_trans h₁ h₂
  le_antisymm x y h₁ h₂ := by
    cases x <;> cases y
    · exact congrArg Sum.inl (le_antisymm h₁ h₂)
    · exact False.elim h₁
    · exact False.elim h₂
    · exact congrArg Sum.inr (le_antisymm h₁ h₂)

/-- Finiteness of `ArrowPoset u` when `J` and `I` are finite. -/
instance instArrowPosetFinite [Finite J] [Finite I] : Finite (ArrowPoset u) :=
  inferInstanceAs (Finite (J ⊕ I))

/-- Inclusion `I ↪ ArrowPoset u` (`inr`, downward-closed sieve). -/
@[expose] def ιI : I ⥤ ArrowPoset u where
  obj := Sum.inr
  map f := homOfLE (leOfHom f)

/-- Inclusion `J ↪ ArrowPoset u` (`inl`, upward-closed cosieve). -/
@[expose] def ιJ : J ⥤ ArrowPoset u where
  obj := Sum.inl
  map f := homOfLE (leOfHom f)

/-- Retraction/projection `ArrowPoset u ⥤ I` sending `inr i ↦ i` and `inl j ↦ u.obj j`. -/
@[expose] def projI : ArrowPoset u ⥤ I where
  obj x :=
    match x with
    | Sum.inr i => i
    | Sum.inl j => u.obj j
  map {x y} f :=
    match x, y, f with
    | Sum.inr _, Sum.inr _, f => homOfLE (leOfHom f)
    | Sum.inl _, Sum.inl _, f => u.map (homOfLE (leOfHom f))
    | Sum.inr _, Sum.inl _, f => homOfLE (leOfHom f)
    | Sum.inl _, Sum.inr _, f => False.elim (leOfHom f)

/-- Canonical natural transformation `u ⋙ ιI u ⟶ ιJ u` given by `inr (u.obj j) ≤ inl j`. -/
@[expose] def arrowNat : u ⋙ ιI u ⟶ ιJ u where
  app j := homOfLE (le_refl (u.obj j))
  naturality _ _ _ := Subsingleton.elim _ _

theorem ιI_comp_projI : ιI u ⋙ projI u = 𝟭 I := by
  exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

theorem ιJ_comp_projI : ιJ u ⋙ projI u = u := by
  exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

theorem reindex_projI_ιI (P : PeriodLabels.System I) :
    (P.reindex (projI u)).reindex (ιI u) = P :=
  rfl

theorem reindex_projI_ιJ (P : PeriodLabels.System I) :
    (P.reindex (projI u)).reindex (ιJ u) = P.reindex u :=
  rfl

end ArrowPoset

end ArrowPosetDef

section ArrowExactAdjoints

open ZeroObject

variable {J I : Type} [PartialOrder J] [PartialOrder I] (u : J ⥤ I)

private theorem ArrowPoset.le_projI_of {i : I} {x : ArrowPoset u}
    (h : (ArrowPoset.ιI u).obj i ≤ x) : i ≤ (ArrowPoset.projI u).obj x := by
  cases x with
  | inl j => exact h
  | inr i' => exact h

private theorem ArrowPoset.ιI_le_of {i : I} {x : ArrowPoset u}
    (h : i ≤ (ArrowPoset.projI u).obj x) : (ArrowPoset.ιI u).obj i ≤ x := by
  cases x with
  | inl j => exact h
  | inr i' => exact h

/-- The Galois connection `ιI ⊣ projI` of the arrow poset, as an adjunction of functors. -/
private def ιIprojIAdj : ArrowPoset.ιI u ⊣ ArrowPoset.projI u :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => homOfLE (ArrowPoset.le_projI_of u (leOfHom f))
          invFun := fun g => homOfLE (ArrowPoset.ιI_le_of u (leOfHom g))
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

private def preIAdj (B : Type*) [Category* B] :
    (Functor.whiskeringLeft (ArrowPoset u) I B).obj (ArrowPoset.projI u) ⊣
      (Functor.whiskeringLeft I (ArrowPoset u) B).obj (ArrowPoset.ιI u) :=
  (ιIprojIAdj u).whiskerLeft B

private def lanJ (B : Type*) [Category* B] [HasZeroObject B] [HasZeroMorphisms B] :
    (J ⥤ B) ⥤ (ArrowPoset u ⥤ B) where
  obj F :=
    { obj := fun x =>
        match x with
        | Sum.inl j => F.obj j
        | Sum.inr _ => 0
      map := fun {x y} f =>
        match x, y, f with
        | Sum.inl _, Sum.inl _, f => F.map (homOfLE (leOfHom f))
        | Sum.inr _, Sum.inr _, _ => 0
        | Sum.inr _, Sum.inl _, _ => 0
        | Sum.inl _, Sum.inr _, f => False.elim (leOfHom f)
      map_id := fun x => by
        cases x with
        | inl j => exact F.map_id j
        | inr i => exact Limits.IsZero.eq_of_src (Limits.isZero_zero B) _ _
      map_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z
        · exact F.map_comp _ _
        · exact False.elim (leOfHom g)
        · exact False.elim (leOfHom f)
        · exact False.elim (leOfHom f)
        · exact (Limits.zero_comp).symm
        · exact False.elim (leOfHom g)
        · exact (Limits.zero_comp).symm
        · exact (Limits.zero_comp).symm }
  map α :=
    { app := fun x =>
        match x with
        | Sum.inl j => α.app j
        | Sum.inr _ => 0
      naturality := fun x y f => by
        cases x <;> cases y
        · exact α.naturality (homOfLE (leOfHom f))
        · exact False.elim (leOfHom f)
        · exact (Limits.zero_comp).trans (Limits.comp_zero).symm
        · exact (Limits.zero_comp).trans (Limits.comp_zero).symm }
  map_id F := by
    apply NatTrans.ext
    funext x
    cases x with
    | inl j => rfl
    | inr i => exact Limits.IsZero.eq_of_src (Limits.isZero_zero B) _ _
  map_comp α β := by
    apply NatTrans.ext
    funext x
    cases x with
    | inl j => rfl
    | inr i => exact (Limits.zero_comp).symm

private def preJAdj (B : Type*) [Category* B] [HasZeroObject B] [HasZeroMorphisms B] :
    lanJ u B ⊣ (Functor.whiskeringLeft J (ArrowPoset u) B).obj (ArrowPoset.ιJ u) :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun F =>
            { app := fun j => 𝟙 (F.obj j)
              naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
          naturality := fun _ _ _ => by
            apply NatTrans.ext
            funext j
            exact (Category.comp_id _).trans (Category.id_comp _).symm }
      counit :=
        { app := fun G =>
            { app := fun x =>
                match x with
                | Sum.inl j => 𝟙 (G.obj (Sum.inl j))
                | Sum.inr _ => 0
              naturality := fun x y f => by
                cases x <;> cases y
                · exact (Category.comp_id _).trans (Category.id_comp _).symm
                · exact False.elim (leOfHom f)
                · exact (Limits.zero_comp).trans (Limits.zero_comp).symm
                · exact (Limits.zero_comp).trans (Limits.zero_comp).symm }
          naturality := fun G₁ G₂ α => by
            apply NatTrans.ext
            funext x
            cases x with
            | inl j => exact (Category.comp_id _).trans (Category.id_comp _).symm
            | inr i => exact Limits.IsZero.eq_of_src (Limits.isZero_zero B) _ _ }
      left_triangle := by
        ext F x
        cases x with
        | inl j =>
          simp [lanJ]
          exact Category.comp_id _
        | inr i => exact Limits.IsZero.eq_of_src (Limits.isZero_zero B) _ _
      right_triangle := by
        ext G j
        simp
        exact Category.comp_id _ }

/-- Precomposition along `ArrowPoset.ιI u` preserves injective diagrams over any index category `D`. -/
theorem ArrowPoset.whiskerPreI_preservesInjectiveObjects (D : Type*) [Category* D]
    (B : Type*) [Category* B] [Abelian B] :
    ((Functor.whiskeringRight D (ArrowPoset u ⥤ B) (I ⥤ B)).obj
      ((Functor.whiskeringLeft I (ArrowPoset u) B).obj (ArrowPoset.ιI u))).PreservesInjectiveObjects := by
  have h₀ : ((Functor.whiskeringLeft (ArrowPoset u) I B).obj
      (ArrowPoset.projI u)).PreservesMonomorphisms := by
    constructor
    intro F G α hα
    have (i : I) : Mono (α.app i) := (NatTrans.mono_iff_mono_app α).mp hα i
    have (x : ArrowPoset u) : Mono
        ((((Functor.whiskeringLeft (ArrowPoset u) I B).obj (ArrowPoset.projI u)).map α).app x) :=
      this ((ArrowPoset.projI u).obj x)
    exact NatTrans.mono_of_mono_app _
  have h₁ : ((Functor.whiskeringRight D (I ⥤ B) (ArrowPoset u ⥤ B)).obj
      ((Functor.whiskeringLeft (ArrowPoset u) I B).obj
        (ArrowPoset.projI u))).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (d : D) : Mono (f.app d) := (NatTrans.mono_iff_mono_app f).mp hf d
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((preIAdj u B).whiskerRight D)

/-- Precomposition along `ArrowPoset.ιJ u` preserves injective diagrams over any index category `D`. -/
theorem ArrowPoset.whiskerPreJ_preservesInjectiveObjects (D : Type*) [Category* D]
    (B : Type*) [Category* B] [Abelian B] :
    ((Functor.whiskeringRight D (ArrowPoset u ⥤ B) (J ⥤ B)).obj
      ((Functor.whiskeringLeft J (ArrowPoset u) B).obj (ArrowPoset.ιJ u))).PreservesInjectiveObjects := by
  have h₀ : (lanJ u B).PreservesMonomorphisms := by
    constructor
    intro F G α hα
    have (j : J) : Mono (α.app j) := (NatTrans.mono_iff_mono_app α).mp hα j
    have (x : ArrowPoset u) : Mono (((lanJ u B).map α).app x) := by
      cases x with
      | inl j => exact this j
      | inr i => exact ⟨fun g h _ => Limits.IsZero.eq_of_tgt (Limits.isZero_zero B) g h⟩
    exact NatTrans.mono_of_mono_app _
  have h₁ : ((Functor.whiskeringRight D (J ⥤ B) (ArrowPoset u ⥤ B)).obj
      (lanJ u B)).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    have (d : D) : Mono (f.app d) := (NatTrans.mono_iff_mono_app f).mp hf d
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((preJAdj u B).whiskerRight D)

end ArrowExactAdjoints

/-! ### Reindexing of `genericCompare` along injective-preserving precomposition -/

section PreModel

local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat

variable {J I : Type} [SmallCategory J] [SmallCategory I] (w : J ⥤ I)
  {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B] [AB4OfSize.{0} B]
  [HasCountableCoproducts B] [HasLimitsOfShape Δ₁ B]
  [(lim (J := Δ₁) (C := B)).Additive]
  [(lim (J := Δ₁) (C := I ⥤ B)).Additive]
  [(lim (J := Δ₁) (C := J ⥤ B)).Additive]
  [EnoughInjectives (Δ₁ ⥤ I ⥤ B)] [EnoughInjectives (Δ₁ ⥤ J ⥤ B)]

/-- Precomposition commutes with the degreewise limit. -/
@[expose] def limPreIso (L : CochainComplex (Δ₁ ⥤ I ⥤ B) ℤ) :
    (((Functor.whiskeringLeft J I B).obj w).mapHomologicalComplex upZ).obj
        ((lim.mapHomologicalComplex upZ).obj L) ≅
      (lim.mapHomologicalComplex upZ).obj
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj
          ((Functor.whiskeringLeft J I B).obj w)).mapHomologicalComplex upZ).obj L) :=
  let G := (Functor.whiskeringLeft J I B).obj w
  HomologicalComplex.Hom.isoOfComponents
    (fun n => preservesLimitIso G (L.X n))
    (fun n m _ => by
      refine limit.hom_ext fun d => ?_
      simp only [Functor.mapHomologicalComplex_obj_d, Category.assoc, lim_map, limMap_π,
        Functor.whiskeringRight_obj_map, Functor.whiskerRight_app]
      erw [preservesLimitIso_hom_π_assoc, preservesLimitIso_hom_π, ← G.map_comp, ← G.map_comp,
        limMap_π])

/-- Naturality in the complex. -/
theorem limPreIso_natural {L L' : CochainComplex (Δ₁ ⥤ I ⥤ B) ℤ} (g : L ⟶ L') :
    (((Functor.whiskeringLeft J I B).obj w).mapHomologicalComplex upZ).map
        ((lim.mapHomologicalComplex upZ).map g) ≫
      (limPreIso w L').hom =
    (limPreIso w L).hom ≫
      (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj
          ((Functor.whiskeringLeft J I B).obj w)).mapHomologicalComplex upZ).map g) := by
  let G := (Functor.whiskeringLeft J I B).obj w
  ext n : 1
  refine limit.hom_ext fun d => ?_
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
    limPreIso, HomologicalComplex.Hom.isoOfComponents_hom_f, lim_map, limMap_π,
    Functor.whiskeringRight_obj_map, Functor.whiskerRight_app]
  erw [preservesLimitIso_hom_π, ← G.map_comp, limMap_π, G.map_comp,
    preservesLimitIso_hom_π_assoc]

private theorem limExtend_pre
    [hInj : ((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj
      ((Functor.whiskeringLeft J I B).obj w)).PreservesInjectiveObjects]
    (L : CochainComplex (Δ₁ ⥤ I ⥤ B) ℕ) :
    let G := (Functor.whiskeringLeft J I B).obj w
    (G.mapHomologicalComplex upZ).map ((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso L emb).hom ≫
      (G.mapExtendIso (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj L) emb).hom ≫
      HomologicalComplex.extendMap (limMapIso G L).hom emb =
    (limPreIso w (L.extend emb)).hom ≫
      ((lim (J := Δ₁) (C := J ⥤ B)).mapHomologicalComplex upZ).map
        (((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj G).mapExtendIso L emb).hom ≫
      ((lim (J := Δ₁) (C := J ⥤ B)).mapExtendIso
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj G).mapHomologicalComplex upN).obj L)
          emb).hom := by
  intro G
  ext n : 1
  by_cases hn : ∃ k, ComplexShape.embeddingUpNat.f k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [← cancel_mono ((((lim (J := Δ₁) (C := J ⥤ B)).mapHomologicalComplex upN).obj
      ((((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj G).mapHomologicalComplex
          upN).obj L)).extendXIso emb rfl).hom]
    refine limit.hom_ext fun d => ?_
    simp only [HomologicalComplex.comp_f, Category.assoc, Functor.mapHomologicalComplex_map_f]
    rw [reassoc_of% (HomologicalComplex.extendMap_f_comp_extendXIso
        (limMapIso G L).hom emb (i := k) rfl), limMapIso_π,
      reassoc_of% (Functor.mapExtendIso_hom_f_comp_extendXIso G
        (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj L) emb (i := k) rfl),
      ← Functor.map_comp_assoc, Functor.mapExtendIso_hom_f_comp_extendXIso, ← Functor.map_comp,
      reassoc_of% (Functor.mapExtendIso_hom_f_comp_extendXIso (lim (J := Δ₁) (C := J ⥤ B))
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj G).mapHomologicalComplex
          upN).obj L) emb (i := k) rfl),
      ← Functor.map_comp_assoc, Functor.mapExtendIso_hom_f_comp_extendXIso]
    simp only [Limits.lim_map, limMap_π, Functor.map_comp]
    rw [← Category.assoc]
    erw [preservesLimitIso_hom_π]
    rfl
  · refine IsZero.eq_of_src ?_ _ _
    exact G.map_isZero ((lim (J := Δ₁) (C := I ⥤ B)).map_isZero
      (HomologicalComplex.isZero_extend_X L emb n fun k hk => hn ⟨k, hk⟩))

private theorem move_model {C : Type*} [Category* C] {A B C₁ D E F : C}
    (a : A ≅ B) (b : B ⟶ C₁) (c : C₁ ⟶ D) (d : A ⟶ E) (e : E ≅ F) (f : F ≅ D)
    (h : a.hom ≫ b ≫ c = d ≫ e.hom ≫ f.hom) :
    a.inv ≫ d = b ≫ c ≫ f.inv ≫ e.inv := by
  rw [Iso.inv_comp_eq, reassoc_of% h, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem modelChain_pre
    [hInj : ((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj
      ((Functor.whiskeringLeft J I B).obj w)).PreservesInjectiveObjects]
    {X : Δ₁ ⥤ I ⥤ B} (R : InjectiveResolution X)
    {K : CochainComplex.Plus (Δ₁ ⥤ I ⥤ B)} (φ : genericPos R.cocomplex ⟶ K) :
    (((Functor.whiskeringLeft J I B).obj w).mapHomologicalComplex upZ).map
        (((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso R.cocomplex emb).inv ≫
          ((lim (J := Δ₁) (C := I ⥤ B)).mapCochainComplexPlus.map φ).hom) ≫
      (limPreIso w K.obj).hom =
    (((Functor.whiskeringLeft J I B).obj w).mapExtendIso
        (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj R.cocomplex) emb).hom ≫
      HomologicalComplex.extendMap (limMapRes ((Functor.whiskeringLeft J I B).obj w) R).hom emb ≫
      ((lim (J := Δ₁) (C := J ⥤ B)).mapExtendIso (mapResolution ((Functor.whiskeringLeft J I B).obj w) R).cocomplex emb).inv ≫
      ((lim (J := Δ₁) (C := J ⥤ B)).mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj ((Functor.whiskeringLeft J I B).obj w)).mapExtendIso
          R.cocomplex emb).inv ≫
        (((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj ((Functor.whiskeringLeft J I B).obj w)).mapHomologicalComplex upZ).map
          φ.hom) := by
  let G := (Functor.whiskeringLeft J I B).obj w
  have h₀ := limPreIso_natural w φ.hom
  have h₁ := limExtend_pre w R.cocomplex
  dsimp only at h₁
  have h₂ : (G.mapHomologicalComplex upZ).map
        ((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso R.cocomplex emb).inv ≫
      (limPreIso w (R.cocomplex.extend emb)).hom =
      (G.mapExtendIso
        (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj R.cocomplex) emb).hom ≫
      HomologicalComplex.extendMap (limMapIso G R.cocomplex).hom emb ≫
      ((lim (J := Δ₁) (C := J ⥤ B)).mapExtendIso
        ((((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj G).mapHomologicalComplex
          upN).obj R.cocomplex) emb).inv ≫
      ((lim (J := Δ₁) (C := J ⥤ B)).mapHomologicalComplex upZ).map
        (((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj G).mapExtendIso
          R.cocomplex emb).inv := by
    exact move_model ((G.mapHomologicalComplex upZ).mapIso
      ((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso R.cocomplex emb)) _ _ _
      (((lim (J := Δ₁) (C := J ⥤ B)).mapHomologicalComplex upZ).mapIso
        (((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj G).mapExtendIso R.cocomplex emb))
      ((lim (J := Δ₁) (C := J ⥤ B)).mapExtendIso _ emb) h₁
  refine ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)).trans ?_
  refine (congrArg _ h₀).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h₂).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ (Functor.map_comp _ _ _).symm)))))).trans ?_
  rfl

/-- Base change of `genericCompare` along an injective-preserving precomposition functor `pre(w)`. -/
theorem genericCompare_derived_pre
    [hInj : ((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj
      ((Functor.whiskeringLeft J I B).obj w)).PreservesInjectiveObjects]
    {X : Δ₁ ⥤ I ⥤ B} {K : CochainComplex.Plus (Δ₁ ⥤ I ⥤ B)}
    (hK : ∀ n, Injective (K.obj.X n)) (q : inDegreeZero X ⟶ K)
    (d : (positive (I ⥤ B)).obj
        ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X)) ⟶
      Q.obj (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upZ).obj K.obj))
    (hd : d ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ B)).rightDerivedFunctorPlusUnit.app K) =
      (genericCompare X).hom ≫ DerivedCategory.Plus.ι.map
        ((lim (J := Δ₁) (C := I ⥤ B)).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map q))) :
    ((Functor.whiskeringLeft J I B).obj w).mapDerivedCategory.map d ≫
        (((Functor.whiskeringLeft J I B).obj w).mapDerivedCategoryFactors.app
          (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upZ).obj K.obj)).hom ≫
        Q.map (limPreIso w K.obj).hom ≫
        DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := J ⥤ B)).rightDerivedFunctorPlusUnit.app
          (((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj ((Functor.whiskeringLeft J I B).obj w)).mapCochainComplexPlus.obj K)) =
      (genericChangePos ((Functor.whiskeringLeft J I B).obj w)
          ((alternatingCofaceMapComplex (I ⥤ B)).obj ((genericReadΔ (I ⥤ B)).obj X))).hom ≫
        (positive (J ⥤ B)).map (changeAltRead ((Functor.whiskeringLeft J I B).obj w) X).hom ≫
        (genericCompare (X ⋙ ((Functor.whiskeringLeft J I B).obj w))).hom ≫
        DerivedCategory.Plus.ι.map ((lim (J := Δ₁) (C := J ⥤ B)).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map ((ObjectProperty.isoMk _
            ((HomologicalComplex.singleMapHomologicalComplex ((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj ((Functor.whiskeringLeft J I B).obj w)) upZ 0).app X)).inv ≫
            ((Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj ((Functor.whiskeringLeft J I B).obj w)).mapCochainComplexPlus.map q))) := by
  let G := (Functor.whiskeringLeft J I B).obj w
  let W := (Functor.whiskeringRight Δ₁ (I ⥤ B) (J ⥤ B)).obj G
  have := unit_isIso_of_injective (lim (J := Δ₁) (C := I ⥤ B)) K hK
  let R := injectiveResolution X
  obtain ⟨φ, ⟨hφ⟩⟩ := exists_resolve_lift R hK q
  have S1 := genericCompare_model R q φ (plusQ_eq_of_homotopy hφ)
  have hd' : d = (genericEdges R).hom ≫ Q.map (((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso
      R.cocomplex emb).inv ≫ ((lim (J := Δ₁) (C := I ⥤ B)).mapCochainComplexPlus.map φ).hom) := by
    rw [← cancel_mono (DerivedCategory.Plus.ι.map
      ((lim (J := Δ₁) (C := I ⥤ B)).rightDerivedFunctorPlusUnit.app K)), hd, S1]
    exact (Category.assoc _ _ _).symm
  let φ' : genericPos (mapResolution G R).cocomplex ⟶ W.mapCochainComplexPlus.obj K :=
    ObjectProperty.homMk ((W.mapExtendIso R.cocomplex emb).inv ≫
      (W.mapHomologicalComplex upZ).map φ.hom)
  have hφ' : Homotopy (genericResolve (mapResolution G R) ≫ φ').hom
      ((ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex W upZ 0).app X)).inv ≫
        W.mapCochainComplexPlus.map q).hom := by
    refine Homotopy.ofEq ?_ |>.trans ((W.mapHomotopy hφ).compLeft
      ((HomologicalComplex.singleMapHomologicalComplex W upZ 0).inv.app X))
    have e := genericResolve_map G R
    change (genericResolve (mapResolution G R)).hom ≫
      (W.mapExtendIso R.cocomplex emb).inv ≫ (W.mapHomologicalComplex upZ).map φ.hom = _
    refine (congrArg (· ≫ _) e).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (Iso.hom_inv_id_assoc _ _))))).trans ?_
    exact congrArg _ (Functor.map_comp _ _ _).symm
  have S2 := genericCompare_model (mapResolution G R) _ φ' (plusQ_eq_of_homotopy hφ')
  have CL := modelChain_pre w (hInj := hInj) R φ
  have E := genericEdges_map G R (totalTransport G R)
  have key : G.mapDerivedCategory.map (Q.map
        (((lim (J := Δ₁) (C := I ⥤ B)).mapExtendIso R.cocomplex emb).inv ≫
          ((lim (J := Δ₁) (C := I ⥤ B)).mapCochainComplexPlus.map φ).hom)) ≫
      (G.mapDerivedCategoryFactors.app
          (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upZ).obj K.obj)).hom ≫
        Q.map (limPreIso w K.obj).hom =
      (genericChangePos G
          (((lim (J := Δ₁) (C := I ⥤ B)).mapHomologicalComplex upN).obj R.cocomplex)).hom ≫
        (positive (J ⥤ B)).map (limMapRes G R).hom ≫
        Q.map (((lim (J := Δ₁) (C := J ⥤ B)).mapExtendIso (mapResolution G R).cocomplex emb).inv ≫
          ((lim (J := Δ₁) (C := J ⥤ B)).mapCochainComplexPlus.map φ').hom) := by
    erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc, ← Q.map_comp, CL]
    dsimp only [genericChangePos, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, positive,
      Functor.comp_map]
    erw [Q.map_comp _ ((lim (J := Δ₁) (C := J ⥤ B)).mapCochainComplexPlus.map φ').hom]
    simp only [Q.map_comp, Category.assoc]
    rfl
  refine (congrArg (fun x => G.mapDerivedCategory.map x ≫ _) hd').trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((reassoc_of% key) _)).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans ?_
  refine ((reassoc_of% E) _).trans ?_
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) S2.symm)

end PreModel

/-! ### Exact-functor precomposition commutation without `valuewise` -/

section WhiskerRightPre

variable {J I : Type*} [Category* J] [Category* I] (u : J ⥤ I)
  {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [HasDerivedCategory (I ⥤ C)] [HasDerivedCategory (J ⥤ C)]
  [Category* D] [Abelian D] [HasDerivedCategory D]
  [HasDerivedCategory (I ⥤ D)] [HasDerivedCategory (J ⥤ D)]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private def whiskerRightPreComplexIso :
    ((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        ((Functor.whiskeringLeft J I D).obj u).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      ((Functor.whiskeringLeft J I C).obj u).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        ((Functor.whiskeringRight J C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents
    (fun _ => HomologicalComplex.Hom.isoOfComponents
      (fun _ => Iso.refl _)
      (fun _ _ _ => by
        simp only [Iso.refl_hom]
        exact (Category.id_comp _).trans (Category.comp_id _).symm))
    (fun _ => by
      ext n j : 3
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Interchanging precomposition and postcomposition after localization. -/
def whiskerRightPreIso :
    ((Functor.whiskeringRight I C D).obj G).mapDerivedCategory ⋙
        ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory ≅
      ((Functor.whiskeringLeft J I C).obj u).mapDerivedCategory ⋙
        ((Functor.whiskeringRight J C D).obj G).mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (I ⥤ C) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ ((Functor.whiskeringRight I C D).obj G).mapDerivedCategory ⋙
      ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory)
    (DerivedCategory.Q ⋙ ((Functor.whiskeringLeft J I C).obj u).mapDerivedCategory ⋙
      ((Functor.whiskeringRight J C D).obj G).mapDerivedCategory) _ _
    (Functor.isoWhiskerRight ((Functor.whiskeringRight I C D).obj G).mapDerivedCategoryFactors
        ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory ≪≫
      Functor.isoWhiskerLeft
        (((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex (ComplexShape.up ℤ))
        ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (whiskerRightPreComplexIso u G) DerivedCategory.Q ≪≫
      Functor.isoWhiskerLeft
        (((Functor.whiskeringLeft J I C).obj u).mapHomologicalComplex (ComplexShape.up ℤ))
        ((Functor.whiskeringRight J C D).obj G).mapDerivedCategoryFactors.symm ≪≫
      Functor.isoWhiskerRight
        ((Functor.whiskeringLeft J I C).obj u).mapDerivedCategoryFactors.symm
        ((Functor.whiskeringRight J C D).obj G).mapDerivedCategory)

/-- The interchange on the image of a complex. -/
theorem whiskerRightPreIso_hom_app_Q (X : CochainComplex (I ⥤ C) ℤ) :
    (whiskerRightPreIso u G).hom.app (DerivedCategory.Q.obj X) =
      ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategory.map
          (((Functor.whiskeringRight I C D).obj G).mapDerivedCategoryFactors.hom.app X) ≫
        ((Functor.whiskeringLeft J I D).obj u).mapDerivedCategoryFactors.hom.app
          ((((Functor.whiskeringRight I C D).obj G).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X) ≫
        ((Functor.whiskeringRight J C D).obj G).mapDerivedCategoryFactors.inv.app
          ((((Functor.whiskeringLeft J I C).obj u).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X) ≫
        ((Functor.whiskeringRight J C D).obj G).mapDerivedCategory.map
          (((Functor.whiskeringLeft J I C).obj u).mapDerivedCategoryFactors.inv.app X) := by
  have hid : (whiskerRightPreComplexIso u G).hom.app X = 𝟙 _ := by
    ext n j : 3
    rfl
  simp only [whiskerRightPreIso, Localization.liftNatIso_hom, Localization.liftNatTrans_app,
    Localization.Lifting.compLeft_iso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.symm_hom, hid,
    Category.id_comp, Category.comp_id]
  erw [DerivedCategory.Q.map_id, Category.id_comp]

end WhiskerRightPre


local notation "upZ" => ComplexShape.up ℤ
private theorem arrow_paste {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b x y : C} {c d p q : D} (i : a ≅ x) (k : b ≅ y) (j : c ≅ p) (l : d ≅ q)
    (m : F.obj x ⟶ p) (n : F.obj y ⟶ q) (f : x ⟶ y) (g : p ⟶ q)
    (h : a ⟶ b) (r : c ⟶ d)
    (hi : h ≫ k.hom = i.hom ≫ f) (hj : r ≫ l.hom = j.hom ≫ g)
    (ht : F.map h ≫ (F.map k.hom ≫ n ≫ l.inv) = (F.map i.hom ≫ m ≫ j.inv) ≫ r) :
    F.map f ≫ n = m ≫ g := by
  apply (cancel_epi (F.map i.hom)).mp
  rw [← Category.assoc, ← F.map_comp, ← hi, F.map_comp, Category.assoc]
  have e := congrArg (· ≫ l.hom) ht
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hj, Iso.inv_hom_id_assoc] at e
  exact e

/-- Abstract arrow-poset reduction: if a derived-category morphism on `P.reindex (projI u)`
commutes with both `pre(ιI u)` and `pre(ιJ u)`, then its restriction to `P` commutes with
`pre(u)` for ANY monotone `u : J ⥤ I`! -/
theorem pre_reindex_of_arrow_inclusions
    {J I : Type} [PartialOrder J] [PartialOrder I] (u : J ⥤ I)
    {V : Type*} [Category* V] [Abelian V]
    [HasDerivedCategory V] [HasDerivedCategory (I ⥤ V)]
    [HasDerivedCategory (J ⥤ V)] [HasDerivedCategory (ArrowPoset u ⥤ V)]
    {A B : CochainComplex (I ⥤ V) ℤ}
    (φI : DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj B)
    (φJ : DerivedCategory.Q.obj
        ((((Functor.whiskeringLeft J I V).obj u).mapHomologicalComplex upZ).obj A) ⟶
      DerivedCategory.Q.obj
        ((((Functor.whiskeringLeft J I V).obj u).mapHomologicalComplex upZ).obj B))
    (φM : DerivedCategory.Q.obj
        ((((Functor.whiskeringLeft (ArrowPoset u) I V).obj (ArrowPoset.projI u)).mapHomologicalComplex upZ).obj A) ⟶
      DerivedCategory.Q.obj
        ((((Functor.whiskeringLeft (ArrowPoset u) I V).obj (ArrowPoset.projI u)).mapHomologicalComplex upZ).obj B))
    (hI : ((Functor.whiskeringLeft I (ArrowPoset u) V).obj (ArrowPoset.ιI u)).mapDerivedCategory.map φM ≫
        ((Functor.whiskeringLeft I (ArrowPoset u) V).obj (ArrowPoset.ιI u)).mapDerivedCategoryFactors.hom.app _ =
      ((Functor.whiskeringLeft I (ArrowPoset u) V).obj (ArrowPoset.ιI u)).mapDerivedCategoryFactors.hom.app _ ≫ φI)
    (hJ : ((Functor.whiskeringLeft J (ArrowPoset u) V).obj (ArrowPoset.ιJ u)).mapDerivedCategory.map φM ≫
        ((Functor.whiskeringLeft J (ArrowPoset u) V).obj (ArrowPoset.ιJ u)).mapDerivedCategoryFactors.hom.app _ =
      ((Functor.whiskeringLeft J (ArrowPoset u) V).obj (ArrowPoset.ιJ u)).mapDerivedCategoryFactors.hom.app _ ≫ φJ) :
    ((Functor.whiskeringLeft J I V).obj u).mapDerivedCategory.map φI ≫
        ((Functor.whiskeringLeft J I V).obj u).mapDerivedCategoryFactors.hom.app B =
      ((Functor.whiskeringLeft J I V).obj u).mapDerivedCategoryFactors.hom.app A ≫ φJ := by
  let Pu := (Functor.whiskeringLeft J I V).obj u
  let Pi := (Functor.whiskeringLeft I (ArrowPoset u) V).obj (ArrowPoset.ιI u)
  let Pj := (Functor.whiskeringLeft J (ArrowPoset u) V).obj (ArrowPoset.ιJ u)
  let Pp := (Functor.whiskeringLeft (ArrowPoset u) I V).obj (ArrowPoset.projI u)
  let AM := (Pp.mapHomologicalComplex upZ).obj A
  let BM := (Pp.mapHomologicalComplex upZ).obj B
  -- Natural transformation η : Pi ⋙ Pu ⟶ Pj induced by arrowNat u : u ⋙ ιI u ⟶ ιJ u
  let η : Pi ⋙ Pu ⟶ Pj :=
    { app := fun F => Functor.whiskerRight (ArrowPoset.arrowNat u) F
      naturality := fun F G α => by
        apply NatTrans.ext
        funext j
        exact (α.naturality ((ArrowPoset.arrowNat u).app j)).symm }
  -- η acts as 𝟙 on any complex pulled back along projI u!
  have hη_proj : ∀ (X : CochainComplex (I ⥤ V) ℤ),
      (NatTrans.mapHomologicalComplex η upZ).app ((Pp.mapHomologicalComplex upZ).obj X) = 𝟙 _ := by
    intro X
    ext n : 1
    apply NatTrans.ext
    funext j
    change (X.X n).map ((ArrowPoset.projI u).map ((ArrowPoset.arrowNat u).app j)) = 𝟙 _
    have h1 : (ArrowPoset.projI u).map ((ArrowPoset.arrowNat u).app j) = 𝟙 (u.obj j) :=
      Subsingleton.elim _ _
    exact (congrArg (X.X n).map h1).trans ((X.X n).map_id _)
  -- Compute NatTrans.mapDerivedCategory η on Q.obj ((Pp.mapHomologicalComplex upZ).obj X)
  have hη_der : ∀ (X : CochainComplex (I ⥤ V) ℤ),
      (Pi.mapDerivedCategoryCompIso Pu).hom.app (DerivedCategory.Q.obj ((Pp.mapHomologicalComplex upZ).obj X)) ≫
        (NatTrans.mapDerivedCategory η).app (DerivedCategory.Q.obj ((Pp.mapHomologicalComplex upZ).obj X)) =
      Pu.mapDerivedCategory.map (Pi.mapDerivedCategoryFactors.hom.app ((Pp.mapHomologicalComplex upZ).obj X)) ≫
        Pu.mapDerivedCategoryFactors.hom.app X ≫
        Pj.mapDerivedCategoryFactors.inv.app ((Pp.mapHomologicalComplex upZ).obj X) := by
    intro X
    let XM := (Pp.mapHomologicalComplex upZ).obj X
    have hcomp := NatTrans.mapDerivedCategory_app_Q_obj η XM
    have hfac := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj Pi Pu XM
    have hcomp_id : (Functor.mapHomologicalComplexCompIso (Iso.refl (Pi ⋙ Pu)) upZ).hom.app XM = 𝟙 _ := by
      ext n : 1
      apply NatTrans.ext
      funext j
      rfl
    erw [hcomp_id, DerivedCategory.Q.map_id, Category.id_comp] at hfac
    erw [hη_proj X, DerivedCategory.Q.map_id, Category.id_comp] at hcomp
    erw [hfac, hcomp, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
    rfl
  -- Naturality of (Pi.mapDerivedCategoryCompIso Pu).hom ≫ NatTrans.mapDerivedCategory η on φM
  let τ : Pi.mapDerivedCategory ⋙ Pu.mapDerivedCategory ⟶ Pj.mapDerivedCategory :=
    (Pi.mapDerivedCategoryCompIso Pu).hom ≫ NatTrans.mapDerivedCategory η
  have hτ_nat : Pu.mapDerivedCategory.map (Pi.mapDerivedCategory.map φM) ≫ τ.app (DerivedCategory.Q.obj BM) =
      τ.app (DerivedCategory.Q.obj AM) ≫ Pj.mapDerivedCategory.map φM :=
    τ.naturality φM
  have hτA : τ.app (DerivedCategory.Q.obj AM) =
      Pu.mapDerivedCategory.map (Pi.mapDerivedCategoryFactors.hom.app AM) ≫
        Pu.mapDerivedCategoryFactors.hom.app A ≫
        Pj.mapDerivedCategoryFactors.inv.app AM := hη_der A
  have hτB : τ.app (DerivedCategory.Q.obj BM) =
      Pu.mapDerivedCategory.map (Pi.mapDerivedCategoryFactors.hom.app BM) ≫
        Pu.mapDerivedCategoryFactors.hom.app B ≫
        Pj.mapDerivedCategoryFactors.inv.app BM := hη_der B
  rw [hτA, hτB] at hτ_nat
  exact arrow_paste Pu.mapDerivedCategory (Pi.mapDerivedCategoryFactors.app AM)
    (Pi.mapDerivedCategoryFactors.app BM) (Pj.mapDerivedCategoryFactors.app AM)
    (Pj.mapDerivedCategoryFactors.app BM) (Pu.mapDerivedCategoryFactors.hom.app A)
    (Pu.mapDerivedCategoryFactors.hom.app B) φI φJ (Pi.mapDerivedCategory.map φM)
    (Pj.mapDerivedCategory.map φM) hI hJ hτ_nat

end Masullo.Foundations.PrismaticSite
