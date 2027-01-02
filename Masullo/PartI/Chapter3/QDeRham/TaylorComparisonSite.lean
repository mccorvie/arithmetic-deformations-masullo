module

public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisComparison
public import Masullo.PartI.Chapter3.Absolute.QOmegaBridge
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonSite_Imports

/-!
# Naturality of `qΩ_A ≃ RΓ(Cris_q(Spec A), Ô_q)` in the smooth `ℤ`-algebra `A`

Complete, Part I, Theorem I.3.5.1.1 (`1:thm:s2-absolute`), p. 98, equation (I.3.5.1.1): there are
natural equivalences over `Ŝ = ℤ[[h]]`

`qΩ_A ≃ R lim_s (C_ℋ(A) ⊗ᴸ_ℋ S/(h^s)) ≃ RΓ(Cris_q(U), Ô_{q,U})`,

with `U = Spec A`, `S = ℤ[q]` and `h = q - 1`. This file states clause `c3`: the equivalence of the
outer two terms is natural for all homomorphisms `f : A → A'` of smooth `ℤ`-algebras. The main
statement is `qOmega_completedCohomology_natural`. Its functor form is
`existsUnique_completedCohomology_iso_qOmegaSh`.

The objects are the following.

* `qΩ_A` is `Masullo.ADII.Scholze.qOmegaSh.obj A`, the derived `h`-adic completion over `Ŝ`, with
  its pullbacks `X_v ↦ X_{f(v)}`.
* The site is `CrisQ (Spec A)` of Definition I.2.1.1.1. `completedSheafTaylor` is the completed
  structure sheaf `Ô_{q,U}` as a sheaf of `Ŝ`-modules, and `completedSheafEval_isIso` proves that
  its restriction to `ℋ` is the sheaf `completedSheaf` of equation (I.3.2.1.1).
  `completedCohomology` is `RΓ(Cris_q(U), Ô_{q,U})` in the derived category of `Ŝ`-modules.
* `sitePullback f` is the pullback on `RΓ(Cris_q(U), O_{q,U})`, defined on the sites. As on p. 56 we
  use the étale charts of `Spec A` and of `Spec A'` in one diagram (`ChartPair f`), with the
  substitutions `X_v ↦ X_{f(v)}`, and restrict from it to each of the two sites.
* `completedPullback f` is the pullback on `RΓ(Cris_q(U), Ô_{q,U})`: the unique `Ŝ`-linear map which
  completes `sitePullback f` at `h`, as in Theorem I.3.2.1.4 and Proposition I.3.4.3.1.
* `chartProjection R ℓ` is the explicit map from the cochains of the site to the nerve `E^•(A_V)` of
  equation (I.1.6.1.2) at a chart with chosen generators. It fixes the values of the equivalence at
  every chart.

No pullback here is obtained by transport along the equivalence. The comparison of the site with its
charts over `ℋ` enters as a `NaturalComparison`. The main statement asserts that one exists and
treats every one of them, so it is not an assumption.

Deviation: the statements are in the derived category `D(Ŝ)`. The `𝔼_∞`-algebra structure is clause
`c1`, which is not stated here.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite.TaylorSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals Masullo.ADII.Hab.TaylorNatural
  Masullo.ADII.Site.ChartLabels

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

universe u v
local notation "SmoothZ" => smoothRings.FullSubcategory

section Comparison

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [EnoughInjectives C] [EnoughInjectives D] {Γ : C ⥤ E} {P : C ⥤ D} {Γ' : D ⥤ E}
  [Γ.Additive] [P.Additive] [Γ'.Additive] (α : Γ ⟶ P ⋙ Γ')

private theorem sw325_02_paste {C : Type*} [Category* C] {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ : C} {a : X₁ ⟶ X₂}
    {b₁ : X₁ ⟶ Y₁} {b₂ : X₂ ⟶ Y₂} {a' : Y₁ ⟶ Y₂} {c₁ : Y₁ ⟶ Z₁} {c₂ : Y₂ ⟶ Z₂} {a'' : Z₁ ⟶ Z₂}
    {d₁ : Z₁ ⟶ W₁} {d₂ : Z₂ ⟶ W₂} {a₃ : W₁ ⟶ W₂} (h1 : a ≫ b₂ = b₁ ≫ a') (h2 : a' ≫ c₂ = c₁ ≫ a'')
    (h3 : a'' ≫ d₂ = d₁ ≫ a₃) : a ≫ b₂ ≫ c₂ ≫ d₂ = (b₁ ≫ c₁ ≫ d₁) ≫ a₃ := by
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc a', h2, Category.assoc, h3]
  simp only [Category.assoc]

/-- Let `P` be a functor between abelian categories and `α : Γ ⟶ P ⋙ Γ'` a map of additive functors.
The map `Γ(K) → Γ'(P(K)) → RΓ'(P(K)) → RΓ'(RP(K))` on bounded below complexes. -/
@[expose] def comparisonUnit : Γ.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
    DerivedCategory.Plus.Q ⋙ P.rightDerivedFunctorPlus ⋙ Γ'.rightDerivedFunctorPlus where
  app K := DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus α).app K) ≫
    Γ'.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj K) ≫
      Γ'.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlusUnit.app K)
  naturality K L t := by
    have h1 := (NatTrans.mapCochainComplexPlus α).naturality t
    have h2 := Γ'.rightDerivedFunctorPlusUnit.naturality (P.mapCochainComplexPlus.map t)
    have h3 := P.rightDerivedFunctorPlusUnit.naturality t
    have h1' := (DerivedCategory.Plus.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Plus.Q.map h1).trans (DerivedCategory.Plus.Q.map_comp _ _))
    have h3' := (Γ'.rightDerivedFunctorPlus.map_comp _ _).symm.trans
      ((congrArg Γ'.rightDerivedFunctorPlus.map h3).trans (Γ'.rightDerivedFunctorPlus.map_comp _ _))
    exact sw325_02_paste h1' h2 h3'

/-- The map `RΓ → RP ⋙ RΓ'` of right derived functors induced by `α : Γ ⟶ P ⋙ Γ'`. It is the unique
extension of `comparisonUnit α` given by the universal property of `RΓ`. -/
@[expose] def derivedComparison : Γ.rightDerivedFunctorPlus ⟶
    P.rightDerivedFunctorPlus ⋙ Γ'.rightDerivedFunctorPlus :=
  Functor.rightDerivedDesc _ Γ.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso _) _
    (comparisonUnit α)

variable [P.PreservesHomology]

/-- For an exact functor `P` the map `RΓ(K) → RΓ'(P(K))` induced by `α : Γ ⟶ P ⋙ Γ'`. The exact
functor `P` is its own right derived functor. -/
@[expose] def exactComparison (K : CochainComplex.Plus C) :
    Γ.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      Γ'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (P.mapCochainComplexPlus.obj K)) :=
  (derivedComparison α).app (DerivedCategory.Plus.Q.obj K) ≫ Γ'.rightDerivedFunctorPlus.map
    (@inv _ _ _ _ (P.rightDerivedFunctorPlusUnit.app K)
      (ChartSite.isIso_rightDerivedUnit_of_exact P K))

/-- Characterization of `exactComparison α K`: on ordinary sections it is the map `α`. -/
theorem exactComparison_unit (K : CochainComplex.Plus C) :
    Γ.rightDerivedFunctorPlusUnit.app K ≫ exactComparison α K =
      DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus α).app K) ≫
        Γ'.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj K) := by
  have hi := ChartSite.isIso_rightDerivedUnit_of_exact P K
  have h := Functor.rightDerived_fac_app _ Γ.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso _) _ (comparisonUnit α) K
  have hm := (Γ'.rightDerivedFunctorPlus.map_comp (P.rightDerivedFunctorPlusUnit.app K)
    (inv (P.rightDerivedFunctorPlusUnit.app K))).symm.trans
      ((congrArg Γ'.rightDerivedFunctorPlus.map (IsIso.hom_inv_id _)).trans
        (Γ'.rightDerivedFunctorPlus.map_id _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) hm).trans (Category.comp_id _)

/-- The map `RΓ(F) → RΓ'(P(F))` for one object `F` in degree zero and an exact functor `P`. -/
@[expose] def objectComparison (F : C) :
    Γ.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero F)) ⟶
      Γ'.rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero (P.obj F))) :=
  exactComparison α (ChartSite.inDegreeZero F) ≫
    Γ'.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (ObjectProperty.homMk
      ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).hom.app F)))

end Comparison

section Reindex

variable {A : Type u} [CommRing A] {I I' : Type v} [Category.{u} I] [Category.{u} I']
  (D : I ⥤ CommAlgCat.{u} A) (w : I' ⥤ I)

/-- Let `D` be a diagram of `A`-algebras on `I` and `w : I' ⥤ I`. An étale chart over the index `i`
of the diagram `w ⋙ D` is an étale chart over the index `w i` of `D`, with the same affine scheme.
-/
@[expose] def reindexCharts : ChartSite.EtaleChart (w ⋙ D) ⥤ ChartSite.EtaleChart D where
  obj Y := ⟨w.obj Y.index, Y.W⟩
  map g := ⟨w.map g.indices, g.pullback, g.w⟩
  map_id _ := ChartSite.EtaleChart.Hom.ext (w.map_id _) rfl
  map_comp _ _ := ChartSite.EtaleChart.Hom.ext (w.map_comp _ _) rfl

open ChartSite.EtaleChart in
private theorem sw325_02_reindex_vertical (Y : ChartSite.EtaleChart (w ⋙ D))
    {W : (ChartSite.chartScheme (w ⋙ D) Y.index).AffineEtale} (g : W ⟶ Y.W) :
    (reindexCharts D w).map (Y.vertical g) = ((reindexCharts D w).obj Y).vertical g :=
  ChartSite.EtaleChart.Hom.ext (w.map_id _) rfl

/-- Coverings lift along `reindexCharts`, since they are the coverings of a fixed affine scheme. -/
instance instCocontinuousReindexCharts : (reindexCharts D w).IsCocontinuous
    (ChartSite.EtaleChart.topology (w ⋙ D)) (ChartSite.EtaleChart.topology D) where
  cover_lift {Y S} hS := fun x => by
    obtain ⟨W, v, hv, hx⟩ := hS x
    refine ⟨W, v, ?_, hx⟩
    exact (congrArg (fun t => S.arrows t) (sw325_02_reindex_vertical D w Y v)).mpr hv

private theorem sw325_02_isSheaf_of_subsieve {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {P : Cᵒᵖ ⥤ Type*}
    (h : ∀ (X : C) (S : Sieve X), S ∈ J X →
      ∃ T : Sieve X, T ≤ S ∧ T ∈ J X ∧ Presieve.IsSheafFor P T.arrows) :
    Presieve.IsSheaf J P := by
  intro X S hS
  obtain ⟨T, hTS, hT, hP⟩ := h X S hS
  refine Presieve.isSheafFor_subsieve_aux P hTS hP fun Y f _ => ?_
  obtain ⟨T', hT', -, hP'⟩ := h Y (T.pullback f) (J.pullback_stable f hT)
  intro x a b ha hb
  apply hP'.isSeparatedFor.ext
  exact fun Z i hi => (ha i (hT' _ hi)).trans (hb i (hT' _ hi)).symm

open ChartSite.EtaleChart in
/-- Composition with `reindexCharts` carries sheaves to sheaves. -/
theorem reindexCharts_isContinuous : (reindexCharts D w).IsContinuous
    (ChartSite.EtaleChart.topology (w ⋙ D)) (ChartSite.EtaleChart.topology D) := by
  constructor
  intro G
  apply sw325_02_isSheaf_of_subsieve
  intro Y S hS
  let K := { p : Σ W : (ChartSite.chartScheme (w ⋙ D) Y.index).AffineEtale, (W ⟶ Y.W) //
    S (Y.vertical p.2) }
  let X (i : K) : ChartSite.EtaleChart (w ⋙ D) := ⟨Y.index, i.1.1⟩
  let π (i : K) : X i ⟶ Y := Y.vertical i.1.2
  refine ⟨Sieve.ofArrows X π, ?_, ?_, ?_⟩
  · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i => i.2
  · intro x
    obtain ⟨W, v, hv, hx⟩ := hS x
    exact ⟨W, v, Sieve.ofArrows_mk X π (⟨⟨W, v⟩, hv⟩ : K), hx⟩
  have hK : Sieve.ofArrows (fun i => (reindexCharts D w).obj (X i))
      (fun i => (reindexCharts D w).map (π i)) ∈
        ChartSite.EtaleChart.topology D ((reindexCharts D w).obj Y) := by
    intro x
    obtain ⟨W, v, hv, hx⟩ := hS x
    refine ⟨W, v, ?_, hx⟩
    have := Sieve.ofArrows_mk (fun i => (reindexCharts D w).obj (X i))
      (fun i => (reindexCharts D w).map (π i)) (⟨⟨W, v⟩, hv⟩ : K)
    exact (congrArg (fun t => (Sieve.ofArrows (fun i => (reindexCharts D w).obj (X i))
      (fun i => (reindexCharts D w).map (π i))).arrows t)
        (sw325_02_reindex_vertical D w Y v)).mp this
  have hp := (isSheaf_iff_isSheaf_of_type _ _).mp G.property _ hK
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hp ⊢
  intro x hx
  apply hp x
  intro i j Z a b he
  obtain ⟨W', v', g', hg', hs⟩ := exists_isPullback (Y.vertical i.1.2) j.1.2
  have hind : g'.indices = 𝟙 Y.index :=
    (Category.id_comp _).symm.trans ((congrArg Hom.indices hg'.w).trans (Category.id_comp _))
  have hw1 {k : I} (c : w.obj Y.index ⟶ k) : w.map (𝟙 Y.index) ≫ c = c :=
    (congrArg (· ≫ c) (w.map_id _)).trans (Category.id_comp _)
  have hi : a.indices = b.indices :=
    (hw1 a.indices).symm.trans ((congrArg Hom.indices he).trans (hw1 b.indices))
  let pa : Spec Z.W.left.unop ⟶ Spec i.1.1.left.unop := Spec.map a.pullback
  let pb : Spec Z.W.left.unop ⟶ Spec j.1.1.left.unop := Spec.map b.pullback
  have hq : pb ≫ Spec.map j.1.2.left.unop =
      pa ≫ points (D := w ⋙ D) (Y' := X i) (Y := Y) (Y.vertical i.1.2) := by
    have h := congrArg Hom.pullback he
    change i.1.2.left.unop ≫ a.pullback = j.1.2.left.unop ≫ b.pullback at h
    exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map h).symm.trans (Spec.map_comp _ _))
  let k := hs.lift pb pa hq
  have hka : v'.left.unop ≫ Spec.preimage k = a.pullback := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage]
    exact hs.lift_snd _ _ hq)
  have hkb : g'.pullback ≫ Spec.preimage k = b.pullback := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage]
    exact hs.lift_fst _ _ hq)
  have hkw : Spec.map (Spec.preimage k) ≫ W'.hom = Z.W.hom ≫ ChartSite.chartSchemeMap D a.indices :=
    (congrArg₂ (· ≫ ·) (Spec.map_preimage k) (affineEtale_w v').symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ i.1.1.hom) (hs.lift_snd _ _ hq)).trans a.w))
  let t : Z ⟶ (reindexCharts D w).obj ⟨Y.index, W'⟩ := ⟨a.indices, Spec.preimage k, hkw⟩
  have ha : t ≫ (reindexCharts D w).map ((X i).vertical v') = a :=
    Hom.ext (hw1 a.indices) hka
  have hb : t ≫ (reindexCharts D w).map g' = b :=
    Hom.ext ((congrArg (fun m => w.map m ≫ a.indices) hind).trans ((hw1 a.indices).trans hi)) hkb
  rw [← ha, ← hb, op_comp, op_comp, G.obj.map_comp, G.obj.map_comp]
  exact congrArg (fun z => G.obj.map t.op z)
    (hx i j ⟨Y.index, W'⟩ ((X i).vertical v') g' hg'.w.symm)

end Reindex

section Sections

variable {A : Type u} [CommRing A] {I I' : Type v} [Category.{u} I] [Category.{u} I']
  [EssentiallySmall.{u} I] [EssentiallySmall.{u} I'] (k : Type u) [CommRing k]
  (D : I ⥤ CommAlgCat.{u} A) (w : I' ⥤ I)

attribute [local instance] reindexCharts_isContinuous

/-- Restriction of sheaves of `k`-modules from the site of the diagram `D` to that of `w ⋙ D`. -/
@[expose] def restrictSheaf : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} k) ⥤
    Sheaf (ChartSite.EtaleChart.topology (w ⋙ D)) (ModuleCat.{u} k) :=
  (reindexCharts D w).sheafPushforwardContinuous _ _ _

/-- Restriction of sheaves is additive. -/
instance instAdditiveRestrictSheaf : (restrictSheaf k D w).Additive where

private theorem sw325_02_hasPointwiseRan (F : (ChartSite.EtaleChart (w ⋙ D))ᵒᵖ ⥤ ModuleCat.{u} k) :
    (reindexCharts D w).op.HasPointwiseRightKanExtension F := by
  intro Y
  have : EssentiallySmall.{u} (StructuredArrow Y (reindexCharts D w).op) := inferInstance
  exact hasLimitsOfShape_of_essentiallySmall.{u} _ _ |>.has_limit _

private theorem sw325_02_restrictSheaf_preservesLimits :
    PreservesLimitsOfSize.{u, u} (restrictSheaf k D w) := by
  have h : PreservesLimitsOfSize.{u, u}
      (restrictSheaf k D w ⋙ sheafToPresheaf _ (ModuleCat.{u} k)) :=
    inferInstanceAs (PreservesLimitsOfSize.{u, u} (sheafToPresheaf _ (ModuleCat.{u} k) ⋙
      (Functor.whiskeringLeft _ _ _).obj (reindexCharts D w).op))
  exact preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf _ (ModuleCat.{u} k))

private theorem sw325_02_restrictSheaf_preservesColimits :
    PreservesColimitsOfSize.{u, u} (restrictSheaf k D w) := by
  have := sw325_02_hasPointwiseRan k D w
  exact ((reindexCharts D w).sheafAdjunctionCocontinuous (ModuleCat.{u} k)
    (ChartSite.EtaleChart.topology (w ⋙ D))
      (ChartSite.EtaleChart.topology D)).leftAdjoint_preservesColimits

/-- The structure sheaf restricts to the structure sheaf: the rings at the indices `i` and `w i`
agree. -/
theorem restrictSheaf_structureSheaf :
    (restrictSheaf A D w).obj (ChartSite.EtaleChart.structureSheaf D) =
      ChartSite.EtaleChart.structureSheaf (w ⋙ D) := by rfl

/-- Restriction of sheaves along `reindexCharts` is exact. -/
theorem restrictSheaf_preservesHomology : (restrictSheaf k D w).PreservesHomology := by
  have := sw325_02_restrictSheaf_preservesLimits k D w
  have := sw325_02_restrictSheaf_preservesColimits k D w
  have := PreservesLimitsOfSize.preservesFiniteLimits (restrictSheaf k D w)
  have := PreservesColimitsOfSize.preservesFiniteColimits (restrictSheaf k D w)
  infer_instance

/-- Restriction of global sections from the site of `D` to the site of `w ⋙ D`. A compatible family
of sections on all charts of `D` is sent to its values on the charts `w i`. -/
@[expose] def sectionsRestriction : ChartSite.globalSections k (ChartSite.EtaleChart.topology D) ⟶
    restrictSheaf k D w ⋙ ChartSite.globalSections k (ChartSite.EtaleChart.topology (w ⋙ D)) where
  app F := limit.pre F.obj (reindexCharts D w).op
  naturality F G t := by
    let u := (reindexCharts D w).op
    refine limit.hom_ext fun j => ?_
    have h1 : lim.map t.hom ≫ limit.pre G.obj u ≫ limit.π (u ⋙ G.obj) j =
        limit.π F.obj (u.obj j) ≫ t.hom.app (u.obj j) :=
      (congrArg (lim.map t.hom ≫ ·) (limit.pre_π G.obj u j)).trans (limMap_π _ _)
    have h2 : limit.pre F.obj u ≫ lim.map (Functor.whiskerLeft u t.hom) ≫ limit.π (u ⋙ G.obj) j =
        limit.π F.obj (u.obj j) ≫ t.hom.app (u.obj j) :=
      (congrArg (limit.pre F.obj u ≫ ·) (limMap_π _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ t.hom.app (u.obj j)) (limit.pre_π F.obj u j)))
    exact (Category.assoc _ _ _).trans (h1.trans (h2.symm.trans (Category.assoc _ _ _).symm))

attribute [local instance] restrictSheaf_preservesHomology

/-- The restriction `RΓ(D, O) → RΓ(w ⋙ D, O)` on the cohomology of the structure sheaf, for a
functor `w` between the index categories. It is derived from the restriction of sections. -/
@[expose] def siteRestriction : ChartSite.siteCohomology D ⟶ ChartSite.siteCohomology (w ⋙ D) :=
  objectComparison (sectionsRestriction A D w) (ChartSite.EtaleChart.structureSheaf D)

end Sections

section Pairs

/-- The smooth scheme `U = Spec A` of a smooth `ℤ`-algebra `A`. -/
@[expose] def affineScheme (A : SmoothZ) : Descent.smoothSchemes.FullSubcategory :=
  smoothSpec.obj (op A)

/-- The scheme underlying `affineScheme A` is `Spec A`. -/
theorem affineScheme_obj (A : SmoothZ) : (affineScheme A).obj = Spec A.obj := by rfl

/-- The affine étale charts of `Spec A`, as the small index category of `CrisQ (Spec A)`. Arrows are
in the direction of the ring maps. -/
@[expose] def AffineChart (A : SmoothZ) : Type :=
  SmallModel.{0} ((affineScheme A).obj.AffineEtaleᵒᵖ)

/-- The category structure on `AffineChart A`. -/
instance instCategoryAffineChart (A : SmoothZ) : SmallCategory (AffineChart A) :=
  inferInstanceAs (SmallCategory (SmallModel.{0} ((affineScheme A).obj.AffineEtaleᵒᵖ)))

/-- The coordinate ring `A_V` of an affine étale chart `V → Spec A`. The site `CrisQ (Spec A)` is
the site of étale charts of `chartAlgebras (affineRings A)`. -/
@[expose] def affineRings (A : SmoothZ) : AffineChart A ⥤ SmoothZ := etaleRings (affineScheme A)

/-- The structure homomorphisms `A → A_V`, natural in the affine étale chart `V → Spec A`. -/
@[expose] def chartStructure (A : SmoothZ) :
    (Functor.const (AffineChart A)).obj A ⟶ affineRings A where
  app c := ObjectProperty.homMk (Spec.preimage
    ((equivSmallModel.{0} ((affineScheme A).obj.AffineEtaleᵒᵖ)).inverse.obj c).unop.hom)
  naturality c c' g := by
    apply ObjectProperty.hom_ext
    apply Spec.map_injective
    let E := (equivSmallModel.{0} ((affineScheme A).obj.AffineEtaleᵒᵖ)).inverse
    have h1 : Spec.map (Spec.preimage (E.obj c').unop.hom) = (E.obj c').unop.hom :=
      Spec.map_preimage _
    have h2 : Spec.map (Spec.preimage (E.obj c).unop.hom) = (E.obj c).unop.hom :=
      Spec.map_preimage _
    refine (congrArg Spec.map (Category.id_comp _)).trans (h1.trans ?_)
    refine Eq.trans ?_ (Spec.map_comp _ _).symm
    exact (ChartSite.EtaleChart.affineEtale_w (E.map g).unop).symm.trans
      (congrArg (Spec.map (E.map g).unop.left.unop ≫ ·) h2.symm)

/-- The coordinate rings `A_V` as `A`-algebras. -/
@[expose] def chartUnder (A : SmoothZ) : AffineChart A ⥤ Under A where
  obj c := Under.mk ((chartStructure A).app c)
  map g := Under.homMk ((affineRings A).map g)
    (((chartStructure A).naturality g).symm.trans (Category.id_comp _))
  map_id c := Under.UnderMorphism.ext ((affineRings A).map_id c)
  map_comp g h := Under.UnderMorphism.ext ((affineRings A).map_comp g h)

variable {A A' : SmoothZ} (f : A ⟶ A')

/-- For `f : A ⟶ A'` the `A`-algebras `A_V`, for charts `V → Spec A`, and `A'_{V'}`, for charts `V'
→ Spec A'`, the latter through `f`. -/
@[expose] def pairObj : AffineChart A ⊕ AffineChart A' → Under A :=
  Sum.elim (chartUnder A).obj (chartUnder A' ⋙ Under.map f).obj

/-- Paper: Complete §I.2.1.2, p. 56 ("we use pairs of affine charts `U' → X'`, `U → X` with a map
`U' → U` over `X`"), and §II.3.5.1, p. 186 ("we shall therefore enlarge the diagram of charts,
keeping the same polynomial substitutions"). The diagram of the charts of `Spec A` and of `Spec A'`,
for a homomorphism `f : A ⟶ A'`. The arrows `V → V'` are the maps `A_V → A'_{V'}` of `A`-algebras,
i.e. the maps `V' → V` over `Spec A`.

Deviation: all maps of `A`-algebras between two charts of `Spec A'` are allowed, not only the maps
of `A'`-algebras. This does not change the limit over the diagram, which is the value at the chart
`Spec A` itself (`sourceRestriction_isIso`). -/
@[expose] def ChartPair : Type := InducedCategory (Under A) (pairObj f)

/-- The category structure on `ChartPair f`. -/
instance instCategoryChartPair : SmallCategory (ChartPair f) :=
  inferInstanceAs (SmallCategory (InducedCategory (Under A) (pairObj f)))

/-- The coordinate rings of the charts in `ChartPair f`. -/
@[expose] def pairRings : ChartPair f ⥤ SmoothZ :=
  inducedFunctor (pairObj f) ⋙ Under.forget A

/-- The charts of `Spec A` in `ChartPair f`. Their rings are `affineRings A`, by definition. -/
@[expose] def sourceCharts : AffineChart A ⥤ ChartPair f where
  obj c := (Sum.inl c : AffineChart A ⊕ AffineChart A')
  map g := InducedCategory.homMk ((chartUnder A).map g)
  map_id c := InducedCategory.hom_ext ((chartUnder A).map_id c)
  map_comp g h := InducedCategory.hom_ext ((chartUnder A).map_comp g h)

/-- The charts of `Spec A'` in `ChartPair f`. Their rings are `affineRings A'`, by definition. -/
@[expose] def targetCharts : AffineChart A' ⥤ ChartPair f where
  obj c := (Sum.inr c : AffineChart A ⊕ AffineChart A')
  map g := InducedCategory.homMk ((chartUnder A' ⋙ Under.map f).map g)
  map_id c := InducedCategory.hom_ext ((chartUnder A' ⋙ Under.map f).map_id c)
  map_comp g h := InducedCategory.hom_ext ((chartUnder A' ⋙ Under.map f).map_comp g h)

/-- Let `φ : C' ⥤ C` and let `R` be a diagram of smooth `ℤ`-algebras on `C`. A chart of `φ ⋙ R` with
a finite set of generators is a chart of `R` with the same generators. -/
@[expose] def labelReindex {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C)
    (R : C ⥤ SmoothZ) : Label (φ ⋙ R) ⥤ Label R where
  obj ℓ := ⟨φ.obj ℓ.chart, ℓ.generators⟩
  map g := ⟨φ.map g.base, g.labels⟩
  map_id _ := Arrow.ext (φ.map_id _)
  map_comp _ _ := Arrow.ext (φ.map_comp _ _)

/-- The functor of indices `((c, V), a, r) ↦ ((φ c, V), a, r)`. The algebras `B^a_{V,r}` at
corresponding indices agree, by definition. -/
@[expose] def towerReindex {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C)
    (R : C ⥤ SmoothZ) : (Label (φ ⋙ R) × SimplexCategory) × ℕ+ᵒᵈ ⥤
      (Label R × SimplexCategory) × ℕ+ᵒᵈ :=
  ((labelReindex φ R).prod (𝟭 _)).prod (𝟭 _)

/-- The restriction on the cohomology of the `q`-crystalline structure sheaf from the site of the
charts `R` to the site of the charts `φ ⋙ R`. -/
@[expose] def labelRestriction {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C)
    (R : C ⥤ SmoothZ) : ChartSite.siteCohomology (chartAlgebras R) ⟶
      ChartSite.siteCohomology (chartAlgebras (φ ⋙ R)) :=
  siteRestriction (chartAlgebras R) (towerReindex φ R)

/-- The cohomology of the `q`-crystalline structure sheaf on the site of both families of charts. -/
@[expose] def pairCohomology : DerivedCategory.Plus (ModuleCat.{0} Habiro) :=
  ChartSite.siteCohomology (chartAlgebras (pairRings f))

/-- Paper: Complete §I.2.1.2, p. 56. The restriction from the site of both families of charts to
`RΓ(Cris_q(Spec A), O_q)`. -/
@[expose] def sourceRestriction : pairCohomology f ⟶ cohomology (affineScheme A) :=
  labelRestriction (sourceCharts f) (pairRings f)

/-- Paper: Complete §I.2.1.2, p. 56. The restriction from the site of both families of charts to
`RΓ(Cris_q(Spec A'), O_q)`. -/
@[expose] def targetRestriction : pairCohomology f ⟶ cohomology (affineScheme A') :=
  labelRestriction (targetCharts f) (pairRings f)

/-! ### Restriction on resolutions

We will use the natural comparison twice, for invertibility at the source and for
compatibility with chart values. In both uses we need to identify the induced pullback
with the specified `exactComparison`. The construction of the lifts follows
`ChartSite.presentationRestriction_of_iso`, keeping track of the maps on derived limits. -/

section
open ChartSite
universe w w'
variable {A₀ : Type u} [CommRing A₀]
variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]
  {S : Type w} {T : Type w'} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  (P : B ⥤ S ⥤ ModuleCat.{u} A₀) (P' : E ⥤ T ⥤ ModuleCat.{u} A₀)
  [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] (v : T ⥤ S)
  (F : B ⥤ E) [F.Additive] [F.PreservesHomology]
  (η : P ⋙ (Functor.whiskeringLeft _ _ _).obj v ⟶ F ⋙ P')

variable (α : P ⋙ lim ⟶ F ⋙ P' ⋙ lim)

private theorem tcs349_natural {K L : CochainComplex.Plus B} (i : K ⟶ L) :
    (P ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫ exactComparison α L =
      exactComparison α K ≫ (P' ⋙ lim).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) := by
  have := ChartSite.isIso_rightDerivedUnit_of_exact F K
  have := ChartSite.isIso_rightDerivedUnit_of_exact F L
  have h := F.rightDerivedFunctorPlusUnit.naturality i
  dsimp only [Functor.comp_map] at h
  have h' : F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫
      inv (F.rightDerivedFunctorPlusUnit.app L) = inv (F.rightDerivedFunctorPlusUnit.app K) ≫
        DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  dsimp only [exactComparison]
  rw [← Category.assoc, (derivedComparison α).naturality]
  dsimp only [Functor.comp_map]
  rw [Category.assoc, ← Functor.map_comp, h', Functor.map_comp, Category.assoc]

/-- Resolve the source first, then resolve its image under the exact functor.
The composite through that image resolves the target and gives a strictly commuting square. -/
private theorem tcs349_resolutions (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ (I : CochainComplex.Plus (InjectiveObject B)) (J : CochainComplex.Plus (InjectiveObject E))
      (i : K ⟶ (InjectiveObject.ι B).mapCochainComplexPlus.obj I)
      (j : L ⟶ (InjectiveObject.ι E).mapCochainComplexPlus.obj J)
      (l : F.mapCochainComplexPlus.obj ((InjectiveObject.ι B).mapCochainComplexPlus.obj I) ⟶
        (InjectiveObject.ι E).mapCochainComplexPlus.obj J),
      QuasiIso i.hom ∧ QuasiIso j.hom ∧
        k.hom ≫ j.hom = (F.mapHomologicalComplex _).map i.hom ≫ l.hom := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism B).RightResolution K))
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have hi : QuasiIso i.hom := r.hw
  obtain ⟨s⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism E).RightResolution (F.mapCochainComplexPlus.obj I)))
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj s.X₁
  let l : F.mapCochainComplexPlus.obj I ⟶ J := s.w
  have hl : QuasiIso l.hom := s.hw
  let j : L ⟶ J := ObjectProperty.homMk
    (k.inv ≫ (F.mapHomologicalComplex _).map i.hom ≫ l.hom)
  have hj : QuasiIso j.hom := by
    dsimp only [j, ObjectProperty.homMk_hom]
    infer_instance
  exact ⟨r.X₁, s.X₁, i, j, l, hi, hj, k.hom_inv_id_assoc _⟩

private theorem tcs349_whisker {X Y : B} {X' Y' : E} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : F.obj X ⟶ X') (j : F.obj Y ⟶ Y') (h : F.map f ≫ j = i ≫ g) :
    Functor.whiskerLeft v (P.map f) ≫ η.app Y ≫ P'.map j =
      (η.app X ≫ P'.map i) ≫ P'.map g := by
  have nat : Functor.whiskerLeft v (P.map f) ≫ η.app Y = η.app X ≫ P'.map (F.map f) :=
    η.naturality f
  rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp, h]

/-- Pass from an isomorphism of complexes after reindexing to a restriction on resolutions. -/
private theorem tcs349_lift
    (ha : ∀ X t, α.app X ≫ limit.π (P'.obj (F.obj X)) t =
      limit.π (P.obj X) (v.obj t) ≫ (η.app X).app t) (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ t : RestrictionLift P P' v K L, t.pull = exactComparison α K ≫
      (P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk k.hom)) ∧ ∀ n, t.base n =
      η.app (K.obj.X n) ≫ P'.map (k.hom.f n) := by
  obtain ⟨R, S', i, j, l₀, hi, hj, h⟩ := tcs349_resolutions F K L k
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj R
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj S'
  let l : F.mapCochainComplexPlus.obj I ⟶ J := l₀
  have hi' : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  let a : (P ⋙ lim).mapCochainComplexPlus.obj I ⟶ (P' ⋙ lim).mapCochainComplexPlus.obj J :=
    α.mapCochainComplexPlus.app I ≫ (P' ⋙ lim).mapCochainComplexPlus.map l
  refine ⟨{
    base := fun n => η.app _ ≫ P'.map (k.hom.f n)
    base_chain := fun m n => tcs349_whisker P P' v F η (K.obj.d m n) (L.obj.d m n)
      (k.hom.f m) (k.hom.f n) (k.hom.comm m n).symm
    I := I, J := J, i := i, j := j, qi := hi, qj := hj
    injI := fun n => (R.obj.X n).property
    injJ := fun n => (S'.obj.X n).property
    lift := fun n => η.app _ ≫ P'.map (l.hom.f n)
    chain := fun m n => tcs349_whisker P P' v F η (I.obj.d m n) (J.obj.d m n)
      (l.hom.f m) (l.hom.f n) (l.hom.comm m n).symm
    square := fun n => tcs349_whisker P P' v F η (i.hom.f n) (j.hom.f n)
      (k.hom.f n) (l.hom.f n) (congrArg (fun g => g.f n) h.symm)
    sections := a
    projections := fun n t => ?_
    pull := exactComparison α K ≫ (P' ⋙ lim).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk k.hom))
    invertible := inferInstance
    computes := ?_ }, rfl, fun _ => rfl⟩
  · suffices (α.app (I.obj.X n) ≫ lim.map (P'.map (l.hom.f n))) ≫
        limit.π (P'.obj (J.obj.X n)) t = limit.π (P.obj (I.obj.X n)) (v.obj t) ≫
          (η.app _ ≫ P'.map (l.hom.f n)).app t from this
    rw [Category.assoc, limit.map_π, ← Category.assoc, ha, Category.assoc, NatTrans.comp_app]
    rfl
  · have hsq : (ObjectProperty.homMk k.hom : F.mapCochainComplexPlus.obj K ⟶ L) ≫ j =
        F.mapCochainComplexPlus.map i ≫ l := ObjectProperty.hom_ext _ h
    have hn := (P' ⋙ lim).rightDerivedFunctorPlusUnit.naturality l
    dsimp only [Functor.comp_map] at hn
    dsimp only [a]
    rw [Category.assoc (exactComparison α K), ← Functor.map_comp, ← Functor.map_comp,
      hsq, DerivedCategory.Plus.Q.map_comp, Functor.map_comp, ← Category.assoc (exactComparison α K),
      ← tcs349_natural, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
      exactComparison_unit, Category.assoc, ← hn, DerivedCategory.Plus.Q.map_comp, Category.assoc]

end

section
open ChartSite
attribute [local instance] restrictSheaf_preservesHomology
variable {C C' : Type} [SmallCategory C] [SmallCategory C']
  (U : C' ⥤ C) (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)

local notation "W" => Functor.prod (Functor.prod U (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)
local notation "ModT" => (ModuleCat Habiro : Type 1)

private def tcs349_pre : (lim : (C ⥤ ModT) ⥤ ModT) ⟶
    (Functor.whiskeringLeft C' C ModT).obj U ⋙ lim where
  app X := limit.pre X U
  naturality _ _ f := limit.map_pre f U

private theorem tcs349_extend {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
    (F : B ⥤ E) [F.Additive] (K : CochainComplex B ℕ) (L : CochainComplex E ℕ)
    (p : ∀ n, F.obj (K.X n) ≅ L.X n)
    (hp : ∀ n, (p n).hom ≫ L.d n (n+1) = F.map (K.d n (n+1)) ≫ (p (n+1)).hom) :
    ∃ k : (F.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) ≅
        L.extend ComplexShape.embeddingUpNat,
      ∀ a : ℕ, k.hom.f a ≫ (L.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom =
        F.map (K.extendXIso ComplexShape.embeddingUpNat (i := a) rfl).hom ≫ (p a).hom := by
  let e := ComplexShape.embeddingUpNat
  let t : ∀ n : ℤ, F.obj ((K.extend e).X n) ≅ (L.extend e).X n := fun n =>
    if h : 0 ≤ n then
      F.mapIso (K.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)) ≪≫ p n.toNat ≪≫
        (L.extendXIso e (i := n.toNat) (Int.toNat_of_nonneg h)).symm
    else (F.map_isZero (K.isZero_extend_X e n (fun i => by
      simp only [e, ComplexShape.embeddingUpNat_f]; omega))).iso
        (L.isZero_extend_X e n (fun i => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))
  have ht (a : ℕ) : t a = F.mapIso (K.extendXIso e (i := a) rfl) ≪≫ p a ≪≫
      (L.extendXIso e (i := a) rfl).symm := by
    dsimp only [t]
    rw [dite_eq_left (Int.natCast_nonneg a)]
    rfl
  refine ⟨HomologicalComplex.Hom.isoOfComponents t ?_, ?_⟩
  · intro i j hij
    suffices (t i).hom ≫ (L.extend e).d i j =
        F.map ((K.extend e).d i j) ≫ (t j).hom from this
    by_cases h : 0 ≤ i
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      have hj : j = ((n+1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Eq.symm hij
      erw [hj, ht, ht, K.extend_d_eq e (i := n) (j := n+1) rfl rfl,
        L.extend_d_eq e (i := n) (j := n+1) rfl rfl]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc]
      rw [Iso.inv_hom_id_map_assoc, ← Category.assoc (p n).hom, hp, Category.assoc]
    · exact (F.map_isZero (K.isZero_extend_X e i
        (fun a => by simp only [e, ComplexShape.embeddingUpNat_f]; omega))).eq_of_src _ _
  · intro a
    suffices (t a).hom ≫ (L.extendXIso e (i := a) rfl).hom =
        F.map (K.extendXIso e (i := a) rfl).hom ≫ (p a).hom from this
    rw [ht]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

private def tcs349_curry {B E G H : Type*} [Category* B] [Category* E] [Category* G]
    [Category* H] (V : B ⥤ E) {P : E × G ⥤ H} {Q : B × G ⥤ H}
    (f : V.prod (𝟭 G) ⋙ P ≅ Q) : V ⋙ Functor.curry.obj P ≅ Functor.curry.obj Q :=
  NatIso.ofComponents (fun b => NatIso.ofComponents (fun g => f.app (b, g)) (by
    intro x y h
    have he : P.map (Prod.mkHom (V.map (𝟙 b)) h) ≫ f.hom.app (b,y) =
        f.hom.app (b,x) ≫ Q.map (Prod.mkHom (𝟙 b) h) :=
      f.hom.naturality (Prod.mkHom (𝟙 b) h)
    rw [V.map_id] at he
    exact he)) (fun h => NatTrans.ext (funext fun g => f.hom.naturality (Prod.mkHom h (𝟙 g))))

section
variable {A : Type u} [CommRing A]
variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  (U : C' ⥤ C) (M : C ⥤ CosimplicialObject (ModuleCat.{u} A))
  (N : C' ⥤ CosimplicialObject (ModuleCat.{u} A)) (β : U ⋙ M ≅ N)

private def tcs349_norm (n : ℕ) :
    U ⋙ (ChartSite.normalizedCochains M).X n ≅ (ChartSite.normalizedCochains N).X n :=
  NatIso.ofComponents (fun c =>
    { hom := ModuleCat.ofHom (((β.hom.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      inv := ModuleCat.ofHom (((β.inv.app c).app (.mk n)).hom.restrict (normMap_mem _ n))
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.hom_inv_id_app c)) x.val))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
        (ConcreteCategory.congr_hom (congrArg (fun f => f.app (.mk n)) (β.inv_hom_id_app c)) x.val)) })
    (fun f => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      (ConcreteCategory.congr_hom (congrArg (fun g => g.app (.mk n)) (β.hom.naturality f)) x.val)))

private theorem tcs349_norm_d (n : ℕ) :
    (tcs349_norm U M N β n).hom ≫ (ChartSite.normalizedCochains N).d n (n+1) =
      Functor.whiskerLeft U ((ChartSite.normalizedCochains M).d n (n+1)) ≫
        (tcs349_norm U M N β (n+1)).hom := by
  dsimp only [ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  exact NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (normMap_cofaceSum (β.hom.app c) n x.val).symm))

end

/-- Reindexing commutes with completion in precision, normalization and extension by
zero. The resulting cochain isomorphism respects projection to every finite level. -/
private theorem tcs349_reindexCochains :
    ∃ k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj, ∀ c (a : ℕ) r,
      (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let F := (Functor.whiskeringLeft C' C ModT).obj U
  let b : U ⋙ completedLevels D ≅ completedLevels (W ⋙ D) :=
    tcs349_curry (P := Functor.curry.obj (levelModules D) ⋙ lim) U (Functor.isoWhiskerRight
      (tcs349_curry (P := levelModules D) (U.prod (𝟭 SimplexCategory)) (Iso.refl (levelModules (W ⋙ D)))) lim)
  obtain ⟨k, hk⟩ := tcs349_extend F (ChartSite.normalizedCochains (completedLevels D))
    (ChartSite.normalizedCochains (completedLevels (W ⋙ D))) (tcs349_norm U _ _ b)
    (tcs349_norm_d U _ _ b)
  refine ⟨k, fun c a r => ?_⟩
  let x := (ChartSite.normalizedCochains (completedLevels D)).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  let y := (ChartSite.normalizedCochains (completedLevels (W ⋙ D))).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  have ha : (k.hom.f a).app c ≫ y.hom.app c =
      x.hom.app (U.obj c) ≫ (tcs349_norm U _ _ b a).hom.app c :=
    congrArg (fun z => z.app c) (hk a)
  let l := (tcs349_curry (P := levelModules D) (U.prod (𝟭 SimplexCategory))
    (Iso.refl (levelModules (W ⋙ D)))).hom.app (c, .mk a)
  let q : ((ChartSite.normalizedCochains (completedLevels D)).X a).obj (U.obj c) ⟶
      ((completedLevels D).obj (U.obj c)).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  let q' : ((ChartSite.normalizedCochains (completedLevels (W ⋙ D))).X a).obj c ⟶
      ((completedLevels (W ⋙ D)).obj c).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  have hb : (tcs349_norm U _ _ b a).hom.app c ≫ q' = q ≫ lim.map l :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  let p := limit.π ((Functor.curry.obj (levelModules D)).obj (U.obj c, .mk a)) r
  let p' := limit.π ((Functor.curry.obj (levelModules (W ⋙ D))).obj (c, .mk a)) r
  have hl : lim.map l ≫ p' = p := (limit.map_π l r).trans (Category.comp_id _)
  suffices (k.hom.f a).app c ≫ y.hom.app c ≫ q' ≫ p' = x.hom.app (U.obj c) ≫ q ≫ p from this
  erw [← Category.assoc, ha, Category.assoc, ← Category.assoc
    ((tcs349_norm U _ _ b a).hom.app c), hb, Category.assoc, hl]
  rfl

private theorem tcs349_site :
    ∃ (t : PresentationRestriction D (W ⋙ D))
      (k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj),
      t.site.pull = siteRestriction D W ∧
      t.cech.pull = exactComparison (tcs349_pre U) (cechDiagram D) ≫
        (derivedLimit Habiro C').map (DerivedCategory.Plus.Q.map (ObjectProperty.homMk k.hom)) ∧
      ∀ c (a : ℕ) r, (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let V := reindexCharts D W
  let P := sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{0} Habiro)
  let P' := sheafToPresheaf (EtaleChart.topology (W ⋙ D)) (ModuleCat.{0} Habiro)
  let F := restrictSheaf Habiro D W
  let X := EtaleChart.structureSheaf D
  obtain ⟨s, hs, hb⟩ := tcs349_lift P P' V.op F (𝟙 _) (sectionsRestriction Habiro D W)
    (fun Z t => (limit.pre_π Z.obj V.op t).trans (Category.comp_id _).symm)
    (structureComplex D) (structureComplex (W ⋙ D))
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X)

  obtain ⟨k, hk⟩ := tcs349_reindexCochains U D
  obtain ⟨q, hq, hq'⟩ := tcs349_lift (𝟭 (C ⥤ ModT)) (𝟭 (C' ⥤ ModT)) U
    ((Functor.whiskeringLeft C' C ModT).obj U) (𝟙 _) (tcs349_pre U)
    (fun Z t => (limit.pre_π Z U t).trans (Category.comp_id _).symm)
    (cechDiagram D) (cechDiagram (W ⋙ D)) k
  refine ⟨{
    U := U, V := V, site := s, cech := q
    w := fun _ => 𝟙 _
    coherent := fun b => (Category.comp_id _).trans (Category.id_comp _).symm
    levels := fun _ => 𝟙 _
    agrees := fun i => ?_
    allDegrees := fun c a r => ?_ }, k, hs, hq, hk⟩
  · have he := hb 0
    dsimp only [Iso.app_hom, NatTrans.id_app] at he
    erw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Category.id_comp] at he
    erw [he, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · erw [hq', NatTrans.id_app, Category.id_comp]
    exact (hk c a r).trans (Category.comp_id _).symm

end

section
open ChartSite
local notation "M₀" => (ModuleCat Habiro : Type 1)
local notation "L₀" C => (lim : (C ⥤ M₀) ⥤ M₀)
variable {C C' : Type} [SmallCategory C] [SmallCategory C']

private theorem tcs349_π_nat {K L : CochainComplex.Plus (C ⥤ M₀)} (i : K ⟶ L) (c : C) :
    (derivedLimit Habiro C).map (DerivedCategory.Plus.Q.map i) ≫ derivedLimitAt Habiro L c =
      derivedLimitAt Habiro K c ≫ DerivedCategory.Plus.Q.map ((complexAt Habiro c).map i) := by
  erw [derivedLimitAt_def, derivedLimitAt_def, ← Category.assoc, Iso.comp_inv_eq,
    Category.assoc, Category.assoc, derivedEvaluationIso_hom]
  have h := ((evaluation C M₀).obj c).rightDerivedFunctorPlusUnit.naturality i
  dsimp only [Functor.comp_map] at h
  erw [h, ← derivedEvaluationIso_hom, Iso.inv_hom_id_assoc]
  exact (NatTrans.rightDerivedFunctorPlus (limProjection Habiro c)).naturality _

private theorem tcs349_π_pre (U : C' ⥤ C) (K : CochainComplex.Plus (C ⥤ M₀)) (c : C') :
    exactComparison (tcs349_pre U) K ≫ derivedLimitAt Habiro
      (((Functor.whiskeringLeft C' C M₀).obj U).mapCochainComplexPlus.obj K) c =
      derivedLimitAt Habiro K (U.obj c) := by
  let F := (Functor.whiskeringLeft C' C M₀).obj U
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism (C ⥤ M₀)).RightResolution K))
  let I := (InjectiveObject.ι (C ⥤ M₀)).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have hq : QuasiIso i.hom := r.hw
  have h : IsIso (DerivedCategory.Plus.Q.map ((complexAt Habiro (U.obj c)).map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso M₀) _
      ((HomologicalComplex.quasiIso_iff_evaluation _).mp hq (U.obj c))
  apply (cancel_mono (DerivedCategory.Plus.Q.map ((complexAt Habiro (U.obj c)).map i))).mp
  have hn : (derivedLimit Habiro C).map (DerivedCategory.Plus.Q.map i) ≫
      exactComparison (tcs349_pre U) I = exactComparison (tcs349_pre U) K ≫
        (derivedLimit Habiro C').map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) :=
    tcs349_natural (𝟭 (C ⥤ M₀)) (𝟭 (C' ⥤ M₀)) F (tcs349_pre U) i
  have hh : exactComparison (tcs349_pre U) I ≫
      derivedLimitAt Habiro (F.mapCochainComplexPlus.obj I) c =
        derivedLimitAt Habiro I (U.obj c) := by
    apply (cancel_epi ((L₀ C).rightDerivedFunctorPlusUnit.app I)).mp
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (exactComparison_unit (tcs349_pre U) I)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (derivedLimitAt_unit Habiro (F.mapCochainComplexPlus.obj I) c)).trans ?_)
    refine (DerivedCategory.Plus.Q.map_comp _ _).symm.trans (Eq.trans ?_
      (derivedLimitAt_unit Habiro I (U.obj c)).symm)
    exact congrArg DerivedCategory.Plus.Q.map (ObjectProperty.hom_ext _
      (HomologicalComplex.hom_ext _ _ fun n => limit.pre_π (I.obj.X n) U c))
  refine (Category.assoc _ _ _).trans ((congrArg (exactComparison (tcs349_pre U) K ≫ ·)
    (tcs349_π_nat (F.mapCochainComplexPlus.map i) c).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hh).trans (tcs349_π_nat i (U.obj c)))))

/-! ### Evaluation at a fixed chart -/

private theorem tcs349_cancel {B : Type*} [Category* B] {X Y Z W : B}
    {p : X ⟶ Y} {q : Y ⟶ W} {r : X ⟶ Z} {s : Z ⟶ W}
    (e : p ≫ q = r ≫ s) (hq : IsIso q) (hr : IsIso r) (hs : IsIso s) : IsIso p :=
  (isIso_comp_right_iff p q).mp ((congrArg IsIso e).mpr (IsIso.comp_isIso' hr hs))

/-- If two successive composites are invertible, the first arrow is invertible. -/
private theorem tcs349_two_composites {B : Type*} [Category* B] {X Y Z W : B}
    (p : X ⟶ Y) (g : Y ⟶ Z) (q : Z ⟶ W)
    (h : IsIso (p ≫ g)) (h' : IsIso (g ≫ q)) : IsIso p := by
  have hg : Mono g := mono_of_mono g q
  refine ⟨g ≫ inv (p ≫ g), ?_, ?_⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · apply (cancel_mono g).mp
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The maps out of the fixed object give an ordinary cone on the reindexed diagram. -/
private def tcs349_cone (c : C) (T : C ⥤ C) (b : (Functor.const C).obj c ⟶ T)
    (Z : C ⥤ M₀) : Cone (T ⋙ Z) where
  pt := Z.obj c
  π :=
    { app := fun j => Z.map (b.app j)
      naturality := fun i j f => by
        have h : b.app j = b.app i ≫ T.map f := (Category.id_comp _).symm.trans (b.naturality f)
        exact (Category.id_comp _).trans ((congrArg Z.map h).trans (Z.map_comp _ _)) }

private def tcs349_liftCone (c : C) (T : C ⥤ C) (b : (Functor.const C).obj c ⟶ T) :
    (evaluation C M₀).obj c ⟶ (Functor.whiskeringLeft C C M₀).obj T ⋙ lim where
  app Z := limit.lift (T ⋙ Z) (tcs349_cone c T b Z)
  naturality X Y f := by
    apply limit.hom_ext
    intro j
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (limit.lift_π (tcs349_cone c T b Y) j)).trans ?_)
    refine Eq.trans (f.naturality (b.app j)).symm ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (limit.map_π (Functor.whiskerLeft T f) j)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (limit.lift_π (tcs349_cone c T b X) j))))).symm

/-- Compute the two composites of the cone map using the unit on ordinary limits. -/
private theorem tcs349_resolved (c : C) {I J : CochainComplex.Plus (C ⥤ M₀)} (u : I ⟶ J)
    (hu : QuasiIso u.hom) (hI : IsIso ((L₀ C).rightDerivedFunctorPlusUnit.app I))
    (v : (complexAt Habiro c).obj I ⟶ (L₀ C).mapCochainComplexPlus.obj J)
    (hv : (limProjection Habiro c).mapCochainComplexPlus.app I ≫ v =
      (L₀ C).mapCochainComplexPlus.map u)
    (hw : v ≫ (limProjection Habiro c).mapCochainComplexPlus.app J =
      (complexAt Habiro c).map u) : IsIso (derivedLimitAt Habiro I c) := by
  let g := DerivedCategory.Plus.Q.map v ≫ (L₀ C).rightDerivedFunctorPlusUnit.app J
  have h : IsIso (DerivedCategory.Plus.Q.map u) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hu
  have h' : IsIso (DerivedCategory.Plus.Q.map ((complexAt Habiro c).map u)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso M₀) _
      ((HomologicalComplex.quasiIso_iff_evaluation _).mp hu c)
  refine tcs349_two_composites _ g (derivedLimitAt Habiro J c) ?_ ?_
  · have e : derivedLimitAt Habiro I c ≫ g =
        (derivedLimit Habiro C).map (DerivedCategory.Plus.Q.map u) := by
      apply (cancel_epi ((L₀ C).rightDerivedFunctorPlusUnit.app I)).mp
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) (derivedLimitAt_unit Habiro I c)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ?_
      have e' := (DerivedCategory.Plus.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Plus.Q.map hv)
      exact (congrArg (· ≫ _) e').trans ((L₀ C).rightDerivedFunctorPlusUnit.naturality u)
    exact (congrArg IsIso e).mpr ((derivedLimit Habiro C).map_isIso _)
  · have e : g ≫ derivedLimitAt Habiro J c =
        DerivedCategory.Plus.Q.map ((complexAt Habiro c).map u) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (derivedLimitAt_unit Habiro J c)).trans
        ((DerivedCategory.Plus.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Plus.Q.map hw)))
    exact (congrArg IsIso e).mpr h'

/-- Contract the diagram via an endofunctor receiving maps from the identity and the
constant diagram, where the former maps act by quasi-isomorphisms. -/
private theorem tcs349_contract (c : C) (T : C ⥤ C) (a : 𝟭 C ⟶ T)
    (b : (Functor.const C).obj c ⟶ T) (he : b.app c = a.app c)
    (K : CochainComplex.Plus (C ⥤ M₀))
    (h : ∀ x, QuasiIso (K.obj.asFunctor.map (a.app x))) :
    IsIso (derivedLimitAt Habiro K c) := by
  let F := (Functor.whiskeringLeft C C M₀).obj T
  let d : 𝟭 (C ⥤ M₀) ⟶ F :=
    { app := fun Z => Functor.whiskerRight a Z
      naturality := fun _ _ f => NatTrans.ext (funext fun x => (f.naturality (a.app x)).symm) }
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism (C ⥤ M₀)).RightResolution K))
  let I := (InjectiveObject.ι (C ⥤ M₀)).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have hq : QuasiIso i.hom := r.hw
  have hi : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hq
  let u : I ⟶ F.mapCochainComplexPlus.obj I := d.mapCochainComplexPlus.app I
  have hu : QuasiIso u.hom := by
    have hd : QuasiIso (d.mapCochainComplexPlus.app K).hom :=
      (HomologicalComplex.quasiIso_iff_evaluation _).mpr h
    have hs : i.hom ≫ u.hom = (d.mapCochainComplexPlus.app K).hom ≫
        (F.mapHomologicalComplex _).map i.hom :=
      congrArg (fun f => f.hom) (d.mapCochainComplexPlus.naturality i)
    have : QuasiIso (i.hom ≫ u.hom) := by rw [hs]; infer_instance
    exact quasiIso_of_comp_left i.hom u.hom
  have hi' : IsIso (DerivedCategory.Plus.Q.map ((complexAt Habiro c).map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso M₀) _
      ((HomologicalComplex.quasiIso_iff_evaluation _).mp hq c)
  refine tcs349_cancel (tcs349_π_nat i c).symm hi' ((derivedLimit Habiro C).map_isIso _) ?_
  refine tcs349_resolved c u hu inferInstance
    ((tcs349_liftCone c T b).mapCochainComplexPlus.app I) ?_ ?_
  · refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
    let Z := I.obj.X n
    refine limit.hom_ext fun x => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (limit.lift_π (tcs349_cone c T b Z) x)).trans ?_)
    exact (limit.w Z (b.app x)).trans ((limit.w Z (a.app x)).symm.trans
      (limit.map_π (Functor.whiskerRight a Z) x).symm)
  · refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
    let Z := I.obj.X n
    exact (limit.lift_π (tcs349_cone c T b Z) c).trans (congrArg Z.map he)

end

section
open ChartSite Masullo.Complete.Globalisation
private theorem tcs349_atWhole (A : SmoothZ) :
    ∃ L : Label (affineRings A), IsIso (labelChart (X := affineScheme A) L).hom ∧
      IsIso ((chartStructure A).app L.chart) := by
  obtain ⟨L, h⟩ := exists_label_isIso (X := affineScheme A)
    (ChartSite.AffineEtale.whole A.obj) (inferInstanceAs (IsIso (𝟙 (Spec A.obj))))
  refine ⟨L, h, ?_⟩
  let u : Spec ((affineRings A).obj L.chart).obj ⟶ Spec A.obj := (labelChart L).hom
  have hu : IsIso u := h
  refine ⟨ObjectProperty.homMk (Spec.preimage (inv u)), ObjectProperty.hom_ext _ ?_,
    ObjectProperty.hom_ext _ ?_⟩
  · exact (Spec.preimage_comp (inv u) u).symm.trans
      ((congrArg Spec.preimage (IsIso.inv_hom_id u)).trans Spec.preimage_id)
  · exact (Spec.preimage_comp u (inv u)).symm.trans
      ((congrArg Spec.preimage (IsIso.hom_inv_id u)).trans Spec.preimage_id)

private theorem tcs349_vert (A : SmoothZ) (c : AffineChart A)
    (G H : generatingSets ((affineRings A).obj c).obj)
    (t : ∀ x ∈ G.val, ((affineRings A).map (𝟙 c)).hom x ∈ H.val) :
    QuasiIso ((labelComplex (affineScheme A)).obj.asFunctor.map
      (show (⟨c, G⟩ : Label (affineRings A)) ⟶ ⟨c, H⟩ from ⟨𝟙 c, t⟩)) := by
  let X := affineScheme A
  let g : (⟨c, G⟩ : Label (affineRings A)) ⟶ ⟨c, H⟩ := ⟨𝟙 c, t⟩
  obtain ⟨T⟩ := exists_threeValues X
  obtain ⟨κ, -, -⟩ := labels_iso_affineRule X T.site
  have h : IsIso ((forgetGenerators X).map g) := by
    let U := (equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse
    exact (congrArg IsIso (U.map_id c)).mpr (IsIso.id _)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    ((NatIso.isIso_map_iff κ g).mpr ((chartRule X ⋙ DerivedCategory.Q).map_isIso
      ((forgetGenerators X).map g)))

private theorem tcs349_transfer {B : Type} [SmallCategory B]
    {K L : CochainComplex (B ⥤ (ModuleCat Habiro : Type 1)) ℤ}
    (i : K ≅ L) {x y : B} (u : x ⟶ y) (hu : QuasiIso (L.asFunctor.map u)) :
    QuasiIso (K.asFunctor.map u) := by
  let a := ((evaluation B (ModuleCat.{0} Habiro)).obj x).mapHomologicalComplex (.up ℤ)
  let b := ((evaluation B (ModuleCat.{0} Habiro)).obj y).mapHomologicalComplex (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso (K.asFunctor.map u) (L.asFunctor.map u)
    (CategoryTheory.Arrow.isoMk (a.mapIso i) (b.mapIso i)
      (HomologicalComplex.hom_ext _ _ fun n => ((i.hom.f n).naturality u).symm))).mpr hu

private theorem tcs349_reindex_quasi {C C' : Type} [SmallCategory C] [SmallCategory C']
    (U : C' ⥤ C) (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    {x y : C'} (g : x ⟶ y)
    (h : QuasiIso ((cechDiagram ((U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ D)).obj.asFunctor.map g)) :
    QuasiIso ((cechDiagram D).obj.asFunctor.map (U.map g)) := by
  obtain ⟨k, -⟩ := tcs349_reindexCochains U D
  exact tcs349_transfer k g h

private theorem tcs349_vert_reindex {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ)
    (A : SmoothZ) (φ : AffineChart A ⥤ C) (e : φ ⋙ R = affineRings A)
    (c : AffineChart A) (G H : generatingSets (R.obj (φ.obj c)).obj)
    (t : ∀ x ∈ G.val, (R.map (𝟙 (φ.obj c))).hom x ∈ H.val) :
    QuasiIso ((cechDiagram (chartAlgebras R)).obj.asFunctor.map
      (show (⟨φ.obj c, G⟩ : Label R) ⟶ ⟨φ.obj c, H⟩ from ⟨𝟙 _, t⟩)) := by
  let U := labelReindex φ R
  have t' : ∀ x ∈ G.val, ((φ ⋙ R).map (𝟙 c)).hom x ∈ H.val := by
    rw [Functor.comp_map, φ.map_id]
    exact t
  let g : (⟨c, G⟩ : Label (φ ⋙ R)) ⟶ ⟨c, H⟩ := ⟨𝟙 _, t'⟩
  have h : QuasiIso ((cechDiagram (chartAlgebras (φ ⋙ R))).obj.asFunctor.map g) := by
    have hv (B : AffineChart A ⥤ SmoothZ) (he : B = affineRings A)
        (V W : generatingSets (B.obj c).obj)
        (s : ∀ x ∈ V.val, (B.map (𝟙 c)).hom x ∈ W.val) :
        QuasiIso ((cechDiagram (chartAlgebras B)).obj.asFunctor.map
          (show (⟨c, V⟩ : Label B) ⟶ ⟨c, W⟩ from ⟨𝟙 _, s⟩)) := by
      subst B
      exact tcs349_vert A c V W s
    exact hv _ e G H t'
  have hg : U.map g = (show (⟨φ.obj c, G⟩ : Label R) ⟶ ⟨φ.obj c, H⟩ from ⟨𝟙 _, t⟩) :=
    Arrow.ext (φ.map_id c)
  rw [← hg]
  exact tcs349_reindex_quasi U (chartAlgebras R) g h

/-- Adjoin the images of the generators of the initial chart. Every label maps to its
enlargement by a vertical arrow, and the chosen label maps to it along the unique base map. -/
private theorem tcs349_contract_labels {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ)
    (L : Label R) (p : ∀ x, L.chart ⟶ x) (uniq : ∀ x (g : L.chart ⟶ x), g = p x)
    (hv : ∀ (c : C) (G H : generatingSets (R.obj c).obj)
      (t : ∀ x ∈ G.val, (R.map (𝟙 c)).hom x ∈ H.val),
      QuasiIso ((cechDiagram (chartAlgebras R)).obj.asFunctor.map
        (show (⟨c, G⟩ : Label R) ⟶ ⟨c, H⟩ from ⟨𝟙 _, t⟩))) :
    IsIso (derivedLimitAt Habiro (cechDiagram (chartAlgebras R)) L) := by
  classical
  let Y : Label R → Label R := fun x =>
    ⟨x.chart, ⟨x.generators.val ∪ L.generators.val.image (R.map (p x.chart)).hom,
      top_unique (x.generators.property.symm.trans_le (Algebra.adjoin_mono
        (show x.generators.val ⊆ x.generators.val ∪
          L.generators.val.image (R.map (p x.chart)).hom from Finset.subset_union_left)))⟩⟩
  let T : Label R ⥤ Label R :=
    { obj := Y
      map := fun {x y} g => ⟨g.base, fun z hz => by
        rcases Finset.mem_union.mp hz with h | h
        · exact Finset.mem_union_left _ (g.labels z h)
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, ?_⟩)
        have he := (congrArg R.map (uniq y.chart (p x.chart ≫ g.base))).symm.trans
          (R.map_comp _ _)
        exact ConcreteCategory.congr_hom (congrArg (fun m => m.hom) he) v⟩
      map_id := fun _ => Arrow.ext rfl
      map_comp := fun _ _ => Arrow.ext rfl }
  let a : 𝟭 (Label R) ⟶ T :=
    { app := fun x => ⟨𝟙 x.chart, by
        erw [R.map_id]
        exact fun z hz => Finset.mem_union_left _ hz⟩
      naturality := fun _ _ g => Arrow.ext
        ((Category.comp_id g.base).trans (Category.id_comp _).symm) }
  let b : (Functor.const (Label R)).obj L ⟶ T :=
    { app := fun x => ⟨p x.chart, fun z hz =>
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩
      naturality := fun x y g => Arrow.ext
        ((Category.id_comp (p y.chart)).trans (uniq _ (p x.chart ≫ g.base)).symm) }
  exact tcs349_contract L T a b (Arrow.ext (uniq _ (𝟙 _)).symm) _
    (fun x => hv x.chart x.generators (Y x).generators (a.app x).labels)

end

section
open ChartSite

/-- The restriction on the site, projected to a reindexed chart. The resulting cochain
map is invertible after localization, and its components preserve finite-level projections.
The two target diagrams are identified before comparing the derived maps. -/
private theorem tcs349_square {C C' : Type} [SmallCategory C] [SmallCategory C']
    (U : C' ⥤ C) (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (W : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ (C × SimplexCategory) × ℕ+ᵒᵈ)
    (hw : W = (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)) (eq : W ⋙ D = D')
    (res : siteCohomology D ⟶ siteCohomology D') (hr : HEq res (siteRestriction D W)) (c : C') :
    ∃ (t : PresentationRestriction D D')
      (v : (complexAt Habiro (U.obj c)).obj (cechDiagram D) ⟶
        (complexAt Habiro c).obj (cechDiagram D')),
      t.site.pull = res ∧ IsIso (DerivedCategory.Plus.Q.map v) ∧
      t.cech.pull ≫ derivedLimitAt Habiro (cechDiagram D') c =
        derivedLimitAt Habiro (cechDiagram D) (U.obj c) ≫ DerivedCategory.Plus.Q.map v ∧
      ∀ (a : ℕ) r, HEq (v.hom.f a ≫ projectDegree D' c a r) (projectDegree D (U.obj c) a r) := by
  subst W
  subst D'
  rw [eq_of_heq hr]
  let W := (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)
  obtain ⟨t, k, hs, hq, hk⟩ := tcs349_site U D
  let F := (Functor.whiskeringLeft C' C (ModuleCat.{0} Habiro)).obj U
  let i : F.mapCochainComplexPlus.obj (cechDiagram D) ⟶ cechDiagram (W ⋙ D) :=
    ObjectProperty.homMk k.hom
  have hi : QuasiIso i.hom := inferInstanceAs (QuasiIso k.hom)
  refine ⟨t, (complexAt Habiro c).map i, hs, ?_, ?_, fun a r => heq_of_eq (hk c a r)⟩
  · exact Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      ((HomologicalComplex.quasiIso_iff_evaluation _).mp hi c)
  · refine (congrArg (· ≫ _) hq).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (tcs349_π_nat i c)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (tcs349_π_pre U (cechDiagram D) c)))

private theorem tcs349_restrict_iso {C C' : Type} [SmallCategory C] [SmallCategory C']
    (U : C' ⥤ C) (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (W : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ (C × SimplexCategory) × ℕ+ᵒᵈ)
    (hw : W = (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)) (eq : W ⋙ D = D')
    (r : siteCohomology D ⟶ siteCohomology D') (hr : HEq r (siteRestriction D W))
    (h : SurjectivePrecision D) (h' : SurjectivePrecision D')
    (c : C') (hc : IsIso (derivedLimitAt Habiro (cechDiagram D) (U.obj c)))
    (hc' : IsIso (derivedLimitAt Habiro (cechDiagram D') c)) :
    IsIso r := by
  obtain ⟨t, v, hs, hi, hπ, -⟩ := tcs349_square U D D' W hw eq r hr c
  obtain ⟨e, -, hn⟩ := comparison_natural.{0, 0} Habiro
  have hb := tcs349_cancel hπ hc' hc hi
  exact tcs349_cancel ((congrArg (· ≫ _) hs.symm).trans (hn D D' h h' t).symm)
    (e D' h').isIso_hom (e D h).isIso_hom hb

/-- The same substitutions give the tower on the reindexed family. -/
private theorem tcs349_tower {C C' : Type} [SmallCategory C] [SmallCategory C']
    (φ : C' ⥤ C) (R : C ⥤ SmoothZ) :
    towerReindex φ R ⋙ chartAlgebras R = chartAlgebras (φ ⋙ R) := by rfl

/-- State the identification before passing to derived projections, so the two
presentations of the target site need only be compared here. -/
private theorem tcs349_restriction {C C' : Type} [SmallCategory C] [SmallCategory C']
    (φ : C' ⥤ C) (R : C ⥤ SmoothZ) :
    HEq (labelRestriction φ R) (siteRestriction (chartAlgebras R) (towerReindex φ R)) := by
  exact HEq.refl (siteRestriction (chartAlgebras R) (towerReindex φ R))

private theorem tcs349_label_iso {C C' : Type} [SmallCategory C] [SmallCategory C']
    (φ : C' ⥤ C) (R : C ⥤ SmoothZ) (L : Label (φ ⋙ R))
    (h : IsIso (derivedLimitAt Habiro (cechDiagram (chartAlgebras R))
      ((labelReindex φ R).obj L)))
    (h' : IsIso (derivedLimitAt Habiro (cechDiagram (chartAlgebras (φ ⋙ R))) L)) :
    IsIso (labelRestriction φ R) :=
  tcs349_restrict_iso (labelReindex φ R) (chartAlgebras R) (chartAlgebras (φ ⋙ R))
    (towerReindex φ R) rfl (tcs349_tower φ R) (labelRestriction φ R) (tcs349_restriction φ R)
    (chartAlgebras_surjectivePrecision R)
    (chartAlgebras_surjectivePrecision (φ ⋙ R)) L h h'

private theorem tcs349_pair {A A' : SmoothZ} (f : A ⟶ A') (L : Label (affineRings A))
    (h : IsIso ((chartStructure A).app L.chart)) :
    IsIso (derivedLimitAt Habiro (cechDiagram (chartAlgebras (pairRings f)))
      ((labelReindex (sourceCharts f) (pairRings f)).obj L)) := by
  let Z := (sourceCharts f).obj L.chart
  let U : ChartPair f ⥤ Under A := inducedFunctor (pairObj f)
  have hZ : IsIso (U.obj Z).hom := h
  let p (x : ChartPair f) : Z ⟶ x := InducedCategory.homMk
    (Under.homMk (inv (U.obj Z).hom ≫ (U.obj x).hom) (IsIso.hom_inv_id_assoc (U.obj Z).hom (U.obj x).hom))
  refine tcs349_contract_labels (pairRings f) _ p ?_ ?_
  · intro x g
    exact InducedCategory.hom_ext (Under.UnderMorphism.ext
      ((cancel_epi (U.obj Z).hom).mp ((Under.w (U.map g)).trans (Under.w (U.map (p x))).symm)))
  · intro x
    cases x with
    | inl c => exact tcs349_vert_reindex (pairRings f) A (sourceCharts f) rfl c
    | inr c => exact tcs349_vert_reindex (pairRings f) A' (targetCharts f) rfl c

end

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56 ("the identity of `X` is initial in the
remaining category"). The chart `Spec A` with its identity is initial in `ChartPair f` as well as
among the charts of `Spec A`. The cohomology over both families of charts is therefore that of
`Cris_q(Spec A)`. -/
theorem sourceRestriction_isIso : IsIso (sourceRestriction f) := by
  obtain ⟨L, hL, h⟩ := tcs349_atWhole A
  have hπ : IsIso (DerivedCategory.Plus.ι.map (ChartSite.derivedLimitAt Habiro
      (labelComplex (affineScheme A)) L)) := labelProjection_isIso (X := affineScheme A) L hL
  exact tcs349_label_iso (sourceCharts f) (pairRings f) L (tcs349_pair f L h)
    (isIso_of_fully_faithful DerivedCategory.Plus.ι
      (ChartSite.derivedLimitAt Habiro (labelComplex (affineScheme A)) L))

/-- Paper: Complete §I.2.1.2, p. 56. The pullback `f^* : RΓ(Cris_q(Spec A), O_q) → RΓ(Cris_q(Spec
A'), O_q)` of a homomorphism `f : A ⟶ A'` of smooth `ℤ`-algebras. It sends each variable `X_v` to
`X_{f(v)}`. We extend to the charts of `Spec A'` by `sourceRestriction_isIso` and restrict to them.
The map `f` need not be étale. -/
@[expose] def sitePullback : cohomology (affineScheme A) ⟶ cohomology (affineScheme A') :=
  @inv _ _ _ _ (sourceRestriction f) (sourceRestriction_isIso f) ≫ targetRestriction f

/-- Characterization of `sitePullback f`: it carries the restriction to the charts of `Spec A` to
the restriction to the charts of `Spec A'`. -/
theorem sourceRestriction_sitePullback :
    sourceRestriction f ≫ sitePullback f = targetRestriction f :=
  @IsIso.hom_inv_id_assoc _ _ _ _ (sourceRestriction f) (sourceRestriction_isIso f) _ _

end Pairs

section Stage

variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) (ℓ : Label R)

/-- The index `(V, a, r)` of the site with `r = n + 1`, for a chart with generators `ℓ`. -/
@[expose] def towerAt (a : SimplexCategory) (n : ℕ) : Index R := ⟨⟨ℓ, n.succPNat⟩, a⟩

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The cosimplicial `ℋ`-module `𝒟_ℋ(P_V(•), J_V(•))`
of the single generating set of `ℓ`. -/
@[expose] def labelNerve : CosimplicialObject (ModuleCat.{0} Habiro) :=
  (stages habiroData (R.obj ℓ.chart)).obj ℓ.generators ⋙
    forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro)

/-- The residue map `B/G_{n+1} → B/H_n`. The first ring is the one on the site, and the second one
occurs in the factorial completion `𝒟_ℋ = lim_n B/H_n` of equation (I.1.4.2.1). -/
@[expose] def levelResidue (a : SimplexCategory) (n : ℕ) : (towerAt R ℓ a n).ring →+*
    (towerAt R ℓ a n).presentation.toAmbient.Bf (towerAt R ℓ a n).presentation.J ⧸
      (towerAt R ℓ a n).presentation.fractional.H n :=
  Ideal.Quotient.factor (((towerAt R ℓ a n).presentation.fractional.G_le_H (n + 1)).trans
    ((towerAt R ℓ a n).presentation.fractional.HSystem.anti n.le_succ))

/-- The component in `B^a_{V,n+1}` of an element of `lim_r B^a_{V,r}`. -/
@[expose] def levelCoordinate (a : SimplexCategory) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) : (towerAt R ℓ a n).ring :=
  limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a))
    (OrderDual.toDual n.succPNat) x

private theorem sw325_02_levelCoordinate_succ (a : SimplexCategory) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    (Index.ringMap (X := towerAt R ℓ a n) (Y := towerAt R ℓ a (n + 1))
      ⟨⟨𝟙 ℓ, Nat.succPNat_le_succPNat.mpr n.le_succ⟩, 𝟙 a⟩).hom (levelCoordinate R ℓ a (n + 1) x) =
      levelCoordinate R ℓ a n x := by
  let F := (Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj (ℓ, a)
  exact ConcreteCategory.congr_hom (limit.w F
    (homOfLE (Nat.succPNat_le_succPNat.mpr n.le_succ) :
      OrderDual.toDual (n + 1).succPNat ⟶ OrderDual.toDual n.succPNat)) x

private theorem sw325_02_levelCoordinate_smul (a : SimplexCategory) (n : ℕ) (c : Habiro)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    levelCoordinate R ℓ a n (c • x) = (towerAt R ℓ a n).scalar c * levelCoordinate R ℓ a n x := by
  refine (map_smul (limit.π ((Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))).obj
    (ℓ, a)) (OrderDual.toDual n.succPNat)).hom c x).trans ?_
  exact Algebra.smul_def (A := (towerAt R ℓ a n).algebra) c _

private theorem sw325_02_levelResidue_scalar (a : SimplexCategory) (n : ℕ) (c : Habiro) :
    levelResidue R ℓ a n ((towerAt R ℓ a n).scalar c) =
      (algebraMap Habiro (towerAt R ℓ a n).presentation.habiroEnvelope c).val n := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (proj (n + 1) c)
  have h1 : (towerAt R ℓ a n).scalar c = (towerAt R ℓ a n).scalarS s :=
    (towerAt R ℓ a n).scalar_of_proj hs.symm
  have h2 : c.val n = Ideal.Quotient.mk (habiroSystem.level n) s :=
    (proj_apply n c).symm.trans ((proj_compat c n.le_succ).symm.trans
      ((congrArg (Ideal.Quotient.factor (habiroSystem.anti n.le_succ)) hs.symm).trans
        (Ideal.Quotient.factor_mk _ _)))
  refine (congrArg (levelResidue R ℓ a n) h1).trans ?_
  exact (congrArg (Ideal.quotientMap _ _ _) h2).symm

/-- The map `lim_r B/G_r → lim_n B/H_n` on elements: the component in `B/H_n` is the residue of the
component in `B/G_{n+1}`. -/
@[expose] def stageValue (a : SimplexCategory)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    ((stage (R.obj ℓ.chart) ℓ.generators).blocks a.len).fractional.HSystem.limit :=
  ⟨fun n => levelResidue R ℓ a n (levelCoordinate R ℓ a n x),
    TauCeti.mem_ringTowerLimit.mpr fun n => by
      obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a (n + 1) x)
      have h1 := (sw325_02_levelCoordinate_succ R ℓ a n x).symm.trans ((congrArg (Index.ringMap
        (X := towerAt R ℓ a n) (Y := towerAt R ℓ a (n + 1)) ⟨⟨𝟙 ℓ, _⟩, 𝟙 a⟩).hom hy.symm).trans
          (Index.ringMap_precision ℓ a (Nat.succPNat_le_succPNat.mpr n.le_succ) y))
      exact (congrArg (((stage (R.obj ℓ.chart) ℓ.generators).blocks
        a.len).fractional.HSystem.step n) (congrArg (levelResidue R ℓ a (n + 1))
        hy.symm)).trans (congrArg (levelResidue R ℓ a n) h1).symm⟩

/-- The `ℋ`-linear map `lim_r B^a_{V,r} → 𝒟_ℋ(P_V(a), J_V(a))` given by `stageValue`. -/
@[expose] def stageComponent (a : SimplexCategory) :
    ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a ⟶ (labelNerve R ℓ).obj a :=
  ModuleCat.ofHom
    { toFun := stageValue R ℓ a
      map_add' := fun x y => Subtype.ext (funext fun n =>
        (congrArg (levelResidue R ℓ a n) (map_add _ x y)).trans (map_add _ _ _))
      map_smul' := fun c x => by
        refine Eq.trans (Subtype.ext (funext fun n => ?_))
          (Algebra.smul_def (A := (towerAt R ℓ a 0).presentation.habiroEnvelope) c
            (stageValue R ℓ a x)).symm
        refine (congrArg (levelResidue R ℓ a n) (sw325_02_levelCoordinate_smul R ℓ a n c x)).trans
          ((map_mul _ _ _).trans ?_)
        exact congrArg (· * levelResidue R ℓ a n (levelCoordinate R ℓ a n x))
          (sw325_02_levelResidue_scalar R ℓ a n c) }

private theorem sw325_02_labelMap_id (c : C) (V : generatingSets (R.obj c).obj)
    (h : ∀ x ∈ V.val, (R.map (𝟙 c)).hom.hom x ∈ V.val) (i : Fin V.val.card) :
    labelMap (R.map (𝟙 c)) V V h i = i := by
  have hx : (⟨(R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val, h _ (V.val.equivFin.symm i).2⟩ :
      V.val) = V.val.equivFin.symm i := by
    refine Subtype.ext ?_
    change (R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val = _
    rw [R.map_id]
    rfl
  exact (congrArg V.val.equivFin hx).trans (V.val.equivFin.apply_symm_apply i)

private theorem sw325_02_presentationMap_ext {n m : ℕ} {T T' : Type} [CommRing T]
    [Algebra (Polynomial ℤ) T] [CommRing T'] [Algebra (Polynomial ℤ) T'] {D : ToricPresentation n T}
    {E : ToricPresentation m T'} {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private def sw325_02_towerDegree {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ) :
    towerAt R ℓ b n ⟶ towerAt R ℓ a n := ⟨𝟙 _, θ⟩

private theorem sw325_02_towerDegree_spec {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (y : (towerAt R ℓ a n).presentation.toAmbient.Bf (towerAt R ℓ a n).presentation.J) :
    (Index.ringMap (sw325_02_towerDegree R ℓ θ n)).hom ((towerAt R ℓ a n).res y) =
      (towerAt R ℓ b n).res (ToricPresentation.fractionalMap
        (blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) y) := by
  obtain ⟨g, hg, hr⟩ := Index.ringMap_spec (sw325_02_towerDegree R ℓ θ n)
  have hl : Index.Hom.labels (sw325_02_towerDegree R ℓ θ n) =
      ToricPresentation.blockIndex θ.toOrderHom := by
    funext t
    exact congrArg (fun i => finProdFinEquiv (θ.toOrderHom (finProdFinEquiv.symm t).1, i))
      (sw325_02_labelMap_id R ℓ.chart ℓ.generators _ _)
  have he : g = blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom :=
    sw325_02_presentationMap_ext ((hg.trans (congrArg (fun l =>
      (MvPolynomial.rename l (R := Polynomial ℤ)).toRingHom) hl)).trans
        (blockPresentationMap_toRingHom _ _).symm)
  exact (hr y).trans (congrArg (fun g => (towerAt R ℓ b n).res
    (ToricPresentation.fractionalMap g y)) he)

private theorem sw325_02_levelCoordinate_map {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    levelCoordinate R ℓ b n (((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).map θ x) =
      (Index.ringMap (sw325_02_towerDegree R ℓ θ n)).hom (levelCoordinate R ℓ a n x) := by
  let F := Functor.curry.obj (ChartSite.levelModules (chartAlgebras R))
  have h1 : lim.map (F.map (X := (ℓ, a)) (Y := (ℓ, b)) (𝟙 ℓ, θ)) ≫
      limit.π (F.obj (ℓ, b)) (OrderDual.toDual n.succPNat) =
      limit.π (F.obj (ℓ, a)) (OrderDual.toDual n.succPNat) ≫
        (ChartSite.levelModules (chartAlgebras R)).map
          (Index.toTowerMap (sw325_02_towerDegree R ℓ θ n)) :=
    limMap_π _ _
  exact (ConcreteCategory.congr_hom h1 x).trans
    (chartAlgebras_map_apply (sw325_02_towerDegree R ℓ θ n) (levelCoordinate R ℓ a n x))

private theorem sw325_02_stageComponent_map {a b : SimplexCategory} (θ : a ⟶ b) (n : ℕ)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a)
    (y : (towerAt R ℓ a n).presentation.toAmbient.Bf (towerAt R ℓ a n).presentation.J)
    (hy : (towerAt R ℓ a n).res y = levelCoordinate R ℓ a n x) :
    ((ToricPresentation.habiroEnvelopeRingHom (blockPresentationMap
      (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) (stageValue R ℓ a x)).val n) =
      levelResidue R ℓ b n ((towerAt R ℓ b n).res (ToricPresentation.fractionalMap
        (blockPresentationMap (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) y)) :=
  congrArg (Ideal.quotientMap _ _ _) (congrArg (levelResidue R ℓ a n) hy.symm)

private theorem sw325_02_stageValue_map {a b : SimplexCategory} (θ : a ⟶ b)
    (x : ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).obj a) :
    stageValue R ℓ b (((ChartSite.completedLevels (chartAlgebras R)).obj ℓ).map θ x) =
      ToricPresentation.habiroEnvelopeRingHom (blockPresentationMap
        (stage (R.obj ℓ.chart) ℓ.generators) θ.toOrderHom) (stageValue R ℓ a x) := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨y, hy⟩ := Index.res_surjective _ (levelCoordinate R ℓ a n x)
  refine Eq.trans ?_ (sw325_02_stageComponent_map R ℓ θ n x y hy).symm
  exact congrArg (levelResidue R ℓ b n) ((sw325_02_levelCoordinate_map R ℓ θ n x).trans
    ((congrArg (Index.ringMap (sw325_02_towerDegree R ℓ θ n)).hom hy.symm).trans
      (sw325_02_towerDegree_spec R ℓ θ n y)))

/-- The maps `lim_r B^a_{V,r} → 𝒟_ℋ(P_V(a), J_V(a))` are compatible with the cosimplicial operators.
-/
@[expose] def chartStageMap :
    (ChartSite.completedLevels (chartAlgebras R)).obj ℓ ⟶ labelNerve R ℓ where
  app := stageComponent R ℓ
  naturality a b θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact sw325_02_stageValue_map R ℓ θ x

/-- The map from the cosimplicial module `a ↦ lim_r B^a_{V,r}` of a chart with generators `ℓ` to the
common nerve `E^•(A_V)` of equation (I.1.6.1.2): `stageComponent` followed by the inclusion of the
generating set into the filtered colimit. -/
@[expose] def chartNerveMap : (ChartSite.completedLevels (chartAlgebras R)).obj ℓ ⟶
    habiroNerve.obj (R.obj ℓ.chart) :=
  chartStageMap R ℓ ≫ Functor.whiskerRight
    (colimit.ι (stages habiroData (R.obj ℓ.chart)) ℓ.generators)
    (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro))

local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)

/-- The inclusion of the normalized cochains of degree `a` of a cosimplicial `ℋ`-module. -/
@[expose] def normalizedIncl (M : CosimplicialObject (ModuleCat.{0} Habiro)) (a : ℕ) :
    ModuleCat.of Habiro (ChartSite.cosimplicialNormSubmodule M a) ⟶ M.obj (.mk a) :=
  ModuleCat.ofHom (Submodule.subtype (ChartSite.cosimplicialNormSubmodule M a))

private theorem sw325_02_normalizedIncl_d (a : ℕ) :
    ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫
      normalizedIncl _ (a + 1) =
    normalizedIncl _ a ≫
      ((AltH).obj ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)).d a (a + 1) := by
  have h1 : ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫ normalizedIncl _ (a + 1) = normalizedIncl _ a ≫
        ModuleCat.ofHom (ChartSite.cosimplicialCofaceSum
          ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ) a) := by
    unfold ChartSite.normalizedCochains
    dsimp only [CochainComplex.of]
    rw [CochainComplex.of_d]
    rfl
  have h2 : ((AltH).obj ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)).d a (a + 1) =
      ModuleCat.ofHom (ChartSite.cosimplicialCofaceSum
          ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ) a) := by
    refine (CochainComplex.of_d _ (AlgebraicTopology.AlternatingCofaceMapComplex.objD
      ((ChartSite.completedLevels (chartAlgebras R)).obj ℓ)) a).trans (ModuleCat.hom_ext ?_)
    simp only [ChartSite.cosimplicialCofaceSum, AlgebraicTopology.AlternatingCofaceMapComplex.objD,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul, CosimplicialObject.δ, ModuleCat.hom_ofHom]
  exact h1.trans (congrArg (normalizedIncl _ a ≫ ·) h2.symm)

private theorem sw325_02_normalized_comm (a : ℕ) :
    ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).d a
      (a + 1)).app ℓ ≫
      normalizedIncl _ (a + 1) ≫ (chartNerveMap R ℓ).app (.mk (a + 1)) =
    normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a) ≫
      ((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).d a (a + 1) := by
  have h1 := ((AltH).map (chartNerveMap R ℓ)).comm a (a + 1)
  refine Eq.trans ?_ (congrArg (normalizedIncl _ a ≫ ·) h1.symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (chartNerveMap R ℓ).app (.mk (a + 1)))
    (sw325_02_normalizedIncl_d R ℓ a)).trans (Category.assoc _ _ _))

/-- The map of cochain complexes from the normalized cochains of `a ↦ lim_r B^a_{V,r}` to the
alternating complex of `E^•(A_V)`, in nonnegative degrees. -/
@[expose] def chartRestriction :
    (((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj.restriction
      upNat) ⟶ (AltH).obj (habiroNerve.obj (R.obj ℓ.chart)) where
  f a := ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).extendXIso
    upNat (i := a) rfl).hom.app ℓ ≫ normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    let N := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
    have h1 : ((N.extend upNat).d (i : ℤ) ((i + 1 : ℕ) : ℤ)).app ℓ ≫
        (N.extendXIso upNat (i := i + 1) rfl).hom.app ℓ =
        (N.extendXIso upNat (i := i) rfl).hom.app ℓ ≫ (N.d i (i + 1)).app ℓ := by
      have h2 : (N.extend upNat).d (i : ℤ) ((i + 1 : ℕ) : ℤ) = _ :=
        N.extend_d_eq upNat (i := i) (j := i + 1) rfl rfl
      rw [h2]
      simp only [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ normalizedIncl _ (i + 1) ≫
      (chartNerveMap R ℓ).app (.mk (i + 1))) h1)).symm)
    exact (Category.assoc _ _ _).trans ((congrArg ((N.extendXIso upNat (i := i) rfl).hom.app ℓ ≫ ·)
      ((Category.assoc _ _ _).trans (sw325_02_normalized_comm R ℓ i).symm)).trans
        (Category.assoc _ _ _).symm)

private theorem sw325_02_hasLift : (upNat).HasLift (chartRestriction R ℓ) := by
  intro j hj i' hi'
  have h0 : IsZero (((ChartSite.normalizedCochains (ChartSite.completedLevels
      (chartAlgebras R))).extend upNat).X i') :=
    HomologicalComplex.isZero_extend_X _ _ i' fun i hi => hj.2 i (hi ▸ hi')
  exact (h0.obj ℓ).eq_of_src _ _

/-- The map of `chartRestriction` on the complexes extended by zero to negative degrees. Its source
is the value at `ℓ` of the diagram of complexes computing the cohomology of the site. -/
@[expose] def chartCochainMap :
    ((ChartSite.complexAt Habiro ℓ).obj (ChartSite.cechDiagram (chartAlgebras R))).obj ⟶
      ((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extend upNat :=
  (upNat).liftExtend (chartRestriction R ℓ) (by exact sw325_02_hasLift R ℓ)

/-- Characterization of `chartCochainMap`: in degree `a` it is the inclusion of the normalized
cochains followed by `chartNerveMap`. -/
theorem chartCochainMap_f (a : ℕ) :
    (chartCochainMap R ℓ).f a ≫
        (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso upNat (i := a) rfl).hom =
      ((ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))).extendXIso
        upNat (i := a) rfl).hom.app ℓ ≫ normalizedIncl _ a ≫ (chartNerveMap R ℓ).app (.mk a) := by
  have h1 := (upNat).liftExtend_f (chartRestriction R ℓ) (sw325_02_hasLift R ℓ) (i := a) rfl
  refine (congrArg (· ≫ (((AltH).obj (habiroNerve.obj (R.obj ℓ.chart))).extendXIso
    upNat (i := a) rfl).hom) h1).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))).trans ?_)
  exact Category.id_comp _

/-- The value at the chart with generators `ℓ` of a class in the derived limit of the complexes
`Tot(lim_r B^•_{V,r})` over all charts with generators, in the complex of the nerve `E^•(A_V)`. -/
@[expose] def chartProjection :
    DerivedCategory.Plus.ι.obj ((ChartSite.derivedLimit Habiro (Label R)).obj
      (DerivedCategory.Plus.Q.obj (ChartSite.cechDiagram (chartAlgebras R)))) ⟶
      uncompleted.obj (R.obj ℓ.chart) :=
  DerivedCategory.Plus.ι.map (ChartSite.derivedLimitAt Habiro
    (ChartSite.cechDiagram (chartAlgebras R)) ℓ) ≫ DerivedCategory.Q.map (chartCochainMap R ℓ)

end Stage

section Scalars

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "resT" => ModuleCat.restrictScalars taylor
local notation "coresT" => ModuleCat.coextendScalars taylor

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)

/-- Restriction of scalars along the Taylor homomorphism `ℋ → Ŝ` carries sheaves to sheaves. -/
theorem hasSheafCompose_restrictTaylor : J.HasSheafCompose resT :=
  letI : PreservesLimitsOfSize.{0, 1} resT :=
    (ModuleCat.extendRestrictScalarsAdj.{0} taylor).rightAdjoint_preservesLimits
  ⟨fun P hP => Presheaf.isSheaf_comp_of_isSheaf _ P _ hP⟩

/-- Coextension of scalars `M ↦ Hom_ℋ(Ŝ, M)` carries sheaves to sheaves. -/
theorem hasSheafCompose_coextendTaylor : J.HasSheafCompose coresT :=
  letI : PreservesLimitsOfSize.{0, 1} coresT :=
    (ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} taylor).rightAdjoint_preservesLimits
  ⟨fun P hP => Presheaf.isSheaf_comp_of_isSheaf _ P _ hP⟩

attribute [local instance] hasSheafCompose_restrictTaylor hasSheafCompose_coextendTaylor

/-- Restriction of scalars from `Ŝ` to `ℋ` on sheaves. -/
@[expose] def restrictTaylorSheaf : Sheaf J (ModuleCat.{0} Sh) ⥤ Sheaf J (ModuleCat.{0} Habiro) :=
  sheafCompose J resT

/-- Coextension of scalars `F ↦ Hom_ℋ(Ŝ, F)` on sheaves of `ℋ`-modules. -/
@[expose] def coextendTaylorSheaf : Sheaf J (ModuleCat.{0} Habiro) ⥤ Sheaf J (ModuleCat.{0} Sh) :=
  sheafCompose J coresT

/-- Restriction of scalars on sheaves is additive. -/
instance instAdditiveRestrictTaylorSheaf : (restrictTaylorSheaf J).Additive where

/-- Restriction of scalars on sheaves is left adjoint to coextension. The counit `Hom_ℋ(Ŝ, F) → F`
is evaluation at `1`. -/
@[expose] def restrictCoextendTaylorAdj : restrictTaylorSheaf J ⊣ coextendTaylorSheaf J :=
  ((ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} taylor).whiskerRight Cᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _) (Iso.refl _) (Iso.refl _)

/-- Restriction of scalars from `Ŝ` to `ℋ` on sheaves commutes with limits. -/
theorem restrictTaylorSheaf_preservesLimits :
    PreservesLimitsOfSize.{0, 0} (restrictTaylorSheaf J) := by
  have h : PreservesLimitsOfSize.{0, 0} (restrictTaylorSheaf J ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0} (sheafToPresheaf J (ModuleCat.{0} Sh) ⋙
      (Functor.whiskeringRight _ _ _).obj resT))
  exact preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf _ (ModuleCat.{0} Habiro))

/-- Restriction of scalars from `Ŝ` to `ℋ` on sheaves is exact. -/
theorem restrictTaylorSheaf_preservesHomology : (restrictTaylorSheaf J).PreservesHomology := by
  have := restrictTaylorSheaf_preservesLimits J
  have : PreservesColimitsOfSize.{0, 0} (restrictTaylorSheaf J) :=
    (restrictCoextendTaylorAdj J).leftAdjoint_preservesColimits
  have := PreservesLimitsOfSize.preservesFiniteLimits (restrictTaylorSheaf J)
  have := PreservesColimitsOfSize.preservesFiniteColimits (restrictTaylorSheaf J)
  infer_instance

attribute [local instance] restrictTaylorSheaf_preservesHomology

/-- Global sections commute with restriction of scalars from `Ŝ` to `ℋ`. -/
@[expose] def sectionsRestrictTaylor : ChartSite.globalSections Sh J ⋙ resT ⟶
    restrictTaylorSheaf J ⋙ ChartSite.globalSections Habiro J where
  app F := limit.post F.obj resT
  naturality F G t := by
    refine limit.hom_ext fun j => ?_
    have h1 : (resT).map (lim.map t.hom) ≫ limit.post G.obj resT ≫ limit.π (G.obj ⋙ resT) j =
        (resT).map (limit.π F.obj j) ≫ (resT).map (t.hom.app j) :=
      (congrArg ((resT).map (lim.map t.hom) ≫ ·) (limit.post_π G.obj resT j)).trans
        (((resT).map_comp _ _).symm.trans ((congrArg (resT).map (limMap_π _ _)).trans
          ((resT).map_comp _ _)))
    have h2 : limit.post F.obj resT ≫ lim.map (Functor.whiskerRight t.hom resT) ≫
        limit.π (G.obj ⋙ resT) j = (resT).map (limit.π F.obj j) ≫ (resT).map (t.hom.app j) :=
      (congrArg (limit.post F.obj resT ≫ ·) (limMap_π _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (resT).map (t.hom.app j)) (limit.post_π F.obj resT j)))
    exact (Category.assoc _ _ _).trans (h1.trans (h2.symm.trans (Category.assoc _ _ _).symm))

/-- For a sheaf `F` of `Ŝ`-modules the map from `RΓ(F)`, computed over `Ŝ` and then restricted to
`ℋ`, to `RΓ` of the underlying sheaf of `ℋ`-modules. -/
@[expose] def restrictTaylorComparison (F : Sheaf J (ModuleCat.{0} Sh)) :
    (resT).mapDerivedCategoryPlus.obj ((ChartSite.derivedGlobalSections Sh J).obj
        (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero F))) ⟶
      (ChartSite.derivedGlobalSections Habiro J).obj
        (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero ((restrictTaylorSheaf J).obj F))) :=
  (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus resT).inv.app _ ≫
    (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (ChartSite.globalSections Sh J) resT
      (fun _ _ => Functor.rightAcyclic_of_exact _ _)).inv.app _ ≫
    objectComparison (sectionsRestrictTaylor J) F

section ComparisonIso

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- Test a resolution after applying a conservative change of coefficients.
private theorem sw340_n01_unit {B D E G : Type*} [Category* B] [Category* D] [Category* E]
    [Category* G] [Abelian B] [Abelian D] [Abelian E] [Abelian G]
    [EnoughInjectives B] [EnoughInjectives D]
    (Γ : B ⥤ E) (Γ' : D ⥤ G) (V : B ⥤ D) (U : E ⥤ G)
    [Γ.Additive] [Γ'.Additive] [V.Additive] [U.Additive]
    [V.PreservesHomology] [U.PreservesHomology] [U.ReflectsIsomorphisms]
    (e : Γ ⋙ U ≅ V ⋙ Γ') (hv : ∀ I, Injective I → Injective (V.obj I))
    (K : CochainComplex.Plus B) (hk : ∀ n, Injective (V.obj (K.obj.X n))) :
    IsIso (Γ.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism B).RightResolution K))
  have hq : QuasiIso r.w.hom := r.hw
  have h₁ : IsIso (DerivedCategory.Plus.Q.map r.w) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ r.hw
  have h₂ : QuasiIso ((Γ.mapHomologicalComplex (.up ℤ)).map r.w.hom) := by
    apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ U).mp
    let a := NatIso.mapHomologicalComplex e (.up ℤ)
    have h₃ := Γ'.quasiIso_mapHomologicalComplex_of_rightAcyclic
      ((V.mapHomologicalComplex (.up ℤ)).map r.w.hom)
      (V.mapCochainComplexPlus.obj K).property
      (V.mapCochainComplexPlus.obj
        ((CochainComplex.Plus.localizerMorphism B).functor.obj r.X₁)).property
      (fun n => @Functor.rightAcyclic_of_injective _ _ _ _ _ _ _ _ _ Γ' _ _ _ (hk n))
      (fun n => @Functor.rightAcyclic_of_injective _ _ _ _ _ _ _ _ _ Γ' _ _ _
        (hv _ (r.X₁.obj.X n).property))
    exact (quasiIso_iff_of_arrow_mk_iso
      (((Γ ⋙ U).mapHomologicalComplex (.up ℤ)).map r.w.hom)
      (((V ⋙ Γ').mapHomologicalComplex (.up ℤ)).map r.w.hom)
      (CategoryTheory.Arrow.isoMk (a.app _) (a.app _) (a.hom.naturality r.w.hom).symm)).mpr h₃
  have h₃ : IsIso (DerivedCategory.Plus.Q.map (Γ.mapCochainComplexPlus.map r.w)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso E) _ h₂
  have h₄ : IsIso (Γ.rightDerivedFunctorPlusUnit.app
      ((CochainComplex.Plus.localizerMorphism B).functor.obj r.X₁)) :=
    inferInstanceAs (IsIso (Γ.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι B).mapCochainComplexPlus.obj r.X₁)))
  have h₅ : IsIso (Γ.rightDerivedFunctorPlusUnit.app K ≫
      Γ.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map r.w)) :=
    (congrArg IsIso (Γ.rightDerivedFunctorPlusUnit.naturality r.w)).mp
      (IsIso.comp_isIso' h₃ h₄)
  exact IsIso.of_isIso_comp_right _ (Γ.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map r.w))

-- The comparison unit is invertible on complexes of injectives, so it also
-- exhibits the composite as a right derived functor.
private theorem sw340_n01_object {B D E : Type*} [Category* B] [Category* D] [Category* E]
    [Abelian B] [Abelian D] [Abelian E] [EnoughInjectives B] [EnoughInjectives D]
    {Γ : B ⥤ E} {P : B ⥤ D} {Γ' : D ⥤ E} [Γ.Additive] [P.Additive] [Γ'.Additive]
    [P.PreservesHomology] (α : Γ ⟶ P ⋙ Γ') [IsIso α]
    (h : ∀ K : CochainComplex.Plus B, (∀ n, Injective (K.obj.X n)) →
      IsIso (Γ'.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj K)))
    (F : B) : IsIso (objectComparison α F) := by
  have hd : IsIso (derivedComparison α) := by
    apply (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _
      Γ.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso B) _ (comparisonUnit α)).mp
    have hΓ := CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus Γ
    apply hΓ.isRightDerivedFunctor_of_isIso
    intro I
    let K := (CochainComplex.Plus.localizerMorphism B).functor.obj I
    have hi : IsIso ((NatTrans.mapCochainComplexPlus α).app K) :=
      (ObjectProperty.isoMk _ (X := Γ.mapCochainComplexPlus.obj K)
        (Y := (P ⋙ Γ').mapCochainComplexPlus.obj K)
        ((NatIso.mapHomologicalComplex (asIso α) (.up ℤ)).app K.obj)).isIso_hom
    have hp := ChartSite.isIso_rightDerivedUnit_of_exact P K
    exact IsIso.comp_isIso'
      (DerivedCategory.Plus.Q.map_isIso ((NatTrans.mapCochainComplexPlus α).app K))
      (IsIso.comp_isIso' (h K fun n => (I.obj.X n).property)
        (Γ'.rightDerivedFunctorPlus.map_isIso (P.rightDerivedFunctorPlusUnit.app K)))
  let K := ChartSite.inDegreeZero F
  have hp := ChartSite.isIso_rightDerivedUnit_of_exact P K
  let s := ObjectProperty.isoMk _ (X := P.mapCochainComplexPlus.obj K)
    (Y := ChartSite.inDegreeZero (P.obj F))
    ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).app F)
  exact IsIso.comp_isIso' (IsIso.comp_isIso'
    (NatIso.isIso_app_of_isIso (derivedComparison α) (DerivedCategory.Plus.Q.obj K))
    (Γ'.rightDerivedFunctorPlus.map_isIso (inv (P.rightDerivedFunctorPlusUnit.app K))))
    (Γ'.rightDerivedFunctorPlus.map_isIso (DerivedCategory.Plus.Q.map s.hom))

end ComparisonIso

section Forget

-- As in RelativeSheafBridge.flat_habiro, test torsion on each polynomial quotient.
private theorem sw340_n01_a_dvd (r : ℕ) {n : ℤ} (hn : n ≠ 0)
    (w : Polynomial ℤ) (hw : a r ∣ n • w) : a r ∣ w := by
  induction r generalizing w with
  | zero => rw [a, Finset.prod_range_zero]; exact one_dvd w
  | succ r ih =>
    have ha : a r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      sub_ne_zero.mpr fun h0 => Nat.succ_ne_zero i
        (by simpa using (congrArg Polynomial.natDegree h0).symm)
    rw [a_succ] at hw ⊢
    obtain ⟨v, rfl⟩ := ih w ((Dvd.intro _ rfl).trans hw)
    rw [← mul_smul_comm, mul_dvd_mul_iff_left ha] at hw
    refine mul_dvd_mul_left _ ?_
    have hm := Polynomial.monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero r)
    rw [← neg_sub, neg_dvd, ← map_one Polynomial.C] at hw ⊢
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm] at hw ⊢
    rw [Polynomial.smul_modByMonic] at hw
    exact (smul_eq_zero.mp hw).resolve_left hn

/-- Habiro's ring is flat over `ℤ`: each `a_r` is a unit multiple of a monic polynomial. -/
private theorem sw340_n01_flat_habiro : (algebraMap ℤ Habiro).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  have : Module.IsTorsionFree ℤ Habiro := ⟨fun n hn => by
    refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun x hx => ?_
    apply Subtype.ext
    funext r
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (proj r x)
    have h₁ : proj r (n • x) = 0 := (congrArg (proj r) hx).trans (map_zero _)
    rw [map_zsmul, ← hw, ← map_zsmul] at h₁
    have h₂ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h₁)
    refine (proj_apply r x).symm.trans (Eq.trans ?_
      ((map_zero (proj r)).symm.trans (proj_apply r 0)))
    exact hw.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (sw340_n01_a_dvd r hn.ne_zero w h₂)))⟩
  infer_instance

private theorem sw340_n01_injective {R : Type} [CommRing R] (ι : ℤ →+* R)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{0} ι)] (hι : ι.Flat)
    (I : Sheaf J (ModuleCat.{0} R)) (hI : Injective I) :
    Injective ((sheafCompose J (ModuleCat.restrictScalars.{0} ι)).obj I) := by
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} ι hι
  have : (Sheaf.composeAndSheafify J
      (ModuleCat.extendScalars.{0,0,0} ι)).PreservesMonomorphisms := by
    unfold Sheaf.composeAndSheafify
    infer_instance
  exact (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj ι)).map_injective I hI

private theorem sw340_n01_flat : (taylor.comp (algebraMap ℤ Habiro)).Flat := by
  have hf : ((algebraMap (Polynomial ℤ) Sh).comp (algebraMap ℤ (Polynomial ℤ))).Flat :=
    RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
      (RingHom.flat_algebraMap_iff.mpr (AdicCompletion.flat_of_isNoetherian _))
  rwa [RingHom.ext_int ((algebraMap (Polynomial ℤ) Sh).comp (algebraMap ℤ (Polynomial ℤ)))
    (taylor.comp (algebraMap ℤ Habiro))] at hf

-- Both coefficient rings are flat over ℤ. Once we forget to ℤ, the
-- restricted complex is again termwise injective.
private theorem sw340_n01_restrictedUnit (K : CochainComplex.Plus (Sheaf J (ModuleCat.{0} Sh)))
    (hk : ∀ n, Injective (K.obj.X n)) :
    IsIso ((ChartSite.globalSections Habiro J).rightDerivedFunctorPlusUnit.app
      ((restrictTaylorSheaf J).mapCochainComplexPlus.obj K)) := by
  let ι := algebraMap ℤ Habiro
  let U := ModuleCat.restrictScalars.{0} ι
  have : PreservesLimitsOfSize.{0,1} U :=
    (ModuleCat.extendRestrictScalarsAdj.{0} ι).rightAdjoint_preservesLimits
  have : J.HasSheafCompose U := ⟨fun P hP => Presheaf.isSheaf_comp_of_isSheaf _ P _ hP⟩
  let V := sheafCompose J U
  have : V.IsRightAdjoint := (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj ι)).isRightAdjoint
  have : V.IsLeftAdjoint := by
    let e := asIso (sheafificationAdjunction J (ModuleCat.{0} ℤ)).counit
    exact Functor.isLeftAdjoint_of_iso (F := Sheaf.composeAndSheafify J U)
      (Functor.isoWhiskerLeft V e ≪≫ Functor.rightUnitor _)
  have : V.Additive := Functor.additive_of_preserves_binary_products _
  let e : ChartSite.globalSections Habiro J ⋙ U ≅ V ⋙ ChartSite.globalSections ℤ J :=
    Functor.isoWhiskerLeft (sheafToPresheaf J _) (preservesLimitNatIso U (J := Cᵒᵖ))
  refine sw340_n01_unit _ _ V U e
    (sw340_n01_injective J ι sw340_n01_flat_habiro) _ fun n => ?_
  have : PreservesLimitsOfSize.{0,1} (ModuleCat.restrictScalars.{0} (taylor.comp ι)) :=
    (ModuleCat.extendRestrictScalarsAdj.{0} _).rightAdjoint_preservesLimits
  have : J.HasSheafCompose (ModuleCat.restrictScalars.{0} (taylor.comp ι)) :=
    ⟨fun P hP => Presheaf.isSheaf_comp_of_isSheaf _ P _ hP⟩
  let a := Functor.isoWhiskerLeft (K.obj.X n).obj (ModuleCat.restrictScalarsComp.{0} ι taylor) ≪≫
    (Functor.associator (K.obj.X n).obj resT U).symm
  let b := (fullyFaithfulSheafToPresheaf J (ModuleCat.{0} ℤ)).preimageIso
    (X := (sheafCompose J (ModuleCat.restrictScalars.{0} (taylor.comp ι))).obj (K.obj.X n))
    (Y := V.obj ((restrictTaylorSheaf J).obj (K.obj.X n))) a
  exact Injective.of_iso b (sw340_n01_injective J _ sw340_n01_flat _ (hk n))

end Forget

/-- The cohomology of a sheaf of `Ŝ`-modules does not change on restriction of scalars to `ℋ`
([Stacks, Tag 03FD] for the change of rings `ℋ → Ŝ`: an injective sheaf of `Ŝ`-modules is acyclic
for global sections of sheaves of `ℋ`-modules). -/
theorem restrictTaylorComparison_isIso (F : Sheaf J (ModuleCat.{0} Sh)) :
    IsIso (restrictTaylorComparison J F) := by
  have : PreservesLimitsOfSize.{0, 1} resT :=
    (ModuleCat.extendRestrictScalarsAdj.{0} taylor).rightAdjoint_preservesLimits
  have : IsIso (sectionsRestrictTaylor J) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun G => inferInstanceAs (IsIso (limit.post G.obj resT))
  have h₁ := sw340_n01_object (sectionsRestrictTaylor J) (sw340_n01_restrictedUnit J) F
  let K := DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero F)
  exact IsIso.comp_isIso'
    (NatIso.inv_app_isIso (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus resT)
      ((ChartSite.globalSections Sh J).rightDerivedFunctorPlus.obj K))
    (IsIso.comp_isIso' (NatIso.inv_app_isIso
      (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (ChartSite.globalSections Sh J) resT
        (fun _ _ => Functor.rightAcyclic_of_exact _ _)) K) h₁)

section Evaluation

private theorem sw325_02_approx (m : ℕ) (s : Sh) :
    ∃ a b, s = taylor a + taylor (algebraMap (Polynomial ℤ) Habiro (h ^ m)) * b := by
  obtain ⟨x, hx⟩ := Scholze.PrimeAction.approx (Ideal.span {h})
    (Submodule.fg_span_singleton h) s m
  rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨algebraMap (Polynomial ℤ) Habiro x, y, ?_⟩
  rw [taylor_algebraMap, taylor_algebraMap]
  exact sub_eq_iff_eq_add'.mp hy

private theorem sw325_02_common_quotient {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : Sh →+* Habiro ⧸ Ideal.span {algebraMap (Polynomial ℤ) Habiro (h ^ m)},
      q.comp taylor = Ideal.Quotient.mk _ := by
  let J := Ideal.span {algebraMap (Polynomial ℤ) Habiro (h ^ m)}
  let π := Ideal.Quotient.mk J
  have hπ : π (algebraMap (Polynomial ℤ) Habiro (h ^ m)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hle : Ideal.span {h} ^ m ≤ RingHom.ker (π.comp (algebraMap (Polynomial ℤ) Habiro)) := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hπ))
  obtain ⟨q, hq⟩ := Scholze.PrimeAction.extend_quotient _ _ hle
  have he (x : Polynomial ℤ) : q (taylor (algebraMap (Polynomial ℤ) Habiro x)) =
      π (algebraMap (Polynomial ℤ) Habiro x) := by
    rw [taylor_algebraMap]
    exact hq x
  refine ⟨q, RingHom.ext fun x => ?_⟩
  obtain ⟨z, hz⟩ := (quotient_bijective isTaylorOrCyclotomic_h hm).surjective (π x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.quotientMap_mk] at hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hz)
  change q (taylor x) = π x
  have H := congrArg (q.comp taylor) hb
  simp only [map_sub, map_mul, RingHom.comp_apply, he, hπ, zero_mul] at H
  exact (sub_eq_zero.mp H).symm.trans hz

/-- Approximation in Ŝ by Habiro scalars, at each precision. -/
public theorem taylor_representative (n : ℕ) (s : Sh) :
    ∃ a b, s = taylor a + taylor (algebraMap (Polynomial ℤ) Habiro (h ^ n)) * b :=
  sw325_02_approx n s

/-- The reverse map on scalar rings at positive precision, with
its prescribed restriction to the original Habiro ring. -/
public theorem taylor_residue {m : ℕ} (hm : 1 ≤ m) :
    ∃ q : Sh →+* Habiro ⧸ Ideal.span {algebraMap (Polynomial ℤ) Habiro (h ^ m)},
      q.comp taylor = Ideal.Quotient.mk _ :=
  sw325_02_common_quotient hm

private theorem sw325_02_counit_isIso (N : ModuleCat.{0} Habiro) {m : ℕ} (hm : 1 ≤ m)
    (hN : ∀ n : N, algebraMap (Polynomial ℤ) Habiro (h ^ m) • n = 0) :
    IsIso ((ModuleCat.restrictCoextendScalarsAdj.{0, 0, 0} taylor).counit.app N) := by
  obtain ⟨q, hq⟩ := sw325_02_common_quotient hm
  let c := algebraMap (Polynomial ℤ) Habiro (h ^ m)
  have hs (L : (ModuleCat.restrictScalars taylor).obj (ModuleCat.of Sh Sh) →ₗ[Habiro] N)
      (a : Habiro) (x : Sh) : L (taylor a * x : Sh) = a • L x := L.map_smul a x
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro φ ψ hφ
    apply (ModuleCat.CoextendScalars.equiv taylor N).injective
    apply LinearMap.ext
    intro x
    obtain ⟨a, b, rfl⟩ := sw325_02_approx m x
    have key (L : (ModuleCat.restrictScalars taylor).obj (ModuleCat.of Sh Sh) →ₗ[Habiro] N) :
        L (taylor a + taylor c * b : Sh) = a • L (1 : Sh) := by
      have h1 := hs L a 1
      rw [mul_one] at h1
      exact (L.map_add (taylor a) (taylor c * b)).trans (by rw [h1, hs, hN, add_zero])
    exact (key _).trans ((congrArg (a • ·) hφ).trans (key _).symm)
  · intro n
    let l : Habiro ⧸ Ideal.span {c} →ₗ[Habiro] N :=
      Submodule.liftQ (Ideal.span {c}) (LinearMap.toSpanSingleton Habiro N n)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hN n)))
    let L : (ModuleCat.restrictScalars taylor).obj (ModuleCat.of Sh Sh) →ₗ[Habiro] N :=
      { toFun := fun x => l (q x)
        map_add' := fun x y => (congrArg l (q.map_add x y)).trans (l.map_add _ _)
        map_smul' := fun a (x : Sh) => by
          have h1 : q (taylor a * x) = a • q x := by
            rw [map_mul]
            exact (congrArg (· * q x) (RingHom.congr_fun hq a)).trans
              (Algebra.smul_def a (q x)).symm
          exact (congrArg l h1).trans (l.map_smul a (q x)) }
    refine ⟨(ModuleCat.CoextendScalars.equiv taylor N).symm L, ?_⟩
    have h1 : L (1 : Sh) = n :=
      (congrArg l (map_one q)).trans (one_smul Habiro n)
    exact h1

variable {X : Descent.smoothSchemes.FullSubcategory}

private theorem sw325_02_quotient_counit (s : ℕ) :
    IsIso ((restrictCoextendTaylorAdj (topology X)).counit.app (quotientSheaf X s)) := by
  have hz : (algebraMap (Polynomial ℤ) Habiro h ^ s) • 𝟙 (quotientSheaf X s) = 0 := by
    have : Epi (quotientProjection X s) := inferInstanceAs (Epi (cokernel.π _))
    apply (cancel_epi (quotientProjection X s)).mp
    rw [Linear.comp_smul, Category.comp_id, comp_zero]
    have h1 := hPowMul_quotientProjection X s
    rwa [hPowMul, Linear.smul_comp, Category.id_comp] at h1
  have hW (W : (CrisQ X)ᵒᵖ) (n : (quotientSheaf X s).obj.obj W) :
      algebraMap (Polynomial ℤ) Habiro (h ^ (s + 1)) • n = 0 := by
    have h1 : (algebraMap (Polynomial ℤ) Habiro h ^ s) • n = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app W) hz) n
    rw [map_pow, pow_succ', mul_smul, h1, smul_zero]
  have h2 : ∀ W : (CrisQ X)ᵒᵖ, IsIso (((sheafToPresheaf _ _).map
      ((restrictCoextendTaylorAdj (topology X)).counit.app (quotientSheaf X s))).app W) := fun W =>
    sw325_02_counit_isIso _ (Nat.le_add_left 1 s) (hW W)
  have := NatIso.isIso_of_isIso_app ((sheafToPresheaf _ _).map
      ((restrictCoextendTaylorAdj (topology X)).counit.app (quotientSheaf X s)))
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

private theorem sw325_02_isIso_app_limit {K C D : Type*} [Category* K] [Category* C] [Category* D]
    {F G : C ⥤ D} (α : F ⟶ G) (T : K ⥤ C) [HasLimit T] [PreservesLimit T F] [PreservesLimit T G]
    (h : ∀ k, IsIso (α.app (T.obj k))) : IsIso (α.app (limit T)) := by
  have hi : IsIso (Functor.whiskerLeft T α) :=
    (NatTrans.isIso_iff_isIso_app _).mpr h
  let e := IsLimit.conePointsIsoOfNatIso (isLimitOfPreserves F (limit.isLimit T))
    (isLimitOfPreserves G (limit.isLimit T)) (asIso (Functor.whiskerLeft T α))
  have he : α.app (limit T) = e.hom := by
    refine (isLimitOfPreserves G (limit.isLimit T)).hom_ext fun k => ?_
    exact (α.naturality (limit.π T k)).symm.trans
      (IsLimit.conePointsIsoOfNatIso_hom_comp (isLimitOfPreserves F (limit.isLimit T))
        (isLimitOfPreserves G (limit.isLimit T)) (asIso (Functor.whiskerLeft T α)) k).symm
  rw [he]
  infer_instance

end Evaluation

section Completed

variable (X : Descent.smoothSchemes.FullSubcategory)

/-- Paper: Complete Equation (I.3.2.1.1), p. 83, and Theorem I.3.5.1.1, p. 98 ("over `Ŝ = ℤ[[h]]`").
The completed structure sheaf `Ô_{q,X}` as a sheaf of `Ŝ`-modules on `Cris_q(X)`.

We take the sheaf `W ↦ Hom_ℋ(Ŝ, Ô_{q,X}(W))` with `Ô_{q,X} = lim_s O_{q,X}/h^s`. Evaluation at `1`
identifies it with `Ô_{q,X}` by `completedSheafEval_isIso`. This is the only `Ŝ`-module structure
extending that over `ℋ`, as each `O_{q,X}/h^s` is killed by `h^s` and `ℋ/h^s = Ŝ/h^s`. -/
@[expose] def completedSheafTaylor : Sheaf (topology X) (ModuleCat.{0} Sh) :=
  (coextendTaylorSheaf (topology X)).obj (completedSheaf X)

/-- Evaluation at `1 ∈ Ŝ`, from the sheaf of `ℋ`-modules underlying `completedSheafTaylor X` to the
completed structure sheaf `Ô_{q,X}`. -/
@[expose] def completedSheafEval :
    (restrictTaylorSheaf (topology X)).obj (completedSheafTaylor X) ⟶ completedSheaf X :=
  (restrictCoextendTaylorAdj (topology X)).counit.app (completedSheaf X)

/-- Paper: Complete Equation (I.3.2.1.1), p. 83. The sheaf of `ℋ`-modules underlying
`completedSheafTaylor X` is the completed structure sheaf `Ô_{q,X} = lim_s O_{q,X}/h^s`. -/
theorem completedSheafEval_isIso : IsIso (completedSheafEval X) := by
  have h1 := restrictTaylorSheaf_preservesLimits (topology X)
  have h2 : PreservesLimitsOfSize.{0, 0} (coextendTaylorSheaf (topology X)) :=
    (restrictCoextendTaylorAdj (topology X)).rightAdjoint_preservesLimits
  exact sw325_02_isIso_app_limit (restrictCoextendTaylorAdj (topology X)).counit (quotientTower X)
    fun s => sw325_02_quotient_counit s.unop

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. `RΓ(Cris_q(X), Ô_{q,X})` in the derived category of
`Ŝ`-modules: the right derived functor of global sections on sheaves of `Ŝ`-modules on the site
`CrisQ X`, applied to `Ô_{q,X}`. -/
@[expose] def completedCohomology : DerivedCategory.Plus (ModuleCat.{0} Sh) :=
  (ChartSite.derivedGlobalSections Sh (topology X)).obj
    (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero (completedSheafTaylor X)))

/-- The map from `RΓ(Cris_q(X), Ô_{q,X})` over `Ŝ`, restricted to `ℋ`, to the cohomology
`completedSiteCohomology X` of `Ô_{q,X}` as a sheaf of `ℋ`-modules. -/
@[expose] def completedCohomologyRestrict :
    (resT).mapDerivedCategoryPlus.obj (completedCohomology X) ⟶ completedSiteCohomology X :=
  restrictTaylorComparison (topology X) (completedSheafTaylor X) ≫
    (ChartSite.derivedGlobalSections Habiro (topology X)).map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        ((CochainComplex.singleFunctor (Sheaf (topology X) (ModuleCat.{0} Habiro)) 0).map
          (completedSheafEval X))))

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Restriction to `ℋ` of the cohomology over `Ŝ`
gives the cohomology `completedSiteCohomology X` of the completed structure sheaf. -/
theorem completedCohomologyRestrict_isIso : IsIso (completedCohomologyRestrict X) := by
  have h1 := restrictTaylorComparison_isIso (topology X) (completedSheafTaylor X)
  have h2 := completedSheafEval_isIso X
  let u := (CochainComplex.singleFunctor (Sheaf (topology X) (ModuleCat.{0} Habiro)) 0).map
    (completedSheafEval X)
  have hu : IsIso u := Functor.map_isIso _ _
  have h3 := (ObjectProperty.isoMk _
    (X := ChartSite.inDegreeZero ((restrictTaylorSheaf (topology X)).obj (completedSheafTaylor X)))
    (Y := ChartSite.inDegreeZero (completedSheaf X)) (@asIso _ _ _ _ u hu)).isIso_hom
  have h4 := (ChartSite.derivedGlobalSections Habiro (topology X)).map_isIso
    (DerivedCategory.Plus.Q.map (ObjectProperty.isoMk _
    (X := ChartSite.inDegreeZero ((restrictTaylorSheaf (topology X)).obj (completedSheafTaylor X)))
    (Y := ChartSite.inDegreeZero (completedSheaf X)) (@asIso _ _ _ _ u hu)).hom)
  exact IsIso.comp_isIso' h1 h4

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The map `RΓ(Cris_q(X), O_{q,X}) → RΓ(Cris_q(X),
Ô_{q,X})` induced by `O_{q,X} → Ô_{q,X}`, with the target over `Ŝ`. -/
@[expose] def completionTaylorMap :
    DerivedCategory.Plus.ι.obj (cohomology X) ⟶
      (resT).mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj (completedCohomology X)) :=
  DerivedCategory.Plus.ι.map (completionMap X ≫
    @inv _ _ _ _ (completedCohomologyRestrict X) (completedCohomologyRestrict_isIso X))

/-- Characterization of `completionTaylorMap X`: over `ℋ` it is the map `completionMap X` induced by
`O_{q,X} → Ô_{q,X}`. -/
theorem completionTaylorMap_restrict :
    completionTaylorMap X ≫ DerivedCategory.Plus.ι.map (completedCohomologyRestrict X) =
      DerivedCategory.Plus.ι.map (completionMap X) := by
  have := completedCohomologyRestrict_isIso X
  refine (DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    (congrArg DerivedCategory.Plus.ι.map ?_)
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84 ("derived sections commute with limits").
`RΓ(Cris_q(X), Ô_{q,X})` is derived `h`-complete over `Ŝ`. -/
theorem completedCohomology_complete :
    IsDerivedComplete (Ideal.span {algebraMap (Polynomial ℤ) Sh h})
      (DerivedCategory.Plus.ι.obj (completedCohomology X)) := by
  have := completedCohomologyRestrict_isIso X
  let e := DerivedCategory.Plus.ι.mapIso (asIso (completedCohomologyRestrict X))
  have hc := IsDerivedCompleteAt.of_restrictScalars_iso taylor
    (DerivedCategory.Plus.ι.obj (completedCohomology X)) e (completedSiteCohomology_isCompletion X).1
  rwa [taylor_algebraMap] at hc

section CompletionTest

open CochainComplex.DerivedExtensionScalars Masullo.ADII.Scholze Masullo.ADII.Hab.TaylorBaseChange

local notation "Dh" => DerivedCategory (ModuleCat Sh)
local notation "H" => algebraMap (Polynomial ℤ) Habiro h
local notation "t₀" => algebraMap (Polynomial ℤ) Sh h

-- The adjoint over Ŝ is an equivalence on the special fibre, since both
-- coefficient rings have the same regular quotient at h.
private theorem sw340_n01_special {K : DerivedCategory (ModuleCat.{0} Habiro)} {L : Dh}
    (u : K ⟶ (resT).mapDerivedCategory.obj L) (hu : IsIso ((derivedReduction H).map u)) :
    IsIso ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).functor.map
      (((totalDerivedExtensionScalars.{0,0,0} taylor).adjunction.homEquiv K L).symm u)) := by
  have hd := sw325_02_approx 1
  have hq := sw325_02_common_quotient (m := 1) le_rfl
  rw [pow_one] at hd hq
  obtain ⟨q, hq⟩ := hq
  have hr := isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h
  have ht : IsRegular (taylor H) := by
    rw [taylor_algebraMap]
    exact Descent.completed_parameter_regular
  have hz : completedBaseAug (taylor H) = 0 := by
    rw [taylor_algebraMap]
    change Polynomial.eval (1 : ℤ) h = 0
    simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
  apply isIso_baseChange_transpose taylor H hr ht hd q hq completedBaseAug hz u
  exact isIso_extend_of_reduction (Ideal.Quotient.mk (Ideal.span {H})) H hr.left
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)) u hu

-- A special-fibre equivalence is inverted by derived completion. The unit
-- of the reflection then makes precomposition bijective into complete targets.
private theorem sw340_n01_precomp {K L : Dh} (u : K ⟶ L)
    (hu : IsIso ((totalDerivedExtensionScalars.{0,0,0} completedBaseAug).functor.map u))
    (Y : Dh) (hY : IsDerivedComplete (Ideal.span {t₀}) Y) :
    Function.Bijective (fun g : L ⟶ Y => u ≫ g) := by
  let b := fun _ : Fin 1 => t₀
  have hb : Set.range b = {t₀} := Set.range_const
  have hm : t₀ ∈ Ideal.span (Set.range b) := by rw [hb]; exact Ideal.mem_span_singleton_self _
  have hi : IsIso (qOmegaCompletion.map u) := by
    let e : 𝟭 Dh ≅ (totalDerivedExtensionScalars.{0,0,0} (RingHom.id Sh)).functor :=
      totalDerivedExtensionScalarsId.{0,0,1} Sh
    exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight e qOmegaCompletion) u).mpr
      (isIso_completed_extension (RingHom.id Sh) b hm u hu)
  have href (M : Dh) : Function.Bijective
      (fun g : qOmegaCompletion.obj M ⟶ Y => qOmegaCompletionUnit.app M ≫ g) :=
    (DerivedCompletion.derivedCompletion_isReflection Sh b).2 M Y (by rw [hb]; exact hY)
  have hpre : Function.Bijective
      (fun g : qOmegaCompletion.obj L ⟶ Y => qOmegaCompletion.map u ≫ g) :=
    (asIso (qOmegaCompletion.map u)).symm.homFromEquiv.bijective
  apply (Function.Bijective.of_comp_iff _ (href L)).mp
  have hsq : (fun g : L ⟶ Y => u ≫ g) ∘
      (fun g : qOmegaCompletion.obj L ⟶ Y => qOmegaCompletionUnit.app L ≫ g) =
      (fun g : qOmegaCompletion.obj K ⟶ Y => qOmegaCompletionUnit.app K ≫ g) ∘
      (fun g : qOmegaCompletion.obj L ⟶ Y => qOmegaCompletion.map u ≫ g) := by
    funext g
    simp only [Function.comp_apply, ← Category.assoc]
    exact congrArg (· ≫ g) (qOmegaCompletionUnit.naturality u)
  rw [hsq]
  exact (href K).comp hpre

end CompletionTest

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84 ("we can first compute sections of `O_q`
... and then complete at `h`"). `RΓ(Cris_q(X), Ô_{q,X})` is the derived `h`-adic completion over `Ŝ`
of `RΓ(Cris_q(X), O_{q,X})`: maps from the latter to a derived `h`-complete object `Y` of `D(Ŝ)`
extend uniquely to `Ŝ`-linear maps. -/
theorem completedCohomology_isCompletion
    (Y : DerivedCategory (ModuleCat.{0} Sh))
    (hY : IsDerivedComplete (Ideal.span {algebraMap (Polynomial ℤ) Sh h}) Y) :
    Function.Bijective (fun g : DerivedCategory.Plus.ι.obj (completedCohomology X) ⟶ Y =>
      completionTaylorMap X ≫ (resT).mapDerivedCategory.map g) := by
  have := completedCohomologyRestrict_isIso X
  let R := derivedReduction (algebraMap (Polynomial ℤ) Habiro h)
  have hu : IsIso (R.map (completionTaylorMap X)) := by
    let r := DerivedCategory.Plus.ι.map (completedCohomologyRestrict X)
    have hi : IsIso (R.map r) := R.map_isIso (DerivedCategory.Plus.ι.map
      (completedCohomologyRestrict X))
    have he := (R.map_comp (completionTaylorMap X) r).symm.trans
      (congrArg R.map (completionTaylorMap_restrict X))
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (R.map (completionTaylorMap X)) (R.map r) hi
      ((congrArg IsIso he).mpr (completedSiteCohomology_isCompletion X).2)
  let adj := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
    taylor).adjunction
  let K := DerivedCategory.Plus.ι.obj (cohomology X)
  let L := DerivedCategory.Plus.ι.obj (completedCohomology X)
  let v := (adj.homEquiv K L).symm (completionTaylorMap X)
  have hv := sw340_n01_precomp v (sw340_n01_special (completionTaylorMap X) hu) Y hY
  apply (Function.Bijective.of_comp_iff' (adj.homEquiv K Y).symm.bijective _).mp
  exact (congrArg Function.Bijective (funext fun g : L ⟶ Y =>
    adj.homEquiv_naturality_right_symm (completionTaylorMap X) g)).mpr hv

end Completed

section Main

open Masullo.ADII.Scholze

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56, and Lemma II.2.1.2.1, p. 159. A natural
comparison of the cohomology of the sites of étale charts with the derived limit of the complexes
`Tot(lim_r D(c, [•], r))` over the charts `c` with generators, over `ℋ`. The fields are the
conclusions of `ChartSite.comparison_natural`: `iso` for every diagram `D` with surjective
transitions in `r`, the values `unit` on ordinary global sections, and the compatibility `natural`
with every change of diagrams. Such a comparison exists by `nonempty_naturalComparison`. -/
structure NaturalComparison where
  iso : ∀ {C : Type} [SmallCategory C] (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro),
    ChartSite.SurjectivePrecision D → (ChartSite.siteCohomology D ≅
      (ChartSite.derivedLimit Habiro C).obj (DerivedCategory.Plus.Q.obj (ChartSite.cechDiagram D)))
  unit : ∀ {C : Type} [SmallCategory C] (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (hD : ChartSite.SurjectivePrecision D),
    ∃ ν : (ChartSite.globalSections Habiro
        (ChartSite.EtaleChart.topology D)).mapCochainComplexPlus.obj
        (ChartSite.structureComplex D) ⟶
      (lim : (C ⥤ ModuleCat.{0} Habiro) ⥤ _).mapCochainComplexPlus.obj (ChartSite.cechDiagram D),
      (∀ (c : C) (r : ℕ+), ν.hom.f 0 ≫ ChartSite.cochainAt D c r =
        ChartSite.sectionAt D ((c, .mk 0), OrderDual.toDual r)) ∧
      (ChartSite.globalSections Habiro
          (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app _ ≫ (iso D hD).hom =
        DerivedCategory.Plus.Q.map ν ≫
        (lim : (C ⥤ ModuleCat.{0} Habiro) ⥤ _).rightDerivedFunctorPlusUnit.app _
  natural : ∀ {C C' : Type} [SmallCategory C] [SmallCategory C']
    (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (D' : (C' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (hD : ChartSite.SurjectivePrecision D) (hD' : ChartSite.SurjectivePrecision D')
    (t : ChartSite.PresentationRestriction D D'),
    (iso D hD).hom ≫ t.cech.pull = t.site.pull ≫ (iso D' hD').hom

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. A natural comparison exists. -/
theorem nonempty_naturalComparison : Nonempty NaturalComparison := by
  obtain ⟨e, h1, h2⟩ := ChartSite.comparison_natural.{0, 0} Habiro
  exact ⟨⟨e, h1, h2⟩⟩

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56. The value of a class of `RΓ(Cris_q(Spec A),
O_q)` at an affine étale chart `V → Spec A` with generators `ℓ`, in the complex of the nerve
`E^•(A_V)`: the comparison `N` followed by `chartProjection`. -/
@[expose] def NaturalComparison.chartValue (N : NaturalComparison) (A : SmoothZ)
    (ℓ : Label (affineRings A)) :
    DerivedCategory.Plus.ι.obj (cohomology (affineScheme A)) ⟶
      uncompleted.obj ((affineRings A).obj ℓ.chart) :=
  DerivedCategory.Plus.ι.map (N.iso (chartAlgebras (affineRings A))
    (chartAlgebras_surjectivePrecision (affineRings A))).hom ≫ chartProjection (affineRings A) ℓ

variable {A A' : SmoothZ} (f : A ⟶ A')

/-- Paper: Complete Theorem I.3.2.1.4 (proof), p. 85, and Proposition I.3.4.3.1 (proof), p. 98: the
pullback on the completed structure sheaf is "the one obtained by completing the pullback over `ℋ`
at `h`". There is exactly one `Ŝ`-linear map `RΓ(Cris_q(Spec A), Ô_q) → RΓ(Cris_q(Spec A'), Ô_q)`
compatible with `sitePullback f` through the maps induced by `O_q → Ô_q`. -/
theorem existsUnique_completedPullback :
    ∃! g : DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A)) ⟶
        DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A')),
      completionTaylorMap (affineScheme A) ≫ (resT).mapDerivedCategory.map g =
        DerivedCategory.Plus.ι.map (sitePullback f) ≫ completionTaylorMap (affineScheme A') :=
  (completedCohomology_isCompletion (affineScheme A) _
    (completedCohomology_complete (affineScheme A'))).existsUnique _

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. The pullback `f^* : RΓ(Cris_q(Spec A), Ô_q) →
RΓ(Cris_q(Spec A'), Ô_q)` over `Ŝ` of a homomorphism `f : A ⟶ A'` of smooth `ℤ`-algebras. It is the
map of `existsUnique_completedPullback`. -/
@[expose] def completedPullback :
    DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A)) ⟶
      DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A')) :=
  (existsUnique_completedPullback f).exists.choose

/-- Characterization of `completedPullback f`: it completes the pullback `sitePullback f` at `h`. -/
theorem completionTaylorMap_completedPullback :
    completionTaylorMap (affineScheme A) ≫ (resT).mapDerivedCategory.map (completedPullback f) =
      DerivedCategory.Plus.ι.map (sitePullback f) ≫ completionTaylorMap (affineScheme A') :=
  (existsUnique_completedPullback f).exists.choose_spec

section
open ChartSite
local notation "M₀" => (ModuleCat Habiro : Type 1)
local notation "L₀" C => (lim : (C ⥤ M₀) ⥤ M₀)
variable {C C' : Type} [SmallCategory C] [SmallCategory C']

/-- The projections of the derived limit are compatible with chart arrows. -/
private theorem tcs349_π_arrow (K : CochainComplex.Plus (C ⥤ M₀)) {c c' : C} (g : c ⟶ c') :
    DerivedCategory.Plus.ι.map (derivedLimitAt Habiro K c) ≫ DerivedCategory.Q.map
      (K.obj.asFunctor.map g) = DerivedCategory.Plus.ι.map (derivedLimitAt Habiro K c') := by
  let u (L : CochainComplex.Plus (C ⥤ M₀)) :
      (complexAt Habiro c).obj L ⟶ (complexAt Habiro c').obj L :=
    ObjectProperty.homMk (L.obj.asFunctor.map g)
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism (C ⥤ M₀)).RightResolution K))
  let I := (InjectiveObject.ι (C ⥤ M₀)).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have h : IsIso (DerivedCategory.Plus.Q.map ((complexAt Habiro c').map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso M₀) _
      ((HomologicalComplex.quasiIso_iff_evaluation i.hom).mp r.hw c')
  suffices derivedLimitAt Habiro K c ≫ DerivedCategory.Plus.Q.map (u K) =
      derivedLimitAt Habiro K c' from
    (DerivedCategory.Plus.ι.map_comp _ _).symm.trans (congrArg DerivedCategory.Plus.ι.map this)
  have hn : u K ≫ (complexAt Habiro c').map i = (complexAt Habiro c).map i ≫ u I :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => (i.hom.f n).naturality g)
  apply (cancel_mono (DerivedCategory.Plus.Q.map ((complexAt Habiro c').map i))).mp
  erw [Category.assoc, ← Functor.map_comp, hn, Functor.map_comp, ← Category.assoc,
    ← tcs349_π_nat i c, ← tcs349_π_nat i c', Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  apply (cancel_epi ((L₀ C).rightDerivedFunctorPlusUnit.app I)).mp
  erw [← Category.assoc, derivedLimitAt_unit, derivedLimitAt_unit, ← Functor.map_comp]
  exact congrArg DerivedCategory.Plus.Q.map (ObjectProperty.hom_ext _
    (HomologicalComplex.hom_ext _ _ fun n => limit.w (I.obj.X n) g))

end

section
open ChartSite Masullo.Complete.Globalisation
private theorem tcs349_affineEtale_hom_ext {T : Scheme.{0}} {V U : T.AffineEtale} (hU : IsIso U.hom)
    (m m' : V ⟶ U) : m = m' := by
  have h : Spec.map m.left.unop = Spec.map m'.left.unop :=
    (cancel_mono U.hom).1 ((ChartSite.EtaleChart.affineEtale_w m).trans
      (ChartSite.EtaleChart.affineEtale_w m').symm)
  exact MorphismProperty.CostructuredArrow.Hom.ext (Quiver.Hom.unop_inj (Spec.map_injective h))

/-- An affine étale `T`-scheme isomorphic to `T` is final. -/
private theorem tcs349_isTerminal {T : Scheme.{0}} (U : T.AffineEtale) (hU : IsIso U.hom) :
    Nonempty (IsTerminal U) := by
  have h (V : T.AffineEtale) : Nonempty (V ⟶ U) := by
    refine ⟨MorphismProperty.CostructuredArrow.homMk (Spec.preimage (V.hom ≫ inv U.hom)).op
      trivial ?_⟩
    refine (congrArg (· ≫ U.hom) (Spec.map_preimage (V.hom ≫ inv U.hom))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (V.hom ≫ ·) (IsIso.inv_hom_id U.hom)).trans
      (Category.comp_id _))
  exact ⟨IsTerminal.ofUniqueHom (fun V => (h V).some)
    (fun V m => tcs349_affineEtale_hom_ext hU m _)⟩

end

section
variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ')
local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)

private theorem tcs349_cochain_natural_f (a : ℕ) :
    ((ChartSite.cechDiagram (chartAlgebras R)).obj.X a).map g ≫ (chartCochainMap R ℓ').f a =
      (chartCochainMap R ℓ).f a ≫ (HomologicalComplex.extendMap
        ((AltH).map (habiroNerve.map (R.map g.base))) upNat).f a := by
  let N := ChartSite.normalizedCochains (ChartSite.completedLevels (chartAlgebras R))
  let e (A : SmoothZ) := ((AltH).obj (habiroNerve.obj A)).extendXIso upNat (i := a) rfl
  have h1 := HomologicalComplex.extendMap_f ((AltH).map (habiroNerve.map (R.map g.base))) upNat
    (i := a) (i' := (a : ℤ)) rfl
  have h2 := congrArg (fun t => t.app (.mk a)) (PairedSite.chartNerveMap_natural R g)
  have h3 : (N.X a).map g ≫ normalizedIncl _ a = normalizedIncl _ a ≫
      ((ChartSite.completedLevels (chartAlgebras R)).map g).app (.mk a) := by rfl
  have h4 := (N.extendXIso upNat (i := a) rfl).hom.naturality g
  refine (cancel_mono (e (R.obj ℓ'.chart)).hom).mp ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chartCochainMap_f R ℓ' a)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h4).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h3).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2))))).trans ?_)
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t ≫ _) h1).trans ?_))
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _)))))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (chartCochainMap_f R ℓ a)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

private theorem tcs349_cochain_natural :
    (ChartSite.cechDiagram (chartAlgebras R)).obj.asFunctor.map g ≫ chartCochainMap R ℓ' =
      chartCochainMap R ℓ ≫ HomologicalComplex.extendMap
        ((AltH).map (habiroNerve.map (R.map g.base))) upNat := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    exact tcs349_cochain_natural_f R g a
  · have h0 : IsZero (((ChartSite.normalizedCochains (ChartSite.completedLevels
        (chartAlgebras R))).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ℓ).eq_of_src _ _

private def tcs349_value (N : NaturalComparison) (x : Label R) :=
  DerivedCategory.Plus.ι.map (N.iso (chartAlgebras R)
    (chartAlgebras_surjectivePrecision R)).hom ≫ chartProjection R x

private theorem tcs349_arrow (N : NaturalComparison) :
    tcs349_value R N ℓ ≫ uncompleted.map (R.map g.base) = tcs349_value R N ℓ' := by
  have h := (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map (tcs349_cochain_natural R g)).trans
      (DerivedCategory.Q.map_comp _ _))
  have hp := tcs349_π_arrow (ChartSite.cechDiagram (chartAlgebras R)) g
  refine (Category.assoc (DerivedCategory.Plus.ι.map (N.iso (chartAlgebras R)
    (chartAlgebras_surjectivePrecision R)).hom) (chartProjection R ℓ) _).trans ?_
  refine congrArg (_ ≫ ·) ?_
  exact (Category.assoc _ (DerivedCategory.Q.map (chartCochainMap R ℓ)) _).trans
    ((congrArg (_ ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)))

/-- For an arbitrary map of charts, enlarge the target label to contain the images of
the source generators. Naturality for the two labelled arrows then gives the formula. -/
private theorem tcs349_base (N : NaturalComparison) (x y : Label R) (f : x.chart ⟶ y.chart) :
    tcs349_value R N x ≫ uncompleted.map (R.map f) = tcs349_value R N y := by
  classical
  let V := y.generators.val ∪ x.generators.val.image (R.map f).hom
  let z : Label R := ⟨y.chart, ⟨V, top_unique (y.generators.property.symm.trans_le
    (Algebra.adjoin_mono (show y.generators.val ⊆ V from Finset.subset_union_left)))⟩⟩
  let u : x ⟶ z := ⟨f, fun a ha => Finset.mem_union_right _
    (Finset.mem_image_of_mem (R.map f).hom ha)⟩
  let v : y ⟶ z := ⟨𝟙 _, by rw [R.map_id]; exact fun a ha => Finset.mem_union_left _ ha⟩
  have h : tcs349_value R N y ≫ uncompleted.map (R.map (𝟙 y.chart)) = tcs349_value R N z :=
    tcs349_arrow R v N
  rw [R.map_id, uncompleted.map_id, Category.comp_id] at h
  exact (tcs349_arrow R u N).trans h.symm

end

section
open ChartSite
local notation "upN" => ComplexShape.embeddingUpNat
local notation "AltT" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)
local notation "M₀" => (ModuleCat Habiro : Type 1)

variable {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C) (R : C ⥤ SmoothZ)
local notation "U₀" => labelReindex φ R
local notation "D₀" => chartAlgebras R
local notation "D₁" => chartAlgebras (φ ⋙ R)

/-- The finite-level projections determine the chart map, by taking the residue at each
positive precision and then passing to the colimit over generating sets. -/
private theorem tcs349_component (x : Label (φ ⋙ R))
    (v : ((complexAt Habiro ((U₀).obj x)).obj (cechDiagram D₀)).obj ⟶
      ((complexAt Habiro x).obj (cechDiagram D₁)).obj)
    (hv : ∀ (a : ℕ) r, v.f a ≫ projectDegree D₁ x a r =
      projectDegree D₀ ((U₀).obj x) a r) :
    v ≫ chartCochainMap (φ ⋙ R) x = chartCochainMap R ((U₀).obj x) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    let e := ((AltT).obj (habiroNerve.obj ((φ ⋙ R).obj x.chart))).extendXIso upN (i := a) rfl
    apply (cancel_mono e.hom).mp
    have h := (Category.assoc (v.f a) ((chartCochainMap (φ ⋙ R) x).f a) e.hom).trans
      (congrArg (v.f a ≫ ·) (chartCochainMap_f (φ ⋙ R) x a))
    refine h.trans (Eq.trans ?_ (chartCochainMap_f R ((U₀).obj x) a).symm)
    let i := Functor.whiskerRight (colimit.ι (stages habiroData ((φ ⋙ R).obj x.chart)) x.generators)
      (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro))
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    refine congrArg (fun z => i.app (.mk a) z) ?_
    refine Subtype.ext (funext fun m => ?_)
    exact congrArg (levelResidue (φ ⋙ R) x (.mk a) m)
      (ConcreteCategory.congr_hom (hv a (OrderDual.toDual m.succPNat)) w)
  · have h0 : IsZero (((ChartSite.normalizedCochains (completedLevels D₀)).extend upN).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ((U₀).obj x)).eq_of_src _ _

/-- Paste the natural comparison with the projected restriction square and a map out of
the cochains which is compatible with the finite-level projections. -/
private theorem tcs349_paste (N : NaturalComparison) {I J : Type}
    [SmallCategory I] [SmallCategory J] (U : J ⥤ I)
    (D : (I × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (D' : (J × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (W : (J × SimplexCategory) × ℕ+ᵒᵈ ⥤ (I × SimplexCategory) × ℕ+ᵒᵈ)
    (hw : W = (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)) (eq : W ⋙ D = D')
    (res : siteCohomology D ⟶ siteCohomology D') (hr : HEq res (siteRestriction D W))
    (h : SurjectivePrecision D) (h' : SurjectivePrecision D')
    (x : J) (Z : CochainComplex M₀ ℤ)
    (f : ((complexAt Habiro (U.obj x)).obj (cechDiagram D)).obj ⟶ Z)
    (g : ((complexAt Habiro x).obj (cechDiagram D')).obj ⟶ Z)
    (hg : ∀ v : ((complexAt Habiro (U.obj x)).obj (cechDiagram D)).obj ⟶
        ((complexAt Habiro x).obj (cechDiagram D')).obj,
      (∀ (a : ℕ) r, HEq (v.f a ≫ projectDegree D' x a r) (projectDegree D (U.obj x) a r)) →
        v ≫ g = f) :
    DerivedCategory.Plus.ι.map res ≫
        DerivedCategory.Plus.ι.map (N.iso D' h').hom ≫
        DerivedCategory.Plus.ι.map (derivedLimitAt Habiro (cechDiagram D') x) ≫
        DerivedCategory.Q.map g =
      DerivedCategory.Plus.ι.map (N.iso D h).hom ≫
        DerivedCategory.Plus.ι.map (derivedLimitAt Habiro (cechDiagram D) (U.obj x)) ≫
        DerivedCategory.Q.map f := by
  obtain ⟨t, v, hs, -, hp, hk⟩ := tcs349_square U D D' W hw eq res hr x
  have hn' : res ≫ (N.iso D' h').hom = (N.iso D h).hom ≫ t.cech.pull :=
    (congrArg (· ≫ _) hs.symm).trans (N.natural D D' h h' t).symm
  have he := hg v.hom hk
  have h1 := (DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Plus.ι.map hn').trans (DerivedCategory.Plus.ι.map_comp _ _))
  have h2 := (DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Plus.ι.map hp).trans (DerivedCategory.Plus.ι.map_comp _ _))
  have h3 := (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map he)
  exact sw325_02_paste h1 h2 (h3.trans (Category.comp_id _).symm) |>.trans (Category.comp_id _)

private theorem tcs349_reindex (N : NaturalComparison) (x : Label (φ ⋙ R)) :
    DerivedCategory.Plus.ι.map (labelRestriction φ R) ≫ tcs349_value (φ ⋙ R) N x =
      tcs349_value R N ((U₀).obj x) :=
  tcs349_paste N (U₀) D₀ D₁ (towerReindex φ R) rfl (tcs349_tower φ R)
    (labelRestriction φ R) (tcs349_restriction φ R) (chartAlgebras_surjectivePrecision R)
    (chartAlgebras_surjectivePrecision (φ ⋙ R)) x _
    (chartCochainMap R ((U₀).obj x)) (chartCochainMap (φ ⋙ R) x)
    (fun v hv => tcs349_component φ R x v (fun a r => eq_of_heq (hv a r)))

end

section
open ChartSite Masullo.Complete.Globalisation
local notation "M₀" => (ModuleCat Habiro : Type 1)
local notation "redH" => derivedReduction (algebraMap (Polynomial ℤ) Habiro h)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

private theorem tcs349_limit_π {C : Type} [SmallCategory C] (G : C ⥤ CochainComplex M₀ ℤ)
    (hG : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n)) (x : C) :
    PairedSite.limitToDerivedLimit G hG ≫
      DerivedCategory.Plus.ι.map (derivedLimitAt Habiro (PairedSite.diagramPlus G hG) x) =
        DerivedCategory.Q.map (limit.π G x) := by
  let K := PairedSite.diagramPlus G hG
  let p := (limProjection Habiro x).mapCochainComplexPlus.app K
  have e : PairedSite.limitToLim G ≫ p.hom = limit.π G x :=
    HomologicalComplex.hom_ext _ _ fun n => limit.post_π G (HomologicalComplex.eval _ _ n) x
  have q := (DerivedCategory.Plus.ι.map_comp _ _).symm.trans
    (congrArg DerivedCategory.Plus.ι.map (derivedLimitAt_unit Habiro K x))
  exact (Category.assoc _ _ _).trans ((congrArg (DerivedCategory.Q.map
    (PairedSite.limitToLim G) ≫ ·) q).trans
      ((DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map e)))

private theorem tcs349_model_π (M : PairedSite.HabiroModel) (X : SmSch)
    (x : Label (etaleRings X)) :
    M.sectionsToLabels X ≫ DerivedCategory.Plus.ι.map (derivedLimitAt Habiro
      (PairedSite.diagramPlus (M.onLabels X) (M.onLabels_bounded X)) x) =
      DerivedCategory.Q.map (limit.π (M.model X).val (op (labelChart x))) := by
  exact (Category.assoc _ _ _).trans ((congrArg (DerivedCategory.Q.map
    (limit.pre (M.model X).val (forgetGenerators X)) ≫ ·)
      (tcs349_limit_π (M.onLabels X) (M.onLabels_bounded X) x)).trans
        ((DerivedCategory.Q.map_comp _ _).symm.trans
          (congrArg DerivedCategory.Q.map (limit.pre_π (M.model X).val (forgetGenerators X) x))))

private def tcs349_paired (N : NaturalComparison) : PairedSite.NaturalComparison :=
  ⟨N.iso, N.unit, N.natural⟩

private theorem tcs349_model_square (N : NaturalComparison) (M : PairedSite.HabiroModel)
    (X : SmSch) (x : Label (etaleRings X)) :
    PairedSite.siteToEtale (tcs349_paired N) M X ≫
      DerivedCategory.Q.map (limit.π (M.model X).val (op (labelChart x))) =
    tcs349_value (etaleRings X) N x ≫
      DerivedCategory.Q.map (habiroCohomologyComplexUnit.app ((etaleRings X).obj x.chart)) ≫
      DerivedCategory.Q.map ((M.model X).unit.app (op (labelChart x))) := by
  let P : DerivedCategory.Plus M₀ ⥤ DerivedCategory M₀ := DerivedCategory.Plus.ι
  let e := (N.iso (diagram X) (chartAlgebras_surjectivePrecision (etaleRings X))).hom
  let f := (derivedLimit Habiro _).map (DerivedCategory.Plus.Q.map (M.labelMap X))
  let p := derivedLimitAt Habiro (labelComplex X) x
  let p' := derivedLimitAt Habiro (PairedSite.diagramPlus (M.onLabels X) (M.onLabels_bounded X)) x
  let i := DerivedCategory.Plus.Q.map ((complexAt Habiro x).map (M.labelMap X))
  have ht : f ≫ p' = p ≫ i := tcs349_π_nat (M.labelMap X) x
  have hq : P.map i = DerivedCategory.Q.map (chartCochainMap (etaleRings X) x) ≫
      DerivedCategory.Q.map (habiroCohomologyComplexUnit.app ((etaleRings X).obj x.chart)) ≫
        DerivedCategory.Q.map ((M.model X).unit.app (op (labelChart x))) :=
    (DerivedCategory.Q.map_comp (chartCochainMap (etaleRings X) x ≫
      habiroCohomologyComplexUnit.app ((etaleRings X).obj x.chart))
        ((M.model X).unit.app (op (labelChart x)))).trans
          ((congrArg (· ≫ _) (DerivedCategory.Q.map_comp _ _)).trans (Category.assoc _ _ _))
  have := M.sectionsToLabels_isIso X
  have hm : inv (M.sectionsToLabels X) ≫ DerivedCategory.Q.map
      (limit.π (M.model X).val (op (labelChart x))) = P.map p' :=
    (IsIso.inv_comp_eq _).mpr (tcs349_model_π M X x).symm
  refine (Category.assoc (P.map (e ≫ f)) _ _).trans ((congrArg (_ ≫ ·) hm).trans ?_)
  erw [← P.map_comp, Category.assoc, ht, P.map_comp, P.map_comp, hq]
  exact (congrArg (P.map e ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm

private theorem tcs349_map_cancel {B E : Type*} [Category* B] [Category* E] (F : B ⥤ E)
    {X Y Z W : B} {p : X ⟶ Y} {q : Y ⟶ W} {r : X ⟶ Z} {s : Z ⟶ W}
    (e : p ≫ q = r ≫ s) (hq : IsIso (F.map q)) (hr : IsIso (F.map r))
    (hs : IsIso (F.map s)) : IsIso (F.map p) :=
  tcs349_cancel ((F.map_comp p q).symm.trans ((congrArg F.map e).trans (F.map_comp r s))) hq hr hs

/-- At the whole chart, projection from the étale model is invertible. Its comparison
with the site and the two units in the projected diagram are invertible modulo h. -/
private theorem tcs349_reduction (N : NaturalComparison) (A : SmoothZ)
    (x : Label (affineRings A)) (hx : IsIso (labelChart (X := affineScheme A) x).hom) :
    IsIso ((redH).map (N.chartValue A x)) := by
  let X := affineScheme A
  obtain ⟨M⟩ := PairedSite.nonempty_habiroModel
  obtain ⟨ht⟩ := tcs349_isTerminal _ hx
  have hp := isIso_π_of_isInitial (initialOpOfTerminal ht) (M.model X).val
  have hs := PairedSite.siteToEtale_reduction (tcs349_paired N) M X
  have hπ := (redH).map_isIso (DerivedCategory.Q.map (limit.π (M.model X).val (op (labelChart x))))
  have hi := isIso_habiroCohomologyComplexUnit_reduction isTaylorOrCyclotomic_h (s := 1) le_rfl
  rw [pow_one] at hi
  have hu : IsIso ((redH).map (DerivedCategory.Q.map
      (habiroCohomologyComplexUnit.app ((etaleRings X).obj x.chart)))) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight
      (Functor.whiskerRight habiroCohomologyComplexUnit DerivedCategory.Q) (redH))
      ((etaleRings X).obj x.chart)
  have hv := affine_unit_reduction_h (M.model X) (op (labelChart x))
  exact tcs349_map_cancel (redH) (tcs349_model_square N M X x).symm
    ((congrArg IsIso ((redH).map_comp _ _)).mpr (IsIso.comp_isIso' hu hv)) hs hπ

end

section
local notation "redH" => derivedReduction (algebraMap (Polynomial ℤ) Habiro h)
local notation "Dh" => DerivedCategory (ModuleCat Sh)
local notation "P₀" => DerivedCategory.Plus.ι
local notation "U₁" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "K₀" A => (DerivedCategory.Plus.ι.obj (cohomology (affineScheme A)))
local notation "K₁" A => (DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A)))

private theorem tcs349_qred (A : SmoothZ) :
    IsIso ((redH).map (qOmegaShRestrictUnit.app A)) := by
  obtain ⟨e, he, -⟩ := existsUnique_qOmegaSh_restrict_iso
  have h1 := isIso_habiroCohomologyUnit_reduction isTaylorOrCyclotomic_h (s := 1) le_rfl
  rw [pow_one] at h1
  have h2 : IsIso ((redH).map (habiroCohomologyUnit.app A)) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight habiroCohomologyUnit (redH)) A
  have h3 := (isTaylorCompletion_obj (habiroCohomology.obj A)).unit_reduction 1
  rw [pow_one, ← taylorCompletionUnit_app] at h3
  have hh : qOmegaShRestrictUnit.app A ≫ e.hom.app A =
      habiroCohomologyUnit.app A ≫ taylorCompletionUnit.app (habiroCohomology.obj A) :=
    congrArg (fun t => t.app A) he
  exact tcs349_map_cancel (redH) hh ((redH).map_isIso (e.hom.app A)) h2 h3

private theorem tcs349_univ {K : DerivedCategory (ModuleCat.{0} Habiro)} {L : Dh}
    (u : K ⟶ (U₁).obj L) (hu : IsIso ((redH).map u))
    (Y : Dh) (hY : IsDerivedComplete (Ideal.span {algebraMap (Polynomial ℤ) Sh h}) Y) :
    Function.Bijective (fun g : L ⟶ Y => u ≫ (U₁).map g) := by
  let adj := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{0,0,0}
    taylor).adjunction
  let v := (adj.homEquiv K L).symm u
  have hv := sw340_n01_precomp v (sw340_n01_special u hu) Y hY
  apply (Function.Bijective.of_comp_iff' (adj.homEquiv K Y).symm.bijective _).mp
  exact (congrArg Function.Bijective (funext fun g : L ⟶ Y =>
    adj.homEquiv_naturality_right_symm u g)).mpr hv

private theorem tcs349_unique {A : SmoothZ} (u : (K₀ A) ⟶ (U₁).obj (qOmegaSh.obj A))
    (hu : IsIso ((redH).map u)) :
    ∃ e : (K₁ A) ≅ qOmegaSh.obj A, completionTaylorMap (affineScheme A) ≫
      (U₁).map e.hom = u := by
  let X := affineScheme A
  let v := completionTaylorMap X
  have h1 := completedCohomology_isCompletion X _ (qOmegaSh_complete A)
  have h2 := tcs349_univ u hu _ (completedCohomology_complete X)
  obtain ⟨f, hf⟩ := h1.surjective u
  obtain ⟨g, hg⟩ := h2.surjective v
  have hf' : v ≫ (U₁).map f = u := hf
  have hg' : u ≫ (U₁).map g = v := hg
  refine ⟨⟨f, g, ?_, ?_⟩, hf'⟩
  · apply (completedCohomology_isCompletion X _ (completedCohomology_complete X)).injective
    exact (congrArg (v ≫ ·) ((U₁).map_comp f g)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hf').trans (hg'.trans ((congrArg (v ≫ ·) ((U₁).map_id _)).trans
        (Category.comp_id _)).symm)))
  · apply (tcs349_univ u hu _ (qOmegaSh_complete A)).injective
    exact (congrArg (u ≫ ·) ((U₁).map_comp g f)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hg').trans (hf'.trans ((congrArg (u ≫ ·) ((U₁).map_id _)).trans
        (Category.comp_id _)).symm)))

/-- Apply the two restriction formulas to the arrow in the joint diagram from a
whole source chart to an arbitrary target chart. -/
private theorem tcs349_cross (N : NaturalComparison) {A B : SmoothZ} (f : A ⟶ B)
    (x : Label (affineRings A)) (y : Label (affineRings B))
    (hx : IsIso ((chartStructure A).app x.chart)) :
    (P₀).map (sitePullback f) ≫ N.chartValue B y = N.chartValue A x ≫
      uncompleted.map (inv ((chartStructure A).app x.chart) ≫ f ≫ (chartStructure B).app y.chart) := by
  let u := inv ((chartStructure A).app x.chart) ≫ f ≫ (chartStructure B).app y.chart
  let g : (sourceCharts f).obj x.chart ⟶ (targetCharts f).obj y.chart :=
    InducedCategory.homMk (Under.homMk u (IsIso.hom_inv_id_assoc ((chartStructure A).app x.chart)
      (f ≫ (chartStructure B).app y.chart)))
  have h1 : (P₀).map (sourceRestriction f) ≫ N.chartValue A x =
      tcs349_value (pairRings f) N ((labelReindex (sourceCharts f) (pairRings f)).obj x) :=
    tcs349_reindex (sourceCharts f) (pairRings f) N x
  have h2 : (P₀).map (targetRestriction f) ≫ N.chartValue B y =
      tcs349_value (pairRings f) N ((labelReindex (targetCharts f) (pairRings f)).obj y) :=
    tcs349_reindex (targetCharts f) (pairRings f) N y
  have h3 := tcs349_base (pairRings f) N ((labelReindex (sourceCharts f) (pairRings f)).obj x)
    ((labelReindex (targetCharts f) (pairRings f)).obj y) g
  have h4 := ((P₀).map_comp _ _).symm.trans (congrArg (P₀).map (sourceRestriction_sitePullback f))
  have hi := sourceRestriction_isIso f
  apply (cancel_epi ((P₀).map (sourceRestriction f))).mp
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h4).trans (h2.trans
    (h3.symm.trans ((congrArg (· ≫ uncompleted.map u) h1.symm).trans (Category.assoc _ _ _)))))

end

section
local notation "redH" => derivedReduction (algebraMap (Polynomial ℤ) Habiro h)
local notation "P₀" => DerivedCategory.Plus.ι
local notation "U₁" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "K₀" A => (DerivedCategory.Plus.ι.obj (cohomology (affineScheme A)))
local notation "K₁" A => (DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A)))

private theorem tcs349_whole_value (N : NaturalComparison) (A : SmoothZ)
    (x y : Label (affineRings A)) (hx : IsIso (labelChart (X := affineScheme A) x).hom)
    (h : IsIso ((chartStructure A).app x.chart)) :
    N.chartValue A x ≫ uncompleted.map
      (inv ((chartStructure A).app x.chart) ≫ (chartStructure A).app y.chart) =
      N.chartValue A y := by
  obtain ⟨ht⟩ := tcs349_isTerminal _ hx
  let E := (equivSmallModel.{0} ((affineScheme A).obj.AffineEtaleᵒᵖ)).inverse
  let g : x.chart ⟶ y.chart := E.preimage (ht.from (labelChart (X := affineScheme A) y)).op
  have h1 : (chartStructure A).app x.chart ≫ (affineRings A).map g =
      (chartStructure A).app y.chart :=
    ((chartStructure A).naturality g).symm.trans (Category.id_comp _)
  have h2 := (IsIso.inv_comp_eq ((chartStructure A).app x.chart)).mpr h1.symm
  erw [h2]
  exact tcs349_base (affineRings A) N x y g

/-- Transport the whole-chart value along its structure isomorphism. This comparison
is natural before completion, and becomes invertible modulo h. -/
private theorem tcs349_family (N : NaturalComparison) :
    ∃ u : ∀ A : SmoothZ, (K₀ A) ⟶ uncompleted.obj A,
      (∀ A, IsIso ((redH).map (u A))) ∧
      (∀ A (x : Label (affineRings A)), u A ≫ uncompleted.map ((chartStructure A).app x.chart) =
        N.chartValue A x) ∧
      ∀ {A B : SmoothZ} (f : A ⟶ B), (P₀).map (sitePullback f) ≫ u B =
        u A ≫ uncompleted.map f := by
  let x (A : SmoothZ) := (tcs349_atWhole A).choose
  have hx (A : SmoothZ) := (tcs349_atWhole A).choose_spec.1
  have hs (A : SmoothZ) : IsIso ((chartStructure A).app (x A).chart) :=
    (tcs349_atWhole A).choose_spec.2
  let i (A : SmoothZ) := @inv _ _ _ _ ((chartStructure A).app (x A).chart) (hs A)
  let u (A : SmoothZ) := N.chartValue A (x A) ≫ uncompleted.map (i A)
  refine ⟨u, fun A => ?_, fun A y => ?_, fun {A B} f => ?_⟩
  · have h := hs A
    have hi : IsIso (i A) := inferInstanceAs (IsIso (inv ((chartStructure A).app (x A).chart)))
    exact (congrArg IsIso ((redH).map_comp _ _)).mpr (IsIso.comp_isIso'
      (tcs349_reduction N A (x A) (hx A)) ((redH).map_isIso (uncompleted.map (i A))))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (uncompleted.map_comp _ _).symm).trans
      (tcs349_whole_value N A (x A) y (hx A) (hs A)))
  · have hB := hs B
    have h1 : (P₀).map (sitePullback f) ≫ N.chartValue B (x B) =
        N.chartValue A (x A) ≫ uncompleted.map
          (i A ≫ f ≫ (chartStructure B).app (x B).chart) :=
      tcs349_cross N f (x A) (x B) (hs A)
    have h2 : (chartStructure B).app (x B).chart ≫ i B = 𝟙 B := IsIso.hom_inv_id _
    have h3 : (i A ≫ f ≫ (chartStructure B).app (x B).chart) ≫ i B = i A ≫ f :=
      (Category.assoc _ _ _).trans (congrArg (i A ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (f ≫ ·) h2).trans (Category.comp_id f))))
    have hm := (uncompleted.map_comp _ _).symm.trans
      ((congrArg uncompleted.map h3).trans (uncompleted.map_comp _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ uncompleted.map (i B)) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg (N.chartValue A (x A) ≫ ·) hm).trans
        (Category.assoc _ _ _).symm)))

/-- Lift the comparison uniquely by completeness. Precomposition with the completion
map detects the pullback identity and evaluation at a whole chart determines the lift. -/
private theorem tcs349_finish (N : NaturalComparison) :
    ∃! φ : ∀ A : SmoothZ, (K₁ A) ≅ qOmegaSh.obj A,
      (∀ (A : SmoothZ) (ℓ : Label (affineRings A)),
        completionTaylorMap (affineScheme A) ≫ (U₁).map
            ((φ A).hom ≫ qOmegaSh.map ((chartStructure A).app ℓ.chart)) =
          N.chartValue A ℓ ≫ qOmegaShRestrictUnit.app ((affineRings A).obj ℓ.chart)) ∧
      ∀ {A A' : SmoothZ} (f : A ⟶ A'),
        completedPullback f ≫ (φ A').hom = (φ A).hom ≫ qOmegaSh.map f := by
  obtain ⟨u, hu, hv, hn⟩ := tcs349_family N
  have hex (A : SmoothZ) : ∃ e : (K₁ A) ≅ qOmegaSh.obj A,
      completionTaylorMap (affineScheme A) ≫ (U₁).map e.hom = u A ≫ qOmegaShRestrictUnit.app A :=
    tcs349_unique (A := A) (u A ≫ qOmegaShRestrictUnit.app A) ((congrArg IsIso ((redH).map_comp _ _)).mpr
      (IsIso.comp_isIso' (hu A) (tcs349_qred A)))
  let φ (A : SmoothZ) := (hex A).choose
  have hφ (A : SmoothZ) := (hex A).choose_spec
  have hmap {A B : SmoothZ} (f : A ⟶ B) :
      completionTaylorMap (affineScheme A) ≫ (U₁).map ((φ A).hom ≫ qOmegaSh.map f) =
        (u A ≫ uncompleted.map f) ≫ qOmegaShRestrictUnit.app B := by
    have h := qOmegaShRestrictUnit.naturality f
    dsimp only [Functor.comp_map] at h
    exact (congrArg (_ ≫ ·) ((U₁).map_comp (φ A).hom (qOmegaSh.map f))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hφ A)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
          (Category.assoc _ _ _).symm))))
  have hchart (A : SmoothZ) (x : Label (affineRings A)) :
      completionTaylorMap (affineScheme A) ≫ (U₁).map
          ((φ A).hom ≫ qOmegaSh.map ((chartStructure A).app x.chart)) =
        N.chartValue A x ≫ qOmegaShRestrictUnit.app ((affineRings A).obj x.chart) :=
    (hmap ((chartStructure A).app x.chart)).trans (congrArg (· ≫ _) (hv A x))
  refine ⟨φ, ⟨hchart, fun {A B} f => ?_⟩, fun ψ hψ => ?_⟩
  · apply (completedCohomology_isCompletion (affineScheme A) _ (qOmegaSh_complete B)).injective
    exact (congrArg (_ ≫ ·) ((U₁).map_comp (completedPullback f) (φ B).hom)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (completionTaylorMap_completedPullback f)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ B)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hn f)).trans (hmap f).symm))))))
  · funext A
    obtain ⟨x, -, hx⟩ := tcs349_atWhole A
    apply Iso.ext
    apply (cancel_mono (qOmegaSh.map ((chartStructure A).app x.chart))).mp
    exact (completedCohomology_isCompletion (affineScheme A) _ (qOmegaSh_complete _)).injective
      ((hψ.1 A x).trans (hchart A x).symm)

end

/-- Paper: Complete Theorem I.3.5.1.1 (`1:thm:s2-absolute`), p. 98, equation (I.3.5.1.1), clause
`c3`. The equivalence `RΓ(Cris_q(U), Ô_{q,U}) ≃ qΩ_A` over `Ŝ = ℤ[[h]]`, for `U = Spec A`, is
natural in the smooth `ℤ`-algebra `A`.

A natural comparison `N` of the site with its charts exists. For every such `N` there is exactly one
family of isomorphisms `φ_A : RΓ(Cris_q(Spec A), Ô_q) ≅ qΩ_A` in `D(Ŝ)`, for all smooth `ℤ`-algebras
`A`, with the following two properties.

* At every affine étale chart `V → Spec A` with every choice of generators `ℓ`, the square formed by
  `O_q → Ô_q`, the value of the cohomology at the chart (`N.chartValue`) and the map from the nerve
  `E^•(A_V)` to its completion `qΩ_{A_V}` commutes. The chart `V = Spec A` already determines `φ_A`.
* For **every** homomorphism `f : A ⟶ A'` of smooth `ℤ`-algebras, étale or not, we have `f^* ≫
  φ_{A'} = φ_A ≫ qΩ(f)`. Here `f^*` is the pullback `completedPullback f` from the sites.

No completeness, coordinates or rank are assumed.

Deviation: the equivalence is one of objects of `D(Ŝ)`. The `𝔼_∞`-algebra structure is clause `c1`.
-/
theorem qOmega_completedCohomology_natural :
    Nonempty NaturalComparison ∧ ∀ N : NaturalComparison,
      ∃! φ : ∀ A : SmoothZ, DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A)) ≅
          qOmegaSh.obj A,
        (∀ (A : SmoothZ) (ℓ : Label (affineRings A)),
          completionTaylorMap (affineScheme A) ≫ (resT).mapDerivedCategory.map
              ((φ A).hom ≫ qOmegaSh.map ((chartStructure A).app ℓ.chart)) =
            N.chartValue A ℓ ≫ qOmegaShRestrictUnit.app ((affineRings A).obj ℓ.chart)) ∧
        ∀ {A A' : SmoothZ} (f : A ⟶ A'),
          completedPullback f ≫ (φ A').hom = (φ A).hom ≫ qOmegaSh.map f := by
  exact ⟨nonempty_naturalComparison, tcs349_finish⟩

/-! ### The functor of completed cohomology -/

/-- The pullback of the identity is the identity. -/
theorem completedPullback_id (A : SmoothZ) : completedPullback (𝟙 A) = 𝟙 _ := by
  obtain ⟨⟨N⟩, h⟩ := qOmega_completedCohomology_natural
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := h N
  have h1 := hφ (𝟙 A)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h1
  exact (cancel_mono (φ A).hom).mp (h1.trans (Category.id_comp _).symm)

/-- Pullbacks on `RΓ(Cris_q(Spec A), Ô_q)` compose. -/
theorem completedPullback_comp {A A' A'' : SmoothZ} (f : A ⟶ A') (g : A' ⟶ A'') :
    completedPullback (f ≫ g) = completedPullback f ≫ completedPullback g := by
  obtain ⟨⟨N⟩, h⟩ := qOmega_completedCohomology_natural
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := h N
  refine (cancel_mono (φ A'').hom).mp ?_
  rw [hφ, CategoryTheory.Functor.map_comp, Category.assoc, hφ g, ← Category.assoc, ← hφ f,
    Category.assoc]

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. The functor `A ↦ RΓ(Cris_q(Spec A), Ô_q)` from smooth
`ℤ`-algebras to `D(Ŝ)`, with the pullbacks `completedPullback f`. -/
@[expose] def completedCohomologyFunctor : SmoothZ ⥤ DerivedCategory (ModuleCat.{0} Sh) where
  obj A := DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A))
  map f := completedPullback f
  map_id := completedPullback_id
  map_comp := completedPullback_comp

/-- Paper: Complete Theorem I.3.5.1.1 (`1:thm:s2-absolute`), p. 98, clause `c3` in the form of
functors. For a natural comparison `N` there is exactly one isomorphism of functors `RΓ(Cris_q(Spec
-), Ô_q) ≅ qΩ` on smooth `ℤ`-algebras with the prescribed value at every affine étale chart with
generators. It follows from `qOmega_completedCohomology_natural`. -/
theorem existsUnique_completedCohomology_iso_qOmegaSh (N : NaturalComparison) :
    ∃! Φ : completedCohomologyFunctor ≅ qOmegaSh, ∀ (A : SmoothZ) (ℓ : Label (affineRings A)),
      completionTaylorMap (affineScheme A) ≫ (resT).mapDerivedCategory.map
          (Φ.hom.app A ≫ qOmegaSh.map ((chartStructure A).app ℓ.chart)) =
        N.chartValue A ℓ ≫ qOmegaShRestrictUnit.app ((affineRings A).obj ℓ.chart) := by
  obtain ⟨φ, ⟨h1, h2⟩, h3⟩ := qOmega_completedCohomology_natural.2 N
  refine ⟨NatIso.ofComponents φ fun f => h2 f, h1, fun Ψ hΨ => ?_⟩
  have h4 := h3 (fun A => Ψ.app A) ⟨hΨ, fun f => Ψ.hom.naturality f⟩
  ext A
  exact congrArg (fun t => (t A).hom) h4

/-- Non-vacuity of `qOmega_completedCohomology_natural`. For `A ≃ ℤ[t]` and the translation `f : t ↦
t + 1`, which is not the identity, the completed cohomology of `Spec A` is not zero, the pullback
`f^*` is not zero, and the naturality square holds for an isomorphism with `qΩ_A`. -/
theorem completedPullback_witness :
    ∃ (A : SmoothZ) (_ : A.obj ≃+* Polynomial ℤ) (f : A ⟶ A), f ≠ 𝟙 A ∧
      ¬ IsZero (DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A))) ∧
      completedPullback f ≠ 0 ∧
      ∃ φ : DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A)) ≅ qOmegaSh.obj A,
        completedPullback f ≫ φ.hom = φ.hom ≫ qOmegaSh.map f := by
  obtain ⟨A, e, hA, -⟩ := qOmegaSh_line_witness
  obtain ⟨⟨N⟩, h⟩ := qOmega_completedCohomology_natural
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := h N
  let t : A.obj ≃+* A.obj :=
    (e.trans (Polynomial.algEquivAevalXAddC (1 : ℤ)).toRingEquiv).trans e.symm
  let i : A ≅ A := smoothRings.isoMk t.toCommRingCatIso
  have hz : ¬ IsZero (DerivedCategory.Plus.ι.obj (completedCohomology (affineScheme A))) :=
    fun hz => hA (hz.of_iso (φ A).symm)
  have hi : IsIso (completedPullback i.hom) := by
    have h1 : completedPullback i.hom = (φ A).hom ≫ qOmegaSh.map i.hom ≫ (φ A).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact hφ i.hom
    rw [h1]
    infer_instance
  refine ⟨A, e, i.hom, fun h1 => ?_, hz, fun h1 => hz ?_, φ A, hφ i.hom⟩
  · have h2 : t (e.symm Polynomial.X) = e.symm Polynomial.X :=
      ConcreteCategory.congr_hom (congrArg (fun g => g.hom) h1) (e.symm Polynomial.X)
    have h3 := congrArg e h2
    simp [t] at h3
  · exact (IsZero.iff_id_eq_zero _).mpr ((IsIso.hom_inv_id (completedPullback i.hom)).symm.trans
      ((congrArg (· ≫ inv (completedPullback i.hom)) h1).trans zero_comp))

end Main

end Scalars

end Masullo.Complete.CrystallineSite.TaylorSite
