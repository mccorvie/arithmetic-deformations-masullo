module

public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalChart
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Imports

/-!
# Étale restriction of the comparison after completion at `(p, I)`: the first equivalence

Paper: Complete Theorem II.3.7.1.4 (Prismatic comparison after completion at `(p, I)`), p. 205. For
a normalized global prism and every smooth `A₀`-scheme `X` there are equivalences (II.3.7.1.10)

`LΛ_(p,I) C_A^fac(X) ≃ LΛ_(p,I) C_A^et(X) ≃ RΓ_Δ(X_p^(1)/B)`,

and (clause c5) "They are compatible with restriction to étale schemes."

This module states clause c5 for the **first** equivalence only, on the printed objects over the
original normalized base: `C_A^fac(X) = RΓ(𝒫_fac(X/A), O_fac)` is `siteCohomology f N k`,
`C_A^et(X) = RΓ(X_ét, 𝒞_{H_A})` is `etaleCohomology f N k`, the comparison is the canonical map
`facToEt f N k`, and `LΛ_(p,I)` is `primeCompletionO G p`. The main statement is
`factorialEtaleIso_restrict`.

For an étale map `π : Y ⟶ X` the two restriction maps are constructed here:

* `siteRestriction π f N k : C_A^fac(X) ⟶ C_A^fac(Y)`, restriction along the functor
  `𝒫_fac(Y/A) ⥤ 𝒫_fac(X/A)` (`siteFunctor`) which regards a presentation `(U, V)` of `Y` as a
  presentation of `X` and keeps `W`;
* `etaleRestriction π f N k : C_A^et(X) ⟶ C_A^et(Y)`, restriction along `Y_ét ⥤ X_ét`
  (`etaleComp`), with the identification of `𝒞_{H_A}` on `Y` with the restriction of `𝒞_{H_A}`
  on `X`.

Neither construction uses an unproved statement. Both are instances of `derivedRestriction`, which
is characterized by its value on ordinary global sections (`unit_derivedRestriction`).

The **second** equivalence of clause c5 is not stated here. The library has no relative prismatic
site of Bhatt and Scholze, hence no object `RΓ_Δ(X_p^(1)/B)`, no restriction map of it along
`Y → X`, and no comparison map from `C_A^et(X)` to it over the original base. The module
`CompletedSupplements.ModeledChain` has a model of that comparison, for the prime-power fractions.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleRestriction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2
open Foundations

universe u v v' w

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A]

section DerivedRestriction

variable {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
variable (v : T ⥤ S) (J : GrothendieckTopology S) (K : GrothendieckTopology T)

variable (A) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup for c5). Restriction `F ↦ F ∘ v` of sheaves of
`A`-modules along a continuous functor `v` of sites. -/
@[expose] def sheafRestriction [v.IsContinuous K J] :
    Sheaf J (ModuleCat.{u} A) ⥤ Sheaf K (ModuleCat.{u} A) :=
  v.sheafPushforwardContinuous (ModuleCat.{u} A) K J

/-- Restriction of sheaves is additive. -/
instance instAdditiveSheafRestriction [v.IsContinuous K J] :
    (sheafRestriction A v J K).Additive where

variable (A) in
/-- Restriction of global sections along `v : T ⥤ S`: the map `lim_S F → lim_T (F ∘ v)`, natural
in the sheaf `F` on `S`. -/
@[expose] def sectionsRestriction [v.IsContinuous K J] :
    globalSections A J ⟶ sheafRestriction A v J K ⋙ globalSections A K :=
  Functor.whiskerLeft (sheafToPresheaf J (ModuleCat.{u} A))
    (limitRestriction (V := ModuleCat.{u} A) v.op)

/-- Characterizing lemma for `sectionsRestriction`: the value at `t` of the restriction of a global
section is its value at `v t`. -/
theorem sectionsRestriction_π [v.IsContinuous K J] (F : Sheaf J (ModuleCat.{u} A)) (t : Tᵒᵖ) :
    (sectionsRestriction A v J K).app F ≫
      limit.π ((sheafRestriction A v J K).obj F).obj t = limit.π F.obj (v.op.obj t) :=
  limit.pre_π F.obj v.op t

private theorem sheafRestriction_exact [v.IsContinuous K J] [v.IsCocontinuous K J] :
    (sheafRestriction A v J K).PreservesHomology := by
  have (w : Sᵒᵖ) : HasLimitsOfShape (StructuredArrow w v.op) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have : (sheafRestriction A v J K).IsLeftAdjoint :=
    (v.sheafAdjunctionCocontinuous (ModuleCat.{u} A) K J).isLeftAdjoint
  have : PreservesFiniteLimits (sheafRestriction A v J K) := by
    have : PreservesFiniteLimits (sheafRestriction A v J K ⋙ sheafToPresheaf K _) :=
      inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf J (ModuleCat.{u} A) ⋙
        (Functor.whiskeringLeft _ _ _).obj v.op))
    exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf K _)
  infer_instance

/-- If `v` is continuous and cocontinuous, restriction of sheaves is exact, so it preserves the
quasi-isomorphism from a complex to its fixed injective resolution. -/
theorem sheafRestriction_inverts [v.IsContinuous K J] [v.IsCocontinuous K J]
    (F : CochainComplex.Plus (Sheaf J (ModuleCat.{u} A))) :
    IsIso (DerivedCategory.Plus.Q.map
      ((sheafRestriction A v J K).mapCochainComplexPlus.map (toInjectiveModel F))) := by
  have := sheafRestriction_exact (A := A) v J K
  refine Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso _) _ ?_
  have h : QuasiIso (toInjectiveModel F).hom := (exists_injectiveModel F).choose_spec.choose_spec
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (toInjectiveModel F).hom
    (sheafRestriction A v J K)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup for c5). Restriction of derived global
sections along a continuous and cocontinuous functor `v : T ⥤ S`, followed by a map of
coefficients `φ : F ∘ v → F'`:
`RΓ(S, F) = Γ(S, I) → Γ(T, I ∘ v) → RΓ(T, I ∘ v) ≃ RΓ(T, F ∘ v) → RΓ(T, F')`, where `F → I` is the
fixed injective resolution of `F` on `S`. -/
@[expose] def derivedRestriction [v.IsContinuous K J] [v.IsCocontinuous K J]
    {F : CochainComplex.Plus (Sheaf J (ModuleCat.{u} A))}
    {F' : CochainComplex.Plus (Sheaf K (ModuleCat.{u} A))}
    (φ : DerivedCategory.Plus.Q.obj ((sheafRestriction A v J K).mapCochainComplexPlus.obj F) ⟶
      DerivedCategory.Plus.Q.obj F') :
    (derivedGlobalSections A J).obj (DerivedCategory.Plus.Q.obj F) ⟶
      (derivedGlobalSections A K).obj (DerivedCategory.Plus.Q.obj F') :=
  haveI := sheafRestriction_inverts v J K F
  (derivedByModel (globalSections A J) F).hom ≫
    DerivedCategory.Plus.Q.map
      ((sectionsRestriction A v J K).mapCochainComplexPlus.app (injectiveModel F)) ≫
    (globalSections A K).rightDerivedFunctorPlusUnit.app
      ((sheafRestriction A v J K).mapCochainComplexPlus.obj (injectiveModel F)) ≫
    (derivedGlobalSections A K).map
      (inv (DerivedCategory.Plus.Q.map
        ((sheafRestriction A v J K).mapCochainComplexPlus.map (toInjectiveModel F))) ≫ φ)

/-- Characterizing lemma for `derivedRestriction`: on ordinary global sections it is restriction
along `v`, followed by the map of coefficients. -/
theorem unit_derivedRestriction [v.IsContinuous K J] [v.IsCocontinuous K J]
    {F : CochainComplex.Plus (Sheaf J (ModuleCat.{u} A))}
    {F' : CochainComplex.Plus (Sheaf K (ModuleCat.{u} A))}
    (φ : (sheafRestriction A v J K).mapCochainComplexPlus.obj F ⟶ F') :
    (globalSections A J).rightDerivedFunctorPlusUnit.app F ≫
        derivedRestriction v J K (DerivedCategory.Plus.Q.map φ) =
      DerivedCategory.Plus.Q.map ((sectionsRestriction A v J K).mapCochainComplexPlus.app F ≫
        (globalSections A K).mapCochainComplexPlus.map φ) ≫
        (globalSections A K).rightDerivedFunctorPlusUnit.app F' := by
  have := sheafRestriction_inverts v J K F
  let R := (sheafRestriction A v J K).mapCochainComplexPlus
  let ΓS := globalSections A J
  let ΓT := globalSections A K
  let i := toInjectiveModel F
  let ρ := (sectionsRestriction A v J K).mapCochainComplexPlus
  have h₁ : ΓS.rightDerivedFunctorPlusUnit.app F ≫ (derivedByModel ΓS F).hom =
      DerivedCategory.Plus.Q.map (ΓS.mapCochainComplexPlus.map i) := by
    have := isIso_unit_injectiveModel ΓS F
    have n := ΓS.rightDerivedFunctorPlusUnit.naturality i
    exact (Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).2 n.symm)
  have h₂ : ΓS.mapCochainComplexPlus.map i ≫ ρ.app (injectiveModel F) =
      ρ.app F ≫ ΓT.mapCochainComplexPlus.map (R.map i) := ρ.naturality i
  have h₃ := ΓT.rightDerivedFunctorPlusUnit.naturality (R.map i)
  have h₄ := ΓT.rightDerivedFunctorPlusUnit.naturality φ
  have h₅ : ΓT.rightDerivedFunctorPlusUnit.app (R.obj F) ≫
      ΓT.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (R.map i)) =
      DerivedCategory.Plus.Q.map (ΓT.mapCochainComplexPlus.map (R.map i)) ≫
        ΓT.rightDerivedFunctorPlusUnit.app (R.obj (injectiveModel F)) := h₃.symm
  have h₆ : DerivedCategory.Plus.Q.map (ΓT.mapCochainComplexPlus.map (R.map i)) ≫
      ΓT.rightDerivedFunctorPlusUnit.app (R.obj (injectiveModel F)) ≫
        ΓT.rightDerivedFunctorPlus.map (inv (DerivedCategory.Plus.Q.map (R.map i)) ≫
          DerivedCategory.Plus.Q.map φ) =
      ΓT.rightDerivedFunctorPlusUnit.app (R.obj F) ≫
        ΓT.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ) := by
    rw [← Category.assoc, ← h₅, Category.assoc, ← CategoryTheory.Functor.map_comp,
      IsIso.hom_inv_id_assoc]
  have h₇ : DerivedCategory.Plus.Q.map (ΓS.mapCochainComplexPlus.map i) ≫
      DerivedCategory.Plus.Q.map (ρ.app (injectiveModel F)) =
      DerivedCategory.Plus.Q.map (ρ.app F) ≫
        DerivedCategory.Plus.Q.map (ΓT.mapCochainComplexPlus.map (R.map i)) := by
    rw [← CategoryTheory.Functor.map_comp, h₂, CategoryTheory.Functor.map_comp]
  have h₈ : ΓT.rightDerivedFunctorPlusUnit.app (R.obj F) ≫
      ΓT.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map φ) =
      DerivedCategory.Plus.Q.map (ΓT.mapCochainComplexPlus.map φ) ≫
        ΓT.rightDerivedFunctorPlusUnit.app F' := h₄.symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₇).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₆.trans h₈)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (CategoryTheory.Functor.map_comp _ _ _).symm

end DerivedRestriction

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup for c5). For `π : Y ⟶ X` étale, the functor
`Y_ét ⥤ X_ét` which regards an affine scheme étale over `Y` as a scheme étale over `X`. -/
@[expose] def etaleComp {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π] :
    Y.AffineEtale ⥤ X.AffineEtale where
  obj U := haveI : Etale U.hom := U.prop
    Scheme.AffineEtale.mk (R := U.left.unop) (U.hom ≫ π)
  map {U V} g :=
    haveI : Etale U.hom := U.prop
    haveI : Etale V.hom := V.prop
    MorphismProperty.CostructuredArrow.homMk g.left trivial
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ π) (Foundations.ChartSite.EtaleChart.affineEtale_w g)))
  map_id _ := MorphismProperty.CostructuredArrow.Hom.ext rfl
  map_comp _ _ := MorphismProperty.CostructuredArrow.Hom.ext rfl

section Sites

/-- A presheaf of sets evaluated on a factorized map. -/
private theorem sw325_19_map_comp {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Type w) {a b c : C}
    {l : a ⟶ b} {m : b ⟶ c} {f : a ⟶ c} (h : l ≫ m = f) (y : P.obj (op c)) :
    P.map f.op y = P.map l.op (P.map m.op y) := by
  rw [← h, op_comp, P.map_comp]
  rfl

/-- Characterizing lemma for `etaleComp`: the affine scheme does not change. -/
theorem etaleComp_left {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π] (U : Y.AffineEtale) :
    ((etaleComp π).obj U).left = U.left := by rfl

/-- Characterizing lemma for `etaleComp`: the structure map is the composite with `π`. -/
theorem etaleComp_hom {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π] (U : Y.AffineEtale) :
    ((etaleComp π).obj U).hom = U.hom ≫ π := by rfl

/-- A map whose composite with an étale map is étale is étale. -/
private theorem sw325_19_etale_left {P Q Y X : Scheme.{u}} {a : P ⟶ Q} {b : Q ⟶ Y} {π : Y ⟶ X}
    [Etale π] {c : P ⟶ X} (hc : Etale c) (w : a ≫ b ≫ π = c) : Etale (a ≫ b) := by
  have : Etale ((a ≫ b) ≫ π) := by rwa [Category.assoc, w]
  exact Etale.of_comp _ π

/-- Let `v : Z → W` be a map of schemes étale over `X`, with `W` étale over `Y`. Then `Z` is étale
over `Y` through `v`, and every `X`-map from `Z` to a scheme étale over `Y` which agrees with `v`
on the maps to `Y` is a `Y`-map. -/
private theorem sw325_19_exists_lift {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π] {W : Y.AffineEtale}
    {Z : X.AffineEtale} (v : Z ⟶ (etaleComp π).obj W) :
    ∃ (Z' : Y.AffineEtale) (v' : Z' ⟶ W) (e : Z ≅ (etaleComp π).obj Z'),
      e.hom ≫ (etaleComp π).map v' = v ∧
      Set.range (Spec.map v'.left.unop) = Set.range (Spec.map v.left.unop) ∧
      ∀ (W₂ : Y.AffineEtale) (v₂ : Z ⟶ (etaleComp π).obj W₂),
        Spec.map v₂.left.unop ≫ W₂.hom = Spec.map v.left.unop ≫ W.hom →
          ∃ v₂' : Z' ⟶ W₂, e.hom ≫ (etaleComp π).map v₂' = v₂ := by
  have hZ : Spec.map v.left.unop ≫ W.hom ≫ π = Z.hom :=
    ChartSite.EtaleChart.affineEtale_w v
  have : Etale (Spec.map v.left.unop ≫ W.hom) := sw325_19_etale_left Z.prop hZ
  let Z' : Y.AffineEtale := .mk (R := Z.left.unop) (Spec.map v.left.unop ≫ W.hom)
  have hom : ((etaleComp π).obj Z').hom = Z.hom := (Category.assoc _ _ _).trans hZ
  let e₁ : Z ⟶ (etaleComp π).obj Z' := MorphismProperty.CostructuredArrow.homMk
    (𝟙 Z.left) trivial ((congrArg (· ≫ _) (Spec.map_id _)).trans ((Category.id_comp _).trans hom))
  let e₂ : (etaleComp π).obj Z' ⟶ Z := MorphismProperty.CostructuredArrow.homMk
    (𝟙 Z.left) trivial ((congrArg (· ≫ _) (Spec.map_id _)).trans
      ((Category.id_comp _).trans hom.symm))
  refine ⟨Z', MorphismProperty.CostructuredArrow.homMk v.left trivial rfl,
    ⟨e₁, e₂, MorphismProperty.CostructuredArrow.Hom.ext (Category.id_comp _),
      MorphismProperty.CostructuredArrow.Hom.ext (Category.id_comp _)⟩,
    MorphismProperty.CostructuredArrow.Hom.ext (Category.id_comp _), rfl, fun W₂ v₂ hv₂ =>
      ⟨MorphismProperty.CostructuredArrow.homMk v₂.left trivial hv₂,
        MorphismProperty.CostructuredArrow.Hom.ext (Category.id_comp _)⟩⟩

/-- The functor `Y_ét ⥤ X_ét` is continuous: étale sheaves on `X` restrict to étale sheaves on
`Y`. -/
theorem etaleComp_isContinuous {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π] :
    (etaleComp π).IsContinuous (Scheme.AffineEtale.topology Y) (Scheme.AffineEtale.topology X) := by
  refine Functor.isContinuous_of_coverPreserving ⟨fun P {W T x} hx {Y₁ Y₂ Z} f₁ f₂ {g₁ g₂} h₁ h₂
    hf => ?_⟩ ⟨fun {W S} hS => ?_⟩
  · obtain ⟨Z', v', e, hv', -, hl⟩ := sw325_19_exists_lift π f₁
    obtain ⟨v₂, hv₂⟩ := hl Y₂ f₂ (by
      have hw := congrArg (fun t => Spec.map t.left.unop ≫ W.hom) hf
      have e₁ : Spec.map (f₁ ≫ (etaleComp π).map g₁).left.unop ≫ W.hom =
          Spec.map f₁.left.unop ≫ Y₁.hom :=
        (congrArg (· ≫ W.hom) (Spec.map_comp _ _)).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (ChartSite.EtaleChart.affineEtale_w g₁)))
      have e₂ : Spec.map (f₂ ≫ (etaleComp π).map g₂).left.unop ≫ W.hom =
          Spec.map f₂.left.unop ≫ Y₂.hom :=
        (congrArg (· ≫ W.hom) (Spec.map_comp _ _)).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (ChartSite.EtaleChart.affineEtale_w g₂)))
      exact e₂.symm.trans (hw.symm.trans e₁))
    have hc : v' ≫ g₁ = v₂ ≫ g₂ := by
      refine MorphismProperty.CostructuredArrow.Hom.ext ?_
      have hm : (etaleComp π).map (v' ≫ g₁) = (etaleComp π).map (v₂ ≫ g₂) := by
        rw [← cancel_epi e.hom, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          reassoc_of% hv', reassoc_of% hv₂, hf]
      exact congrArg (fun t => t.left) hm
    have := congrArg (P.obj.map e.hom.op) (hx v' v₂ h₁ h₂ hc)
    rw [← hv', ← hv₂, op_comp, op_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]
    exact this
  · rw [ChartSite.EtaleChart.mem_affineEtale_topology] at hS ⊢
    intro x
    obtain ⟨V, v, hv, hx⟩ := hS x
    exact ⟨_, (etaleComp π).map v, Sieve.image_mem_functorPushforward _ _ hv, hx⟩

/-- The functor `Y_ét ⥤ X_ét` is cocontinuous: a covering over `X` of a scheme étale over `Y` is a
covering over `Y`. -/
theorem etaleComp_isCocontinuous {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π] :
    (etaleComp π).IsCocontinuous (Scheme.AffineEtale.topology Y)
      (Scheme.AffineEtale.topology X) where
  cover_lift {W S} hS := by
    rw [ChartSite.EtaleChart.mem_affineEtale_topology] at hS ⊢
    intro x
    obtain ⟨V, v, hv, hx⟩ := hS x
    obtain ⟨Z', v', e, hv', hr, -⟩ := sw325_19_exists_lift π v
    refine ⟨Z', v', ?_, hr.symm ▸ hx⟩
    change S ((etaleComp π).map v')
    rw [(Iso.eq_inv_comp e).2 hv']
    exact S.downward_closed hv _

variable {I : Type v} [Category.{u} I] (D : I ⥤ CommAlgCat.{u} A)

/-- The inclusion of the small affine étale site of one chart into the site of étale charts is
continuous. -/
theorem atIndex_isContinuous (i : I) :
    (ChartSite.EtaleChart.atIndex D i).IsContinuous (Scheme.AffineEtale.topology _)
      (ChartSite.EtaleChart.topology D) := by
  refine Functor.isContinuous_of_coverPreserving ⟨fun P {W T x} hx {Y₁ Y₂ Z} f₁ f₂ {g₁ g₂} h₁ h₂
    hf => ?_⟩ ⟨fun {W S} hS => ?_⟩
  · obtain ⟨W', v', g', hp, -⟩ := ChartSite.EtaleChart.exists_isPullback
      ((ChartSite.EtaleChart.atIndex D i).map g₁) g₂
    have hi : g'.indices = 𝟙 i := (Category.id_comp _).symm.trans
      ((congrArg ChartSite.EtaleChart.Hom.indices hp.w).trans (Category.id_comp _))
    let g'' : W' ⟶ Y₂ := MorphismProperty.CostructuredArrow.homMk g'.pullback.op trivial
      (g'.w.trans ((congrArg (fun t => W'.hom ≫ ChartSite.chartSchemeMap D t) hi).trans
        ((congrArg (W'.hom ≫ ·) (ChartSite.chartSchemeMap_id D i)).trans (Category.comp_id _))))
    have hg : (ChartSite.EtaleChart.atIndex D i).map g'' = g' :=
      ChartSite.EtaleChart.Hom.ext hi.symm rfl
    have hc : v' ≫ g₁ = g'' ≫ g₂ := by
      refine MorphismProperty.CostructuredArrow.Hom.ext (Quiver.Hom.unop_inj ?_)
      exact congrArg ChartSite.EtaleChart.Hom.pullback hp.w.symm
    obtain ⟨l, hl₂, hl₁⟩ : ∃ l : Z ⟶ (ChartSite.EtaleChart.atIndex D i).obj W',
        l ≫ (ChartSite.EtaleChart.atIndex D i).map g'' = f₂ ∧
          l ≫ (ChartSite.EtaleChart.atIndex D i).map v' = f₁ :=
      ⟨hp.lift f₂ f₁ hf.symm, (congrArg (_ ≫ ·) hg).trans (hp.lift_fst f₂ f₁ hf.symm),
        hp.lift_snd f₂ f₁ hf.symm⟩
    have := congrArg (P.obj.map l.op) (hx v' g'' h₁ h₂ hc)
    have e₁ := sw325_19_map_comp P.obj hl₁ (x g₁ h₁)
    have e₂ := sw325_19_map_comp P.obj hl₂ (x g₂ h₂)
    exact e₁.trans (this.trans e₂.symm)
  · intro x
    obtain ⟨V, v, hv, hx⟩ := (ChartSite.EtaleChart.mem_affineEtale_topology _ _).1 hS x
    exact ⟨V, v, Sieve.image_mem_functorPushforward (ChartSite.EtaleChart.atIndex D i) _ hv, hx⟩

variable {D} in
/-- A presheaf of sets, in any universe, on the site of étale charts is a sheaf if its restriction
to the étale site of every chart is a sheaf. This is `ChartSite.EtaleChart.isSheaf_of_atIndex`
without its restriction on the universe. -/
private theorem sw325_19_isSheaf_of_atIndex {P : (ChartSite.EtaleChart D)ᵒᵖ ⥤ Type w}
    (h : ∀ i, Presieve.IsSheaf (Scheme.AffineEtale.topology _)
      ((ChartSite.EtaleChart.atIndex D i).op ⋙ P)) :
    Presieve.IsSheaf (ChartSite.EtaleChart.topology D) P := by
  intro Y S hS s hs
  have hfib (Z : ChartSite.EtaleChart D) {T : Sieve Z} (hT : ChartSite.EtaleChart.Covers Z T) :
      Presieve.IsSheafFor ((ChartSite.EtaleChart.atIndex D Z.index).op ⋙ P)
        (Sieve.functorPullback (X := Z.W) (ChartSite.EtaleChart.atIndex D Z.index) T).arrows :=
    h Z.index _ ((ChartSite.EtaleChart.mem_topology_iff Z T).1 hT)
  obtain ⟨t, ht, hunique⟩ := hfib Y hS
    (s.functorPullback (ChartSite.EtaleChart.atIndex D Y.index))
    (hs.functorPullback (ChartSite.EtaleChart.atIndex D Y.index))
  have hc := hs.to_sieveCompatible
  let R : Sieve Y :=
    { arrows := fun _ g => ∃ hg : S g, P.map g.op t = s g hg
      downward_closed := by
        rintro Z T g ⟨hg, ha⟩ l
        exact ⟨S.downward_closed hg l, by
          calc
            P.map (l ≫ g).op t = P.map l.op (P.map g.op t) := by
              rw [op_comp, P.map_comp]
              rfl
            _ = P.map l.op (s g hg) := congrArg (fun x => P.map l.op x) ha
            _ = _ := (hc g l hg).symm⟩ }
  have hR : ChartSite.EtaleChart.Covers Y R := by
    intro x
    obtain ⟨W, v, hv, hx⟩ := hS x
    exact ⟨W, v, ⟨hv, ht v hv⟩, hx⟩
  refine ⟨t, ?_, fun b hb => hunique b fun V l hl =>
    hb ((ChartSite.EtaleChart.atIndex D Y.index).map l) hl⟩
  intro Z g hg
  apply (hfib Z (hR.pullback g)).isSeparatedFor.ext
  intro U l hl
  let j := Z.vertical l
  obtain ⟨hgj, he⟩ : R (j ≫ g) := hl
  have he' := he.trans (hc g j hg)
  rw [op_comp, P.map_comp] at he'
  exact he'

end Sites

section Generic

variable {I : Type v} [Category.{u} I] {I' : Type v'} [Category.{u} I']
variable {D : I ⥤ CommAlgCat.{u} A} {D' : I' ⥤ CommAlgCat.{u} A}
variable (U : I' ⥤ I) (α : U ⋙ D ≅ D')

/-- The isomorphism `T'_i ≅ T_{U i}` of charts given by an isomorphism `α` from the restriction of
the diagram of rings `D` along `U` to `D'`. -/
@[expose] def schemeIso (i : I') :
    ChartSite.chartScheme D' i ≅ ChartSite.chartScheme D (U.obj i) where
  hom := Spec.map (CommRingCat.ofHom (α.hom.app i).hom.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (α.inv.app i).hom.toRingHom)
  hom_inv_id := (Spec.map_comp _ _).symm.trans ((congrArg (fun t : D'.obj i ⟶ D'.obj i =>
    Spec.map (CommRingCat.ofHom t.hom.toRingHom)) (α.inv_hom_id_app i)).trans (Spec.map_id _))
  inv_hom_id := (Spec.map_comp _ _).symm.trans ((congrArg (fun t =>
    Spec.map (CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom)) (α.hom_inv_id_app i)).trans
      (Spec.map_id _))

/-- The isomorphisms `schemeIso` are natural in the index. -/
theorem schemeIso_naturality {i j : I'} (g : i ⟶ j) :
    (schemeIso U α j).hom ≫ ChartSite.chartSchemeMap D (U.map g) =
      ChartSite.chartSchemeMap D' g ≫ (schemeIso U α i).hom :=
  (Spec.map_comp (CommRingCat.ofHom (D.map (U.map g)).hom.toRingHom) _).symm.trans
    ((congrArg (fun t => Spec.map (CommRingCat.ofHom (CommAlgCat.Hom.hom t).toRingHom))
      (α.hom.naturality g)).trans (Spec.map_comp
        (CommRingCat.ofHom (α.hom.app i).hom.toRingHom)
        (CommRingCat.ofHom (D'.map g).hom.toRingHom)))

/-- Paper: Complete Definition II.2.1.1.1, p. 158 (functoriality in the diagram of rings). The
functor of sites `(i, W) ↦ (U i, W)`, where `W → T'_i ≅ T_{U i}`. -/
@[expose] def reindexCharts : ChartSite.EtaleChart D' ⥤ ChartSite.EtaleChart D where
  obj W := ⟨U.obj W.index, (etaleComp (schemeIso U α W.index).hom).obj W.W⟩
  map {W W'} g := ⟨U.map g.indices, g.pullback,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (schemeIso U α W'.index).hom) g.w).trans
      ((Category.assoc _ _ _).trans ((congrArg (W.W.hom ≫ ·)
        (schemeIso_naturality U α g.indices).symm).trans (Category.assoc _ _ _).symm)))⟩
  map_id _ := ChartSite.EtaleChart.Hom.ext (U.map_id _) rfl
  map_comp _ _ := ChartSite.EtaleChart.Hom.ext (U.map_comp _ _) rfl

/-- `reindexCharts` on the maps with fixed index. -/
theorem reindexCharts_vertical (W : ChartSite.EtaleChart D')
    {V : (ChartSite.chartScheme D' W.index).AffineEtale} (v : V ⟶ W.W) :
    (reindexCharts U α).map (W.vertical v) = ((reindexCharts U α).obj W).vertical
      ((etaleComp (schemeIso U α W.index).hom).map v) :=
  ChartSite.EtaleChart.Hom.ext (U.map_id _) rfl

/-- At a fixed index `i` the functor `reindexCharts` is composition with `T'_i ≅ T_{U i}`. -/
@[expose] def atIndexReindex (i : I') : ChartSite.EtaleChart.atIndex D' i ⋙ reindexCharts U α ≅
    etaleComp (schemeIso U α i).hom ⋙ ChartSite.EtaleChart.atIndex D (U.obj i) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun g => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact ChartSite.EtaleChart.Hom.ext (U.map_id _) rfl)

/-- `reindexCharts` is continuous. -/
theorem reindexCharts_isContinuous :
    (reindexCharts U α).IsContinuous (ChartSite.EtaleChart.topology D')
      (ChartSite.EtaleChart.topology D) where
  op_comp_isSheaf_of_types P := by
    refine sw325_19_isSheaf_of_atIndex fun i => ?_
    have := etaleComp_isContinuous (schemeIso U α i).hom
    have := atIndex_isContinuous D (U.obj i)
    have h₁ := (ChartSite.EtaleChart.atIndex D (U.obj i)).op_comp_isSheaf_of_isSheaf_type
      (Scheme.AffineEtale.topology _) ((isSheaf_iff_isSheaf_of_type _ _).1 P.property)
    have h₂ := (etaleComp (schemeIso U α i).hom).op_comp_isSheaf_of_isSheaf_type
      (Scheme.AffineEtale.topology _) h₁
    exact Presieve.isSheaf_iso _
      (Functor.isoWhiskerRight (NatIso.op (atIndexReindex U α i)) P.obj) h₂

/-- `reindexCharts` is cocontinuous. -/
theorem reindexCharts_isCocontinuous :
    (reindexCharts U α).IsCocontinuous (ChartSite.EtaleChart.topology D')
      (ChartSite.EtaleChart.topology D) where
  cover_lift {W S} hS := by
    intro x
    obtain ⟨V, v, hv, hx⟩ := hS x
    obtain ⟨Z', v', e, hv', hr, -⟩ := sw325_19_exists_lift (schemeIso U α W.index).hom v
    refine ⟨Z', v', ?_, hr.symm ▸ hx⟩
    change S ((reindexCharts U α).map (W.vertical v'))
    have he : (reindexCharts U α).map (W.vertical v') =
        (⟨U.obj W.index, V⟩ : ChartSite.EtaleChart D).vertical e.inv ≫
          ((reindexCharts U α).obj W).vertical v :=
      (reindexCharts_vertical U α W v').trans
        ((congrArg ((reindexCharts U α).obj W).vertical ((Iso.eq_inv_comp e).2 hv')).trans
          (ChartSite.EtaleChart.vertical_comp _ v e.inv).symm)
    exact he ▸ S.downward_closed hv _

/-- `reindexCharts` preserves the structure map `A → Γ(W, O_W)`. -/
theorem scalars_reindexCharts (W : ChartSite.EtaleChart D') :
    ChartSite.EtaleChart.scalars D ((reindexCharts U α).obj W) =
      ChartSite.EtaleChart.scalars D' W := by
  have h : Spec.preimage (W.W.hom ≫ (schemeIso U α W.index).hom) =
      CommRingCat.ofHom (α.hom.app W.index).hom.toRingHom ≫ Spec.preimage W.W.hom :=
    (Spec.preimage_comp _ _).trans (congrArg (· ≫ Spec.preimage W.W.hom) (Spec.preimage_map _))
  refine RingHom.ext fun a => ?_
  refine (ConcreteCategory.congr_hom h (algebraMap A (D.obj (U.obj W.index)) a)).trans ?_
  exact congrArg (Spec.preimage W.W.hom).hom ((α.hom.app W.index).hom.commutes a)

/-- The identification of the restriction of the structure sheaf along `reindexCharts` with the
structure sheaf: on `(i, W)` both have the sections `Γ(W, O_W)`, and the map is the identity. -/
@[expose] def structureSheafPullback :
    (reindexCharts U α).op ⋙ (ChartSite.EtaleChart.structureSheaf D).obj ⟶
      (ChartSite.EtaleChart.structureSheaf D').obj where
  app W := ModuleCat.ofHom
    (X := (ChartSite.EtaleChart.structureSheaf D).obj.obj (op ((reindexCharts U α).obj W.unop)))
    (Y := (ChartSite.EtaleChart.structureSheaf D').obj.obj W)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => congrArg (fun t : W.unop.W.left.unop =>
        t * (show W.unop.W.left.unop from x))
          (RingHom.congr_fun (scalars_reindexCharts U α W.unop) a) }
  naturality _ _ _ := rfl

/-- The structure sheaf restricts to the structure sheaf. -/
theorem structureSheafPullback_isIso : IsIso (structureSheafPullback U α) := by
  have (W : (ChartSite.EtaleChart D')ᵒᵖ) : IsIso ((structureSheafPullback U α).app W) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact Function.bijective_id
  exact NatIso.isIso_of_isIso_app _

end Generic

variable {X Y : Scheme.{u}} {G : ADIV.AllOrders.Prism A}

/-- The structure map `A₀ → Γ(U, O_U)` is the same over `X` and over `Y`. -/
theorem chartScalars_etaleComp (π : Y ⟶ X) [Etale π]
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (U : Y.AffineEtale) :
    chartScalars f ((etaleComp π).obj U) = chartScalars (π ≫ f) U :=
  congrArg (fun t => (Spec.preimage t).hom) (Category.assoc U.hom π f)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup for c5). A presentation `(U, V)` of `Y` is a
presentation of `X`: `U` is étale over `X` through `π`, and `V` still generates `Γ(U, O_U)` over
`A₀`. -/
@[expose] def restrictChart (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    Chart (π ≫ f) ⥤ Chart f where
  obj C := ⟨(etaleComp π).obj C.U, C.V, by
    rw [chartScalars_etaleComp π f C.U]
    exact C.generates⟩
  map g := ⟨(etaleComp π).map g.base, g.labels⟩
  map_id _ := Chart.Hom.ext ((etaleComp π).map_id _)
  map_comp _ _ := Chart.Hom.ext ((etaleComp π).map_comp _ _)

/-- The kernel of evaluation depends only on the structure map from `A₀`. -/
private theorem sw325_19_ker_congr {R : Type u} [CommRing R] (V : Finset R) (a : ℕ)
    {φ ψ : A ⧸ G.I →+* R} (h : φ = ψ) :
    RingHom.ker (MvPolynomial.eval₂Hom (σ := Fin (a + 1) × V) (φ.comp (Ideal.Quotient.mk G.I))
      (fun i => i.2.val)) =
    RingHom.ker (MvPolynomial.eval₂Hom (ψ.comp (Ideal.Quotient.mk G.I)) (fun i => i.2.val)) := by
  rw [h]

/-- The kernel of `A[T_{j,v}] → Γ(U, O_U)` is the same over `X` and over `Y`. -/
theorem restrictChart_kernel (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (C : Chart (π ≫ f)) (a : ℕ) : ((restrictChart π f).obj C).kernel a = C.kernel a :=
  sw325_19_ker_congr C.V a (chartScalars_etaleComp π f C.U)

section Levels

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The identity substitution of variables carries an ideal into every larger one. -/
theorem le_comap_rename_id {σ : Type u} {K K' : Ideal (MvPolynomial σ A)} (h : K ≤ K') :
    K ≤ K'.comap (MvPolynomial.rename (R := A) (id : σ → σ)) := fun x hx => by
  rw [Ideal.mem_comap, MvPolynomial.rename_id_apply]
  exact h hx

/-- For ideals `K ≤ K'` of `A[T]` containing `I`, the map of the rings `F/G_r` given by the identity
substitution of variables. -/
@[expose] def levelHom {σ : Type u} {K K' : Ideal (MvPolynomial σ A)}
    (hK : G.I.map (algebraMap A _) ≤ K) (hK' : G.I.map (algebraMap A _) ≤ K') (h : K ≤ K')
    (r : ℕ+) :
    (ADIV.AllOrders.adams N σ k K ⧸ N.factorialLevel k hK r) →ₐ[A]
      (ADIV.AllOrders.adams N σ k K' ⧸ N.factorialLevel k hK' r) :=
  Ideal.quotientMapₐ _ (N.adamsMap k id (le_comap_rename_id h))
    (N.adamsMap_level k hK hK' id _ le_rfl)

/-- For equal ideals the maps `levelHom` are mutually inverse. -/
theorem levelHom_comp {σ : Type u} {K K' : Ideal (MvPolynomial σ A)}
    (hK : G.I.map (algebraMap A _) ≤ K) (hK' : G.I.map (algebraMap A _) ≤ K') (h : K ≤ K')
    (h' : K' ≤ K) (r : ℕ+) :
    (levelHom N k hK' hK h' r).comp (levelHom N k hK hK' h r) =
      AlgHom.id A _ := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine congrArg (Ideal.Quotient.mk (N.factorialLevel k hK r)) (Subtype.ext ?_)
  have e := RingHom.congr_fun (N.renameLocalization_id (σ := σ))
  exact (e _).trans (e _)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup for c5). The rings `B^a_{U,V,r}` of a
presentation of `Y`, formed over `X` and over `Y`, are the same. -/
@[expose] def levelIso (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (C : Chart (π ≫ f)) (a : ℕ) (r : ℕ+) :
    ((restrictChart π f).obj C).Level N k a r ≅ C.Level N k a r where
  hom := CommAlgCat.ofHom (levelHom N k _ _ (restrictChart_kernel π f C a).le r)
  inv := CommAlgCat.ofHom (levelHom N k _ _ (restrictChart_kernel π f C a).ge r)
  hom_inv_id := CommAlgCat.hom_ext (levelHom_comp N k _ _ (restrictChart_kernel π f C a).le
    (restrictChart_kernel π f C a).ge r)
  inv_hom_id := CommAlgCat.hom_ext (levelHom_comp N k _ _ (restrictChart_kernel π f C a).ge
    (restrictChart_kernel π f C a).le r)

/-- Characterizing lemma for `levelIso`: it is the identity on the algebra of fractions. -/
theorem levelIso_mk (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (C : Chart (π ≫ f)) (a : ℕ) (r : ℕ+)
    (x : ADIV.AllOrders.adams N (C.Variables a) k (((restrictChart π f).obj C).kernel a))
    (y : ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a)) (hxy : x.val = y.val) :
    (levelIso N k π f C a r).hom.hom (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y :=
  congrArg (Ideal.Quotient.mk (N.factorialLevel k (C.ideal_le_kernel a) r)) (Subtype.ext
    ((RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a)) x.val).trans hxy))

/-- The indices `(U, V, a, r)` of the site of `Y` as indices of the site of `X`. -/
@[expose] def restrictIndex (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    Index (π ≫ f) ⥤ Index f :=
  ((restrictChart π f).prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)

/-- The diagram of rings `(U, V, a, r) ↦ B^a_{U,V,r}` of `Y` is the restriction of that of `X`. -/
@[expose] def levelFunctorIso (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) :
    restrictIndex π f ⋙ levelFunctor f N k ≅ levelFunctor (π ≫ f) N k :=
  NatIso.ofComponents (fun i => levelIso N k π f i.1.1 i.1.2.len (OrderDual.ofDual i.2)) (by
    intro i j g
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine congrArg (Ideal.Quotient.mk (N.factorialLevel k (j.1.1.ideal_le_kernel j.1.2.len)
      (OrderDual.ofDual j.2))) (Subtype.ext ?_)
    have e (τ : Type u) := RingHom.congr_fun (N.renameLocalization_id (σ := τ))
    exact (e _ _).trans (congrArg (N.renameLocalization (Chart.substitute g.1.1 g.1.2))
      (e (i.1.1.Variables i.1.2.len) x.val).symm))

end Levels

variable (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section Site

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup for c5). The functor
`𝒫_fac(Y/A) ⥤ 𝒫_fac(X/A)`, `((U, V, a, r), W) ↦ ((U, V, a, r), W)`, for `π : Y ⟶ X` étale. -/
@[expose] def siteFunctor : EtaleChart (π ≫ f) N k ⥤ EtaleChart f N k :=
  reindexCharts (restrictIndex π f) (levelFunctorIso N k π f)

/-- The functor `𝒫_fac(Y/A) ⥤ 𝒫_fac(X/A)` is continuous. -/
theorem siteFunctor_isContinuous : (siteFunctor π f N k).IsContinuous
    (EtaleChart.topology (π ≫ f) N k) (EtaleChart.topology f N k) :=
  reindexCharts_isContinuous (restrictIndex π f) (levelFunctorIso N k π f)

/-- The functor `𝒫_fac(Y/A) ⥤ 𝒫_fac(X/A)` is cocontinuous. -/
theorem siteFunctor_isCocontinuous : (siteFunctor π f N k).IsCocontinuous
    (EtaleChart.topology (π ≫ f) N k) (EtaleChart.topology f N k) :=
  reindexCharts_isCocontinuous (restrictIndex π f) (levelFunctorIso N k π f)

attribute [local instance] siteFunctor_isContinuous siteFunctor_isCocontinuous

/-- The restriction of `O_fac` on `𝒫_fac(X/A)` to `𝒫_fac(Y/A)` is `O_fac`. On an object `W` the
map is the identity of `Γ(W, O_W)`. -/
@[expose] def functionsPullback :
    (sheafRestriction A (siteFunctor π f N k) (EtaleChart.topology f N k)
      (EtaleChart.topology (π ≫ f) N k)).obj (EtaleChart.structureSheaf f N k) ⟶
        EtaleChart.structureSheaf (π ≫ f) N k :=
  ⟨structureSheafPullback (restrictIndex π f) (levelFunctorIso N k π f)⟩

/-- Characterizing lemma for `functionsPullback`: on an object `W` of `𝒫_fac(Y/A)` it is the
identity of `Γ(W, O_W)`. -/
theorem functionsPullback_apply (W : EtaleChart (π ≫ f) N k) (x : W.W.left.unop) :
    (functionsPullback π f N k).hom.app (op W) x = x := by rfl

/-- The structure sheaf `O_fac` of `𝒫_fac(X/A)` restricts to the structure sheaf of `𝒫_fac(Y/A)`. -/
theorem functionsPullback_isIso : IsIso (functionsPullback π f N k) := by
  have : IsIso ((sheafToPresheaf (EtaleChart.topology (π ≫ f) N k) (ModuleCat.{u} A)).map
      (functionsPullback π f N k)) :=
    structureSheafPullback_isIso (restrictIndex π f) (levelFunctorIso N k π f)
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

/-- The map `functionsPullback`, for the complexes `O_fac[0]`. -/
@[expose] def structureComplexPullback :
    (sheafRestriction A (siteFunctor π f N k) (EtaleChart.topology f N k)
      (EtaleChart.topology (π ≫ f) N k)).mapCochainComplexPlus.obj (structureComplex f N k) ⟶
        structureComplex (π ≫ f) N k :=
  ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex (sheafRestriction A (siteFunctor π f N k)
      (EtaleChart.topology f N k) (EtaleChart.topology (π ≫ f) N k)) (.up ℤ) 0).hom.app
        (EtaleChart.structureSheaf f N k) ≫
      (HomologicalComplex.single _ (.up ℤ) 0).map (functionsPullback π f N k))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup for c5). Restriction of the cohomology of the
global prismatic site along an étale map `π : Y ⟶ X`,
`C_A^fac(X) = RΓ(𝒫_fac(X/A), O_fac) ⟶ RΓ(𝒫_fac(Y/A), O_fac) = C_A^fac(Y)`. -/
@[expose] def siteRestriction : siteCohomology f N k ⟶ siteCohomology (π ≫ f) N k :=
  derivedRestriction (siteFunctor π f N k) (EtaleChart.topology f N k)
    (EtaleChart.topology (π ≫ f) N k)
    (DerivedCategory.Plus.Q.map (structureComplexPullback π f N k))

/-- Characterizing lemma for `siteRestriction`: on ordinary global sections of `O_fac[0]` it is
restriction of sections along `𝒫_fac(Y/A) ⥤ 𝒫_fac(X/A)`. -/
theorem unit_siteRestriction :
    (globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app
        (structureComplex f N k) ≫ siteRestriction π f N k =
      DerivedCategory.Plus.Q.map ((sectionsRestriction A (siteFunctor π f N k)
          (EtaleChart.topology f N k)
          (EtaleChart.topology (π ≫ f) N k)).mapCochainComplexPlus.app (structureComplex f N k) ≫
        (globalSections A (EtaleChart.topology (π ≫ f) N k)).mapCochainComplexPlus.map
          (structureComplexPullback π f N k)) ≫
        (globalSections A (EtaleChart.topology (π ≫ f) N k)).rightDerivedFunctorPlusUnit.app
          (structureComplex (π ≫ f) N k) :=
  unit_derivedRestriction _ _ _ _

end Site

section Etale

/-- The isomorphism `levelFunctorIso`, on underlying `A`-modules. -/
@[expose] def levelModulesIso : levelModules (π ≫ f) N k ≅
    restrictIndex π f ⋙ levelModules f N k :=
  Functor.isoWhiskerRight (levelFunctorIso N k π f).symm
    (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙ forget₂ _ (ModuleCat.{u} A))

/-- Limits preserve commutative squares. -/
private theorem sw325_19_lim_square {J V : Type*} [Category* J] [Category* V] [HasLimitsOfShape J V]
    {F F₁ F₂ H : J ⥤ V} {a : F ⟶ F₁} {b : F₁ ⟶ H} {c : F ⟶ F₂} {d : F₂ ⟶ H}
    (e : ∀ j, a.app j ≫ b.app j = c.app j ≫ d.app j) :
    lim.map a ≫ lim.map b = lim.map c ≫ lim.map d :=
  (lim.map_comp a b).symm.trans ((congrArg lim.map (NatTrans.ext (funext e))).trans
    (lim.map_comp c d))

/-- The differential of normalized cochains is the alternating sum of the cofaces. -/
private theorem sw325_19_cochains_d {D : Type*} [Category* D]
    (F : D ⥤ CosimplicialObject (ModuleCat.{u} A)) (a : ℕ) (C : D)
    (x : ADIII.cosimplicialNormSubmodule (F.obj C) a) :
    ((((normalizedCochains F).d a (a + 1)).app C).hom x :
      ChartSite.cosimplicialNormSubmodule (F.obj C) (a + 1)).val =
      ChartSite.cosimplicialCofaceSum (F.obj C) a x.val := by
  unfold normalizedCochains ChartSite.normalizedCochains
  dsimp only [CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

/-- Normalized cochains are functorial: a map `η : F' → F ∘ U` of diagrams of cosimplicial modules
induces a map from the normalized cochains of `F'` to the restriction along `U` of those of `F`. -/
@[expose] def cochainsMap {D : Type*} [Category* D] {D' : Type*} [Category* D'] (U : D' ⥤ D)
    {F : D ⥤ CosimplicialObject (ModuleCat.{u} A)} {F' : D' ⥤ CosimplicialObject (ModuleCat.{u} A)}
    (η : F' ⟶ U ⋙ F) : normalizedCochains F' ⟶
      (((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj U).mapHomologicalComplex (.up ℕ)).obj
        (normalizedCochains F) where
  f a :=
    { app := fun C => ModuleCat.ofHom (((η.app C).app (.mk a)).hom.restrict
        (normMap_mem (η.app C) a))
      naturality := fun C C' g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality g) (.mk a)) x.val }
  comm' := by
    rintro a _ rfl
    refine NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext ?_))
    refine (sw325_19_cochains_d F a (U.obj C) _).trans (Eq.trans ?_
      (congrArg ((η.app C).app (.mk (a + 1))).hom (sw325_19_cochains_d F' a C x)).symm)
    exact (normMap_cofaceSum (η.app C) a x.val).symm

/-- An isomorphism of diagrams induces an isomorphism on normalized cochains. -/
theorem cochainsMap_isIso {D : Type*} [Category* D] {D' : Type*} [Category* D'] (U : D' ⥤ D)
    {F : D ⥤ CosimplicialObject (ModuleCat.{u} A)} {F' : D' ⥤ CosimplicialObject (ModuleCat.{u} A)}
    (η : F' ⟶ U ⋙ F) [IsIso η] : IsIso (cochainsMap U η) := by
  have (a : ℕ) : IsIso ((cochainsMap U η).f a) := by
    have (C : D') : IsIso (((cochainsMap U η).f a).app C) := by
      have hi := ConcreteCategory.congr_hom (congrArg (fun t => t.app (.mk a))
        (IsIso.hom_inv_id (η.app C)))
      have hi' := ConcreteCategory.congr_hom (congrArg (fun t => t.app (.mk a))
        (IsIso.inv_hom_id (η.app C)))
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun x y hxy => Subtype.ext ?_, fun y => ?_⟩
      · exact (hi x.val).symm.trans ((congrArg ((inv (η.app C)).app (.mk a)).hom
          (congrArg Subtype.val hxy)).trans (hi y.val))
      · exact ⟨⟨_, normMap_mem (inv (η.app C)) a y.val y.property⟩, Subtype.ext (hi' y.val)⟩
    exact NatIso.isIso_of_isIso_app _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Paper: Complete Definition II.1.6.1.1, p. 155, and Theorem II.3.7.1.4, p. 205 (setup for c5).
The cosimplicial modules `D^•_{U,V} = lim_r B^•_{U,V,r}` of `Y` are the restriction of those of
`X`. -/
@[expose] def completedLevelsIso : completedLevels (π ≫ f) N k ≅
    restrictChart π f ⋙ completedLevels f N k :=
  NatIso.ofComponents (fun C => NatIso.ofComponents (fun a => lim.mapIso
    (NatIso.ofComponents (fun r => (levelModulesIso π f N k).app ((C, a), r))
      (fun g => (levelModulesIso π f N k).hom.naturality
        (show (((C, a), _) : Index (π ≫ f)) ⟶ ((C, a), _) from ((𝟙 C, 𝟙 a), g)))))
      (fun {a b} θ => by
        exact sw325_19_lim_square fun r => (levelModulesIso π f N k).hom.naturality
          (show (((C, a), r) : Index (π ≫ f)) ⟶ ((C, b), r) from ((𝟙 C, θ), 𝟙 r))))
      (fun {C C'} g => by
        refine NatTrans.ext (funext fun a => ?_)
        exact sw325_19_lim_square fun r => (levelModulesIso π f N k).hom.naturality
          (show (((C, a), r) : Index (π ≫ f)) ⟶ ((C', a), r) from ((g, 𝟙 a), 𝟙 r)))

/-- Base change for the colimit over presentations: for a diagram `P` on the presentations of `X`,
the map `colim_{(U,V)} P` over the presentations of `Y` to the restriction to `Y_ét` of the same
colimit over the presentations of `X`. -/
@[expose] def lanRestriction :
    ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (restrictChart π f) ⋙
      (Chart.toAffineEtale (π ≫ f)).lan) ⟶
    ((Chart.toAffineEtale f).lan ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (etaleComp π).op) :=
  ((mateEquiv ((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A))
    ((Chart.toAffineEtale (π ≫ f)).lanAdjunction (ModuleCat.{u} A))).symm
      (TwoSquare.mk _ _ _ _ { app := fun P => { app := fun C => 𝟙 _ } }))

/-- Characterizing lemma for `lanRestriction`: it is the identity of `P(U, V)` at every presentation
`(U, V)` of `Y`. -/
theorem unit_lanRestriction (P : Chart f ⥤ ModuleCat.{u} A) :
    (Chart.toAffineEtale (π ≫ f)).lanUnit.app (restrictChart π f ⋙ P) ≫
      Functor.whiskerLeft (Chart.toAffineEtale (π ≫ f)) ((lanRestriction π f).app P) =
        Functor.whiskerLeft (restrictChart π f) ((Chart.toAffineEtale f).lanUnit.app P) := by
  have e := unit_mateEquiv_symm ((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A))
    ((Chart.toAffineEtale (π ≫ f)).lanAdjunction (ModuleCat.{u} A))
      (TwoSquare.mk _ ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (etaleComp π).op)
        ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (restrictChart π f)) _
          { app := fun P => { app := fun C => 𝟙 _ } }) P
  rw [Functor.lanAdjunction_unit, Functor.lanAdjunction_unit] at e
  refine Eq.trans e.symm ?_
  exact NatTrans.ext (funext fun C => Category.comp_id _)

/-- The functor on the index categories of the two colimits at `W → Y`. -/
@[expose] def commaRestriction (W : Y.AffineEtale) :
    CostructuredArrow (Chart.toAffineEtale (π ≫ f)) (op W) ⥤
      CostructuredArrow (Chart.toAffineEtale f) (op ((etaleComp π).obj W)) where
  obj c := CostructuredArrow.mk (S := Chart.toAffineEtale f)
    (Y := (restrictChart π f).obj c.left) ((etaleComp π).op.map c.hom)
  map {_ c'} g := CostructuredArrow.homMk ((restrictChart π f).map g.left)
    (((etaleComp π).op.map_comp ((Chart.toAffineEtale (π ≫ f)).map g.left) c'.hom).symm.trans
      (congrArg (etaleComp π).op.map (CostructuredArrow.w g)))
  map_id _ := CostructuredArrow.hom_ext _ _ ((restrictChart π f).map_id _)
  map_comp _ _ := CostructuredArrow.hom_ext _ _ ((restrictChart π f).map_comp _ _)

variable {π f} in
/-- A finite set containing a generating set generates. -/
private theorem sw325_19_generates_mono {U : X.AffineEtale} {V W : Finset U.left.unop}
    (hVW : V ⊆ W) (hV : Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V → U.left.unop))) :
    Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : W → U.left.unop)) := by
  intro y
  obtain ⟨x, rfl⟩ := hV y
  refine ⟨MvPolynomial.rename (fun v : V => (⟨v.1, hVW v.2⟩ : W)) x, ?_⟩
  exact MvPolynomial.eval₂Hom_rename _ _ _ _

/-- For `X` smooth, every finite subset of `Γ(U, O_U)` lies in a finite generating set. -/
private theorem sw325_19_exists_superset [Smooth f] (U : X.AffineEtale) (V : Finset U.left.unop) :
    ∃ V' : Finset U.left.unop, V ⊆ V' ∧ Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V' → U.left.unop)) := by
  classical
  obtain ⟨C, rfl⟩ := exists_chart (f := f) U
  exact ⟨V ∪ C.V, Finset.subset_union_left,
    sw325_19_generates_mono Finset.subset_union_right C.generates⟩

/-- The index category over `Y` is final in the one over `X`: for `(U, V)` over `X` and an `X`-map
`a : W → U`, the presentations `(W, V')` with `a^* V ⊆ V'` refine `(U, V)`. -/
theorem commaRestriction_final [Smooth f] (W : Y.AffineEtale) :
    (commaRestriction π f W).Final where
  out d := by
    classical
    let a := d.hom.unop
    let V₀ : Finset W.left.unop := d.left.V.image a.left.unop
    let T (V : Finset W.left.unop) (hV : Function.Surjective (MvPolynomial.eval₂Hom
        (chartScalars (π ≫ f) W) (Subtype.val : V → W.left.unop))) (h₀ : V₀ ⊆ V) :
        StructuredArrow d (commaRestriction π f W) :=
      StructuredArrow.mk (Y := CostructuredArrow.mk (S := Chart.toAffineEtale (π ≫ f))
        (Y := (⟨W, V, hV⟩ : Chart (π ≫ f))) (𝟙 (op W)))
        (CostructuredArrow.homMk ⟨a, fun v hv => h₀ (Finset.mem_image_of_mem _ hv)⟩
          ((congrArg (a.op ≫ ·) ((etaleComp π).op.map_id (op W))).trans (Category.comp_id _)))
    have hT (o : StructuredArrow d (commaRestriction π f W)) (V) (hV) (h₀)
        (ho : o.right.left.V.image o.right.hom.unop.left.unop ⊆ V) : Nonempty (o ⟶ T V hV h₀) :=
      ⟨StructuredArrow.homMk (CostructuredArrow.homMk ⟨o.right.hom.unop, fun v hv =>
        ho (Finset.mem_image_of_mem _ hv)⟩ (Category.comp_id _))
          (CostructuredArrow.hom_ext _ _ (Chart.Hom.ext
            (congrArg Quiver.Hom.unop (CostructuredArrow.w o.hom))))⟩
    have : Nonempty (StructuredArrow d (commaRestriction π f W)) := by
      obtain ⟨V, h₀, hV⟩ := sw325_19_exists_superset (π ≫ f) W V₀
      exact ⟨T V hV h₀⟩
    refine zigzag_isConnected fun o₁ o₂ => ?_
    obtain ⟨V, hs, hV⟩ := sw325_19_exists_superset (π ≫ f) W
      (V₀ ∪ (o₁.right.left.V.image o₁.right.hom.unop.left.unop ∪
        o₂.right.left.V.image o₂.right.hom.unop.left.unop))
    obtain ⟨g₁⟩ := hT o₁ V hV (Finset.union_subset_left hs)
      (Finset.union_subset_left (Finset.union_subset_right hs))
    obtain ⟨g₂⟩ := hT o₂ V hV (Finset.union_subset_left hs)
      (Finset.union_subset_right (Finset.union_subset_right hs))
    exact (Zigzag.of_hom g₁).trans (Zigzag.of_inv g₂)

/-- For `X` smooth over `A₀`, the colimit over presentations commutes with restriction to `Y`. -/
theorem lanRestriction_isIso [Smooth f] : IsIso (lanRestriction (A := A) π f) := by
  have (P : Chart f ⥤ ModuleCat.{u} A) : IsIso ((lanRestriction π f).app P) := by
    refine (Functor.isLeftKanExtension_iff_isIso _ _ _ (unit_lanRestriction π f P)).1 ?_
    refine Functor.LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
      (E := Functor.LeftExtension.mk _ _) fun W => ?_
    have hP := (Chart.toAffineEtale f).isPointwiseLeftKanExtensionOfIsLeftKanExtension
      ((Chart.toAffineEtale f).lan.obj P) ((Chart.toAffineEtale f).lanUnit.app P)
        (op ((etaleComp π).obj W.unop))
    have := commaRestriction_final π f W.unop
    exact (Functor.Final.isColimitWhiskerEquiv (commaRestriction π f W.unop) _).symm hP
  exact NatIso.isIso_of_isIso_app _

variable {F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)}
  {F' : Chart (π ≫ f) ⥤ CosimplicialObject (ModuleCat.{u} A)}

variable {π f} in
/-- Paper: Complete Equation (II.2.3.1.1), p. 164 (functoriality in `X`). The map from the affine
complex `U ↦ colim_V Tot(F'_{U,V})` on `Y_ét` to the restriction of the affine complex on `X_ét`,
for a map `η` from `F'` to the restriction of `F`. -/
@[expose] def affineRestriction (η : F' ⟶ restrictChart π f ⋙ F) : affineComplexOf (π ≫ f) F' ⟶
    ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
      (etaleComp π).op).mapCochainComplexPlus.obj (affineComplexOf f F) :=
  ObjectProperty.homMk
    (HomologicalComplex.extendMap
      ((((Chart.toAffineEtale (π ≫ f)).lan : (_ ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex
          (.up ℕ)).map (cochainsMap (restrictChart π f) η) ≫
        (NatTrans.mapHomologicalComplex (lanRestriction π f) (.up ℕ)).app (normalizedCochains F))
          ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso
        ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (etaleComp π).op)
        ((((Chart.toAffineEtale f).lan : (_ ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex
          (.up ℕ)).obj (normalizedCochains F)) ComplexShape.embeddingUpNat).hom)

variable {π f} in
/-- The affine complex of `Y` is the restriction of the affine complex of `X`. -/
theorem affineRestriction_isIso [Smooth f] (η : F' ⟶ restrictChart π f ⋙ F) [IsIso η] :
    IsIso (affineRestriction η) := by
  have := cochainsMap_isIso (restrictChart π f) η
  have := lanRestriction_isIso (A := A) π f
  have : IsIso ((NatTrans.mapHomologicalComplex (lanRestriction (A := A) π f) (.up ℕ)).app
      (normalizedCochains F)) := by
    have (a : ℕ) : IsIso (((NatTrans.mapHomologicalComplex (lanRestriction (A := A) π f)
        (.up ℕ)).app (normalizedCochains F)).f a) :=
      inferInstanceAs (IsIso ((lanRestriction π f).app ((normalizedCochains F).X a)))
    exact HomologicalComplex.Hom.isIso_of_components _
  have : IsIso ((CochainComplex.Plus.ι _).map (affineRestriction η)) := by
    have h₁ : IsIso (HomologicalComplex.extendMap
      ((((Chart.toAffineEtale (π ≫ f)).lan : (_ ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex
          (.up ℕ)).map (cochainsMap (restrictChart π f) η) ≫
        (NatTrans.mapHomologicalComplex (lanRestriction π f) (.up ℕ)).app (normalizedCochains F))
          ComplexShape.embeddingUpNat) :=
      inferInstanceAs (IsIso ((ComplexShape.embeddingUpNat.extendFunctor _).map _))
    exact IsIso.comp_isIso' h₁ (Iso.isIso_hom _)
  exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι _)

/-- Right Kan extensions of presheaves of `A`-modules along `Y_ét ⥤ X_ét` exist. -/
theorem etaleComp_hasRan (P : Y.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) :
    (etaleComp π).op.HasPointwiseRightKanExtension P := fun U => by
  have : HasLimitsOfShape (StructuredArrow U (etaleComp π).op) (ModuleCat.{u} A) :=
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  infer_instance

attribute [local instance] etaleComp_isContinuous etaleComp_isCocontinuous etaleComp_hasRan

variable {π f} in
/-- Paper: Complete Equation (II.2.3.1.1), p. 164 (functoriality in `X`). The identification of the
restriction to `Y_ét` of the complex of étale sheaves attached to `F` on `X` with the one attached
to `F'` on `Y`: sheafification commutes with restriction, and the affine complexes agree by
`affineRestriction`. -/
@[expose] def etaleComplexPullback [Smooth f] (η : F' ⟶ restrictChart π f ⋙ F) [IsIso η] :
    (sheafRestriction A (etaleComp π) (Scheme.AffineEtale.topology X)
      (Scheme.AffineEtale.topology Y)).mapCochainComplexPlus.obj (etaleSheafComplexOf f F) ⟶
        etaleSheafComplexOf (π ≫ f) F' :=
  haveI := affineRestriction_isIso η
  ((etaleComp π).pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} A)
      (Scheme.AffineEtale.topology Y)
      (Scheme.AffineEtale.topology X)).inv.mapCochainComplexPlus.app (affineComplexOf f F) ≫
    (presheafToSheaf (Scheme.AffineEtale.topology Y)
      (ModuleCat.{u} A)).mapCochainComplexPlus.map (inv (affineRestriction η))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup for c5). Restriction of the étale cohomology
along an étale map `π : Y ⟶ X`,
`C_A^et(X) = RΓ(X_ét, 𝒞_{H_A}) ⟶ RΓ(Y_ét, 𝒞_{H_A}) = C_A^et(Y)`. -/
@[expose] def etaleRestriction [Smooth f] :
    etaleCohomology f N k ⟶ etaleCohomology (π ≫ f) N k :=
  derivedRestriction (etaleComp π) (Scheme.AffineEtale.topology X) (Scheme.AffineEtale.topology Y)
    (DerivedCategory.Plus.Q.map (etaleComplexPullback (completedLevelsIso π f N k).hom))

/-- Characterizing lemma for `etaleRestriction`: on ordinary global sections of `𝒞_{H_A}` it is
restriction of sections along `Y_ét ⥤ X_ét`. -/
theorem unit_etaleRestriction [Smooth f] :
    (globalSections A (Scheme.AffineEtale.topology X)).rightDerivedFunctorPlusUnit.app
        (etaleSheafComplex f N k) ≫ etaleRestriction π f N k =
      DerivedCategory.Plus.Q.map ((sectionsRestriction A (etaleComp π)
          (Scheme.AffineEtale.topology X)
          (Scheme.AffineEtale.topology Y)).mapCochainComplexPlus.app (etaleSheafComplex f N k) ≫
        (globalSections A (Scheme.AffineEtale.topology Y)).mapCochainComplexPlus.map
          (etaleComplexPullback (completedLevelsIso π f N k).hom)) ≫
        (globalSections A (Scheme.AffineEtale.topology Y)).rightDerivedFunctorPlusUnit.app
          (etaleSheafComplex (π ≫ f) N k) :=
  unit_derivedRestriction _ _ _ _

section RestrictionProof

attribute [local instance] siteFunctor_isContinuous siteFunctor_isCocontinuous

open CompletedFunctoriality Resolutions

/-! ### Restricting the structure sheaf and the normalized Čech diagram -/

section
variable {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]

private theorem siteRestrictionLift (v : T ⥤ S) (J : GrothendieckTopology S)
    (K : GrothendieckTopology T) [v.IsContinuous K J] [v.IsCocontinuous K J]
    {F : CochainComplex.Plus (Sheaf J (ModuleCat.{u} A))}
    {F' : CochainComplex.Plus (Sheaf K (ModuleCat.{u} A))}
    (a : (sheafRestriction A v J K).mapCochainComplexPlus.obj F ⟶ F') [IsIso a] :
    ∃ t : ChartSite.RestrictionLift (sheafToPresheaf J (ModuleCat.{u} A)) (sheafToPresheaf K (ModuleCat.{u} A)) v.op F F',
      t.pull = derivedRestriction v J K (DerivedCategory.Plus.Q.map a) ∧ ∀ n, t.base n = (a.hom.f n).hom := by
  have := sheafRestriction_exact (A := A) v J K
  have := sheafRestriction_inverts v J K F
  obtain ⟨t, ht, h⟩ := restrictionLift (sheafToPresheaf J (ModuleCat.{u} A)) (sheafToPresheaf K (ModuleCat.{u} A)) v.op
    (sheafRestriction A v J K) (𝟙 _) (sectionsRestriction A v J K)
    (fun X t => (sectionsRestriction_π v J K X t).trans (Category.comp_id _).symm)
    a (derivedRestriction v J K (DerivedCategory.Plus.Q.map a)) rfl
  exact ⟨t, ht, fun n => (h n).trans (Category.id_comp _)⟩

end

private def cochainRestriction {F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)}
    {F' : Chart (π ≫ f) ⥤ CosimplicialObject (ModuleCat.{u} A)}
    (η : F' ⟶ restrictChart π f ⋙ F) :
    (⟨(normalizedCochains F').extend ComplexShape.embeddingUpNat, 0, inferInstance⟩ :
      CochainComplex.Plus (Chart (π ≫ f) ⥤ ModuleCat.{u} A)) ⟶
    (reindex A (restrictChart π f)).mapCochainComplexPlus.obj
      (⟨(normalizedCochains F).extend ComplexShape.embeddingUpNat, 0, inferInstance⟩ :
        CochainComplex.Plus (Chart f ⥤ ModuleCat.{u} A)) :=
  ObjectProperty.homMk
    (HomologicalComplex.extendMap
      (cochainsMap (restrictChart π f) η) ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (reindex A (restrictChart π f))
        (normalizedCochains F) ComplexShape.embeddingUpNat).hom)

private def cechRestriction : cechDiagram (π ≫ f) N k ⟶
    (reindex A (restrictChart π f)).mapCochainComplexPlus.obj (cechDiagram f N k) :=
  cochainRestriction π f (completedLevelsIso π f N k).hom

private theorem cochainRestriction_isIso {F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)}
    {F' : Chart (π ≫ f) ⥤ CosimplicialObject (ModuleCat.{u} A)}
    (η : F' ⟶ restrictChart π f ⋙ F) [IsIso η] : IsIso (cochainRestriction π f η) := by
  have := cochainsMap_isIso (restrictChart π f) η
  have h : IsIso (HomologicalComplex.extendMap
      (cochainsMap (restrictChart π f) η) ComplexShape.embeddingUpNat) :=
    inferInstanceAs (IsIso ((ComplexShape.embeddingUpNat.extendFunctor _).map _))
  have : IsIso ((CochainComplex.Plus.ι _).map (cochainRestriction π f η)) :=
    IsIso.comp_isIso' h (Iso.isIso_hom _)
  exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι _)

private theorem cechRestriction_isIso : IsIso (cechRestriction π f N k) :=
  cochainRestriction_isIso π f (completedLevelsIso π f N k).hom

attribute [local instance] cechRestriction_isIso

private theorem completedLevelsIso_π (c : Chart (π ≫ f)) (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((completedLevelsIso π f N k).hom.app c).app (.mk a) ≫
      limit.π ((Functor.curry.obj (levelModules f N k)).obj
        ((restrictChart π f).obj c, .mk a)) r =
    limit.π ((Functor.curry.obj (levelModules (π ≫ f) N k)).obj (c, .mk a)) r ≫
      (levelModulesIso π f N k).hom.app ((c, .mk a), r) := by
  let L := (Functor.curry.obj (levelModules f N k)).obj ((restrictChart π f).obj c, .mk a)
  let L' := (Functor.curry.obj (levelModules (π ≫ f) N k)).obj (c, .mk a)
  let u : L' ⟶ L := {
    app := fun s => (levelModulesIso π f N k).hom.app ((c, .mk a), s)
    naturality := fun _ _ g => (levelModulesIso π f N k).hom.naturality
      (show (((c, .mk a), _) : Index (π ≫ f)) ⟶ ((c, .mk a), _) from
        ((𝟙 c, 𝟙 (SimplexCategory.mk a)), g)) }
  exact limit.map_π u r

private theorem projection_square {D : Type*} [Category* D]
    {X X' Y Y' Z Z' W W' : D} (b : X' ⟶ X) (b' : X ⟶ X')
    (x : X ≅ Y) (y : X' ≅ Y') (m : Y' ⟶ Y) (q : Y ⟶ Z) (q' : Y' ⟶ Z')
    (u : Z' ⟶ Z) (p : Z ⟶ W) (p' : Z' ⟶ W') (d : W' ≅ W)
    (h₁ : b = y.hom ≫ m ≫ x.inv) (h₂ : m ≫ q = q' ≫ u)
    (h₃ : u ≫ p = p' ≫ d.hom) (h₄ : b' ≫ b = 𝟙 X) :
    b' ≫ y.hom ≫ q' ≫ p' = (x.hom ≫ q ≫ p) ≫ d.inv := by
  have h : b ≫ x.hom ≫ q ≫ p = y.hom ≫ q' ≫ p' ≫ d.hom := by
    simp only [h₁, Category.assoc, x.inv_hom_id_assoc, reassoc_of% h₂, h₃]
  apply (cancel_mono d.hom).mp
  simp only [Category.assoc, d.inv_hom_id, Category.comp_id]
  rw [← h, ← Category.assoc, h₄, Category.id_comp]

private theorem cechRestriction_projectDegree (c : Chart (π ≫ f)) (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((inv (cechRestriction π f N k)).hom.f a).app c ≫ projectDegree N k c a r =
      projectDegree N k ((restrictChart π f).obj c) a r ≫
        (levelModulesIso π f N k).inv.app ((c, .mk a), r) := by
  let b := cechRestriction π f N k
  let C := (restrictChart π f).obj c
  let M := normalizedCochains (completedLevels f N k)
  let M' := normalizedCochains (completedLevels (π ≫ f) N k)
  let x := M.extendXIso ComplexShape.embeddingUpNat (i := a) rfl
  let y := M'.extendXIso ComplexShape.embeddingUpNat (i := a) rfl
  let q : (M.X a).obj C ⟶ ((completedLevels f N k).obj C).obj (.mk a) :=
    ModuleCat.ofHom (Submodule.subtype _)
  let q' : (M'.X a).obj c ⟶ ((completedLevels (π ≫ f) N k).obj c).obj (.mk a) :=
    ModuleCat.ofHom (Submodule.subtype _)
  let p := limit.π ((Functor.curry.obj (levelModules f N k)).obj (C, .mk a)) r
  let p' := limit.π ((Functor.curry.obj (levelModules (π ≫ f) N k)).obj (c, .mk a)) r
  let m := cochainsMap (restrictChart π f) (completedLevelsIso π f N k).hom
  let d := (levelModulesIso π f N k).app ((c, .mk a), r)
  let u := ((completedLevelsIso π f N k).hom.app c).app (.mk a)
  have h₁ : (b.hom.f a).app c = y.hom.app c ≫ (m.f a).app c ≫ x.inv.app C :=
    NatTrans.congr_app (HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f
      (reindex A (restrictChart π f)) M m ComplexShape.embeddingUpNat (i := a) rfl) c
  have h₂ : (m.f a).app c ≫ q = q' ≫ u := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have h₃ : u ≫ p = p' ≫ d.hom :=
    completedLevelsIso_π π f N k c a r
  have h₄ : ((inv b).hom.f a).app c ≫ (b.hom.f a).app c = 𝟙 _ :=
    congrArg (fun t => (t.hom.f (a : ℤ)).app c) (IsIso.inv_hom_id b)
  suffices ((inv b).hom.f a).app c ≫ y.hom.app c ≫ q' ≫ p' =
      (x.hom.app C ≫ q ≫ p) ≫ d.inv from this
  exact projection_square (b.hom.f a |>.app c) ((inv b).hom.f a |>.app c)
    (x.app C) (y.app c) (m.f a |>.app c) q q' u p p' d h₁ h₂ h₃ h₄

private def wholeRestriction (i : Index (π ≫ f)) :
    (siteFunctor π f N k).obj (EtaleChart.whole N k i) ⟶
      EtaleChart.whole N k ((restrictIndex π f).obj i) :=
  ⟨𝟙 _, CommRingCat.ofHom ((levelFunctorIso N k π f).hom.app i).hom.toRingHom, by
    erw [ChartSite.chartSchemeMap_id, Category.comp_id]⟩

private theorem plus_isIso {B : Type*} [Category* B] [Abelian B]
    {K L : CochainComplex.Plus B} (g : K ⟶ L) (h : IsIso g.hom) : IsIso g := by
  have : IsIso ((CochainComplex.Plus.ι B).map g) := h
  exact isIso_of_reflects_iso g (CochainComplex.Plus.ι B)

private theorem single_pullback {B E : Type*} [Category* B] [Category* E]
    [Preadditive B] [Preadditive E] [HasZeroObject B] [HasZeroObject E]
    (F : B ⥤ E) [F.Additive] (X : B) (Y : E) (a : F.obj X ⟶ Y) :
    (((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X ≫
      (HomologicalComplex.single E (.up ℤ) 0).map a).f 0) ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).hom =
    F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫ a := by
  rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem structureComplexPullback_isIso : IsIso (structureComplexPullback π f N k) := by
  have := functionsPullback_isIso π f N k
  have h : IsIso ((CochainComplex.Plus.ι _).map (structureComplexPullback π f N k)) := by
    exact IsIso.comp_isIso' (Iso.isIso_hom ((HomologicalComplex.singleMapHomologicalComplex
      (sheafRestriction A (siteFunctor π f N k) (EtaleChart.topology f N k)
        (EtaleChart.topology (π ≫ f) N k)) (.up ℤ) 0).app _)) (Functor.map_isIso _ (functionsPullback π f N k))
  exact plus_isIso _ h

-- The degree-zero calculation in arbitrary sites avoids elaborating the chart model.
private theorem single_pullback_app {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
    [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
    (v : T ⥤ S) (J : GrothendieckTopology S) (K : GrothendieckTopology T)
    [v.IsContinuous K J]
    (F : Sheaf J (ModuleCat.{u} A)) (F' : Sheaf K (ModuleCat.{u} A))
    (a : (sheafRestriction A v J K).obj F ⟶ F') (W : Tᵒᵖ) :
    ((((HomologicalComplex.singleMapHomologicalComplex (sheafRestriction A v J K) (.up ℤ) 0).hom.app F ≫
      (HomologicalComplex.single _ (.up ℤ) 0).map a).f 0).hom.app W) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 F').hom.hom.app W =
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 F).hom.hom.app (v.op.obj W) ≫ a.hom.app W :=
  congrArg (fun z => z.hom.app W) (single_pullback (sheafRestriction A v J K) F F' a)

private theorem zero_square {S : Type*} [Category* S]
    {P Q : S ⥤ ModuleCat.{u} A} (a : P ⟶ Q) {i j : S} (w : i ⟶ j)
    {Y Y' Z Z' : ModuleCat.{u} A} (b : P.obj j ⟶ Y) (c : Y ⟶ Y')
    (d : Q.obj j ⟶ Y') (p : Q.obj i ⟶ Z) (q : Z ⟶ Z') (r : Y' ⟶ Z')
    (hb : b ≫ c = a.app j ≫ d) (hr : Q.map w ≫ d ≫ r = p ≫ q) :
    (a.app i ≫ p) ≫ q = P.map w ≫ b ≫ c ≫ r := by
  rw [Category.assoc, ← hr, ← a.naturality_assoc, ← Category.assoc (a.app j), ← hb,
    Category.assoc]

private theorem structureComplexPullback_zero (i : Index (π ≫ f)) :
    zeroAt N k ((restrictIndex π f).obj i) ≫ (levelModulesIso π f N k).inv.app i =
      ((structureComplex f N k).obj.X 0).obj.map (wholeRestriction π f N k i).op ≫
      ((structureComplexPullback π f N k).hom.f 0).hom.app (op (EtaleChart.whole N k i)) ≫
        zeroAt N k i := by
  let W := op (EtaleChart.whole N k i)
  let U := op (EtaleChart.whole N k ((restrictIndex π f).obj i))
  let w := (wholeRestriction π f N k i).op
  let a := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (EtaleChart.structureSheaf f N k)).hom.hom
  let b := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (EtaleChart.structureSheaf (π ≫ f) N k)).hom.hom
  let t := ((structureComplexPullback π f N k).hom.f 0).hom.app W
  let φ := (functionsPullback π f N k).hom.app W
  let p := EtaleChart.sectionsWhole N k ((restrictIndex π f).obj i)
  let q := (levelModulesIso π f N k).inv.app i
  let r := EtaleChart.sectionsWhole N k i
  have hb : t ≫ b.app W = a.app ((siteFunctor π f N k).op.obj W) ≫ φ :=
    single_pullback_app (siteFunctor π f N k) _ _ _ _ (functionsPullback π f N k) W
  have hr : (EtaleChart.structureSheaf f N k).obj.map w ≫ φ ≫ r = p ≫ q := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  exact (zero_square a w t (b.app W) φ p q r hb hr)

private theorem siteComparison_square [Smooth f] :
    ((comparison_natural N k).choose f).hom ≫ (limitPullback A (restrictChart π f)).app
      (cechDiagram f N k) ≫ (derivedLimit A (Chart (π ≫ f))).map
        (DerivedCategory.Plus.Q.map (inv (cechRestriction π f N k))) =
    siteRestriction π f N k ≫ ((comparison_natural N k).choose (π ≫ f)).hom := by
  have := structureComplexPullback_isIso π f N k
  obtain ⟨s, hs, hs'⟩ := siteRestrictionLift _ _ _ (structureComplexPullback π f N k)
  obtain ⟨t, ht, ht'⟩ := chartRestrictionLift (restrictChart π f) (inv (cechRestriction π f N k))
  let w := wholeRestriction π f N k
  let d := levelModulesIso π f N k
  let r : ChartSite.PresentationRestriction (C := Chart f) (C' := Chart (π ≫ f))
      (levelFunctor f N k) (levelFunctor (π ≫ f) N k) := {
    U := restrictChart π f
    V := siteFunctor π f N k
    site := s
    cech := t
    w := w
    coherent := fun {i j} b => ChartSite.EtaleChart.Hom.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      (congrArg (fun z => CommRingCat.ofHom (CommAlgCat.Hom.hom z).toRingHom)
        ((levelFunctorIso N k π f).hom.naturality b).symm)
    levels := fun i => d.inv.app i
    agrees := fun i => by
      erw [hs']
      exact structureComplexPullback_zero π f N k i
    allDegrees := fun c a r => by rw [ht']; exact cechRestriction_projectDegree π f N k c a r }
  have h : ((comparison_natural N k).choose f).hom ≫ t.pull =
      s.pull ≫ ((comparison_natural N k).choose (π ≫ f)).hom :=
    (comparison_natural N k).choose_spec.2 f (π ≫ f) r
  rw [ht, hs] at h
  exact h

/-! ### The affine colimit and étale sheafification -/

private theorem extend_square {D : Type*} [Category* D]
    {X X' Y Y' Z Z' W W' : D} (x : X ≅ Y) (y : X' ≅ Y') (z : Z ≅ W) (w : Z' ≅ W')
    (m : Y' ⟶ Y) (a : Y ⟶ W) (a' : Y' ⟶ W') (t : W' ⟶ W)
    (e : m ≫ a = a' ≫ t) :
    (y.hom ≫ m ≫ x.inv) ≫ x.hom ≫ a ≫ z.inv =
      (y.hom ≫ a' ≫ w.inv) ≫ w.hom ≫ t ≫ z.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% e]

private theorem cochainRestriction_square {F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)}
    {F' : Chart (π ≫ f) ⥤ CosimplicialObject (ModuleCat.{u} A)}
    (η : F' ⟶ restrictChart π f ⋙ F) :
    cochainRestriction π f η ≫ (reindex A (restrictChart π f)).mapCochainComplexPlus.map
      (chartsToAffine f F) =
    chartsToAffine (π ≫ f) F' ≫
      (restrictToPresentations (π ≫ f)).mapCochainComplexPlus.map
        (affineRestriction η) := by
  let U := restrictChart π f
  let M := normalizedCochains F
  let M' := normalizedCochains F'
  let P := Chart.toAffineEtale f
  let P' := Chart.toAffineEtale (π ≫ f)
  let L := (P.lan : (_ ⥤ ModuleCat.{u} A) ⥤ _)
  let L' := (P'.lan : (_ ⥤ ModuleCat.{u} A) ⥤ _)
  let m := cochainsMap U η
  let W := reindex A (etaleComp π).op
  let t := (L'.mapHomologicalComplex (.up ℕ)).map m ≫
    (NatTrans.mapHomologicalComplex (lanRestriction π f) (.up ℕ)).app M
  apply (CochainComplex.Plus.ι _).map_injective
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases h : 0 ≤ i
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨_, (Int.toNat_of_nonneg h).symm⟩
    have e : m.f n ≫ Functor.whiskerLeft U (P.lanUnit.app (M.X n)) =
        P'.lanUnit.app (M'.X n) ≫ Functor.whiskerLeft P' (t.f n) := by
      have hn : m.f n ≫ P'.lanUnit.app (U ⋙ M.X n) = P'.lanUnit.app (M'.X n) ≫
          Functor.whiskerLeft P' (L'.map (m.f n)) := P'.lanUnit.naturality (m.f n)
      have hunit := unit_lanRestriction π f (M.X n)
      have ht : t.f n = L'.map (m.f n) ≫ (lanRestriction π f).app (M.X n) := rfl
      calc
        _ = m.f n ≫ (P'.lanUnit.app (U ⋙ M.X n) ≫
            P'.whiskerLeft ((lanRestriction π f).app (M.X n))) :=
          congrArg (m.f n ≫ ·) hunit.symm
        _ = (m.f n ≫ P'.lanUnit.app (U ⋙ M.X n)) ≫ _ := (Category.assoc _ _ _).symm
        _ = (P'.lanUnit.app (M'.X n) ≫ P'.whiskerLeft (L'.map (m.f n))) ≫ _ :=
          congrArg (· ≫ _) hn
        _ = P'.lanUnit.app (M'.X n) ≫ P'.whiskerLeft (t.f n) := by
          exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((Functor.map_comp ((Functor.whiskeringLeft _ _ _).obj P') _ _).symm.trans
              (congrArg (P'.whiskerLeft) ht.symm)))
    refine NatTrans.ext (funext fun c => ?_)
    let C := U.obj c
    let x := M.extendXIso ComplexShape.embeddingUpNat (i := n) rfl
    let y := M'.extendXIso ComplexShape.embeddingUpNat (i := n) rfl
    let z := ((L.mapHomologicalComplex (.up ℕ)).obj M).extendXIso ComplexShape.embeddingUpNat (i := n) rfl
    let w := ((L'.mapHomologicalComplex (.up ℕ)).obj M').extendXIso ComplexShape.embeddingUpNat (i := n) rfl
    have h₁ := NatTrans.congr_app (HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f
      (reindex A U) M m ComplexShape.embeddingUpNat (i := n) rfl) c
    have h₂ := NatTrans.congr_app (HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f
      W ((L.mapHomologicalComplex (.up ℕ)).obj M) t ComplexShape.embeddingUpNat (i := n) rfl) (op c.U)
    refine (congrArg₂ (· ≫ ·) h₁ (chartsToAffine_app f _ C n)).trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) (chartsToAffine_app (π ≫ f) _ c n) h₂).symm)
    have ec : (m.f n).app c ≫ (chartToAffineNat F C).f n =
        (chartToAffineNat F' c).f n ≫ (t.f n).app (op c.U) :=
      NatTrans.congr_app e c
    suffices (y.hom.app c ≫ (m.f n).app c ≫ x.inv.app C) ≫ x.hom.app C ≫
        (chartToAffineNat F C).f n ≫ z.inv.app (op C.U) =
        (y.hom.app c ≫ (chartToAffineNat F' c).f n ≫
          w.inv.app (op c.U)) ≫ w.hom.app (op c.U) ≫ (t.f n).app (op c.U) ≫
          z.inv.app (op C.U) from this
    exact extend_square (x.app C) (y.app c) (z.app (op C.U)) (w.app (op c.U))
      _ _ _ _ ec
  · exact (M'.isZero_extend_X ComplexShape.embeddingUpNat i
      (fun a => by simp only [ComplexShape.embeddingUpNat_f]; omega)).eq_of_src _ _

private theorem chartsToAffine_square :
    cechRestriction π f N k ≫ (reindex A (restrictChart π f)).mapCochainComplexPlus.map
      (chartsToAffine f (completedLevels f N k)) =
    chartsToAffine (π ≫ f) (completedLevels (π ≫ f) N k) ≫
      (restrictToPresentations (π ≫ f)).mapCochainComplexPlus.map
        (affineRestriction (completedLevelsIso π f N k).hom) :=
  cochainRestriction_square π f (completedLevelsIso π f N k).hom

private theorem sheafification_square [Smooth f] :
    let η := (completedLevelsIso π f N k).hom
    let V := (sheafToPresheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A)).mapCochainComplexPlus
    affineRestriction η ≫ (reindex A (etaleComp π).op).mapCochainComplexPlus.map
        (affineToEtaleSheaf f (completedLevels f N k)) ≫ V.map (etaleComplexPullback η) =
      affineToEtaleSheaf (π ≫ f) (completedLevels (π ≫ f) N k) := by
  intro η V
  let J := Scheme.AffineEtale.topology Y
  let K := Scheme.AffineEtale.topology X
  let S := (presheafToSheaf J (ModuleCat.{u} A)).mapCochainComplexPlus
  let W := (reindex A (etaleComp π).op).mapCochainComplexPlus
  let B := affineComplexOf f (completedLevels f N k)
  let α := ((etaleComp π).pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} A) J K)
  let u := (sheafificationAdjunction J (ModuleCat.{u} A)).unit.mapCochainComplexPlus
  have hu : u.app (W.obj B) ≫ V.map (α.hom.mapCochainComplexPlus.app B) =
      W.map (affineToEtaleSheaf f (completedLevels f N k)) := by
    apply (CochainComplex.Plus.ι _).map_injective
    exact HomologicalComplex.hom_ext _ _ fun n =>
      (etaleComp π).toSheafify_pullbackSheafificationCompatibility (ModuleCat.{u} A) J K (B.obj.X n)
  have hα : α.hom.mapCochainComplexPlus.app B ≫ α.inv.mapCochainComplexPlus.app B = 𝟙 _ := by
    apply (CochainComplex.Plus.ι _).map_injective
    exact HomologicalComplex.hom_ext _ _ fun n => α.hom_inv_id_app (B.obj.X n)
  have := affineRestriction_isIso η
  have hn : affineRestriction η ≫ u.app (W.obj B) =
      u.app _ ≫ V.map (S.map (affineRestriction η)) := u.naturality (affineRestriction η)
  suffices affineRestriction η ≫ W.map (affineToEtaleSheaf f (completedLevels f N k)) ≫
      V.map (α.inv.mapCochainComplexPlus.app B ≫ S.map (inv (affineRestriction η))) =
      affineToEtaleSheaf (π ≫ f) (completedLevels (π ≫ f) N k) from this
  erw [← hu, Category.assoc, ← Functor.map_comp, ← Category.assoc
    (α.hom.mapCochainComplexPlus.app B), hα, Category.id_comp, ← Category.assoc, hn,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id S, CategoryTheory.Functor.map_id V, Category.comp_id]
  rfl

/-! ### Derived sections on the two sites -/

private theorem etaleSections_square
    (K : CochainComplex.Plus (Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)))
    (L : CochainComplex.Plus (Sheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A)))
    (a : (sheafRestriction A (etaleComp π) (Scheme.AffineEtale.topology X)
      (Scheme.AffineEtale.topology Y)).mapCochainComplexPlus.obj K ⟶ L) :
    let P := globalSections A (Scheme.AffineEtale.topology X)
    let T := globalSections A (Scheme.AffineEtale.topology Y)
    let R := sheafRestriction A (etaleComp π) (Scheme.AffineEtale.topology X)
      (Scheme.AffineEtale.topology Y)
    let V := (sheafToPresheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A) ⋙
      restrictToPresentations (π ≫ f)).mapCochainComplexPlus
    let B := (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).mapCochainComplexPlus.obj
      (injectiveModel K)
    let B' := (sheafToPresheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A)).mapCochainComplexPlus.obj
      (injectiveModel L)
    let Z := (restrictToPresentations f).mapCochainComplexPlus.obj B
    let Z' := (restrictToPresentations (π ≫ f)).mapCochainComplexPlus.obj B'
    ∀ l : R.mapCochainComplexPlus.obj (injectiveModel K) ⟶ injectiveModel L,
    Homotopy (R.mapCochainComplexPlus.map (toInjectiveModel K) ≫ l).hom
      (a ≫ toInjectiveModel L).hom →
    derivedRestriction (etaleComp π) (Scheme.AffineEtale.topology X)
      (Scheme.AffineEtale.topology Y) (DerivedCategory.Plus.Q.map a) ≫
      (derivedByModel T L).hom ≫ DerivedCategory.Plus.Q.map
        ((limitRestriction (V := ModuleCat.{u} A) (Chart.toAffineEtale (π ≫ f))).mapCochainComplexPlus.app B') ≫
      (lim : (Chart (π ≫ f) ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app Z' =
    ((derivedByModel P K).hom ≫ DerivedCategory.Plus.Q.map
        ((limitRestriction (V := ModuleCat.{u} A) (Chart.toAffineEtale f)).mapCochainComplexPlus.app B) ≫
      (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app Z) ≫
      (limitPullback A (restrictChart π f)).app Z ≫
        (derivedLimit A (Chart (π ≫ f))).map (DerivedCategory.Plus.Q.map (V.map l)) := by
  intro P T R V B B' Z Z' l hl
  let J := Scheme.AffineEtale.topology X
  let J' := Scheme.AffineEtale.topology Y
  let W := (reindex A (restrictChart π f)).mapCochainComplexPlus
  let D := (lim : (Chart (π ≫ f) ⥤ ModuleCat.{u} A) ⥤ _)
  let ρ := sectionsRestriction A (etaleComp π) J J'
  let m : W.obj Z ⟶ Z' := V.map l
  let s := ρ.mapCochainComplexPlus.app (injectiveModel K) ≫ T.mapCochainComplexPlus.map l
  let x := (limitRestriction (V := ModuleCat.{u} A)
    (Chart.toAffineEtale f)).mapCochainComplexPlus.app B
  let y := (limitRestriction (V := ModuleCat.{u} A)
    (Chart.toAffineEtale (π ≫ f))).mapCochainComplexPlus.app B'
  let z := (limitRestriction (V := ModuleCat.{u} A) (restrictChart π f)).mapCochainComplexPlus.app Z
  have sq : s ≫ y = x ≫ z ≫ D.mapCochainComplexPlus.map m := by
    apply (CochainComplex.Plus.ι _).map_injective
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    exact limit_square (Chart.toAffineEtale f) (Chart.toAffineEtale (π ≫ f)) (etaleComp π).op
      (restrictChart π f) ((injectiveModel K).obj.X n).obj ((injectiveModel L).obj.X n).obj
      (l.hom.f n).hom (fun _ => rfl) (m.hom.f n)
      (fun c => by erw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]; rfl)
  have hR : IsIso (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map
      (toInjectiveModel K))) :=
    sheafRestriction_inverts (etaleComp π) J J' K
  have hb := restrictResolved P T R ρ a
    (derivedRestriction (etaleComp π) J J' (DerivedCategory.Plus.Q.map a)) rfl l hl
  exact derivedLimitSquare (restrictChart π f) (Z := Z) (Z' := Z') _ _ _ s x y m hb sq

private theorem chartSections_square [Smooth f] :
    let K := etaleSheafComplex f N k
    let L := etaleSheafComplex (π ≫ f) N k
    let R := sheafRestriction A (etaleComp π) (Scheme.AffineEtale.topology X)
      (Scheme.AffineEtale.topology Y)
    let V := (sheafToPresheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A) ⋙
      restrictToPresentations (π ≫ f)).mapCochainComplexPlus
    let W := (reindex A (restrictChart π f)).mapCochainComplexPlus
    let a := etaleComplexPullback (completedLevelsIso π f N k).hom
    let g₀ := chartsToAffine f (completedLevels f N k) ≫ (restrictToPresentations f).mapCochainComplexPlus.map
      (affineToEtaleSheaf f (completedLevels f N k) ≫
        (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).mapCochainComplexPlus.map
        (toInjectiveModel K))
    let g₁ := chartsToAffine (π ≫ f) (completedLevels (π ≫ f) N k) ≫
      (restrictToPresentations (π ≫ f)).mapCochainComplexPlus.map
        (affineToEtaleSheaf (π ≫ f) (completedLevels (π ≫ f) N k) ≫
          (sheafToPresheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A)).mapCochainComplexPlus.map
          (toInjectiveModel L))
    ∀ l : R.mapCochainComplexPlus.obj (injectiveModel K) ⟶ injectiveModel L,
    Homotopy (R.mapCochainComplexPlus.map (toInjectiveModel K) ≫ l).hom
      (a ≫ toInjectiveModel L).hom →
    DerivedCategory.Plus.Q.map (W.map g₀) ≫
        DerivedCategory.Plus.Q.map (V.map l) =
      DerivedCategory.Plus.Q.map (inv (cechRestriction π f N k)) ≫
        DerivedCategory.Plus.Q.map g₁ := by
  intro K L R V W a g₀ g₁ l hl
  let P := (restrictToPresentations (π ≫ f)).mapCochainComplexPlus
  let B := (sheafToPresheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A)).mapCochainComplexPlus
  let U := (reindex A (etaleComp π).op).mapCochainComplexPlus
  let g := chartsToAffine (π ≫ f) (completedLevels (π ≫ f) N k)
  let α := affineRestriction (completedLevelsIso π f N k).hom
  let u := affineToEtaleSheaf f (completedLevels f N k)
  let u' := affineToEtaleSheaf (π ≫ f) (completedLevels (π ≫ f) N k)
  have e : cechRestriction π f N k ≫ W.map g₀ =
      (g ≫ P.map (α ≫ U.map u)) ≫ V.map (R.mapCochainComplexPlus.map (toInjectiveModel K)) := by
    have h : W.map g₀ =
        W.map (chartsToAffine f (completedLevels f N k)) ≫ P.map (U.map u) ≫
          V.map (R.mapCochainComplexPlus.map (toInjectiveModel K)) := by
      dsimp only [g₀]
      erw [Functor.map_comp,
        Functor.map_comp, Functor.map_comp W]
      rfl
    erw [h, ← Category.assoc, chartsToAffine_square, P.map_comp]
    erw [Category.assoc]
  have h' : (g ≫ P.map (α ≫ U.map u)) ≫ V.map (a ≫ toInjectiveModel L) =
      g₁ := by
    have ha : V.map a = P.map (B.map a) := rfl
    have hu : α ≫ U.map u ≫ B.map a = u' := sheafification_square π f N k
    dsimp only [g₁]
    erw [V.map_comp, ha, Category.assoc, ← Category.assoc (P.map _), ← P.map_comp,
      Category.assoc α, hu, Functor.map_comp]
    rfl
  have h₀ := map_homotopy
    (sheafToPresheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A) ⋙
      restrictToPresentations (π ≫ f)) (g := R.mapCochainComplexPlus.map (toInjectiveModel K) ≫ l)
      (h := a ≫ toInjectiveModel L) hl
  apply (cancel_epi (DerivedCategory.Plus.Q.map (cechRestriction π f N k))).mp
  erw [← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc,
    ← Functor.map_comp, ← V.map_comp, h₀, ← Functor.map_comp, h', ← Category.assoc,
    ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem pasteSquares {D : Type*} [Category* D]
    {A B C E P Q R S T U : D}
    (f : A ⟶ B) (r : B ⟶ C) (f' : E ⟶ C) (s : A ⟶ E)
    (e : B ⟶ P) (e' : C ⟶ Q) (a : A ⟶ R) (b : R ⟶ P)
    (a' : E ⟶ S) (b' : S ⟶ Q) (q : R ⟶ T) (w : T ⟶ S)
    (p : P ⟶ U) (r' : T ⟶ U) (l : U ⟶ Q)
    (h1 : f ≫ e = a ≫ b) (h2 : f' ≫ e' = a' ≫ b')
    (h3 : r ≫ e' = e ≫ p ≫ l) (h4 : a ≫ q ≫ w = s ≫ a')
    (h5 : b ≫ p = q ≫ r') (h6 : r' ≫ l = w ≫ b') :
    (f ≫ r) ≫ e' = (s ≫ f') ≫ e' := by
  calc
    _ = f ≫ (r ≫ e') := Category.assoc _ _ _
    _ = f ≫ (e ≫ p ≫ l) := congrArg (f ≫ ·) h3
    _ = (f ≫ e) ≫ p ≫ l := (Category.assoc _ _ _).symm
    _ = (a ≫ b) ≫ p ≫ l := congrArg (· ≫ p ≫ l) h1
    _ = a ≫ (b ≫ p) ≫ l := by simp only [Category.assoc]
    _ = a ≫ (q ≫ r') ≫ l := congrArg (fun z => a ≫ z ≫ l) h5
    _ = a ≫ q ≫ (r' ≫ l) := by simp only [Category.assoc]
    _ = a ≫ q ≫ (w ≫ b') := congrArg (fun z => a ≫ q ≫ z) h6
    _ = (a ≫ q ≫ w) ≫ b' := by simp only [Category.assoc]
    _ = (s ≫ a') ≫ b' := congrArg (· ≫ b') h4
    _ = s ≫ (a' ≫ b') := Category.assoc _ _ _
    _ = s ≫ (f' ≫ e') := congrArg (s ≫ ·) h2.symm
    _ = (s ≫ f') ≫ e' := (Category.assoc _ _ _).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Clause c5 for the first equivalence, before
completion; in the proof, p. 206, "The map is a map of derived algebras and commutes with
restriction". For `π : Y ⟶ X` étale the canonical map `C_A^fac → C_A^et` of §II.2.3.1, p. 164,
commutes with the restriction maps from `X` to `Y`, for both choices of the algebra of
fractions. -/
theorem facToEt_restrict [Smooth f] : facToEt f N k ≫ etaleRestriction π f N k =
    siteRestriction π f N k ≫ facToEt (π ≫ f) N k := by
  let R := sheafRestriction A (etaleComp π) (Scheme.AffineEtale.topology X)
    (Scheme.AffineEtale.topology Y)
  have : R.PreservesHomology := sheafRestriction_exact _ _ _
  obtain ⟨l, ⟨hl⟩⟩ := liftToInjectives R (etaleComplexPullback (completedLevelsIso π f N k).hom)
  let K := etaleSheafComplex f N k
  let H := (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).mapCochainComplexPlus
  let U := (restrictToPresentations f).mapCochainComplexPlus
  let B := H.obj (injectiveModel K)
  let Z := U.obj B
  let D := derivedLimit A (Chart f)
  let g := chartsToAffine f (completedLevels f N k) ≫ U.map
    (affineToEtaleSheaf f (completedLevels f N k) ≫ H.map (toInjectiveModel K))
  let K' := etaleSheafComplex (π ≫ f) N k
  let P' := globalSections A (Scheme.AffineEtale.topology Y)
  let H' := (sheafToPresheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A)).mapCochainComplexPlus
  let U' := (restrictToPresentations (π ≫ f)).mapCochainComplexPlus
  let B' := H'.obj (injectiveModel K')
  let Z' := U'.obj B'
  let D' := derivedLimit A (Chart (π ≫ f))
  let e' := (derivedByModel P' K').hom ≫ DerivedCategory.Plus.Q.map
      ((limitRestriction (V := ModuleCat.{u} A) (Chart.toAffineEtale (π ≫ f))).mapCochainComplexPlus.app B') ≫
    (lim : (Chart (π ≫ f) ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app Z'
  let g' := chartsToAffine (π ≫ f) (completedLevels (π ≫ f) N k) ≫ U'.map
    (affineToEtaleSheaf (π ≫ f) (completedLevels (π ≫ f) N k) ≫ H'.map (toInjectiveModel K'))
  have s := etaleSections_square π f K K' (etaleComplexPullback (completedLevelsIso π f N k).hom) l hl
  have h := chartSections_square π f N k l hl
  have t := siteComparison_square π f N k
  obtain ⟨_, hf⟩ := facToEt_spec f N k
  obtain ⟨hi, hf'⟩ := facToEt_spec (π ≫ f) N k
  let W := (reindex A (restrictChart π f)).mapCochainComplexPlus
  let V := (sheafToPresheaf (Scheme.AffineEtale.topology Y) (ModuleCat.{u} A) ⋙
      restrictToPresentations (π ≫ f)).mapCochainComplexPlus
  have n : D.map (DerivedCategory.Plus.Q.map g) ≫
      (limitPullback A (restrictChart π f)).app Z =
    (limitPullback A (restrictChart π f)).app (cechDiagram f N k) ≫
      D'.map (DerivedCategory.Plus.Q.map (W.map g)) :=
    (limitPullback A (restrictChart π f)).naturality g
  have hh : D'.map (DerivedCategory.Plus.Q.map (W.map g)) ≫
      D'.map (DerivedCategory.Plus.Q.map (V.map l)) =
    D'.map (DerivedCategory.Plus.Q.map (inv (cechRestriction π f N k))) ≫
      D'.map (DerivedCategory.Plus.Q.map g') :=
    (D'.map_comp _ _).symm.trans ((congrArg D'.map h).trans (D'.map_comp _ _))
  exact (cancel_mono e').mp
    (pasteSquares _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hf' s t n hh)

end RestrictionProof

end Etale

section Completion

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The functor `LΛ_(p,I)` on bounded below complexes of
`A`-modules, with values in `D(A)`. -/
@[expose] def completeAtPrime (p : Nat.Primes) :
    DerivedCategory.Plus (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.Plus.ι ⋙ ADIV.CompletedSupplements.primeCompletionO G p

/-! ### Descent on the residue fibre

Use `Fractions.chart_iso` to compute the reduced cohomology of the affine
complex on a presentation. The étale base change step of (II.3.7.1.14)
is isolated in `ModeledChainExact_Frobenius` as `baseChange_of_lift`.
Its consequence `Fractions.pd_cartesian` gives tensor descriptions, which
descend to the affine site by passage to common generating sets.
-/

section AffineDescent

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance] etaleComp_isContinuous etaleComp_isCocontinuous etaleComp_hasRan

-- Above a given map into an object over Y there is an initial lift of its source
-- to Y. Any other factorisation with the same map to Y factors through this one.
private theorem lift_comma (V : X.AffineEtale) (x : StructuredArrow V (etaleComp π)) :
    ∃ w : StructuredArrow V (etaleComp π),
      (∀ y, (y ⟶ x) → Nonempty (w ⟶ y)) ∧ ∀ z, Subsingleton (w ⟶ z) := by
  obtain ⟨Z, _, e, _, _, hl⟩ := sw325_19_exists_lift π x.hom
  refine ⟨StructuredArrow.mk e.hom, fun y g => ?_, fun z => ⟨fun a b => ?_⟩⟩
  · have h : Spec.map y.hom.left.unop ≫ y.right.hom =
        Spec.map x.hom.left.unop ≫ x.right.hom := by
      have hh := congrArg (fun t : V ⟶ (etaleComp π).obj x.right =>
        Spec.map t.left.unop ≫ x.right.hom) (StructuredArrow.w g)
      exact ((congrArg (· ≫ x.right.hom) (Spec.map_comp _ _)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (ChartSite.EtaleChart.affineEtale_w g.right)))).symm.trans hh
    obtain ⟨u, hu⟩ := hl y.right y.hom h
    exact ⟨StructuredArrow.homMk u hu⟩
  · have eq : (etaleComp π).map a.right = (etaleComp π).map b.right :=
      (cancel_epi e.hom).mp ((StructuredArrow.w a).trans (StructuredArrow.w b).symm)
    exact StructuredArrow.hom_ext a b
      (MorphismProperty.CostructuredArrow.Hom.ext (congrArg (fun t => t.left) eq))

local instance etale_affine (U : X.AffineEtale) : Etale U.hom := U.prop

private theorem over_whole (U : X.AffineEtale) :
    ∃ W, Nonempty (U ≅ (etaleComp U.hom).obj W) := by
  let W := AffineEtale.whole U.left.unop
  have hw : ((etaleComp U.hom).obj W).hom = U.hom := Category.id_comp _
  let a : U ⟶ (etaleComp U.hom).obj W := MorphismProperty.CostructuredArrow.homMk
    (𝟙 U.left) trivial ((congrArg (· ≫ _) (Spec.map_id _)).trans ((Category.id_comp _).trans hw))
  let b : (etaleComp U.hom).obj W ⟶ U := MorphismProperty.CostructuredArrow.homMk
    (𝟙 U.left) trivial ((congrArg (· ≫ _) (Spec.map_id _)).trans ((Category.id_comp _).trans hw.symm))
  exact ⟨W, ⟨⟨a, b, MorphismProperty.CostructuredArrow.Hom.ext (Category.id_comp _),
    MorphismProperty.CostructuredArrow.Hom.ext (Category.id_comp _)⟩⟩⟩

open scoped TensorProduct

private def overMap (U : X.AffineEtale) (W : (Spec U.left.unop).AffineEtale) :
    (etaleComp U.hom).obj W ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (Spec.preimage W.hom).op trivial
    (congrArg (· ≫ U.hom) (Spec.map_preimage _))

private theorem over_comp (U : X.AffineEtale) {W V : (Spec U.left.unop).AffineEtale} (g : V ⟶ W) :
    (etaleComp U.hom).map g ≫ overMap U W = overMap U V := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  change Spec.map (Spec.preimage W.hom ≫ g.left.unop) = Spec.map (Spec.preimage V.hom)
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  exact ChartSite.EtaleChart.affineEtale_w g

-- Choose presentations over each object containing the pullback of a single
-- presentation of U. Test compatibility by enlarging two such choices together.
private theorem tensor_descent [Smooth f] (H : X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A)
    (U : X.AffineEtale) (h : Fractions.Cartesian (Chart.toAffineEtale f ⋙ H)) :
    Affine.IsTensor (((etaleComp U.hom).op ⋙ H) ⋙ forget₂ _ Ab.{u}) := by
  classical
  let G := etaleComp U.hom
  obtain ⟨T₀, _, ht₀⟩ := sw325_19_exists_superset f U ∅
  let C₀ : Chart f := ⟨U, T₀, ht₀⟩
  obtain ⟨M, e, he⟩ := h C₀
  choose T hs ht using fun W => sw325_19_exists_superset f (G.obj W)
    (T₀.image (overMap U W).left.unop)
  let C (W) : Chart f := ⟨G.obj W, T W, ht W⟩
  let l (W) : C₀ ⟶ C W :=
    ⟨overMap U W, fun _ hv => hs W (Finset.mem_image_of_mem _ hv)⟩
  refine ⟨M, fun W => (e (l W)).toAddCommGrpIso, ?_⟩
  intro W V g x m
  let S := (T W).image (G.map g).left.unop ∪ T V
  obtain ⟨B, hB, hb⟩ := sw325_19_exists_superset f (G.obj V) S
  let D : Chart f := ⟨G.obj V, B, hb⟩
  let a : C W ⟶ D :=
    ⟨G.map g, fun _ hv => hB (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))⟩
  let b : C V ⟶ D := ⟨𝟙 _, fun _ hv => hB (Finset.mem_union_right _ hv)⟩
  have hab : l W ≫ a = l V ≫ b := Chart.Hom.ext
    ((over_comp U g).trans (Category.id_comp _).symm)
  have h₁ := he (l W) a x m
  have h₂ := he (l V) b (g.left.unop x) m
  rw [hab] at h₁
  let : Algebra U.left.unop (C V).U.left.unop := (overMap U V).left.unop.hom.toAlgebra
  let y := e (l V) (g.left.unop x ⊗ₜ[U.left.unop] m)
  have hy : H.map (𝟙 (op (G.obj V))) y = y := ConcreteCategory.congr_hom (H.map_id _) y
  exact h₁.trans (h₂.symm.trans hy)

private theorem residue_tensor [Smooth f] (p : Nat.Primes) (s : A)
    (hs : G.I = Ideal.span {s}) (hr : s = 0 ∨ IsLeftRegular s) (i : ℤ) (U : X.AffineEtale) :
    let K := (affineComplexOf f (completedLevels f N k)).obj
    let H := (CochainComplex.mappingCone ((p.val : A) • 𝟙 (Descent.firstStep s K))).homology i
    Affine.IsTensor (((etaleComp U.hom).op ⋙ H) ⋙ forget₂ _ Ab.{u}) := by
  intro K H
  exact tensor_descent f H U (Fractions.Cartesian.of_iso
    (Fractions.chart_iso f N k p s hs hr i).some (Fractions.pd_cartesian N k p i f))

private theorem affineDescent [Smooth f] (p : Nat.Primes) (U : X.AffineEtale) :
    IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation _ (ModuleCat.{u} A)).obj (op U)).mapHomologicalComplex _).map
        (affineToDerivedSections f (completedLevels f N k)).hom))) := by
  obtain ⟨s, hs, hr⟩ : ∃ s : A, G.I = Ideal.span {s} ∧ (s = 0 ∨ IsLeftRegular s) := by
    rcases N.principal with h | ⟨s, r, e⟩
    · exact ⟨0, h.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm, Or.inl rfl⟩
    · exact ⟨s, e, Or.inr r⟩
  have : ∀ V : X.AffineEtale, (etaleComp V.hom).IsContinuous
      (Scheme.AffineEtale.topology (Spec V.left.unop)) (Scheme.AffineEtale.topology X) :=
    fun V => etaleComp_isContinuous V.hom
  have : ∀ V : X.AffineEtale, (etaleComp V.hom).IsCocontinuous
      (Scheme.AffineEtale.topology (Spec V.left.unop)) (Scheme.AffineEtale.topology X) :=
    fun V => etaleComp_isCocontinuous V.hom
  have : ∀ (V : X.AffineEtale) (P : (Spec V.left.unop).AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A),
      (etaleComp V.hom).op.HasPointwiseRightKanExtension P :=
    fun V => etaleComp_hasRan V.hom
  have h (i : ℤ) := Affine.of_tensor (A := A) _ (fun V : X.AffineEtale => etaleComp V.hom)
    (fun V => lift_comma V.hom) over_whole (residue_tensor f N k p s hs hr i)
  exact Descent.affine_of_homology f N k p s hs hr (fun i => (h i).1) (fun i => (h i).2) U

end AffineDescent

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. First equivalence of (II.3.7.1.10), on the printed
objects. For `X` smooth over `A₀` and every prime `p`, the canonical map `C_A^fac(X) → C_A^et(X)`
becomes an isomorphism after derived completion at `(p, I)`. It is needed to speak of the
equivalence in clause c5. -/
theorem completeAtPrime_facToEt_isIso [Smooth f] (p : Nat.Primes) :
    IsIso ((completeAtPrime G p).map (facToEt f N k)) := by
  exact Residue.of_local f N k p
    (fun U _ _ g => Fractions.DividedPower.generators f N k U p g)
    (affineDescent f N k p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. First equivalence of (II.3.7.1.10),
`LΛ_(p,I) C_A^fac(X) ≃ LΛ_(p,I) C_A^et(X)`: the derived `(p, I)`-completion of `facToEt`. -/
@[expose] def factorialEtaleIso [Smooth f] (p : Nat.Primes) :
    (completeAtPrime G p).obj (siteCohomology f N k) ≅
      (completeAtPrime G p).obj (etaleCohomology f N k) :=
  haveI := completeAtPrime_facToEt_isIso f N k p
  asIso ((completeAtPrime G p).map (facToEt f N k))

/-- Characterizing lemma for `factorialEtaleIso`. -/
theorem factorialEtaleIso_hom [Smooth f] (p : Nat.Primes) :
    (factorialEtaleIso f N k p).hom = (completeAtPrime G p).map (facToEt f N k) := by rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Clause c5 ("They are compatible with restriction
to étale schemes"), for the first equivalence of (II.3.7.1.10). For a normalized global prism, `X`
smooth over `A₀`, `π : Y ⟶ X` étale, every prime `p` and both choices of the algebra of fractions,
the square

`LΛ_(p,I) C_A^fac(X) ≃ LΛ_(p,I) C_A^et(X)`
`        ↓                     ↓        `
`LΛ_(p,I) C_A^fac(Y) ≃ LΛ_(p,I) C_A^et(Y)`

commutes in `D(A)`. Its horizontal maps are the equivalences `factorialEtaleIso`, and its vertical
maps are the derived completions of the restrictions `siteRestriction` and `etaleRestriction`.

The second equivalence `LΛ_(p,I) C_A^et(X) ≃ RΓ_Δ(X_p^(1)/B)` of the clause is not covered, since
the library has no relative prismatic site of `X_p^(1)/B`.

Deviation: `RΓ(X_ét, -)` and the sites are taken on affine schemes étale over `X`, and complexes
are complexes of `A`-modules, as in `siteCohomology` and `etaleCohomology`. -/
theorem factorialEtaleIso_restrict [Smooth f] (p : Nat.Primes) :
    (factorialEtaleIso f N k p).hom ≫ (completeAtPrime G p).map (etaleRestriction π f N k) =
      (completeAtPrime G p).map (siteRestriction π f N k) ≫
        (factorialEtaleIso (π ≫ f) N k p).hom := by
  rw [factorialEtaleIso_hom, factorialEtaleIso_hom, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, facToEt_restrict]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Clause c5, non-degenerate instance of the
hypotheses of `factorialEtaleIso_restrict`: a normalized global prism on `A = ℤ` with `I = 0`, the
identity of `X = Spec A₀ = Spec ℤ`, and an étale map `π` from `Y = Spec ℤ[1/2]` to `X` which is not
an isomorphism. There is a presentation of `Y` whose ring of functions and whose rings
`B^0_{U,V,1}`, formed over `X` and for both algebras of fractions, are nonzero. -/
theorem etaleRestrictionWitness :
    ∃ (G : ADIV.AllOrders.Prism ℤ) (_ : G.I = ⊥) (N : ADIV.AllOrders.Normalized G)
      (f : Spec (CommRingCat.of (ℤ ⧸ G.I)) ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I)))
      (π : Spec (CommRingCat.of (Localization.Away (2 : ℤ ⧸ G.I))) ⟶
        Spec (CommRingCat.of (ℤ ⧸ G.I))) (_ : Etale π) (C : Chart (π ≫ f)),
      Smooth f ∧ ¬ IsIso π ∧ Nontrivial C.U.left.unop ∧
        ∀ k : ADIV.AllOrders.Choice, Nontrivial (((restrictChart π f).obj C).Level N k 0 1) := by
  obtain ⟨G, hJ, ⟨N⟩⟩ := exists_integralPrism
  have hi : G.I = ⊥ := by simp [← G.J_one, hJ, Polynomial.cyclotomic_one]
  let R := ℤ ⧸ G.I
  let e : R ≃+* ℤ := (Ideal.quotEquivOfEq hi).trans (RingEquiv.quotientBot ℤ)
  let B := Localization.Away (2 : R)
  have : IsDomain R := e.toMulEquiv.isDomain ℤ
  have h2 : (2 : R) ≠ 0 := fun h0 => absurd
    ((map_ofNat e 2).symm.trans ((congrArg e h0).trans (map_zero e))) (by norm_num)
  have hB : Nontrivial B := (IsLocalization.injective B
    (powers_le_nonZeroDivisors_of_noZeroDivisors h2)).nontrivial
  let π : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R B))
  have ho : IsOpenImmersion π :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R B))))
  let f := 𝟙 (Spec (CommRingCat.of R))
  obtain ⟨C, hC⟩ := exists_chart (f := π ≫ f) (AffineEtale.whole (CommRingCat.of B))
  have hn : Nontrivial C.U.left.unop := by
    rw [hC]
    exact hB
  refine ⟨G, hi, N, f, π, inferInstance, C, inferInstance, fun hh => ?_, hn, fun k => ?_⟩
  · let b := RingEquiv.ofBijective (algebraMap R B) (isIso_SpecMap_iff.1 hh)
    have hu : IsUnit (algebraMap R B 2) := IsLocalization.Away.algebraMap_isUnit _
    have hu' : IsUnit (2 : R) := (b.symm_apply_apply 2) ▸ hu.map b.symm
    have := hu'.map e
    rw [map_ofNat] at this
    exact absurd (Int.isUnit_iff.1 this) (by norm_num)
  · obtain ⟨e, -⟩ := level_one N k ((restrictChart π f).obj C) 0
    have : Nontrivial ((restrictChart π f).obj C).U.left.unop := hn
    exact e.symm.injective.nontrivial

end Completion

end Masullo.PartII.Chapter3.EtaleRestriction
