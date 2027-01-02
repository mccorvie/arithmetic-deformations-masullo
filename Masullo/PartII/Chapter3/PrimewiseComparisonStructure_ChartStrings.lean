module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsPassage
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_PrecisionSite

/-!
# The cohomology of the site as cochains on strings of charts

Complete, Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.2, pp. 202–204. The cohomology of the
uncompleted site of charts, lifted to the next universe, is computed by cochains on strings of
charts with values in the limits over the factorial order (`siteStrings`). The isomorphism is
compatible with the canonical projections `raisedProjection` to all the rings `B^a_{U,V,r}`
(`siteStrings_vertex`) and with restriction along étale maps (`siteStrings_restrict`). The three
statements are collected in `site_strings`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open StringCobar
open DerivedCategory.Plus (Q)
attribute [local instance] HasDerivedCategory.standard

universe u

section Values

variable {A : Type u} [CommRing A] {I : Type (u + 1)} [Category.{u} I] (M : I × ℕ+ᵒᵈ ⥤ ModuleCat.{u} A)
  (i : I) (r : ℕ+ᵒᵈ)

private theorem cst_single {Y Z : ModuleCat.{u + 1} A} (g : Y ⟶ Z) :
    (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app Y ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u + 1} A) 0).map g =
      DerivedCategory.Plus.ι.map (Q.map (zeroHom g)) ≫
        (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app Z :=
  ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u + 1} A) 0).inv.naturality g).symm

private theorem cst_complex {B E F : Type*} [Category* B] [Category* E] [Category* F] [Abelian B]
    [Abelian E] [Abelian F] (V : B ⥤ E) (W : E ⥤ F) [V.Additive] [W.Additive] (X : B) :
    (W.mapHomologicalComplex (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0).hom.app X) ≫
      (HomologicalComplex.singleMapHomologicalComplex W (.up ℤ) 0).hom.app (V.obj X) =
    (HomologicalComplex.singleMapHomologicalComplex (V ⋙ W) (.up ℤ) 0).hom.app X ≫
      (HomologicalComplex.single F (.up ℤ) 0).map (𝟙 (W.obj (V.obj X))) := by
  apply HomologicalComplex.to_single_hom_ext
  refine Eq.trans ?_ (congrArg (fun t => ((HomologicalComplex.singleMapHomologicalComplex
    (V ⋙ W) (.up ℤ) 0).hom.app X ≫ t).f 0)
    ((HomologicalComplex.single F (.up ℤ) 0).map_id (W.obj (V.obj X)))).symm
  refine Eq.trans ?_ (congrArg (fun t => t.f 0) (Category.comp_id
    ((HomologicalComplex.singleMapHomologicalComplex (V ⋙ W) (.up ℤ) 0).hom.app X))).symm
  rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    Functor.mapHomologicalComplex_map_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_map]
  rw [← W.map_comp_assoc, ← W.map_comp_assoc, Category.assoc, Iso.inv_hom_id]
  exact congrArg (fun t => W.map t ≫ _) (Category.comp_id _)

private theorem cst_paste {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D) {K S S' : C}
    {T U V Z : D} (q : K ⟶ S) (x : S' ≅ S) (φ : P.obj S ⟶ T) (m : T ⟶ U) (y : U ⟶ V)
    (φ' : P.obj K ⟶ Z) (n : Z ⟶ T) (t : Z ⟶ U) (h₁ : P.map q ≫ φ = φ' ≫ n) (h₂ : n ≫ m = t) :
    P.map (q ≫ x.inv) ≫ P.map x.hom ≫ φ ≫ m ≫ y = (φ' ≫ t) ≫ y := by
  rw [← h₂, ← P.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    reassoc_of% h₁]
  simp only [Category.assoc]

private theorem cst_value : (raise A).map (valueSingle M (i, r)) ≫
    ((ModuleCat.uliftFunctor.{u + 1, u} A).mapDerivedCategorySingleFunctor 0).hom.app
      (M.obj (i, r)) =
    DerivedCategory.Plus.ι.map ((exactFactor (ModuleCat.uliftFunctor.{u + 1, u} A)).inv.app
      ((valueAt A (I × ℕ+ᵒᵈ) (i, r)).mapCochainComplexPlus.obj
        (Foundations.ChartSite.inDegreeZero M)) ≫
          Q.map (zeroMap (raisedValue A i r) (X := M) (𝟙 _))) ≫
            (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _ := by
  let W := ModuleCat.uliftFunctor.{u + 1, u} A
  let V := valueAt A (I × ℕ+ᵒᵈ) (i, r)
  let c := (HomologicalComplex.singleMapHomologicalComplex V (.up ℤ) 0).hom.app M
  have h₁ := W.mapDerivedCategoryFactors.hom.naturality c
  have h₂ := (DerivedCategory.Q.map_comp _ _).symm.trans
    (congrArg DerivedCategory.Q.map (cst_complex V W M))
  have h₃ : (W.mapDerivedCategorySingleFunctor 0).hom.app (M.obj (i, r)) = _ :=
    W.mapDerivedCategorySingleFunctor_hom_app 0 _
  refine (congrArg (_ ≫ ·) h₃).trans ?_
  exact cst_paste W.mapDerivedCategory (DerivedCategory.Q.map c)
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).app _) _ _ _ _ _ _ h₁ h₂

private theorem cst_final {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D) {X₀ X₁ X₂ X₃ X₄ : C}
    {Y Z V : D} (c : X₀ ⟶ X₁) (s : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) (e : X₃ ⟶ X₄) (t : X₂ ⟶ X₄)
    (y : P.obj X₄ ⟶ V) (b : P.obj X₂ ⟶ Y) (g : Y ⟶ V) (w : P.obj X₃ ⟶ Z) (d : Z ⟶ V)
    (h₁ : s ≫ t = l ≫ e) (h₂ : w ≫ d = P.map e ≫ y) (h₃ : b ≫ g = P.map t ≫ y) :
    P.map (c ≫ s) ≫ b ≫ g = (P.map c ≫ P.map l ≫ w) ≫ d := by
  simp only [Category.assoc]
  rw [h₂, h₃, ← P.map_comp_assoc, ← P.map_comp_assoc, ← P.map_comp_assoc, Category.assoc, Category.assoc, h₁]

end Values

section Strings

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159 (setup). The transition maps
`B^a_{U,V,r+1} → B^a_{U,V,r}` are surjective. -/
theorem levelModules_surjective : SurjectivePrecision (levelModules f N k) := by
  intro j r y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk _ y, ?_⟩
  refine (Masullo.PartII.Chapter2.Chart.levelMap_mk N k (𝟙 j.1) (𝟙 j.2)
    (PNat.lt_add_right r 1).le y).trans (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := j.1.Variables j.2.len)) y.val

/-- The indices `(U, V, a)` form an essentially small category. -/
instance instEssentiallySmallChartDegrees :
    EssentiallySmall.{u} (Masullo.PartII.Chapter2.Chart f × SimplexCategory) := by
  let C := Masullo.PartII.Chapter2.Chart f
  let e := equivSmallModel.{u} C
  rw [essentiallySmall_iff]
  let s (x : SmallModel.{u} C × ℕ) : C × SimplexCategory := (e.inverse.obj x.1, .mk x.2)
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  let i := (fromSkeleton (C × SimplexCategory)).obj y
  refine ⟨(e.functor.obj i.1, i.2.len), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (e.unitIso.app i.1) (Iso.refl _)).symm

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The canonical map from the cohomology of the site to
cochains on strings of charts with values in the factorial limits. -/
@[expose] def siteStringsArrow :
    (raisePlus A).obj (siteCohomology f N k) ⟶ Q.obj (stringPlus (origDiagram f N k)) :=
  (raisePlus A).map (precisionComparison (levelFunctor f N k)).hom ≫
    precisionStrings (levelModules f N k) (levelModules_surjective f N k)

/-- The canonical map to cochains on strings is an isomorphism. -/
theorem siteStringsArrow_isIso : IsIso (siteStringsArrow f N k) :=
  IsIso.comp_isIso' ((raisePlus A).mapIso (precisionComparison (levelFunctor f N k))).isIso_hom
    (precisionStrings_isIso _ _)

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The cohomology of the site, in the next universe, is
the complex of cochains on strings of charts with values in the factorial limits. -/
@[expose] def siteStrings : (raise A).obj (DerivedCategory.Plus.ι.obj (siteCohomology f N k)) ≅
    (stringTotal A).obj (chartStrings (origDiagram f N k)) :=
  haveI := siteStringsArrow_isIso f N k
  DerivedCategory.Plus.ι.mapIso (asIso (siteStringsArrow f N k))

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The comparison with cochains on strings carries the
value at the constant string at a chart to the canonical projection, at every factorial order. -/
theorem siteStrings_vertex (i : Masullo.PartII.Chapter2.Chart f × SimplexCategory) (r : ℕ+) :
    (siteStrings f N k).hom ≫ stringVertex (origDiagram f N k) i ≫
      (DerivedCategory.singleFunctor _ 0).map ((projectionLift A).map
        (limit.π ((Functor.curry.obj (levelModules f N k)).obj i) (OrderDual.toDual r))) =
      raisedProjection f N k (i, OrderDual.toDual r) := by
  let M := levelModules f N k
  let r' := OrderDual.toDual r
  let g := (projectionLift A).map (limit.π ((Functor.curry.obj M).obj i) r')
  let c := (precisionComparison (levelFunctor f N k)).hom
  let l := (limitProjection A (i, r')).app (Foundations.ChartSite.inDegreeZero M)
  have h₁ := precisionStrings_point M i r' (levelModules_surjective f N k)
  have h₂ := cst_value M i r'
  have h₃ : stringVertex (origDiagram f N k) i ≫ (DerivedCategory.singleFunctor _ 0).map g =
      DerivedCategory.Plus.ι.map (Q.map (stringPoint (origDiagram f N k) i ≫ zeroHom g)) ≫
        (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app _ := by
    refine Eq.trans ?_ (congrArg (· ≫ _) (((Q ⋙ DerivedCategory.Plus.ι).map_comp
      (stringPoint (origDiagram f N k) i) (zeroHom g)).symm))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (cst_single g))
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
    exact (Category.comp_id _).symm
  have h₄ : (raise A).map (siteProjection f N k (i, r')) =
      DerivedCategory.Plus.ι.map ((raisePlus A).map c) ≫
        DerivedCategory.Plus.ι.map ((raisePlus A).map l) ≫ (raise A).map (valueSingle M (i, r')) :=
    ((raise A).map_comp _ _).trans (congrArg (_ ≫ ·) ((raise A).map_comp _ _))
  refine Eq.trans ?_ (congrArg (· ≫ _) h₄).symm
  exact cst_final DerivedCategory.Plus.ι _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The comparison with cochains on strings
commutes with étale restriction. -/
theorem siteStrings_restrict :
    (siteStrings f N k).hom ≫ (stringTotal A).map (stringPull
      ((restrictChart π f).prod (𝟭 SimplexCategory)) (origRestriction π f N k)) =
    (raise A).map (DerivedCategory.Plus.ι.map (siteRestriction π f N k)) ≫
      (siteStrings (π ≫ f) N k).hom := by
  let v := (restrictChart π f).prod (𝟭 SimplexCategory)
  let M := levelModules f N k
  let M' := levelModules (π ≫ f) N k
  let m : (reindex A (v.prod (𝟭 ℕ+ᵒᵈ))).obj M ⟶ M' := (levelModulesIso π f N k).inv
  have ha (i) (r : ℕ+ᵒᵈ) : (origRestriction π f N k).app i ≫
      (projectionLift A).map (limit.π ((Functor.curry.obj M').obj i) r) =
      (projectionLift A).map (limit.π ((Functor.curry.obj M).obj (v.obj i)) r) ≫
        (projectionLift A).map (m.app (i, r)) :=
    ((projectionLift A).map_comp _ _).symm.trans ((congrArg (projectionLift A).map
      (limMap_π ((Functor.curry.map (levelModulesIso π f N k).inv).app i) r)).trans
        ((projectionLift A).map_comp _ _))
  have h₁ := precisionStrings_reindex v m (levelModules_surjective f N k)
    (levelModules_surjective (π ≫ f) N k) (Iso.isIso_inv (levelModulesIso π f N k))
    (origRestriction π f N k) ha
  have h₂ := congrArg (raisePlus A).map (precisionComparison_reindex (restrictIndex π f)
    (levelFunctorIso N k π f))
  have h₂ := ((raisePlus A).map_comp _ _).symm.trans (h₂.trans ((raisePlus A).map_comp _ _))
  have h : siteStringsArrow f N k ≫ Q.map (stringPullPlus v (origRestriction π f N k)) =
      (raisePlus A).map (siteRestriction π f N k) ≫ siteStringsArrow (π ≫ f) N k := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
    exact Category.assoc _ _ _
  have e := congrArg DerivedCategory.Plus.ι.map h
  exact (Functor.map_comp _ _ _).symm.trans (e.trans (Functor.map_comp _ _ _))

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The cohomology of the site of charts, lifted to the
next universe, is computed by cochains on strings of charts with values in the limits over the
factorial order. The isomorphisms are compatible with the canonical projections to all the rings
`B^a_{U,V,r}`, and they commute with restriction along étale maps. -/
theorem site_strings :
    ∃ e : ∀ {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g],
        (raise A).obj (DerivedCategory.Plus.ι.obj (siteCohomology g N k)) ≅
          (stringTotal A).obj (chartStrings (origDiagram g N k)),
      (∀ {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth g]
        (i : Masullo.PartII.Chapter2.Chart g × SimplexCategory) (r : ℕ+),
        (e g).hom ≫ stringVertex (origDiagram g N k) i ≫
          (DerivedCategory.singleFunctor _ 0).map ((projectionLift A).map
            (limit.π ((Functor.curry.obj (levelModules g N k)).obj i) (OrderDual.toDual r))) =
          raisedProjection g N k (i, OrderDual.toDual r)) ∧
      ∀ {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
        (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
        (e f).hom ≫ (stringTotal A).map (stringPull
          ((restrictChart π f).prod (𝟭 SimplexCategory)) (origRestriction π f N k)) =
        (raise A).map (DerivedCategory.Plus.ι.map (siteRestriction π f N k)) ≫ (e (π ≫ f)).hom :=
  ⟨fun g _ => siteStrings g N k, fun g _ i r => siteStrings_vertex g N k i r,
    fun π _ f _ => siteStrings_restrict π f N k⟩

end Strings

end Masullo.ADIV.PrimewiseComparisonUncompleted
