module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Reindex
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Strings
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality
import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Resolutions
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Étale restriction before completion

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). Let `π : Y ⟶ X` be étale. The comparison
of the derived limit of the complexes `C_{H_A,V}(R)` with cochains on strings commutes with the
restriction along `π` (`levelsStrings_restrict`), and so does the comparison of the cohomology of
the factorial site with this derived limit, both through strings (`levelsComparison_restrict`) and
for the isomorphism chosen in `comparison_natural` (`siteComparison_restrict`). Hence the
automorphism `siteDefect` commutes with étale restriction (`siteDefect_restrict`).
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements UncompletedSiteCompletion StringCobar PrimeComparison
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### The chosen comparison

The declarations of this section are adapted from the private part of
`CompletedSiteNaturality_Etale` which proves the étale compatibility of the chosen comparison of
Lemma II.2.1.2.1. -/

section Square

variable {A : Type u} [CommRing A]

section

variable {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
variable (v : T ⥤ S) (J : GrothendieckTopology S) (K : GrothendieckTopology T)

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

end

section

variable {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]

open Resolutions

private theorem siteRestrictionLift (v : T ⥤ S) (J : GrothendieckTopology S)
    (K : GrothendieckTopology T) [v.IsContinuous K J] [v.IsCocontinuous K J]
    {F : CochainComplex.Plus (Sheaf J (ModuleCat.{u} A))}
    {F' : CochainComplex.Plus (Sheaf K (ModuleCat.{u} A))}
    (a : (sheafRestriction A v J K).mapCochainComplexPlus.obj F ⟶ F') [IsIso a] :
    ∃ t : ChartSite.RestrictionLift (sheafToPresheaf J (ModuleCat.{u} A))
        (sheafToPresheaf K (ModuleCat.{u} A)) v.op F F',
      t.pull = derivedRestriction v J K (DerivedCategory.Plus.Q.map a) ∧
        ∀ n, t.base n = (a.hom.f n).hom := by
  have := sheafRestriction_exact (A := A) v J K
  have := sheafRestriction_inverts v J K F
  obtain ⟨t, ht, h⟩ := restrictionLift (sheafToPresheaf J (ModuleCat.{u} A))
    (sheafToPresheaf K (ModuleCat.{u} A)) v.op
    (sheafRestriction A v J K) (𝟙 _) (sectionsRestriction A v J K)
    (fun X t => (sectionsRestriction_π v J K X t).trans (Category.comp_id _).symm)
    a (derivedRestriction v J K (DerivedCategory.Plus.Q.map a)) rfl
  exact ⟨t, ht, fun n => (h n).trans (Category.id_comp _)⟩

end

section Cancel
open Resolutions
variable {C T : Type (u + 1)} [Category.{u} C] [Category.{u} T] (v : T ⥤ C)
  {F : C ⥤ CosimplicialObject (ModuleCat.{u} A)} {F' : T ⥤ CosimplicialObject (ModuleCat.{u} A)}

private theorem cochains_cancel (η : F' ⟶ v ⋙ F) (a : v ⋙ F ⟶ F') (h : η ≫ a = 𝟙 F') :
    cochainsMap v η ≫ normalizedPull v a = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => NatTrans.ext (funext fun c =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h c) (.mk n)) x.val

private theorem pull_cancel (η : F' ⟶ v ⋙ F) (a : v ⋙ F ⟶ F') (h : η ≫ a = 𝟙 F') :
    (ObjectProperty.homMk (HomologicalComplex.extendMap (cochainsMap v η)
      ComplexShape.embeddingUpNat ≫ (HomologicalComplex.mapHomologicalComplexExtendIso
        (reindex A v) (normalizedCochains F) ComplexShape.embeddingUpNat).hom) :
      natPlus.obj (normalizedCochains F') ⟶
        (reindex A v).mapCochainComplexPlus.obj (natPlus.obj (normalizedCochains F))) ≫
      normalizedPullPlus v a = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Iso.hom_inv_id_assoc (HomologicalComplex.mapHomologicalComplexExtendIso (reindex A v)
      (normalizedCochains F) ComplexShape.embeddingUpNat) _)).trans ?_))
  refine (HomologicalComplex.extendMap_comp _ _ _).symm.trans
    (Eq.trans (congrArg (fun t => HomologicalComplex.extendMap t ComplexShape.embeddingUpNat)
      (cochains_cancel v η a h)) (HomologicalComplex.extendMap_id _ _))

end Cancel

variable {G : AllOrders.Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)

attribute [local instance] siteFunctor_isContinuous siteFunctor_isCocontinuous

open Resolutions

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
        (EtaleChart.topology (π ≫ f) N k)) (.up ℤ) 0).app _))
          (Functor.map_isIso _ (functionsPullback π f N k))
  exact plus_isIso _ h

-- The degree-zero calculation in arbitrary sites avoids elaborating the chart model.
private theorem single_pullback_app {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
    [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
    (v : T ⥤ S) (J : GrothendieckTopology S) (K : GrothendieckTopology T)
    [v.IsContinuous K J]
    (F : Sheaf J (ModuleCat.{u} A)) (F' : Sheaf K (ModuleCat.{u} A))
    (a : (sheafRestriction A v J K).obj F ⟶ F') (W : Tᵒᵖ) :
    ((((HomologicalComplex.singleMapHomologicalComplex
        (sheafRestriction A v J K) (.up ℤ) 0).hom.app F ≫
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
  let b := (HomologicalComplex.singleObjXSelf (.up ℤ) 0
    (EtaleChart.structureSheaf (π ≫ f) N k)).hom.hom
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

/-- Restriction of the complexes `C_{H_A,V}(R)` along an étale map. -/
@[expose] def levelsRestriction : (reindex A (restrictChart π f)).mapCochainComplexPlus.obj
    (cechDiagram f N k) ⟶ cechDiagram (π ≫ f) N k :=
  normalizedPullPlus (restrictChart π f) (completedLevelsIso π f N k).inv

/-- Restriction of the derived limit of the complexes `C_{H_A,V}(R)` along an étale map. -/
@[expose] def levelsLimitRestriction :
    (derivedLimit A (Chart f)).obj (Q.obj (cechDiagram f N k)) ⟶
      (derivedLimit A (Chart (π ≫ f))).obj (Q.obj (cechDiagram (π ≫ f) N k)) :=
  (limitPullback A (restrictChart π f)).app (cechDiagram f N k) ≫
    (derivedLimit A (Chart (π ≫ f))).map (Q.map (levelsRestriction π f N k))

private theorem levels_cancel : cechRestriction π f N k ≫ levelsRestriction π f N k = 𝟙 _ :=
  pull_cancel (restrictChart π f) (completedLevelsIso π f N k).hom (completedLevelsIso π f N k).inv
    (completedLevelsIso π f N k).hom_inv_id

private theorem levelsRestriction_eq : levelsRestriction π f N k = inv (cechRestriction π f N k) :=
  (IsIso.inv_eq_of_hom_inv_id (levels_cancel π f N k)).symm

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The isomorphism chosen in `comparison_natural`
commutes with étale restriction. -/
theorem siteComparison_restrict [Smooth f] :
    ((comparison_natural N k).choose f).hom ≫ levelsLimitRestriction π f N k =
      siteRestriction π f N k ≫ ((comparison_natural N k).choose (π ≫ f)).hom := by
  rw [levelsLimitRestriction, levelsRestriction_eq]
  exact siteComparison_square π f N k

end Square

/-! ### The comparison through strings -/

section Strings
variable {A : Type u} [CommRing A] {C T : Type (u + 1)} [Category.{u} C] [Category.{u} T]
  (v : T ⥤ C) {D D₁ : C × SimplexCategory ⥤ ModuleCat.{u + 1} A}
  {D' D₁' : T × SimplexCategory ⥤ ModuleCat.{u + 1} A}

theorem stringPullPlus_map (b : v.prod (𝟭 SimplexCategory) ⋙ D ⟶ D') (t : D' ⟶ D₁') :
    stringPullPlus (v.prod (𝟭 SimplexCategory)) b ≫ natPlus.map (stringComplexMap t) =
      stringPullPlus (v.prod (𝟭 SimplexCategory)) (b ≫ t) := by
  refine ObjectProperty.hom_ext _ ((HomologicalComplex.extendMap_comp _ _ _).symm.trans ?_)
  refine congrArg (fun t => HomologicalComplex.extendMap t ComplexShape.embeddingUpNat) ?_
  exact ((alternatingCofaceMapComplex _).map_comp _ _).symm

theorem stringPullPlus_whisker (t : D ⟶ D₁) (b : v.prod (𝟭 SimplexCategory) ⋙ D₁ ⟶ D') :
    natPlus.map (stringComplexMap t) ≫ stringPullPlus (v.prod (𝟭 SimplexCategory)) b =
      stringPullPlus (v.prod (𝟭 SimplexCategory)) (Functor.whiskerLeft _ t ≫ b) := by
  refine ObjectProperty.hom_ext _ ((HomologicalComplex.extendMap_comp _ _ _).symm.trans ?_)
  refine congrArg (fun t => HomologicalComplex.extendMap t ComplexShape.embeddingUpNat) ?_
  exact ((alternatingCofaceMapComplex _).map_comp _ _).symm

end Strings

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X)
  [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "v₁" => Functor.prod (restrictChart π f) (𝟭 SimplexCategory)
local notation "ι" => DerivedCategory.Plus.ι

private theorem levels_square :
    flattenPull (restrictChart π f) (completedLevelsIso π f N k).inv ≫ levelsFlat (π ≫ f) N k =
      Functor.whiskerLeft v₁ (levelsFlat f N k) ≫ origRestriction π f N k := by
  refine NatTrans.ext (funext fun i => ?_)
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact congrArg (projectionLift A).map rfl

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). The comparison of the derived limit of
the complexes `C_{H_A,V}(R)` with cochains on strings commutes with étale restriction. -/
theorem levelsStrings_restrict :
    (raisePlus A).map (levelsLimitRestriction π f N k) ≫ levelsStrings (π ≫ f) N k =
      levelsStrings f N k ≫ Q.map (stringPullPlus v₁ (origRestriction π f N k)) := by
  have h := stringComparison_reindex (restrictChart π f) (completedLevelsIso π f N k).inv
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ((Q.map_comp _ _).symm.trans (Eq.trans ?_ (Q.map_comp _ _)))
  refine congrArg Q.map ((stringPullPlus_map _ _ _).trans (Eq.trans ?_
    (stringPullPlus_whisker _ _ _).symm))
  exact congrArg (stringPullPlus v₁) (levels_square π f N k)

private theorem paste_unique {D : Type*} [Category* D] {S S' L₀ L₁ P P' : D} (c : S ⟶ L₀)
    (r : L₀ ⟶ L₁) (l' : L₁ ⟶ P') (l : L₀ ⟶ P) (q : P ⟶ P') (e : S ⟶ P) (s : S ⟶ S')
    (e' : S' ⟶ P') (c' : S' ⟶ L₁) (h₁ : r ≫ l' = l ≫ q) (h₂ : c ≫ l = e) (h₃ : e ≫ q = s ≫ e')
    (h₄ : c' ≫ l' = e') : (c ≫ r) ≫ l' = (s ≫ c') ≫ l' := by
  rw [Category.assoc, h₁, reassoc_of% h₂, h₃, Category.assoc, h₄]

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The comparison through strings of the cohomology of
the site with the derived limit of the complexes `C_{H_A,V}(R)` commutes with étale restriction. -/
theorem levelsComparison_restrict :
    (levelsComparison f N k).hom ≫ levelsLimitRestriction π f N k =
      siteRestriction π f N k ≫ (levelsComparison (π ≫ f) N k).hom := by
  have hi := levelsStrings_isIso (π ≫ f) N k
  have hi' : IsIso ((ι).map (levelsStrings (π ≫ f) N k)) := Functor.map_isIso _ _
  refine (ι).map_injective ((Masullo.ADIV.SmallModel.raiseFullyFaithful A).map_injective ?_)
  refine (@cancel_mono _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ hi') _ _).mp ?_
  have h₁ : (raise A).map ((ι).map (levelsLimitRestriction π f N k)) ≫
      (ι).map (levelsStrings (π ≫ f) N k) = (ι).map (levelsStrings f N k) ≫
        (ι).map (Q.map (stringPullPlus v₁ (origRestriction π f N k))) :=
    ((ι).map_comp _ _).symm.trans ((congrArg (ι).map (levelsStrings_restrict π f N k)).trans
      ((ι).map_comp _ _))
  have h := paste_unique _ _ _ _ _ _ _ _ _ h₁ (levelsComparison_strings f N k)
    (siteStrings_restrict π f N k) (levelsComparison_strings (π ≫ f) N k)
  refine Eq.trans (congrArg (· ≫ _) ?_) (h.trans (congrArg (· ≫ _) ?_))
  · exact (congrArg (raise A).map ((ι).map_comp _ _)).trans ((raise A).map_comp _ _)
  · exact ((congrArg (raise A).map ((ι).map_comp _ _)).trans ((raise A).map_comp _ _)).symm

private theorem paste_defect {D : Type*} [Category* D] {S S' L₀ L₁ : D} (c c₀ : S ≅ L₀)
    (c' c₀' : S' ≅ L₁) (r : L₀ ⟶ L₁) (s : S ⟶ S') (h : c.hom ≫ r = s ≫ c'.hom)
    (h₀ : c₀.hom ≫ r = s ≫ c₀'.hom) :
    (c ≪≫ c₀.symm).hom ≫ s = s ≫ (c' ≪≫ c₀'.symm).hom := by
  have h₁ : c₀.inv ≫ s = r ≫ c₀'.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% h₀, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h₁, reassoc_of% h]

/-- The automorphism `siteDefect` commutes with étale restriction. -/
theorem siteDefect_restrict [Smooth f] :
    (siteDefect f N k).hom ≫ siteRestriction π f N k =
      siteRestriction π f N k ≫ (siteDefect (π ≫ f) N k).hom :=
  paste_defect _ _ _ _ _ _ (siteComparison_restrict π f N k) (levelsComparison_restrict π f N k)

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
