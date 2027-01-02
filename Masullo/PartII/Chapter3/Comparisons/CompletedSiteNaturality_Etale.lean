module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Resolutions
import Masullo.PartII.Chapter1.Factorial.ICrystallineCriterion
import StacksFrontier.Homology.DerivedComplete.NakayamaModule
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.Algebra.Category.ModuleCat.AB
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.KFlat.Bifunctor
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Masullo.PartII.Chapter2.Globalisation
import StacksFrontier.Homology.KFlat.Resolution
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness

/-!
# The pullbacks for smooth schemes extend étale restriction

Paper: Complete Theorem II.3.7.1.4, p. 205.

`CompletedSiteNaturality` defines pullbacks on both completed sites for arbitrary maps of smooth
`A₀`-schemes. Here we check that for an étale map `π : Y ⟶ X` they are the completions of the
restrictions `siteRestriction` and `etaleRestriction`. Hence for étale maps the second equivalence
is natural for the new pullbacks too. This does not prove its naturality for arbitrary maps.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements UncompletedSiteCompletion
attribute [local instance] HasDerivedCategory.standard

universe u

-- The declarations of this section are adapted from the private part of `ModeledChainExact` which
-- proves the étale compatibility of the chosen comparison of Lemma II.2.1.2.1.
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

end Square

section Labels

variable {A : Type u} [CommRing A]

section Transformation

variable {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]

-- A map of index functors induces a map of the restricted diagrams.
private def reindexMap {v w : T ⥤ S} (a : v ⟶ w) : reindex A v ⟶ reindex A w :=
  (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).map a

private theorem limitPullback_transformation {v w : T ⥤ S} (a : v ⟶ w)
    (K : CochainComplex.Plus (S ⥤ ModuleCat.{u} A)) :
    (limitPullback A v).app K ≫ (derivedLimit A T).map (DerivedCategory.Plus.Q.map
      ((reindexMap a).mapCochainComplexPlus.app K)) = (limitPullback A w).app K := by
  let b := Functor.whiskerRight (reindexMap (A := A) a).mapCochainComplexPlus
    (DerivedCategory.Plus.Q ⋙ derivedLimit A T)
  suffices h : limitPullback A v ≫ b = limitPullback A w from NatTrans.congr_app h K
  refine limitPullback_unique A w (NatTrans.ext (funext fun L => ?_))
  let q : CochainComplex.Plus (ModuleCat.{u} A) ⥤ _ := DerivedCategory.Plus.Q
  let η := (lim : (T ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit
  let c := (reindexMap (A := A) a).mapCochainComplexPlus.app L
  let r := (limitRestriction (V := ModuleCat.{u} A) v).mapCochainComplexPlus.app L
  have h₁ := congrArg (· ≫ b.app L) (NatTrans.congr_app (limitPullback_fac A v) L)
  have h₂ : q.map ((lim : (T ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.map c) ≫ η.app _ =
      η.app _ ≫ b.app L := η.naturality c
  have h₃ : r ≫ (lim : (T ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.map c =
      (limitRestriction (V := ModuleCat.{u} A) w).mapCochainComplexPlus.app L := by
    refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      limit.hom_ext fun j => ?_)
    let M := L.obj.X n
    change (limit.pre M v ≫ lim.map (Functor.whiskerRight a M)) ≫ limit.π (w ⋙ M) j =
      limit.pre M w ≫ limit.π (w ⋙ M) j
    have e₁ : lim.map (Functor.whiskerRight a M) ≫ limit.π (w ⋙ M) j =
        limit.π (v ⋙ M) j ≫ M.map (a.app j) := limMap_π _ _
    rw [Category.assoc, e₁, ← Category.assoc, limit.pre_π, limit.pre_π]
    exact limit.w M (a.app j)
  refine (Category.assoc _ _ _).symm.trans (h₁.trans ((Category.assoc (q.map r) _ _).trans
    ((congrArg (q.map r ≫ ·) h₂.symm).trans ((Category.assoc _ _ _).symm.trans ?_))))
  exact congrArg (· ≫ η.app _) ((q.map_comp _ _).symm.trans (congrArg q.map h₃))

end Transformation

variable {G : AllOrders.Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

-- The algebra of `U` formed over `X` and over `Y`: the identity on functions.
private def sameEtaleAlgebra (U : Y.AffineEtale) :
    etaleAlgebra f ((etaleComp π).obj U) ⟶ etaleAlgebra (π ≫ f) U :=
  letI := (chartScalars f ((etaleComp π).obj U)).toAlgebra
  letI := (chartScalars (π ≫ f) U).toAlgebra
  CommAlgCat.ofHom { (𝟙 U.left.unop : U.left.unop ⟶ U.left.unop).hom with
    commutes' := fun a => RingHom.congr_fun (chartScalars_etaleComp π f U) a }

private def sameAlgebra (U : Y.AffineEtale) :
    (toSmoothAlgebra f).obj (op ((etaleComp π).obj U)) ⟶ (toSmoothAlgebra (π ≫ f)).obj (op U) :=
  ObjectProperty.homMk (sameEtaleAlgebra π f U)

-- The presentations of a chart of `Y`, formed over `X` and over `Y`.
private def samePresentation : restrictChart π f ⋙ Chart.toPresentation (f := f) ⟶
    Chart.toPresentation (f := π ≫ f) where
  app C := ⟨sameAlgebra π f C.U, fun _ h => h⟩
  naturality _ _ _ := Presentation.Hom.ext (ObjectProperty.hom_ext _ (CommAlgCat.hom_ext
    (AlgHom.ext fun _ => rfl)))

-- The same identification, as charts smooth over `X`.
private def sameChart : restrictChart π f ⋙ SmoothChart.ofEtale f ⟶
    SmoothChart.ofEtale (π ≫ f) ⋙ SmoothChart.postcompose (g := f) π rfl where
  app C := ⟨(samePresentation π f).app C, (congrArg (· ≫ C.U.hom ≫ π)
    (Spec.map_id _)).trans (Category.id_comp _)⟩
  naturality _ _ g := SmoothChart.Hom.ext ((samePresentation π f).naturality g)

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)

-- On the level rings the two identifications of the charts are mutually inverse.
private theorem level_cancel (C : Chart (π ≫ f)) (a : SimplexCategory) (r : ℕ+)
    (x : ((Chart.toPresentation (f := f)).obj ((restrictChart π f).obj C)).Level N k a.len r) :
    (levelHom N k _ _ (restrictChart_kernel π f C a.len).ge r)
      ((Presentation.levelMap N k ((samePresentation π f).app C) (𝟙 a) (le_refl r)).hom x) = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  have e := RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a.len))
  exact (e _).trans (e _)

private theorem comparison_π (C : Chart f) (a : SimplexCategory) (r : ℕ+ᵒᵈ) :
    ((completedComparison f N k).app C).app a ≫
      limit.π ((Functor.curry.obj (levelModules f N k)).obj (C, a)) r =
    (algebraModule A).map (limit.π ((Functor.curry.obj (Presentation.levels N k)).obj
      ((Chart.toPresentation (f := f)).obj C, a)) r) := by
  let K := (Functor.curry.obj (Presentation.levels N k)).obj
    ((Chart.toPresentation (f := f)).obj C, a)
  let L := (Functor.curry.obj (levelModules f N k)).obj (C, a)
  let t : K ⋙ algebraModule A ⟶ L := (Functor.curry.map
    (Functor.whiskerRight (levelsComparison f N k).hom (algebraModule A))).app (C, a)
  have h : t.app r = 𝟙 _ := (algebraModule A).map_id _
  have h₁ : lim.map t ≫ limit.π L r = limit.π (K ⋙ algebraModule A) r ≫ t.app r := limMap_π _ _
  change (limit.post K (algebraModule A) ≫ lim.map t) ≫ limit.π L r = _
  rw [Category.assoc, h₁, h]
  exact (congrArg (limit.post K (algebraModule A) ≫ ·) (Category.comp_id _)).trans
    (limit.post_π K (algebraModule A) r)

private theorem cancel_projection {D : Type*} [Category* D] {P P' M M' W W' : D}
    {a : P ⟶ P'} {b : P' ⟶ M'} {c : M' ⟶ M} {q : M ⟶ W} {q' : M' ⟶ W'} {d : W' ⟶ W}
    {p' : P' ⟶ W'} {p : P ⟶ W} {l : W ⟶ W'} (h₁ : c ≫ q = q' ≫ d) (h₂ : b ≫ q' = p')
    (h₃ : a ≫ p' = p ≫ l) (h₄ : l ≫ d = 𝟙 W) : (a ≫ b ≫ c) ≫ q = p := by
  rw [Category.assoc, Category.assoc, h₁, ← Category.assoc b, h₂, ← Category.assoc, h₃,
    Category.assoc, h₄, Category.comp_id]

private theorem completed_cancel (C : Chart (π ≫ f)) (n : ℕ) :
    (((Presentation.completedAlgebras N k ⋙ cosimplicialModule).map
      ((samePresentation π f).app C)).app (.mk n)) ≫
      ((completedComparison (π ≫ f) N k).app C).app (.mk n) ≫
        ((completedLevelsIso π f N k).hom.app C).app (.mk n) =
      ((completedComparison f N k).app ((restrictChart π f).obj C)).app (.mk n) := by
  refine limit.hom_ext fun r => ?_
  let C' := (restrictChart π f).obj C
  let t := (samePresentation π f).app C
  let F := Functor.curry.obj (Presentation.levels N k)
  let V := (Chart.toPresentation (f := f)).obj C'
  let V' := (Chart.toPresentation (f := π ≫ f)).obj C
  let s : (V, SimplexCategory.mk n) ⟶ (V', SimplexCategory.mk n) := (t, 𝟙 _)
  have h₃ : lim.map (F.map s) ≫ limit.π (F.obj (V', .mk n)) r =
      limit.π (F.obj (V, .mk n)) r ≫ (F.map s).app r := limMap_π _ _
  have h₄ : (algebraModule A).map ((F.map s).app r) ≫
      (levelModulesIso π f N k).hom.app ((C, .mk n), r) = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext fun x => level_cancel π f N k C (.mk n) (OrderDual.ofDual r) x)
  refine (cancel_projection (completedLevelsIso_π π f N k C n r)
    (comparison_π (π ≫ f) N k C (.mk n) r) ?_ h₄).trans
      (comparison_π f N k C' (.mk n) r).symm
  exact ((algebraModule A).map_comp _ _).symm.trans
    ((congrArg (algebraModule A).map h₃).trans ((algebraModule A).map_comp _ _))

private theorem cochains_cancel (n : ℕ) (C : Chart (π ≫ f)) :
    ((presentationCochains N k).X n).map ((samePresentation π f).app C) ≫
      ((chartCochains (π ≫ f) N k).hom.f n).app C ≫
        ((cochainsMap (restrictChart π f) (completedLevelsIso π f N k).hom).f n).app C =
      ((chartCochains f N k).hom.f n).app ((restrictChart π f).obj C) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
    (ConcreteCategory.congr_hom (completed_cancel π f N k C n) x.val))

private theorem assemble_degree {D : Type*} [Category* D] {P P' Q Q' E E' R R' : D}
    (e : P ≅ P') (e' : Q ≅ Q') (y : E ≅ E') (x : R ≅ R')
    {a : P' ⟶ Q'} {a₀ : P ⟶ Q} {b : Q' ⟶ E'} {b₀ : Q ⟶ E} {c : E' ⟶ R'} {c₀ : E ⟶ R}
    {d : P' ⟶ R'} {d₀ : P ⟶ R} (h₁ : a₀ ≫ e'.hom = e.hom ≫ a) (h₂ : e'.hom ≫ b = b₀ ≫ y.hom)
    (h₃ : c = y.inv ≫ c₀ ≫ x.hom) (h₄ : e.hom ≫ d = d₀ ≫ x.hom) (h : a₀ ≫ b₀ ≫ c₀ = d₀) :
    a ≫ b ≫ c = d := by
  rw [← cancel_epi e.hom, h₄, ← h, h₃, ← Category.assoc, ← h₁, Category.assoc,
    ← Category.assoc e'.hom, h₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem diagram_f (n : ℕ) (C : Chart (π ≫ f)) :
    ((beforeCompletion N k).obj.X (n : ℤ)).map ((samePresentation π f).app C) ≫
      ((chartDiagramIso (π ≫ f) N k).hom.hom.f (n : ℤ)).app C ≫
        ((cechRestriction π f N k).hom.f (n : ℤ)).app C =
      ((chartDiagramIso f N k).hom.hom.f (n : ℤ)).app ((restrictChart π f).obj C) := by
  let X₁ : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))) := ⟨Over.mk f, ‹Smooth f›⟩
  let Y₁ : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))) :=
    ⟨Over.mk (π ≫ f), (inferInstance : Smooth (π ≫ f))⟩
  let C' := (restrictChart π f).obj C
  let M := normalizedCochains (completedLevels f N k)
  let M' := normalizedCochains (completedLevels (π ≫ f) N k)
  let z := (presentationCochains N k).extendXIso ComplexShape.embeddingUpNat (i := n) rfl
  let x := M.extendXIso ComplexShape.embeddingUpNat (i := n) rfl
  let y := M'.extendXIso ComplexShape.embeddingUpNat (i := n) rfl
  have h₃ : ((cechRestriction π f N k).hom.f (n : ℤ)).app C =
      y.hom.app C ≫ ((cochainsMap (restrictChart π f) (completedLevelsIso π f N k).hom).f n).app C ≫
        x.inv.app C' :=
    NatTrans.congr_app (HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f
      (reindex A (restrictChart π f)) M (cochainsMap (restrictChart π f)
        (completedLevelsIso π f N k).hom) ComplexShape.embeddingUpNat (i := n) rfl) C
  exact assemble_degree (z.symm.app ((Chart.toPresentation (f := f)).obj C'))
    (z.symm.app ((Chart.toPresentation (f := π ≫ f)).obj C)) (y.symm.app C) (x.symm.app C')
    (z.inv.naturality ((samePresentation π f).app C))
    (NatTrans.congr_app (chartDiagramIso_f N k Y₁ n) C) h₃
    (NatTrans.congr_app (chartDiagramIso_f N k X₁ n) C') (cochains_cancel π f N k n C)

attribute [local instance] cechRestriction_isIso

private theorem diagram_restriction :
    (reindexMap (A := A) (samePresentation π f)).mapCochainComplexPlus.app (beforeCompletion N k) ≫
      (chartDiagramIso (π ≫ f) N k).hom =
    (reindex A (restrictChart π f)).mapCochainComplexPlus.map (chartDiagramIso f N k).hom ≫
      inv (cechRestriction π f N k) := by
  refine (IsIso.eq_comp_inv _).mpr ((Category.assoc _ _ _).trans ?_)
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
    NatTrans.ext (funext fun C => ?_))
  by_cases hi : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, rfl⟩ := hi
    exact diagram_f π f N k n C
  · have hz : IsZero ((beforeCompletion N k).obj.X i) :=
      (presentationCochains N k).isZero_extend_X ComplexShape.embeddingUpNat i (by
        intro n hn
        exact hi ⟨n, hn⟩)
    exact (((evaluation _ (ModuleCat.{u} A)).obj
      ((Chart.toPresentation (f := f)).obj ((restrictChart π f).obj C))).map_isZero
        hz).eq_of_src _ _

end Labels

section Agreement

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))
  {Y : Scheme.{u}} (π : Y ⟶ X.scheme) [Etale π]

attribute [local instance] SmoothOver.smooth cechRestriction_isIso

/-- A scheme étale over a smooth `A₀`-scheme `X`, as a smooth `A₀`-scheme. -/
@[expose] def etaleSource : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))) :=
  ⟨Over.mk (π ≫ X.structureMap), (inferInstance : Smooth (π ≫ X.structureMap))⟩

/-- An étale map to a smooth `A₀`-scheme, as a map of smooth `A₀`-schemes. -/
@[expose] def etaleMap : etaleSource X π ⟶ X :=
  ObjectProperty.homMk (Over.homMk π rfl)

private theorem paste {D : Type*} [Category* D] {T T' E E' F F' S S' : D} {a : T ⟶ E} {b : E ⟶ F}
    (c : S ≅ F) (c' : S' ≅ F') {s : S ⟶ S'} {r : F ⟶ F'} {q : T ⟶ T'} {a' : T' ⟶ E'}
    {b' : E' ⟶ F'} (h : c.hom ≫ r = s ≫ c'.hom) (h' : a ≫ b ≫ r = q ≫ a' ≫ b') :
    (a ≫ b ≫ c.inv) ≫ s = q ≫ a' ≫ b' ≫ c'.inv := by
  have e : c.inv ≫ s = r ≫ c'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, e, ← Category.assoc b, ← Category.assoc a, h']
  simp only [Category.assoc]

private theorem chase {D : Type*} [Category* D] {T T' E F E₁ F₁ E' F' : D} {a : T ⟶ E}
    {b : E ⟶ F} {l : F ⟶ F₁} {m : F₁ ⟶ F'} {l' : E ⟶ E₁} {b' : E₁ ⟶ F₁} {t : E₁ ⟶ E'}
    {c : E' ⟶ F'} {q : T ⟶ T'} {a' : T' ⟶ E'} (h₁ : b ≫ l = l' ≫ b') (h₂ : b' ≫ m = t ≫ c)
    (h₃ : (a ≫ l') ≫ t = q ≫ a') : a ≫ b ≫ l ≫ m = q ≫ a' ≫ c := by
  rw [← Category.assoc b, h₁, Category.assoc, h₂, ← Category.assoc a, ← Category.assoc _ t, h₃,
    Category.assoc]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For `π : Y ⟶ X` étale, restriction of the smooth
tests to `Y` induces the restriction `siteRestriction` of the factorial site, before completion. -/
theorem testsToSite_siteRestriction :
    testsToSite N k X ≫ siteRestriction π X.structureMap N k =
      (testRestriction (etaleMap X π)).app (beforeCompletion N k) ≫
        testsToSite N k (etaleSource X π) := by
  let f := X.structureMap
  let L := (reindex A (SmoothChart.toPresentation f)).mapCochainComplexPlus.obj
    (beforeCompletion N k)
  let P := SmoothChart.postcompose (g := f) π rfl
  let H : CochainComplex.Plus (Chart (π ≫ f) ⥤ ModuleCat.{u} A) ⥤ _ :=
    DerivedCategory.Plus.Q ⋙ derivedLimit A (Chart (π ≫ f))
  have h₂ : H.map ((reindex A (restrictChart π f)).mapCochainComplexPlus.map
        (chartDiagramIso f N k).hom) ≫ H.map (inv (cechRestriction π f N k)) =
      H.map ((reindexMap (A := A) (samePresentation π f)).mapCochainComplexPlus.app
        (beforeCompletion N k)) ≫ H.map (chartDiagramIso (π ≫ f) N k).hom :=
    (H.map_comp _ _).symm.trans ((congrArg H.map (diagram_restriction π f N k)).symm.trans
      (H.map_comp _ _))
  have h₃ : ((limitPullback A (SmoothChart.ofEtale f)).app L ≫
        (limitPullback A (restrictChart π f)).app
          ((reindex A (SmoothChart.ofEtale f)).mapCochainComplexPlus.obj L)) ≫
        H.map ((reindexMap (A := A) (samePresentation π f)).mapCochainComplexPlus.app
          (beforeCompletion N k)) =
      (limitPullback A P).app L ≫ (limitPullback A (SmoothChart.ofEtale (π ≫ f))).app
        ((reindex A P).mapCochainComplexPlus.obj L) :=
    (congrArg (· ≫ _) (NatTrans.congr_app (limitPullback_comp A (restrictChart π f)
      (SmoothChart.ofEtale f)) L).symm).trans
      ((limitPullback_transformation (sameChart π f) L).trans
        (NatTrans.congr_app (limitPullback_comp A (SmoothChart.ofEtale (π ≫ f)) P) L))
  exact paste ((comparison_natural N k).choose f) ((comparison_natural N k).choose (π ≫ f))
    (siteComparison_square π f N k) (chase
      ((limitPullback A (restrictChart π f)).naturality (chartDiagramIso f N k).hom) h₂ h₃)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Along an étale map the pullback `sitePullbackAt` is
the completion of the restriction `siteRestriction` of the factorial site. -/
theorem sitePullbackAt_etaleMap : sitePullbackAt N k p (etaleMap X π) =
    (completeAtPrime G p).map (siteRestriction π X.structureMap N k) := by
  let B := completeAtPrime G p
  exact (sitePullbackAt_unique N k p (etaleMap X π) _ ((B.map_comp _ _).symm.trans
    ((congrArg B.map (testsToSite_siteRestriction N k X π)).trans (B.map_comp _ _)))).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Along an étale map the completed pullback of the big
étale hypersheaf is the completion of the restriction `etaleRestriction` of the small étale site. -/
theorem etalePullbackAt_etaleMap : etalePullbackAt N k p (etaleMap X π) =
    (completeAtPrime G p).map (etaleRestriction π X.structureMap N k) := by
  refine (cancel_epi (factorialEtaleIso X.structureMap N k p).hom).mp ?_
  exact (factorialEtaleIso_naturality N k p (etaleMap X π)).trans
    ((congrArg (· ≫ _) (sitePullbackAt_etaleMap N k p X π)).trans
      (factorialEtaleIso_restrict π X.structureMap N k p).symm)

variable [Fact p.val.Prime] (J : JointCompletion N)

local notation "V" => restrictAdicRaised G
local notation "Rs" => restrictBase (JointCompletion.prism J) p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison of the factorial site is natural for
the pullbacks of this file along étale maps. Arbitrary maps are not covered. -/
theorem siteComparison_etaleMap :
    (siteComparison X.structureMap N k p J).hom ≫
        (V).map ((Rs).map (prismaticPullback N p J (etaleMap X π))) =
      (raise A).map (sitePullbackAt N k p (etaleMap X π)) ≫
        (siteComparison (etaleSource X π).structureMap N k p J).hom :=
  (siteComparison_restrict π X.structureMap N k p J).trans (congrArg (· ≫ _)
    (congrArg (raise A).map (sitePullbackAt_etaleMap N k p X π).symm))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence is natural for the pullbacks
of this file along étale maps. Arbitrary maps are not covered. -/
theorem etaleComparison_etaleMap :
    (etaleComparison X.structureMap N k p J).hom ≫
        (V).map ((Rs).map (prismaticPullback N p J (etaleMap X π))) =
      (raise A).map (etalePullbackAt N k p (etaleMap X π)) ≫
        (etaleComparison (etaleSource X π).structureMap N k p J).hom :=
  (etaleComparison_natural_iff_site N k p J (etaleMap X π)).mpr
    (siteComparison_etaleMap N k p X π J)

end Agreement

end Masullo.ADIV.CompletedEtaleComparison
