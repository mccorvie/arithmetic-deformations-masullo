module

public import Masullo.PartI.Chapter2.Crystals.RawSitePullback
public import Masullo.PartI.Chapter2.Crystals.SiteMultiplication
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.HodgeTateSiteProduct
public import Masullo.PartI.Chapter3.QDeRham.HabiroNormalizedTieExact
import Masullo.PartI.Chapter2.Crystals.RawChartProjection_Imports

/-!
# The two natural equivalences of Complete I.2.1.2.1, pp. 55–56

On the right, augment the additive bar on smooth affines and factor the
unit of an arbitrary chart resolution through that augmentation. Descent
identifies the resulting cone map with an isomorphism on sections.

On the left, use the labelled comparison of `SiteMultiplication`. Both
branches of the joint site give values of a single cone. For the square on
sections we compare the **whole diagrams** on smooth affine tests before
restriction to étale charts. The chart projections alone would not justify
cancelling a map into a derived limit.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.Foundations Masullo.ADII
  Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Site.ChartLabels Masullo.Complete.Crystals
  Masullo.Complete.Globalisation PairedSite RawSiteRestriction RawSitePullback

attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => CochainComplex ModH ℤ

open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
local notation "X(" A ")" => smoothSpec.obj (op A)
local notation "Q" => DerivedCategory.Q
local notation "ι" => DerivedCategory.Plus.ι
local notation "Strict" => (habiroCohomologyComplex ⋙ DerivedCategory.Q)
local notation "Sp" => Functor.rightOp (smoothRings.ι.op ⋙ Scheme.Spec)
local notation "bar" => Comparison.allAffine

/-! ## The additive augmentation on spectra

Use the extra codegeneracy on the bar of algebras, then change coefficients
to the strict complexes. This also gives the comparison needed to apply
the algebra descent test to the additive cone.
-/

section Augmentation
open Masullo.ADII.Higher Masullo.ADII.Scholze Weighted IAlgebra IAlgebra.Precision
  Descent.SmallCharts Comparison Comparison.Replacement
attribute [local instance] complexProducts
local notation "U₀" => Descent.SmallCharts.U
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "Aq" => (Hab.commonFunctor habiroData ⋙ RelativeAlgebra.functor Habiro)
local notation "F₀" => (equiv.leftOp.functor ⋙ Aq)
local notation "F" => (equiv.leftOp.functor ⋙ habiroCohomologyComplex)
local notation "S₀" => Nonempty.some (resolution_exists Habiro)
local notation "Tot" => total (simplexChains Habiro)
local notation "Δ" => SimplexCategory

private def toAffine : (Aq) ⋙ Ev ⟶ habiroCohomologyComplex :=
  Functor.whiskerLeft (Hab.commonFunctor habiroData) (RelativeAlgebra.toAlternating Habiro) ≫
    habiroCohomologyComplexUnit

private theorem affine_weak (A : SmoothZ) : QuasiIso (toAffine.app A) :=
  quasiIso_comp _ _ (hφ := RelativeAlgebra.quasiIso_toAlternating_app Habiro _)
    (hφ' := actual_unit A)

private def coefficients : F₀ ⋙ Ev ⟶ equiv.leftOp.functor ⋙ habiroCohomologyComplex :=
  Functor.whiskerLeft equiv.leftOp.functor toAffine

/-- Underlying additive comparison on every scheme, before any restriction
to the affine étale charts. -/
private def barComparison : globalAlgebra ⋙ Ev ⟶ allAffine where
  app Y := (S₀).compare.app ((Bar.bar U₀ F₀).obj Y) ≫
    (Tot).map (Replacement.changeCoeff U₀ coefficients Y.unop)
  naturality Y Z f := by
    have h := (S₀).compare.naturality ((Bar.bar U₀ F₀).map f)
    erw [← Category.assoc, h, Category.assoc, ← (Tot).map_comp,
      Replacement.changeCoeff_natural U₀ coefficients f.unop, (Tot).map_comp, Category.assoc]
    rfl

private theorem barComparison_weak (Y : Scheme.{0}ᵒᵖ) : QuasiIso (barComparison.app Y) :=
  quasiIso_comp _ _ (hφ := (S₀).weak_compare ((Bar.bar U₀ F₀).obj Y))
    (hφ' := Replacement.changeCoeff_weak U₀ coefficients (fun _ => affine_weak _) Y.unop)

private def expandMap : F ⟶ (U₀).op ⋙ (bar) :=
  Functor.whiskerLeft F (constComparison (simplexChainsAugmentation Habiro)) ≫
    Functor.whiskerRight (Descent.AffineBar.augmentation U₀ F) Tot

private theorem expandMap_weak (j : Cᵒᵖ) : QuasiIso (expandMap.app j) := by
  have h := Weighted.quasiIso_total_map (simplexChains Habiro)
    ((Functor.const Δ).map (coefficients.app j)) (fun _ => affine_weak _)
  refine quasiIso_comp _ _ (hφ := quasiIso_constComparison_simplexChains ((F).obj j)) (hφ' := ?_)
  change QuasiIso ((Tot).map ((Descent.AffineBar.augmentation U₀ F).app j))
  have hs : (Functor.const Δ).map (coefficients.app j) ≫ (Descent.AffineBar.augmentation U₀ F).app j =
      (Functor.constComp Δ ((F₀).obj j) Ev).inv ≫
        Functor.whiskerRight ((Bar.augmentation U₀ F₀).app j) Ev ≫
          changeCoeff U₀ coefficients ((U₀).obj j.unop) := by
    symm
    refine NatTrans.ext (funext fun a => Descent.AffineBar.hom_ext fun s => ?_)
    erw [NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp, NatTrans.comp_app,
      Category.assoc, changeCoeff, Category.assoc, Pi.map_π, piComparison_comp_π_assoc,
      ← Category.assoc, ← (Ev).map_comp, Bar.augmentation_π,
      NatTrans.comp_app, Category.assoc, Descent.AffineBar.augmentation_π]
    exact coefficients.naturality ((U₀).preimage s.base).op
  rw [← quasiIso_iff_comp_left _ _ (hφ := h), ← Functor.map_comp, hs,
    Functor.map_comp, Functor.map_comp]
  exact quasiIso_comp _ _ (hφ' := quasiIso_comp _ _ (hφ := quasiIso_prefix U₀ F₀ j.unop Ev)
    (hφ' := changeCoeff_weak U₀ coefficients (fun _ => affine_weak _) _))

private def specTransport : equiv.leftOp.inverse ⋙ (U₀).op ⟶ Sp where
  app A := (specIso A).inv.op
  naturality _ _ f := by
    erw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (specIso_inv_naturality f).symm

private def affineUnit : habiroCohomologyComplex ⟶ Sp ⋙ (bar) :=
  (Functor.isoWhiskerRight equiv.leftOp.counitIso.symm habiroCohomologyComplex).hom ≫
    Functor.whiskerLeft equiv.leftOp.inverse expandMap ≫
    Functor.whiskerRight specTransport (bar)

private theorem affineUnit_quasi (A : SmoothZ) : QuasiIso (affineUnit.app A) := by
  have ht : QuasiIso ((bar).map (specIso A).inv.op) := by
    have : IsIso ((bar).map (specIso A).inv.op) := ((bar).mapIso (specIso A).op).isIso_inv
    exact quasiIso_of_isIso _
  exact quasiIso_comp (habiroCohomologyComplex.map (equiv.leftOp.counitIso.inv.app A))
    (expandMap.app (equiv.leftOp.inverse.obj A) ≫ (bar).map (specIso A).inv.op)
    (hφ' := quasiIso_comp _ _ (hφ := expandMap_weak _) (hφ' := ht))

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. On a spectrum the
affine bar is identified with the strict rule by inverting its augmentation. -/
public def allAffineSpecIso : Sp ⋙ (bar) ⋙ (Q) ≅ Strict :=
  let a : Strict ⟶ Sp ⋙ (bar) ⋙ (Q) := Functor.whiskerRight affineUnit (Q)
  have ha : IsIso a := (NatTrans.isIso_iff_isIso_app _).mpr fun A =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (affineUnit_quasi A)
  (@asIso _ _ _ _ a ha).symm

end Augmentation

/-! ## Sections of the bar on the affine étale charts -/

section Models
open Masullo.ADII.Scholze Comparison Comparison.Replacement
variable (X : SmSch)

private theorem unit_iso (B : HyperModel ⊥ (chartRule X)) (U : X.obj.AffineEtaleᵒᵖ) :
    IsIso ((Q).map (B.unit.app U)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso, quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight B.unit (HomologicalComplex.homologyFunctor ModH (.up ℤ) n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (B.isLocal n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

variable (M : HyperModel ⊥ (chartRule X))
local notation "G" => (Descent.chartRings X ⋙ Sp ⋙ (bar))
local notation "a₀" => Functor.whiskerLeft (Descent.chartRings X) affineUnit

private theorem model_injective (n : ℤ) :
    Injective (M.val ⋙ HomologicalComplex.eval _ _ n) :=
  (sheafBotEquivalence (C := X.obj.AffineEtale) ModH).functor.injective_obj_of_injective
    (M.injective n)

/-- A single factorization in complexes of diagrams. Retain the homotopy for
the subsequent restriction to labels, before taking derived limits. -/
private theorem factor_unit :
    ∃ z : G ⟶ M.val, Nonempty (Homotopy (asComplex.map a₀ ≫ asComplex.map z)
      (asComplex.map M.unit)) := by
  obtain ⟨b, hb⟩ := M.bounded
  have := kInjective M.val b hb (model_injective X M)
  have : QuasiIso (asComplex.map a₀) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun i =>
      affineUnit_quasi ((Descent.chartRings X).obj i)
  obtain ⟨f, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (asComplex.map a₀) (asComplex.map M.unit)).1
  exact ⟨HomologicalComplex.complexOfFunctorsToFunctorToComplex.map f, ⟨h⟩⟩

private def legs : G ⟶ M.val := (factor_unit X M).choose

private theorem legs_unit (i : X.obj.AffineEtaleᵒᵖ) :
    (Q).map ((a₀).app i) ≫ (Q).map ((legs X M).app i) = (Q).map (M.unit.app i) := by
  obtain ⟨h⟩ := (factor_unit X M).choose_spec
  have he := DerivedCategory.Q_map_eq_of_homotopy ModH
    (((evaluation X.obj.AffineEtaleᵒᵖ ModH).obj i).mapHomotopy h)
  rw [Functor.map_comp, (Q).map_comp] at he
  exact he

private theorem legs_quasi (i : X.obj.AffineEtaleᵒᵖ) : QuasiIso ((legs X M).app i) := by
  have : QuasiIso ((a₀).app i) := affineUnit_quasi _
  rw [← quasiIso_iff_comp_left ((a₀).app i), ← DerivedCategory.isIso_Q_map_iff_quasiIso,
    (Q).map_comp, legs_unit]
  exact unit_iso X M i

private def toSections : (bar).obj (op X.obj) ⟶ limit M.val :=
  limit.lift M.val ⟨_, Comparison.restrict (bar) X ≫ legs X M⟩

private theorem toSections_π (i : X.obj.AffineEtaleᵒᵖ) :
    toSections X M ≫ limit.π M.val i =
      (bar).map i.unop.hom.op ≫ (legs X M).app i :=
  limit.lift_π _ _

private theorem toSections_quasi : QuasiIso (toSections X M) := by
  obtain ⟨b, hb⟩ := M.bounded
  have hc := barComparison_weak (op X.obj)
  rw [← quasiIso_iff_comp_left (barComparison.app (op X.obj))]
  let u := Functor.whiskerLeft (Descent.chartRings X ⋙ Sp) barComparison ≫ legs X M
  refine (injective_iff (equivSmallModel.{0} X.obj.AffineEtale).symm.op
    (Comparison.restrict globalAlgebra X) u (fun i => quasiIso_comp _ _
      (hφ := barComparison_weak _) (hφ' := legs_quasi X M i))
    b hb (model_injective X M) _ (limit.isLimit M.val) _ ?_).mp (chart_descent X)
  intro i
  erw [Category.assoc, toSections_π, ← Category.assoc, ← barComparison.naturality]
  exact Category.assoc _ _ _

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. Restrict the additive
bar to the affine étale charts and map the resulting cone to the chosen
injective resolution. The algebra descent test proves this is an equivalence. -/
public def allAffineSectionsIso : (Q).obj ((bar).obj (op X.obj)) ≅ M.sections :=
  @asIso _ _ _ _ _ ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (toSections_quasi X M))

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. Each component is
restriction to the chart, inverse augmentation and the resolution unit. -/
public theorem allAffineSectionsIso_π (U : X.obj.AffineEtale) :
    (allAffineSectionsIso X M).hom ≫ (Q).map (limit.π M.val (op U)) =
      (Q).map ((bar).map U.hom.op) ≫ allAffineSpecIso.hom.app ((Descent.chartRings X).obj (op U)) ≫
        (Q).map (M.unit.app (op U)) := by
  change (Q).map (toSections X M) ≫ _ = _
  erw [← (Q).map_comp, toSections_π, (Q).map_comp]
  refine congrArg (_ ≫ ·) ?_
  exact ((allAffineSpecIso.app ((Descent.chartRings X).obj (op U))).symm.eq_inv_comp).mpr (legs_unit X M _)

end Models

namespace RawChart

/-! ## Changing the diagram of presentations

The restriction lifts in `RawSitePullback` are private. We adapt their
construction here, retaining the isomorphism on normalized cochains and
its coordinates at every precision. These identify both the projections
of derived limits and the maps from individual labels to the affine rule.
-/

section
variable {A B E : Type*} [Category* A] [Category* B] [Category* E]
  [Abelian A] [Abelian B] [Abelian E] [EnoughInjectives A] [EnoughInjectives B]
  {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G : A ⥤ E} {G' : B ⥤ E} [G.Additive] [G'.Additive] (α : G ⟶ F ⋙ G')

private def exactComparison (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      G'.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K)) :=
  (PairedSite.derivedRestriction α).app _ ≫ G'.rightDerivedFunctorPlus.map ((exactDerivedFac F).hom.app K)

private theorem exactComparison_unit (K : CochainComplex.Plus A) :
    G.rightDerivedFunctorPlusUnit.app K ≫ exactComparison α K =
      DerivedCategory.Plus.Q.map ((NatTrans.mapCochainComplexPlus α).app K) ≫
        G'.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) := by
  rw [exactComparison, ← Category.assoc, PairedSite.derivedRestriction_unit, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [G'.rightDerivedFunctorPlus.map_id, Category.comp_id]

private theorem exactComparison_degreeZero (X : A) :
    exactComparison α (ChartSite.inDegreeZero X) ≫ G'.rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (ObjectProperty.homMk
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X) :
        F.mapCochainComplexPlus.obj (ChartSite.inDegreeZero X) ⟶ ChartSite.inDegreeZero (F.obj X))) =
      derivedValue α (F := X) (𝟙 (F.obj X)) := by
  rw [exactComparison, derivedValue, Category.assoc, ← Functor.map_comp]
  dsimp only [PairedSite.restrictDegreeZero]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem exactComparison_natural {K L : CochainComplex.Plus A} (i : K ⟶ L) :
    G.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫ exactComparison α L =
      exactComparison α K ≫ G'.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) := by
  have h := (exactDerivedFac F).hom.naturality i
  dsimp only [Functor.comp_map] at h
  rw [exactComparison, exactComparison, ← Category.assoc, (PairedSite.derivedRestriction α).naturality]
  dsimp only [Functor.comp_map]
  rw [Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]

end

section
universe u v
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
  (F : B ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (η : P ⋙ (Functor.whiskeringLeft _ _ _).obj v ⟶ F ⋙ P')

variable (α : P ⋙ lim ⟶ F ⋙ P' ⋙ lim)

/-- Resolve the source first, then resolve its image under the exact functor.
The composite through that image resolves the target and gives a strictly commuting square. -/
private theorem compatibleResolutions (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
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

private theorem whisker_square {X Y : B} {X' Y' : E} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : F.obj X ⟶ X') (j : F.obj Y ⟶ Y') (h : F.map f ≫ j = i ≫ g) :
    Functor.whiskerLeft v (P.map f) ≫ η.app Y ≫ P'.map j =
      (η.app X ≫ P'.map i) ≫ P'.map g := by
  have nat : Functor.whiskerLeft v (P.map f) ≫ η.app Y = η.app X ≫ P'.map (F.map f) :=
    η.naturality f
  rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp, h]

/-- Pass from an isomorphism of complexes after reindexing to a restriction on resolutions. -/
private theorem liftRestriction
    (ha : ∀ X t, α.app X ≫ limit.π (P'.obj (F.obj X)) t =
      limit.π (P.obj X) (v.obj t) ≫ (η.app X).app t) (K : CochainComplex.Plus B) (L : CochainComplex.Plus E)
    (k : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj) :
    ∃ t : RestrictionLift P P' v K L, t.pull = exactComparison α K ≫
      (P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk k.hom)) ∧ ∀ n, t.base n =
      η.app (K.obj.X n) ≫ P'.map (k.hom.f n) := by
  obtain ⟨R, S', i, j, l₀, hi, hj, h⟩ := compatibleResolutions F K L k
  let I := (InjectiveObject.ι B).mapCochainComplexPlus.obj R
  let J := (InjectiveObject.ι E).mapCochainComplexPlus.obj S'
  let l : F.mapCochainComplexPlus.obj I ⟶ J := l₀
  have hi' : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso B) _ hi
  let a : (P ⋙ lim).mapCochainComplexPlus.obj I ⟶ (P' ⋙ lim).mapCochainComplexPlus.obj J :=
    α.mapCochainComplexPlus.app I ≫ (P' ⋙ lim).mapCochainComplexPlus.map l
  refine ⟨{
    base := fun n => η.app _ ≫ P'.map (k.hom.f n)
    base_chain := fun m n => whisker_square P P' v F η (K.obj.d m n) (L.obj.d m n)
      (k.hom.f m) (k.hom.f n) (k.hom.comm m n).symm
    I := I, J := J, i := i, j := j, qi := hi, qj := hj
    injI := fun n => (R.obj.X n).property
    injJ := fun n => (S'.obj.X n).property
    lift := fun n => η.app _ ≫ P'.map (l.hom.f n)
    chain := fun m n => whisker_square P P' v F η (I.obj.d m n) (J.obj.d m n)
      (l.hom.f m) (l.hom.f n) (l.hom.comm m n).symm
    square := fun n => whisker_square P P' v F η (i.hom.f n) (j.hom.f n)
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
      ← exactComparison_natural, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc,
      exactComparison_unit, Category.assoc, ← hn, DerivedCategory.Plus.Q.map_comp, Category.assoc]

end

section
open ChartSite
variable {C C' : Type} [SmallCategory C] [SmallCategory C']
  (U : C' ⥤ C) (D : (C × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)

local notation "W" => Functor.prod (Functor.prod U (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ)
local notation "ModT" => (ModuleCat Habiro : Type 1)

private def preMap : (lim : (C ⥤ ModT) ⥤ ModT) ⟶
    (Functor.whiskeringLeft C' C ModT).obj U ⋙ lim where
  app X := limit.pre X U
  naturality _ _ f := limit.map_pre f U

private theorem extendIso {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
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

private def curryIso {B E G H₀ : Type*} [Category* B] [Category* E] [Category* G]
    [Category* H₀] (V : B ⥤ E) {P : E × G ⥤ H₀} {Q₂ : B × G ⥤ H₀}
    (f : V.prod (𝟭 G) ⋙ P ≅ Q₂) : V ⋙ Functor.curry.obj P ≅ Functor.curry.obj Q₂ :=
  NatIso.ofComponents (fun b => NatIso.ofComponents (fun g => f.app (b, g)) (by
    intro x y h
    have he : P.map (Prod.mkHom (V.map (𝟙 b)) h) ≫ f.hom.app (b,y) =
        f.hom.app (b,x) ≫ Q₂.map (Prod.mkHom (𝟙 b) h) :=
      f.hom.naturality (Prod.mkHom (𝟙 b) h)
    rw [V.map_id] at he
    exact he)) (fun h => NatTrans.ext (funext fun g => f.hom.naturality (Prod.mkHom h (𝟙 g))))

section
variable {A : Type u} [CommRing A]
variable {C C' : Type v} [Category.{u} C] [Category.{u} C']
  (U : C' ⥤ C) (M : C ⥤ CosimplicialObject (ModuleCat.{u} A))
  (N : C' ⥤ CosimplicialObject (ModuleCat.{u} A)) (β : U ⋙ M ≅ N)

private def normalizedIso (n : ℕ) :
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

private theorem normalizedIso_d (n : ℕ) :
    (normalizedIso U M N β n).hom ≫ (ChartSite.normalizedCochains N).d n (n+1) =
      Functor.whiskerLeft U ((ChartSite.normalizedCochains M).d n (n+1)) ≫
        (normalizedIso U M N β (n+1)).hom := by
  dsimp only [ChartSite.normalizedCochains, CochainComplex.of]
  rw [CochainComplex.of_d, CochainComplex.of_d]
  exact NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (normMap_cofaceSum (β.hom.app c) n x.val).symm))

end

/-- Reindexing commutes with completion in precision, normalization and extension by
zero. The resulting cochain isomorphism respects projection to every finite level. -/
private theorem reindexCochains :
    ∃ k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj, ∀ c (a : ℕ) r,
      (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let F := (Functor.whiskeringLeft C' C ModT).obj U
  let b : U ⋙ completedLevels D ≅ completedLevels (W ⋙ D) :=
    curryIso (P := Functor.curry.obj (levelModules D) ⋙ lim) U (Functor.isoWhiskerRight
      (curryIso (P := levelModules D) (U.prod (𝟭 SimplexCategory)) (Iso.refl (levelModules (W ⋙ D)))) lim)
  obtain ⟨k, hk⟩ := extendIso F (ChartSite.normalizedCochains (completedLevels D))
    (ChartSite.normalizedCochains (completedLevels (W ⋙ D))) (normalizedIso U _ _ b)
    (normalizedIso_d U _ _ b)
  refine ⟨k, fun c a r => ?_⟩
  let x := (ChartSite.normalizedCochains (completedLevels D)).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  let y := (ChartSite.normalizedCochains (completedLevels (W ⋙ D))).extendXIso ComplexShape.embeddingUpNat
    (i := a) rfl
  have ha : (k.hom.f a).app c ≫ y.hom.app c =
      x.hom.app (U.obj c) ≫ (normalizedIso U _ _ b a).hom.app c :=
    congrArg (fun z => z.app c) (hk a)
  let l := (curryIso (P := levelModules D) (U.prod (𝟭 SimplexCategory))
    (Iso.refl (levelModules (W ⋙ D)))).hom.app (c, .mk a)
  let q : ((ChartSite.normalizedCochains (completedLevels D)).X a).obj (U.obj c) ⟶
      ((completedLevels D).obj (U.obj c)).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  let q' : ((ChartSite.normalizedCochains (completedLevels (W ⋙ D))).X a).obj c ⟶
      ((completedLevels (W ⋙ D)).obj c).obj (.mk a) := ModuleCat.ofHom (Submodule.subtype _)
  have hb : (normalizedIso U _ _ b a).hom.app c ≫ q' = q ≫ lim.map l :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  let p := limit.π ((Functor.curry.obj (levelModules D)).obj (U.obj c, .mk a)) r
  let p' := limit.π ((Functor.curry.obj (levelModules (W ⋙ D))).obj (c, .mk a)) r
  have hl : lim.map l ≫ p' = p := (limit.map_π l r).trans (Category.comp_id _)
  suffices (k.hom.f a).app c ≫ y.hom.app c ≫ q' ≫ p' = x.hom.app (U.obj c) ≫ q ≫ p from this
  erw [← Category.assoc, ha, Category.assoc, ← Category.assoc
    ((normalizedIso U _ _ b a).hom.app c), hb, Category.assoc, hl]
  rfl

private theorem presentationLift :
    ∃ (t : PresentationRestriction D (W ⋙ D))
      (k : (((Functor.whiskeringLeft C' C ModT).obj U).mapCochainComplexPlus.obj
        (cechDiagram D)).obj ≅ (cechDiagram (W ⋙ D)).obj),
      t.site.pull = siteRestriction W D ∧
      t.cech.pull = exactComparison (preMap U) (cechDiagram D) ≫
        (derivedLimit Habiro C').map (DerivedCategory.Plus.Q.map (ObjectProperty.homMk k.hom)) ∧
      ∀ c (a : ℕ) r, (k.hom.f a).app c ≫ projectDegree (W ⋙ D) c a r =
        projectDegree D (U.obj c) a r := by
  let V := PairedSite.reindex W D
  let P := sheafToPresheaf (EtaleChart.topology D) (ModuleCat.{0} Habiro)
  let P' := sheafToPresheaf (EtaleChart.topology (W ⋙ D)) (ModuleCat.{0} Habiro)
  let F := PairedSite.restrictSheaf Habiro W D
  let X := EtaleChart.structureSheaf D
  obtain ⟨s, hs, hb⟩ := liftRestriction P P' V.op F (𝟙 _) (PairedSite.sectionsRestriction (A := Habiro) W D)
    (fun Z t => (limit.pre_π Z.obj V.op t).trans (Category.comp_id _).symm)
    (structureComplex D) (structureComplex (W ⋙ D))
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app X)

  obtain ⟨k, hk⟩ := reindexCochains U D
  obtain ⟨q, hq, hq'⟩ := liftRestriction (𝟭 (C ⥤ ModT)) (𝟭 (C' ⥤ ModT)) U
    ((Functor.whiskeringLeft C' C ModT).obj U) (𝟙 _) (preMap U)
    (fun Z t => (limit.pre_π Z U t).trans (Category.comp_id _).symm)
    (cechDiagram D) (cechDiagram (W ⋙ D)) k

  have heq : s.pull = siteRestriction W D := by
    exact hs.trans (exactComparison_degreeZero (PairedSite.sectionsRestriction (A := Habiro) W D) X)
  refine ⟨{
    U := U, V := V, site := s, cech := q
    w := fun _ => 𝟙 _
    coherent := fun b => (Category.comp_id _).trans (Category.id_comp _).symm
    levels := fun _ => 𝟙 _
    agrees := fun i => ?_
    allDegrees := fun c a r => ?_ }, k, heq, hq, hk⟩
  · have he := hb 0
    dsimp only [Iso.app_hom, NatTrans.id_app] at he
    erw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Category.id_comp] at he
    erw [he, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  · erw [hq', NatTrans.id_app, Category.id_comp]
    exact (hk c a r).trans (Category.comp_id _).symm

end

end

section
open ChartSite Masullo.ADII.Hab.TaylorNatural
local notation "upNat" => ComplexShape.embeddingUpNat
local notation "AltH" => AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Habiro)
variable {C C' : Type} [SmallCategory C] [SmallCategory C'] (φ : C' ⥤ C) (R : C ⥤ SmoothZ)
local notation "V₀" => labelReindex φ R
local notation "D₀" => chartAlgebras R
local notation "D₁" => chartAlgebras (φ ⋙ R)

/-- The finite-level projections determine the chart map, by taking the residue at each
positive precision and then passing to the colimit over generating sets. -/
private theorem reindex_component (x : Label (φ ⋙ R))
    (v : ((complexAt Habiro ((V₀).obj x)).obj (cechDiagram D₀)).obj ⟶
      ((complexAt Habiro x).obj (cechDiagram D₁)).obj)
    (hv : ∀ (a : ℕ) r, v.f a ≫ projectDegree D₁ x a r =
      projectDegree D₀ ((V₀).obj x) a r) :
    v ≫ chartCochainMap (φ ⋙ R) x = chartCochainMap R ((V₀).obj x) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : ∃ a : ℕ, (a : ℤ) = n
  · obtain ⟨a, rfl⟩ := hn
    let e := ((AltH).obj (habiroNerve.obj ((φ ⋙ R).obj x.chart))).extendXIso upNat (i := a) rfl
    apply (cancel_mono e.hom).mp
    have h := (Category.assoc (v.f a) ((chartCochainMap (φ ⋙ R) x).f a) e.hom).trans
      (congrArg (v.f a ≫ ·) (chartCochainMap_f (φ ⋙ R) x a))
    refine h.trans (Eq.trans ?_ (chartCochainMap_f R ((V₀).obj x) a).symm)
    let i := Functor.whiskerRight (colimit.ι (stages habiroData ((φ ⋙ R).obj x.chart)) x.generators)
      (forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙ forget₂ _ (ModuleCat.{0} Habiro))
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    refine congrArg (fun z => i.app (.mk a) z) ?_
    refine Subtype.ext (funext fun m => ?_)
    exact congrArg (levelResidue (φ ⋙ R) x (.mk a) m)
      (ConcreteCategory.congr_hom (hv a (OrderDual.toDual m.succPNat)) w)
  · have h0 : IsZero (((ChartSite.normalizedCochains (completedLevels D₀)).extend upNat).X n) :=
      HomologicalComplex.isZero_extend_X _ _ n fun i hi => hn ⟨i, hi⟩
    exact (h0.obj ((V₀).obj x)).eq_of_src _ _

local notation "Q₊" => DerivedCategory.Plus.Q

private theorem reindex_normalized (N : NaturalComparison)
    {I J : Type} [SmallCategory I] [SmallCategory J] (U : J ⥤ I)
    (D : (I × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (E : (J × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro)
    (eq : (U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ D = E)
    (h : SurjectivePrecision D) (h' : SurjectivePrecision E) :
    ∃ k : ((Functor.whiskeringLeft J I ModH).obj U).mapCochainComplexPlus.obj
        (cechDiagram D) ⟶ cechDiagram E,
      (siteRestriction ((U.prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ)) D ≫
        eqToHom (congrArg (fun T => siteCohomology T) eq)) ≫ (N.iso E h').hom =
        (N.iso D h).hom ≫ exactComparison (preMap U) (cechDiagram D) ≫
          (derivedLimit Habiro J).map ((Q₊).map k) ∧
      IsIso k.hom ∧ ∀ c (a : ℕ) r, HEq ((k.hom.f a).app c ≫ projectDegree E c a r)
        (projectDegree D (U.obj c) a r) := by
  subst E
  obtain ⟨t, k, hs, hq, hk⟩ := presentationLift U D
  refine ⟨ObjectProperty.homMk k.hom, ?_, k.isIso_hom, fun c a r => heq_of_eq (hk c a r)⟩
  rw [eqToHom_refl, Category.comp_id, ← hs]
  exact (N.natural D _ h h' t).symm.trans (congrArg (_ ≫ ·) hq)

private theorem reindex_label (N : NaturalComparison) :
    ∃ k : ((Functor.whiskeringLeft _ _ ModH).obj (V₀)).mapCochainComplexPlus.obj (cechDiagram D₀) ⟶ cechDiagram D₁,
      siteLabelRestriction φ R rfl ≫ (N.iso D₁ (chartAlgebras_surjectivePrecision _)).hom =
        (N.iso D₀ (chartAlgebras_surjectivePrecision _)).hom ≫
          exactComparison (preMap (V₀)) (cechDiagram D₀) ≫
            (derivedLimit Habiro _).map ((Q₊).map k) ∧
      IsIso k.hom ∧ ∀ x, ((complexAt Habiro x).map k).hom ≫ (labelToRule (φ ⋙ R)).app x =
        (labelToRule R).app ((V₀).obj x) := by
  obtain ⟨k, he, hi, hk⟩ := reindex_normalized N (V₀) D₀ D₁ (towerReindex_chartAlgebras φ R)
    (chartAlgebras_surjectivePrecision _) (chartAlgebras_surjectivePrecision _)
  refine ⟨k, ?_, hi, fun x => ?_⟩
  · simp only [siteLabelRestriction, eqToHom_refl, Category.comp_id] at he ⊢
    exact he
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (reindex_component φ R x _ (fun a r => eq_of_heq (hk x a r))))

end

/-! ## Projections before and after restriction

We use the derived projection calculation of `CompletedCrisPullback` for
the specified `PairedSite.labelToRule`. Compatibility with restriction is
checked on a resolution of the larger diagram only.
-/

open ChartSite
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "N₀" => SiteMultiplication.charts

section
variable {C B : Type} [SmallCategory C] [SmallCategory B]
local notation "L₀" C => (lim : (C ⥤ ModH) ⥤ ModH)

private theorem at_natural {K L : CochainComplex.Plus (C ⥤ ModH)} (f : K ⟶ L) (c : C) :
    (derivedLimit Habiro C).map ((Q₊).map f) ≫ derivedLimitAt Habiro L c =
      derivedLimitAt Habiro K c ≫ (Q₊).map ((complexAt Habiro c).map f) := by
  rw [derivedLimitAt_def, derivedLimitAt_def]
  apply (cancel_mono (derivedEvaluationIso Habiro L c).hom).mp
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    derivedEvaluationIso_hom]
  have hn := ((evaluation C ModH).obj c).rightDerivedFunctorPlusUnit.naturality f
  dsimp only [Functor.comp_map] at hn
  erw [hn, Category.assoc, ← derivedEvaluationIso_hom, Iso.inv_hom_id_assoc]
  exact (limProjection Habiro c).rightDerivedFunctorPlus.naturality _

/-- The projections of the derived limit are compatible with chart arrows. -/
private theorem π_arrow (K : CochainComplex.Plus (C ⥤ ModH)) {c c' : C} (g : c ⟶ c') :
    DerivedCategory.Plus.ι.map (derivedLimitAt Habiro K c) ≫ DerivedCategory.Q.map
      (K.obj.asFunctor.map g) = DerivedCategory.Plus.ι.map (derivedLimitAt Habiro K c') := by
  let u (L : CochainComplex.Plus (C ⥤ ModH)) :
      (complexAt Habiro c).obj L ⟶ (complexAt Habiro c').obj L :=
    ObjectProperty.homMk (L.obj.asFunctor.map g)
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism (C ⥤ ModH)).RightResolution K))
  let I := (InjectiveObject.ι (C ⥤ ModH)).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  have h : IsIso (DerivedCategory.Plus.Q.map ((complexAt Habiro c').map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso ModH) _
      ((HomologicalComplex.quasiIso_iff_evaluation i.hom).mp r.hw c')
  suffices derivedLimitAt Habiro K c ≫ DerivedCategory.Plus.Q.map (u K) =
      derivedLimitAt Habiro K c' from
    (DerivedCategory.Plus.ι.map_comp _ _).symm.trans (congrArg DerivedCategory.Plus.ι.map this)
  have hn : u K ≫ (complexAt Habiro c').map i = (complexAt Habiro c).map i ≫ u I :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => (i.hom.f n).naturality g)
  apply (cancel_mono (DerivedCategory.Plus.Q.map ((complexAt Habiro c').map i))).mp
  erw [Category.assoc, ← Functor.map_comp, hn, Functor.map_comp, ← Category.assoc,
    ← at_natural i c, ← at_natural i c', Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  apply (cancel_epi ((L₀ C).rightDerivedFunctorPlusUnit.app I)).mp
  erw [← Category.assoc, derivedLimitAt_unit, derivedLimitAt_unit, ← Functor.map_comp]
  exact congrArg DerivedCategory.Plus.Q.map (ObjectProperty.hom_ext _
    (HomologicalComplex.hom_ext _ _ fun n => limit.w (I.obj.X n) g))

private theorem at_pre (v : B ⥤ C) (K : CochainComplex.Plus (C ⥤ ModH)) (b : B) :
    exactComparison (preMap v) K ≫ derivedLimitAt Habiro
        (((Functor.whiskeringLeft B C ModH).obj v).mapCochainComplexPlus.obj K) b =
      derivedLimitAt Habiro K (v.obj b) := by
  obtain ⟨r⟩ := (inferInstance : Nonempty
    ((CochainComplex.Plus.localizerMorphism (C ⥤ ModH)).RightResolution K))
  let I := (InjectiveObject.ι (C ⥤ ModH)).mapCochainComplexPlus.obj r.X₁
  let i : K ⟶ I := r.w
  let F := (Functor.whiskeringLeft B C ModH).obj v
  have h : IsIso ((Q₊).map ((complexAt Habiro (v.obj b)).map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso ModH) _
      ((HomologicalComplex.quasiIso_iff_evaluation i.hom).mp r.hw (v.obj b))
  apply (cancel_mono ((Q₊).map ((complexAt Habiro (v.obj b)).map i))).mp
  erw [Category.assoc, ← at_natural (F.mapCochainComplexPlus.map i) b,
    ← at_natural i (v.obj b), ← Category.assoc, ← exactComparison_natural, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  apply (cancel_epi ((L₀ C).rightDerivedFunctorPlusUnit.app I)).mp
  erw [← Category.assoc, exactComparison_unit, Category.assoc, derivedLimitAt_unit,
    derivedLimitAt_unit, ← Functor.map_comp]
  exact congrArg (Q₊).map (ObjectProperty.hom_ext _
    (HomologicalComplex.hom_ext _ _ fun n => limit.pre_π (I.obj.X n) v b))

private theorem proj (G : C ⥤ Cx) (hb : ∃ m : ℤ, ∀ n < m, ∀ c, IsZero ((G.obj c).X n))
    (c : C) :
    limitToDerivedLimit G hb ≫ DerivedCategory.Plus.ι.map
      (ChartSite.derivedLimitAt Habiro (diagramPlus G hb) c) =
        DerivedCategory.Q.map (limit.π G c) := by
  erw [limitToDerivedLimit, Category.assoc, ← Functor.map_comp, ChartSite.derivedLimitAt_unit]
  let u := ((NatTrans.mapCochainComplexPlus (ChartSite.limProjection Habiro c)).app
    (diagramPlus G hb)).hom
  have hu : limitToLim G ≫ u = limit.π G c :=
    HomologicalComplex.hom_ext _ _ fun n => limit.post_π G (HomologicalComplex.eval _ _ n) c
  exact (DerivedCategory.Q.map_comp (limitToLim G) u).symm.trans
    (congrArg DerivedCategory.Q.map hu)

end

section
variable {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ')

private def value (N : NaturalComparison) (x : Label R) :
    (ι).obj (siteCohomology (chartAlgebras R)) ⟶ (Strict).obj (R.obj x.chart) :=
  (ι).map (N.iso (chartAlgebras R) (chartAlgebras_surjectivePrecision R)).hom ≫
    (ι).map (derivedLimitAt Habiro (cechDiagram (chartAlgebras R)) x) ≫
      DerivedCategory.Q.map ((labelToRule R).app x)

private theorem value_arrow (N : NaturalComparison) :
    value R N ℓ ≫ (Strict).map (R.map g.base) = value R N ℓ' := by
  have h := (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map ((labelToRule R).naturality g)).trans
      (DerivedCategory.Q.map_comp _ _))
  have hp := π_arrow (cechDiagram (chartAlgebras R)) g
  dsimp only [value]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (Category.assoc _ (DerivedCategory.Q.map ((labelToRule R).app ℓ)) _).trans
    ((congrArg (_ ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)))

/-- For an arbitrary map of charts, enlarge the target label to contain the images of
the source generators. Naturality for the two labelled arrows then gives the formula. -/
private theorem value_base (N : NaturalComparison) (x y : Label R) (f : x.chart ⟶ y.chart) :
    value R N x ≫ (Strict).map (R.map f) = value R N y := by
  classical
  let V := y.generators.val ∪ x.generators.val.image (R.map f).hom
  let z : Label R := ⟨y.chart, ⟨V, top_unique (y.generators.property.symm.trans_le
    (Algebra.adjoin_mono (show y.generators.val ⊆ V from Finset.subset_union_left)))⟩⟩
  let u : x ⟶ z := ⟨f, fun a ha => Finset.mem_union_right _
    (Finset.mem_image_of_mem (R.map f).hom ha)⟩
  let v : y ⟶ z := ⟨𝟙 _, by rw [R.map_id]; exact fun a ha => Finset.mem_union_left _ ha⟩
  have h : value R N y ≫ (Strict).map (R.map (𝟙 y.chart)) = value R N z :=
    value_arrow R v N
  rw [R.map_id, (Strict).map_id, Category.comp_id] at h
  exact (value_arrow R u N).trans h.symm

end

section
variable {C B : Type} [SmallCategory C] [SmallCategory B] (v : B ⥤ C) (R : C ⥤ SmoothZ)

private theorem paste {D : Type*} [Category* D] {T U V W X Y Z : D}
    {a : T ⟶ U} {b : U ⟶ V} {c : V ⟶ W} {d : T ⟶ X} {e : X ⟶ Y}
    {f : Y ⟶ W} {g : W ⟶ Z} {i : Y ⟶ Z}
    (h : a ≫ b ≫ c = d ≫ e ≫ f) (k : f ≫ g = i) :
    a ≫ b ≫ c ≫ g = d ≫ e ≫ i := by
  rw [← Category.assoc b, ← Category.assoc, h, Category.assoc, Category.assoc, k]

/-- Restricting and then evaluating a label agrees with evaluating it in
the original diagram. This uses the comparison at all positive precisions. -/
private theorem value_pre (N : NaturalComparison) (x : Label (v ⋙ R)) :
    (ι).map (siteLabelRestriction v R rfl) ≫ value (v ⋙ R) N x =
      value R N ((labelReindex v R).obj x) := by
  obtain ⟨k, he, -, hk⟩ := reindex_label v R N
  let L := labelReindex v R
  let p := derivedLimitAt Habiro (cechDiagram (chartAlgebras R)) (L.obj x)
  let q := derivedLimitAt Habiro (cechDiagram (chartAlgebras (v ⋙ R))) x
  have h : siteLabelRestriction v R rfl ≫
        (N.iso (chartAlgebras (v ⋙ R)) (chartAlgebras_surjectivePrecision _)).hom ≫ q =
      (N.iso (chartAlgebras R) (chartAlgebras_surjectivePrecision _)).hom ≫
        p ≫ (Q₊).map ((complexAt Habiro x).map k) := by
    erw [← Category.assoc, he, Category.assoc, Category.assoc, at_natural k x,
      ← Category.assoc (exactComparison _ _), at_pre]
    rfl
  have h' := congrArg (ι).map h
  simp only [Functor.map_comp] at h'
  have hk' := ((Q).map_comp ((complexAt Habiro x).map k).hom
    ((labelToRule (v ⋙ R)).app x)).symm.trans (congrArg (Q).map (hk x))
  exact paste h' hk'

private theorem iso_map_iff {A B D : Cx} (g : A ⟶ B) (a : B ⟶ D) (b : A ⟶ D)
    (hg : IsIso g) (h : g ≫ a = b) : IsIso ((Q).map a) ↔ IsIso ((Q).map b) := by
  rw [← h, (Q).map_comp, isIso_comp_left_iff]

private theorem iso_pre (x : Label (v ⋙ R)) :
    IsIso ((Q).map ((labelToRule (v ⋙ R)).app x)) ↔
      IsIso ((Q).map ((labelToRule R).app ((labelReindex v R).obj x))) := by
  obtain ⟨k, -, hi, hk⟩ := reindex_label v R N₀
  have h : IsIso ((complexAt Habiro x).map k).hom :=
    (((evaluation _ ModH).obj x).mapHomologicalComplex (.up ℤ)).map_isIso k.hom
  exact iso_map_iff _ _ _ h (hk x)

end

/-! ## Projections on injective models -/

section
variable (X : SmSch)

private theorem sections_π (M : HyperModel ⊥ (chartRule X)) (x : Label (etaleRings X)) :
    (SiteMultiplication.e X M).hom ≫ (Q).map (limit.π M.val (op (labelChart x))) =
      value (etaleRings X) N₀ x ≫ (Q).map (M.unit.app (op (labelChart x))) := by
  obtain ⟨hb, h⟩ := SiteMultiplication.comparison_sections X M
  let p := forgetGenerators X
  let G := p ⋙ M.val
  let k : labelComplex X ⟶ diagramPlus G hb := ObjectProperty.homMk
    (toDiagramComplex (labelToRule (etaleRings X) ≫ Functor.whiskerLeft p M.unit))
  let q := (ι).map (derivedLimitAt Habiro (diagramPlus G hb) x)
  have ht : ((Q).map (limit.pre M.val p) ≫ limitToDerivedLimit G hb) ≫ q =
      (Q).map (limit.π M.val (op (labelChart x))) := by
    erw [Category.assoc, proj, ← (Q).map_comp, limit.pre_π]
    rfl
  have hn := congrArg (ι).map (at_natural k x)
  rw [Functor.map_comp, Functor.map_comp] at hn
  erw [← ht, ← Category.assoc, h, Category.assoc, hn]
  unfold value
  erw [Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Q).map_comp
    ((labelToRule (etaleRings X)).app x) (M.unit.app (op (labelChart x)))))

end

/-! ## The specified label map is an equivalence

At a whole affine chart both projections are invertible, so the formula
for `SiteMultiplication.e` detects the equivalence on the label. Transport
along an isomorphism of rings, carrying the generating set with it. This
avoids repeating the calculation of the completed envelopes.
-/

section
variable {X : SmSch}

private theorem whole_label (x : Label (etaleRings X)) (hx : IsIso (labelChart x).hom) :
    IsIso ((Q).map ((labelToRule (etaleRings X)).app x)) := by
  obtain ⟨T⟩ := exists_threeValues X
  let M := T.site
  obtain ⟨κ, e, he⟩ := labels_iso_affineRule X M
  have hu := unit_iso X M (op (labelChart x))
  have hp := labelProjection_isIso x hx
  have hπ : IsIso ((Q).map (limit.π M.val (op (labelChart x)))) := by
    apply (isIso_comp_left_iff e.hom _).mp
    rw [← he]
    exact IsIso.comp_isIso' hp (IsIso.comp_isIso' (κ.app x).isIso_hom hu)
  have hv : IsIso (value (etaleRings X) N₀ x) := by
    apply (isIso_comp_right_iff _ ((Q).map (M.unit.app (op (labelChart x))))).mp
    exact (congrArg IsIso (sections_π X M x)).mp
      (IsIso.comp_isIso' (SiteMultiplication.e X M).isIso_hom hπ)
  let a := (ι).map ((N₀).iso (diagram X) (chartAlgebras_surjectivePrecision (etaleRings X))).hom
  exact (isIso_comp_left_iff (labelProjection X x) _).mp
    ((isIso_comp_left_iff a _).mp hv)

private theorem generators_image {A B : SmoothZ} (e : A ≅ B) (V : generatingSets A.obj) :
    ∃ W : generatingSets B.obj,
      (∀ x ∈ V.val, e.hom.hom x ∈ W.val) ∧ ∀ y ∈ W.val, e.inv.hom y ∈ V.val := by
  classical
  let f := e.hom.hom.hom.toIntAlgHom
  have h (x : A.obj) : e.inv.hom (f x) = x :=
    ConcreteCategory.congr_hom (congrArg (fun g => g.hom) e.hom_inv_id) x
  have hs : Function.Surjective f := fun y =>
    ⟨e.inv.hom y, ConcreteCategory.congr_hom (congrArg (fun g => g.hom) e.inv_hom_id) y⟩
  refine ⟨⟨V.val.image f, ?_⟩, fun _ hx => Finset.mem_image_of_mem f hx, ?_⟩
  · change Algebra.adjoin ℤ (↑(V.val.image f) : Set B.obj) = ⊤
    rw [Finset.coe_image, Algebra.adjoin_image, show Algebra.adjoin ℤ (V.val : Set A.obj) = ⊤
      from V.property, Algebra.map_top, f.range_eq_top]
    exact hs
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (h x).symm ▸ hx

private theorem iso_of_label_iso {I : Type} [SmallCategory I] (R : I ⥤ SmoothZ)
    {x y : Label R} (e : x ≅ y) (h : IsIso ((Q).map ((labelToRule R).app y))) :
    IsIso ((Q).map ((labelToRule R).app x)) := by
  let t := Functor.whiskerRight (labelToRule R) (Q)
  have ht : IsIso (t.app y) := h
  have : IsIso (t.app x) := by
    apply (isIso_comp_left_iff (((cechDiagram (chartAlgebras R)).obj.asFunctor ⋙ (Q)).map e.inv) _).mp
    rw [t.naturality]
    infer_instance
  exact this

/-- Put two families in one small full diagram. A ring isomorphism then
induces a labelled isomorphism after transporting the generators. -/
private theorem transfer {I J : Type} [SmallCategory I] [SmallCategory J]
    (R : I ⥤ SmoothZ) (S : J ⥤ SmoothZ) (x : Label R) (j : J) (e : R.obj x.chart ≅ S.obj j)
    (h : ∀ W, IsIso ((Q).map ((labelToRule S).app ⟨j, W⟩))) :
    IsIso ((Q).map ((labelToRule R).app x)) := by
  let T := Sum.elim R.obj S.obj
  let A := inducedFunctor T
  let p : I ⥤ InducedCategory SmoothZ T :=
    { obj := Sum.inl
      map := fun f => InducedCategory.homMk (R.map f)
      map_id := fun i => InducedCategory.hom_ext (R.map_id i)
      map_comp := fun f g => InducedCategory.hom_ext (R.map_comp f g) }
  let q : J ⥤ InducedCategory SmoothZ T :=
    { obj := Sum.inr
      map := fun f => InducedCategory.homMk (S.map f)
      map_id := fun i => InducedCategory.hom_ext (S.map_id i)
      map_comp := fun f g => InducedCategory.hom_ext (S.map_comp f g) }
  obtain ⟨W, h₁, h₂⟩ := generators_image e x.generators
  let y : Label S := ⟨j, W⟩
  let a : p.obj x.chart ≅ q.obj j := InducedCategory.isoMk e
  let b : (labelReindex p A).obj x ≅ (labelReindex q A).obj y :=
    ⟨⟨a.hom, h₁⟩, ⟨a.inv, h₂⟩, Arrow.ext a.hom_inv_id, Arrow.ext a.inv_hom_id⟩
  exact (iso_pre p A x).mpr (iso_of_label_iso A b ((iso_pre q A y).mp (h W)))

end

end RawChart

open RawChart
local notation "N₀" => SiteMultiplication.charts

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The specified map of normalized
cochains to the affine rule is a quasi-isomorphism for every labelled chart. -/
public theorem labelToRule_quasiIso {I : Type} [SmallCategory I] (R : I ⥤ SmoothZ)
    (x : Label R) : QuasiIso ((labelToRule R).app x) := by
  let A := R.obj x.chart
  let W : (X(A)).obj.AffineEtale := ChartSite.AffineEtale.whole A.obj
  obtain ⟨y, ⟨a⟩⟩ := exists_label (X := X(A)) W
  let e : A ≅ (etaleRings X(A)).obj y.chart := (Descent.chartRings X(A)).mapIso a.op
  have ha : IsIso a.hom.left.unop :=
    ⟨a.inv.left.unop, congrArg (fun m : W ⟶ W => m.left.unop) a.inv_hom_id,
      congrArg (fun m : labelChart y ⟶ labelChart y => m.left.unop) a.hom_inv_id⟩
  have hy : IsIso (labelChart y).hom := by
    rw [← ChartSite.EtaleChart.affineEtale_w a.hom]
    have : IsIso W.hom := inferInstanceAs (IsIso (𝟙 (Spec A.obj)))
    infer_instance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (transfer R (etaleRings X(A)) x y.chart e (fun V => whole_label ⟨y.chart, V⟩ hy))

section Models
variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The derived projection
to a chart, obtained by inverting the unit of the model at that chart. -/
public def chartLimitProjection (U : X.obj.AffineEtaleᵒᵖ) :
    M.sections ⟶ (Q).obj ((chartRule X).obj U) :=
  (Q).map (limit.π M.val U) ≫ (@asIso _ _ _ _ _ (unit_iso X M U)).inv

/-- Characterization by the actual projection of the resolution. -/
public theorem chartLimitProjection_unit (U : X.obj.AffineEtaleᵒᵖ) :
    chartLimitProjection X M U ≫ (Q).map (M.unit.app U) = (Q).map (limit.π M.val U) := by
  unfold chartLimitProjection
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def modelValue (U : X.obj.AffineEtaleᵒᵖ) :
    (ι).obj (cohomology X) ⟶ (Q).obj ((chartRule X).obj U) :=
  (SiteMultiplication.e X M).hom ≫ chartLimitProjection X M U

private theorem modelValue_unit (U : X.obj.AffineEtaleᵒᵖ) :
    modelValue X M U ≫ (Q).map (M.unit.app U) =
      (SiteMultiplication.e X M).hom ≫ (Q).map (limit.π M.val U) := by
  rw [modelValue, Category.assoc, chartLimitProjection_unit]

private theorem modelValue_map {U V : X.obj.AffineEtaleᵒᵖ} (u : U ⟶ V) :
    modelValue X M U ≫ (Q).map ((chartRule X).map u) = modelValue X M V := by
  have := unit_iso X M V
  apply (cancel_mono ((Q).map (M.unit.app V))).mp
  erw [Category.assoc, ← (Q).map_comp, M.unit.naturality, (Q).map_comp,
    ← Category.assoc, modelValue_unit, Category.assoc, ← (Q).map_comp, limit.w, modelValue_unit]

private theorem modelValue_label (x : Label (etaleRings X)) :
    modelValue X M (op (labelChart x)) = value (etaleRings X) N₀ x := by
  have := unit_iso X M (op (labelChart x))
  apply (cancel_mono ((Q).map (M.unit.app (op (labelChart x))))).mp
  exact (modelValue_unit X M _).trans (sections_π X M x)

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. Evaluate the comparison
on an affine étale chart using the projection of the resolved diagram and
the inverse of its unit. The following equations remove the choice of model. -/
public def rawChartProjection (X : SmSch) (U : X.obj.AffineEtale) :
    (ι).obj (cohomology X) ⟶ (Q).obj ((chartRule X).obj (op U)) :=
  modelValue X (exists_threeValues X).some.site (op U)

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Before forgetting generators
the chart value is given by the derived projection and the substitution
into the common affine nerve, followed by the completion unit. -/
public theorem rawChartProjection_label (x : Label (etaleRings X)) :
    rawChartProjection X (labelChart x) =
      (ι).map ((N₀).iso (diagram X) (chartAlgebras_surjectivePrecision (etaleRings X))).hom ≫
        labelProjection X x ≫ (Q).map ((labelToRule (etaleRings X)).app x) :=
  modelValue_label X (exists_threeValues X).some.site x

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The chart values agree
with the projections of the geometric comparison on every injective model. -/
public theorem rawChartProjection_unit (U : X.obj.AffineEtale) :
    rawChartProjection X U ≫ (Q).map (M.unit.app (op U)) =
      (SiteMultiplication.e X M).hom ≫ (Q).map (limit.π M.val (op U)) := by
  obtain ⟨x, ⟨a⟩⟩ := exists_label U
  unfold rawChartProjection
  rw [← modelValue_unit X M, ← modelValue_map X M a.inv.op,
    ← modelValue_map X (exists_threeValues X).some.site a.inv.op, modelValue_label, modelValue_label]

/-- The comparison with any chart model has the prescribed components. -/
public theorem rawChartProjection_model (U : X.obj.AffineEtale) :
    (SiteMultiplication.e X M).hom ≫ chartLimitProjection X M (op U) =
      rawChartProjection X U := by
  have := unit_iso X M (op U)
  apply (cancel_mono ((Q).map (M.unit.app (op U)))).mp
  rw [Category.assoc, chartLimitProjection_unit, rawChartProjection_unit]

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. The raw chart family
realizes the labelled comparison, including the square on ordinary sections. -/
public theorem isChartProjection_rawChartProjection (Y : SmSch) :
    IsChartProjection Y (rawChartProjection Y) := by
  let t := Functor.whiskerRight (labelToRule (etaleRings Y)) (Q)
  have ht : IsIso t := (NatTrans.isIso_iff_isIso_app _).mpr fun x =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (labelToRule_quasiIso _ x)
  obtain ⟨ν, hν, he⟩ := (N₀).unit (diagram Y) (chartAlgebras_surjectivePrecision (etaleRings Y))
  exact ⟨ν, _, @asIso _ _ _ _ t ht, hν, he, rawChartProjection_label Y,
    fun B => ⟨SiteMultiplication.e Y B, rawChartProjection_unit Y B⟩⟩

end Models

/-! ## Pullback along pairs of charts -/

section Pairs
variable {X Y : SmSch} (f : X ⟶ Y)

/-- Both branches are evaluations of the same labelled comparison on the
joint diagram. The two finite generating sets can be chosen independently. -/
private theorem joint_values (p : ChartPairs f) :
    (ι).map (sourceRestrictionO f) ≫ rawChartProjection X ((pairSource f).obj p).unop =
      (ι).map (targetRestrictionO f) ≫ rawChartProjection Y ((pairTarget f).obj p).unop ≫
        (Strict).map ((pairRingMap f).app p) := by
  let R := jointRings f
  let U := targetCharts f
  let V := sourceCharts f
  let x : Label (etaleRings Y) :=
    ⟨p.left, (generatingSets_filtered ((etaleRings Y).obj p.left)).nonempty.some⟩
  let y : Label (etaleRings X) :=
    ⟨p.right, (generatingSets_filtered ((etaleRings X).obj p.right)).nonempty.some⟩
  let i := (labelReindex U R).obj x
  let j := (labelReindex V R).obj y
  let g : i.chart ⟶ j.chart := InducedCategory.homMk p.hom
  have ht : (ι).map (targetRestrictionO f) ≫ rawChartProjection Y (labelChart x) =
      value R N₀ i :=
    (congrArg ((ι).map (targetRestrictionO f) ≫ ·) (rawChartProjection_label Y x)).trans
      (value_pre U R N₀ x)
  have hs : (ι).map (sourceRestrictionO f) ≫ rawChartProjection X (labelChart y) =
      value R N₀ j :=
    (congrArg ((ι).map (sourceRestrictionO f) ≫ ·) (rawChartProjection_label X y)).trans
      (value_pre V R N₀ y)
  exact hs.trans ((value_base R N₀ i j g).symm.trans
    ((congrArg (· ≫ (Strict).map ((pairRingMap f).app p)) ht.symm).trans (Category.assoc _ _ _)))

private theorem via_joint {D : Type*} [Category* D] {T J L B E : D}
    {j : T ⟶ J} {t : J ⟶ L} {s : J ⟶ B} {f : L ⟶ B} {a : B ⟶ E} {b : L ⟶ E}
    (r : T ⟶ L) [Epi r] (hr : j ≫ t = r) (hf : j ≫ t ≫ f = j ≫ s)
    (h : s ≫ a = t ≫ b) : f ≫ a = b := by
  apply (cancel_epi r).mp
  rw [← hr, Category.assoc, ← Category.assoc t, ← Category.assoc, hf,
    Category.assoc, h, Category.assoc]

private theorem small_pair (p : ChartPairs f) :
    (ι).map (rawPB f) ≫ rawChartProjection X ((pairSource f).obj p).unop =
      rawChartProjection Y ((pairTarget f).obj p).unop ≫ (Strict).map ((pairRingMap f).app p) := by
  have := tests_iso Y
  have hr := congrArg (ι).map (restrictJoint_target f)
  have h := congrArg (ι).map (rawPB_joint f)
  simp only [Functor.map_comp] at hr h
  exact via_joint ((ι).map (restrictTests Y)) hr h (joint_values f p)

private theorem chart_map {U V : X.obj.AffineEtaleᵒᵖ} (u : U ⟶ V) :
    rawChartProjection X U.unop ≫ (Strict).map ((Descent.chartRings X).map u) =
      rawChartProjection X V.unop :=
  modelValue_map X (exists_threeValues X).some.site u

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. On every pair of
affine étale charts over a morphism of smooth schemes, the actual raw
pullback acts by the induced substitution on the affine rule. -/
public theorem rawPB_chartProjection_pair (U : Y.obj.AffineEtale) (V : X.obj.AffineEtale)
    (u : (Descent.chartRings Y).obj (op U) ⟶ (Descent.chartRings X).obj (op V))
    (h : Spec.map u.hom ≫ U.hom = V.hom ≫ f.hom) :
    (ι).map (rawPB f) ≫ rawChartProjection X V =
      rawChartProjection Y U ≫ (Q).map (habiroCohomologyComplex.map u) := by
  obtain ⟨p, a, b, hp⟩ := exists_chartPair f V U u h
  have e := congrArg (Strict).map hp
  rw [Functor.map_comp, Functor.map_comp] at e
  exact (congrArg ((ι).map (rawPB f) ≫ ·) (chart_map b.hom).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (small_pair f p)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (chart_map a.hom)))))))

end Pairs

/-! ## The whole chart and the affine equivalence -/

section Affine

private theorem whole_isIso (A : SmoothZ) :
    IsIso (rawChartProjection X(A) (ChartSite.AffineEtale.whole A.obj)) := by
  let W : (X(A)).obj.AffineEtale := ChartSite.AffineEtale.whole A.obj
  let t (V : (X(A)).obj.AffineEtale) : V ⟶ W :=
    MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
      ((Category.comp_id _).trans (Spec.map_preimage _))
  have h : IsTerminal W := IsTerminal.ofUniqueHom t (by
    intro V g
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    apply Spec.map_injective
    exact (Category.comp_id _).symm.trans ((ChartSite.EtaleChart.affineEtale_w g).trans
      (Spec.map_preimage V.hom).symm))
  let M := (exists_threeValues X(A)).some.site
  have hp : IsIso (limit.π M.val (op W)) := isIso_π_of_isInitial (initialOpOfTerminal h) M.val
  have := unit_iso X(A) M (op W)
  apply (isIso_comp_right_iff _ ((Q).map (M.unit.app (op W)))).mp
  exact (congrArg IsIso (rawChartProjection_unit X(A) M W)).mpr
    (IsIso.comp_isIso' (SiteMultiplication.e _ M).isIso_hom ((Q).map_isIso _))

/-- Paper: Complete Theorem I.2.1.2.1, p. 55. The second equivalence is
evaluation of the first at the identity chart. -/
public def rawChartAffineIso (A : SmoothZ) :
    (ι).obj (cohomology X(A)) ≅ (Q).obj (habiroCohomologyComplex.obj A) :=
  @asIso _ _ _ _ _ (whole_isIso A)

/-- The whole-chart component of the raw comparison. -/
public theorem rawChartAffineIso_whole (A : SmoothZ) :
    (rawChartAffineIso A).hom = rawChartProjection X(A) (ChartSite.AffineEtale.whole A.obj) := by
  rfl

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. Naturality of the
second equivalence in the smooth algebra, with the actual site pullback. -/
public theorem rawPB_chartAffine {A B : SmoothZ} (u : A ⟶ B) :
    (ι).map (rawPB (smoothSpec.map u.op)) ≫ (rawChartAffineIso B).hom =
      (rawChartAffineIso A).hom ≫ (Q).map (habiroCohomologyComplex.map u) :=
  rawPB_chartProjection_pair (smoothSpec.map u.op) (ChartSite.AffineEtale.whole A.obj)
    (ChartSite.AffineEtale.whole B.obj) u ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Evaluation on an arbitrary chart factors through the raw pullback to
its spectrum and the whole-chart equivalence there. -/
public theorem rawChartProjection_eq (Y : SmSch) (U : Y.obj.AffineEtale) :
    rawChartProjection Y U =
      (ι).map (rawPB (ObjectProperty.homMk U.hom : X((Descent.chartRings Y).obj (op U)) ⟶ Y)) ≫
        (rawChartAffineIso ((Descent.chartRings Y).obj (op U))).hom := by
  let A : SmoothZ := (Descent.chartRings Y).obj (op U)
  let f : X(A) ⟶ Y := ObjectProperty.homMk U.hom
  have h : Spec.map (𝟙 A.obj) ≫ U.hom = 𝟙 _ ≫ f.hom :=
    congrArg (· ≫ U.hom) (Spec.map_id A.obj)
  have e := rawPB_chartProjection_pair f U (ChartSite.AffineEtale.whole A.obj) (𝟙 A) h
  erw [habiroCohomologyComplex.map_id, (Q).map_id, Category.comp_id] at e
  exact e.symm

end Affine

/-! ## Whole-chart evaluation and the product on the common nerve -/

section Nerve
open Masullo.ADII.Hab.PrimePower.SiteProduct

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. The completion unit on
the whole common nerve carries the multiplicative comparison to the
second equivalence, with its specified projection. -/
public theorem affineIso_nerveUnit (A : SmoothZ) :
    (affineIso A).hom ≫ (Q).map (habiroCohomologyComplexUnit.app A) =
      (rawChartAffineIso A).hom := by
  let U := ChartSite.AffineEtale.whole A.obj
  have := unit_iso X(A) (model X(A)) (op U)
  apply (cancel_mono ((Q).map ((model X(A)).unit.app (op U)))).mp
  erw [rawChartAffineIso_whole, rawChartProjection_unit, affineIso_hom,
    Category.assoc, Category.assoc, evaluate_spec]

open Masullo.Complete.UncompletedCrystalline

/-- The preceding identity as an equality of isomorphisms, with the
completion unit and the strict comparison used in the site product. -/
public theorem affineIso_comp_nerveUnit (A : SmoothZ) :
    affineIso A ≪≫ ((@asIso _ _ _ _ _ isIso_habiroCohomologyUnit).app A ≪≫ strictIso.app A) =
      rawChartAffineIso A := by
  apply Iso.ext
  refine Eq.trans ?_ (affineIso_nerveUnit A)
  exact congrArg ((affineIso A).hom ≫ ·) (NatTrans.congr_app strictIso_fac A)

end Nerve

/-! ## Pullback of sections on the right-hand side -/

section Naturality
variable {X Y Z : SmSch} (f : X ⟶ Y) (M : HyperModel ⊥ (chartRule X))
  (N : HyperModel ⊥ (chartRule Y))

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Restrict the common bar by
postcomposition of smooth affine tests, using arbitrary injective models
for the two chart limits. -/
@[expose] public def rawSectionsPullback : N.sections ⟶ M.sections :=
  (allAffineSectionsIso Y N).inv ≫ (Q).map ((bar).map f.hom.op) ≫ (allAffineSectionsIso X M).hom

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. Composition holds for
arbitrary choices of the intermediate resolution. -/
public theorem rawSectionsPullback_comp (g : Y ⟶ Z) (P : HyperModel ⊥ (chartRule Z)) :
    rawSectionsPullback (f ≫ g) M P =
      rawSectionsPullback g N P ≫ rawSectionsPullback f M N := by
  unfold rawSectionsPullback
  erw [ObjectProperty.FullSubcategory.comp_hom, op_comp, (bar).map_comp, (Q).map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Pullback along the identity on one model. -/
public theorem rawSectionsPullback_id : rawSectionsPullback (𝟙 X) M M = 𝟙 M.sections := by
  unfold rawSectionsPullback
  erw [ObjectProperty.FullSubcategory.id_hom, op_id, (bar).map_id, (Q).map_id,
    Category.id_comp, Iso.inv_hom_id]

private theorem bar_projection (U : X.obj.AffineEtale) :
    (allAffineSectionsIso X M).hom ≫ chartLimitProjection X M (op U) =
      (Q).map ((bar).map U.hom.op) ≫
        allAffineSpecIso.hom.app ((Descent.chartRings X).obj (op U)) := by
  have := unit_iso X M (op U)
  apply (cancel_mono ((Q).map (M.unit.app (op U)))).mp
  erw [Category.assoc, chartLimitProjection_unit, allAffineSectionsIso_π, Category.assoc]
  rfl

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. On the right side of
the comparison the map of derived limits induces the given affine map
for every chart pair and every choice of the two resolutions. -/
public theorem rawSectionsPullback_pair (U : Y.obj.AffineEtale) (V : X.obj.AffineEtale)
    (u : (Descent.chartRings Y).obj (op U) ⟶ (Descent.chartRings X).obj (op V))
    (h : Spec.map u.hom ≫ U.hom = V.hom ≫ f.hom) :
    rawSectionsPullback f M N ≫ chartLimitProjection X M (op V) =
      chartLimitProjection Y N (op U) ≫ (Q).map (habiroCohomologyComplex.map u) := by
  apply (cancel_epi (allAffineSectionsIso Y N).hom).mp
  erw [rawSectionsPullback, ← Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
    bar_projection, ← Category.assoc (allAffineSectionsIso Y N).hom, bar_projection,
    Category.assoc, ← allAffineSpecIso.hom.naturality u]
  change _ = _ ≫ (Q).map ((bar).map (Spec.map u.hom).op) ≫ _
  erw [← Category.assoc, ← Category.assoc, ← (Q).map_comp, ← (Q).map_comp,
    ← (bar).map_comp, ← (bar).map_comp, ← op_comp, ← op_comp, h]
  rfl

end Naturality

/-! ## The restriction cone on all smooth affine tests

We use the restriction calculation of `RawSitePullback`, this time directly
on the additive bar. No injectivity of its restrictions is necessary. The
comparison maps *into* the derived limits by their units, and invertibility
will follow from descent on the étale charts.
-/

namespace RawChart
open ChartSite Descent.SmallCharts
local notation "Q₊" => DerivedCategory.Plus.Q
local notation "L" I => (lim : (I ⥤ ModH) ⥤ ModH)
local notation "U₀" => Descent.SmallCharts.U
local notation "Sources" X => CostructuredArrow U₀ (ObjectProperty.FullSubcategory.obj X)

section
open Masullo.ADII.Higher Weighted Descent.AffineBar
open scoped Simplicial
attribute [local instance] Comparison.Replacement.complexProducts
  Stacks.DerivedProducts.hasProductsOfShape_nat

private theorem bar_bounded (n : ℤ) (hn : n < -1) (Y : Scheme.{0}ᵒᵖ) :
    IsZero (((bar).obj Y).X n) := by
  let F := equiv.leftOp.functor ⋙ habiroCohomologyComplex
  refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => singleton_ext
    ((Descent.AffineBar.bar U₀ F).obj Y) fun p => ?_⟩
  have h : IsZero ((((Descent.AffineBar.bar U₀ F).obj Y).obj ⦋p⦌).X (n - p)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Fan.IsLimit.hom_ext (isLimitOfHasProductOfPreservesLimit
      (HomologicalComplex.eval ModH (.up ℤ) (n - p)) (coeff F : Index U₀ Y.unop ⦋p⦌ → Cx))
    intro s
    let A := equiv.leftOp.functor.obj (op (s.chain.obj 0))
    have hA : (habiroCohomologyComplex.obj A).IsStrictlyGE (-1) := by
      simp only [habiroCohomologyComplex, Functor.comp_obj, ComplexShape.Embedding.extendFunctor_obj]
      simpa only [zero_sub] using cyclotomicCompletionComplex_isStrictlyGE
        (((totalComplexFunctor habiroData).obj A).extend ComplexShape.embeddingUpNat) 0
    exact ((habiroCohomologyComplex.obj A).isZero_of_isStrictlyGE (-1) (n - p)
      (by omega)).eq_of_tgt _ _
  exact ModuleCat.subsingleton_of_isZero h |>.elim _ _

end

section Cones
variable {I J : Type} [SmallCategory I] [SmallCategory J] (A : I ⥤ SmoothZ)
local notation "D" A => (projection A ⋙ A ⋙ Sp ⋙ (bar))

private def labelled :=
  diagramPlus (D A) ⟨-1, fun n hn _ => bar_bounded n hn _⟩

private def onLabels : cechDiagram (chartAlgebras A) ⟶ labelled A :=
  ObjectProperty.homMk (toDiagramComplex
    (labelToRule A ≫ Functor.whiskerLeft (projection A ⋙ A) affineUnit))

private theorem onLabels_iso : IsIso ((Q₊).map (onLabels A)) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
    ((HomologicalComplex.quasiIso_iff_evaluation _).mpr fun x =>
      quasiIso_comp _ _ (hφ := labelToRule_quasiIso A x) (hφ' := affineUnit_quasi (A.obj x.chart)))

private def identify : siteCohomology (chartAlgebras A) ≅
    (derivedLimit Habiro _).obj ((Q₊).obj (labelled A)) :=
  (N₀).iso _ (chartAlgebras_surjectivePrecision A) ≪≫
    (derivedLimit Habiro _).mapIso (@asIso _ _ _ _ _ (onLabels_iso A))

variable (v : J ⥤ I)

private theorem identify_pre :
    siteLabelRestriction v A rfl ≫ (identify (v ⋙ A)).hom =
      (identify A).hom ≫ exactComparison (preMap (labelReindex v A)) (labelled A) := by
  obtain ⟨k, he, -, hk⟩ := reindex_label v A N₀
  let F := (Functor.whiskeringLeft _ _ ModH).obj (labelReindex v A)
  have h : k ≫ onLabels (v ⋙ A) = F.mapCochainComplexPlus.map (onLabels A) := by
    apply ObjectProperty.hom_ext
    refine HomologicalComplex.hom_ext _ _ fun n => NatTrans.ext (funext fun x => ?_)
    exact HomologicalComplex.congr_hom ((Category.assoc _ _ (affineUnit.app (A.obj (v.obj x.chart)))).symm.trans
      (congrArg (· ≫ _) (hk x))) n
  dsimp only [identify, Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  erw [← Category.assoc, he, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, h, ← exactComparison_natural, Category.assoc]
  rfl

variable {Y : Scheme.{0}} (p : (Functor.const I).obj (op Y) ⟶ A ⋙ Sp)

private def barCone : Cone (A ⋙ Sp ⋙ (bar)) where
  pt := (bar).obj (op Y)
  π := (Functor.constComp I (op Y) (bar)).inv ≫ Functor.whiskerRight p (bar)

private theorem barCone_app (i : I) :
    (barCone A p).π.app i = (bar).map (p.app i) := Category.id_comp _

private def coneMap : (bar).obj (op Y) ⟶
    ((L (Label A)).mapCochainComplexPlus.obj (labelled A)).obj :=
  limit.lift _ (barCone A p) ≫ limit.pre (A ⋙ Sp ⋙ (bar)) (projection A) ≫ limitToLim (D A)

private theorem coneMap_π (n : ℤ) (x : Label A) :
    (coneMap A p).f n ≫ limit.π ((labelled A).obj.X n) x =
      ((bar).map (p.app x.chart)).f n := by
  let E := HomologicalComplex.eval ModH (.up ℤ) n
  let F := A ⋙ Sp ⋙ (bar)
  have h : (limit.lift F (barCone A p) ≫ limit.pre F (projection A)) ≫
      limit.π (D A) x = (bar).map (p.app x.chart) := by
    erw [Category.assoc, limit.pre_π, limit.lift_π, barCone_app]
    rfl
  unfold coneMap
  erw [← Category.assoc]
  refine (Category.assoc _ (limit.post (D A) E) _).trans ?_
  exact (congrArg (_ ≫ ·) (limit.post_π (D A) E x)).trans (HomologicalComplex.congr_hom h n)

private def fromCone : (Q).obj ((bar).obj (op Y)) ⟶ (ι).obj (siteCohomology (chartAlgebras A)) :=
  (Q).map (coneMap A p) ≫ (ι).map
    ((L (Label A)).rightDerivedFunctorPlusUnit.app (labelled A) ≫ (identify A).inv)

private theorem fromCone_pre {X : Scheme.{0}} {B : J ⥤ SmoothZ} (e : v ⋙ A = B)
    (q : (Functor.const J).obj (op X) ⟶ B ⋙ Sp) (f : X ⟶ Y)
    (h : ∀ j, p.app (v.obj j) ≫ eqToHom (congrArg (Sp).obj (Functor.congr_obj e j)) =
      f.op ≫ q.app j) :
    fromCone A p ≫ (ι).map (siteLabelRestriction v A e) =
      (Q).map ((bar).map f.op) ≫ fromCone B q := by
  subst B
  let U := labelReindex v A
  let s := (preMap U).mapCochainComplexPlus.app (labelled A)
  have hc : coneMap A p ≫ s.hom = (bar).map f.op ≫ coneMap (v ⋙ A) q := by
    refine HomologicalComplex.hom_ext _ _ fun n => limit.hom_ext fun x => ?_
    have hx := h x.chart
    rw [eqToHom_refl, Category.comp_id] at hx
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc,
      limit.pre_π, coneMap_π, Category.assoc, coneMap_π, hx, (bar).map_comp]
    rfl
  have ha := exactComparison_unit (preMap U) (labelled A)
  have hb := identify_pre A v
  have hd : (identify A).inv ≫ siteLabelRestriction v A rfl =
      exactComparison (preMap U) (labelled A) ≫ (identify (v ⋙ A)).inv := by
    erw [Iso.inv_comp_eq, ← Category.assoc, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold fromCone
  erw [Category.assoc, ← (ι).map_comp, Category.assoc, hd,
    ← Category.assoc _ (exactComparison (preMap U) (labelled A)), ha,
    Category.assoc, (ι).map_comp]
  rw [← Category.assoc ((Q).map (coneMap A p)), ← Category.assoc ((Q).map ((bar).map f.op))]
  exact congrArg (· ≫ _) (((Q).map_comp (coneMap A p) s.hom).symm.trans
    ((congrArg (Q).map hc).trans ((Q).map_comp _ _)))

end Cones

section TestMaps
variable (X : SmSch)

private def repMaps : (Functor.const (Sources X)ᵒᵖ).obj (op X.obj) ⟶ repRings X ⋙ Sp where
  app i := i.unop.hom.op
  naturality i j g := by
    erw [Functor.const_obj_map, Category.id_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (CostructuredArrow.w g.unop).symm

private def testMaps : (Functor.const (tests X)).obj (op X.obj) ⟶ R X ⋙ Sp :=
  Functor.whiskerLeft (forgetNames X).op (repMaps X) ≫
    Functor.whiskerRight (representativeIso X).hom Sp

private theorem testMaps_reps (j : (Sources X)ᵒᵖ) :
    (testMaps X).app ((reps X).obj j) = j.unop.hom.op := by
  change j.unop.hom.op ≫ (Sp).map (𝟙 _) = _
  erw [(Sp).map_id, Category.comp_id]

private def chartMaps : (Functor.const (Chart X)).obj (op X.obj) ⟶ etaleRings X ⋙ Sp where
  app i := ((chartScheme X).obj i).unop.hom.op
  naturality i j g := by
    erw [Functor.const_obj_map, Category.id_comp, ← op_comp]
    exact congrArg Quiver.Hom.op (ChartSite.EtaleChart.affineEtale_w ((chartScheme X).map g).unop).symm

private theorem testMaps_inc (i : Chart X) :
    (testMaps X).app ((inc X).obj i) = (chartMaps X).app i := by
  let A := (etaleRings X).obj i
  let g := ((chartScheme X).obj i).unop.hom
  let e := (smoothRings.ι.op ⋙ Scheme.Spec).mapIso (equiv.counitIso.app (op A))
  have he : (specIso A).hom = e.hom := specIso_hom_eq_counit A
  change ((specIso A).hom ≫ g).op ≫ e.inv.op = g.op
  erw [← op_comp, he, Iso.inv_hom_id_assoc]
  rfl

end TestMaps

section Naturality
variable (X : SmSch)

private def toTests : (Q).obj ((bar).obj (op X.obj)) ⟶
    (ι).obj (siteCohomology (testDiagram X)) :=
  fromCone (R X) (testMaps X)

private theorem toTests_reps : toTests X ≫ (ι).map (restrictReps X) =
    fromCone (repRings X) (repMaps X) := by
  have h := fromCone_pre (R X) (reps X) (testMaps X)
    (reps_rings X) (repMaps X) (𝟙 X.obj) (fun i => by
      erw [eqToHom_refl, Category.comp_id, op_id, Category.id_comp]
      exact testMaps_reps X i)
  rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

private def toSite (X : SmSch) : (Q).obj ((bar).obj (op X.obj)) ⟶ (ι).obj (cohomology X) :=
  toTests X ≫ (ι).map (restrictTests X)

private theorem toSite_chart :
    toSite X = fromCone (etaleRings X) (chartMaps X) := by
  have h := fromCone_pre (R X) (inc X) (testMaps X)
    (inc_rings X) (chartMaps X) (𝟙 X.obj) (fun i => by
      erw [eqToHom_refl, Category.comp_id, op_id, Category.id_comp]
      exact testMaps_inc X i)
  rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact h

variable {X Y : SmSch} (f : X ⟶ Y)
local notation "res" f => siteRes (postTests f) (postTests_rings f)

private theorem toTests_post :
    toTests Y ≫ (ι).map (res f) =
      (Q).map ((bar).map f.hom.op) ≫ toTests X := by
  have := restrictReps_iso X
  apply (cancel_mono ((ι).map (restrictReps X))).mp
  have h : (res f) ≫ restrictReps X =
      siteLabelRestriction (reps X ⋙ postTests f) (R Y) (postTests_rings f) := by
    erw [siteRes, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [Category.assoc, ← (ι).map_comp, h, Category.assoc, toTests_reps]
  exact fromCone_pre (R Y) (reps X ⋙ postTests f) (testMaps Y)
    (postTests_rings f) (repMaps X) f.hom (fun i => by
      erw [eqToHom_refl, Category.comp_id]
      exact testMaps_reps Y ((CostructuredArrow.map f.hom).op.obj i))

private theorem toSite_post : toSite Y ≫ (ι).map (rawPB f) =
    (Q).map ((bar).map f.hom.op) ≫ toSite X := by
  rw [toSite, Category.assoc, ← (ι).map_comp, restrictTests_rawPB, (ι).map_comp,
    ← Category.assoc, toTests_post, Category.assoc]
  rfl

end Naturality

/-! ## Compatibility before evaluation at individual charts -/

section
variable (X : SmSch) (M : HyperModel ⊥ (chartRule X))
local notation "A" => etaleRings X
local notation "p" => forgetGenerators X
local notation "V" => (p ⋙ M.val)
local notation "Rlim" => derivedLimit Habiro (Label A)
local notation "limH" => (L (Label A))
local notation "RL" => (Q₊ ⋙ Rlim ⋙ ι)

private def values := diagramPlus V (M.bounded.imp fun _ h n hn x => h n hn ((p).obj x))

private def onModel : labelled A ⟶ values X M :=
  ObjectProperty.homMk (toDiagramComplex (K := (labelled A).obj)
    (Functor.whiskerLeft p (legs X M)))

private def geometric : labelComplex X ⟶ values X M :=
  ObjectProperty.homMk (toDiagramComplex
    (labelToRule A ≫ Functor.whiskerLeft p M.unit))

/-- The homotopy obtained when factoring the resolution unit is a
homotopy on the diagram, hence can be used inside the derived limit. -/
private theorem onModel_fac :
    (Q₊).map (onLabels A) ≫ (Q₊).map (onModel X M) = (Q₊).map (geometric X M) := by
  obtain ⟨h⟩ := (factor_unit X M).choose_spec
  let F := (Functor.whiskeringLeft _ _ ModH).obj p
  let a := toDiagramComplex (labelToRule A)
  have e : (onLabels A).hom = a ≫
      (F.mapHomologicalComplex _).map (Comparison.Replacement.asComplex.map
        (Functor.whiskerLeft (Descent.chartRings X) affineUnit)) := by rfl
  rw [← Functor.map_comp]
  apply (ι).map_injective
  change (Q).map ((onLabels A).hom ≫ (onModel X M).hom) = (Q).map (geometric X M).hom
  erw [e, Category.assoc]
  have hh := DerivedCategory.Q_map_eq_of_homotopy _ ((F.mapHomotopy h).compLeft a)
  rw [(F.mapHomologicalComplex _).map_comp] at hh
  exact hh

private theorem coneMap_model :
    coneMap A (chartMaps X) ≫ ((limH).mapCochainComplexPlus.map (onModel X M)).hom =
      toSections X M ≫ limit.pre M.val p ≫ limitToLim V := by
  refine HomologicalComplex.hom_ext _ _ fun n => limit.hom_ext fun x => ?_
  let E := HomologicalComplex.eval ModH (.up ℤ) n
  have h : (toSections X M ≫ limit.pre M.val p) ≫ limit.π V x =
      (bar).map ((chartMaps X).app x.chart) ≫ (legs X M).app ((p).obj x) := by
    erw [Category.assoc, limit.pre_π, toSections_π]
    rfl
  erw [← Category.assoc (toSections X M), HomologicalComplex.comp_f, Category.assoc,
    limMap_π, ← Category.assoc, coneMap_π, HomologicalComplex.comp_f, Category.assoc,
    limit.post_π V E]
  exact (HomologicalComplex.congr_hom h n).symm

private def toValues : M.sections ⟶ (RL).obj (values X M) :=
  (Q).map (limit.pre M.val p) ≫ limitToDerivedLimit V
    (M.bounded.imp fun _ h n hn x => h n hn ((p).obj x))

private theorem e_values :
    (SiteMultiplication.e X M).hom ≫ toValues X M =
      (ι).map (identify A).hom ≫ (RL).map (onModel X M) := by
  obtain ⟨_, h⟩ := SiteMultiplication.comparison_sections X M
  refine h.trans ?_
  change (ι).map _ ≫ (ι).map ((Rlim).map ((Q₊).map (geometric X M))) =
    (ι).map (_ ≫ (Rlim).map ((Q₊).map (onLabels A))) ≫
      (ι).map ((Rlim).map ((Q₊).map (onModel X M)))
  erw [← onModel_fac, (Rlim).map_comp, (ι).map_comp, (ι).map_comp, Category.assoc]
  rfl

private theorem toValues_iso : IsIso (toValues X M) := by
  have hi : IsIso ((Q₊).map (onModel X M)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
      ((HomologicalComplex.quasiIso_iff_evaluation _).mpr fun x => legs_quasi X M ((p).obj x))
  apply (isIso_comp_left_iff (SiteMultiplication.e X M).hom _).mp
  rw [e_values]
  exact IsIso.comp_isIso' ((ι).map_isIso _) ((ι).map_isIso ((Rlim).map ((Q₊).map (onModel X M))))

private theorem toSite_sections :
    toSite X ≫ (SiteMultiplication.e X M).hom = (allAffineSectionsIso X M).hom := by
  have := toValues_iso X M
  apply (cancel_mono (toValues X M)).mp
  rw [Category.assoc, e_values, toSite_chart]
  have h := (limH).rightDerivedFunctorPlusUnit.naturality (onModel X M)
  dsimp only [Functor.comp_map] at h
  unfold fromCone
  erw [Category.assoc, ← (ι).map_comp, Category.assoc _ (identify A).inv,
    Iso.inv_hom_id_assoc]
  change (Q).map (coneMap A (chartMaps X)) ≫ (ι).map
    ((limH).rightDerivedFunctorPlusUnit.app (labelled A) ≫ (Rlim).map ((Q₊).map (onModel X M))) = _
  erw [← h, (ι).map_comp]
  change (Q).map _ ≫ (Q).map ((limH).mapCochainComplexPlus.map (onModel X M)).hom ≫ _ =
    (Q).map (toSections X M) ≫ (Q).map (limit.pre M.val p) ≫ (Q).map (limitToLim V) ≫ _
  erw [← Category.assoc, ← (Q).map_comp, coneMap_model, (Q).map_comp, (Q).map_comp, Category.assoc,
    Category.assoc]
  rfl

private theorem toSite_iso (Z : SmSch) : IsIso (toSite Z) := by
  let T := (exists_threeValues Z).some.site
  apply (isIso_comp_right_iff _ (SiteMultiplication.e Z T).hom).mp
  rw [toSite_sections]
  infer_instance

end
end RawChart

section Compatibility
variable {X Y : SmSch} (f : X ⟶ Y) (M : HyperModel ⊥ (chartRule X))
  (N : HyperModel ⊥ (chartRule Y))

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. The geometric
comparison intertwines the actual restriction on the site with the
independent pullback on the derived limits over affine étale charts. -/
public theorem rawPB_sections :
    (ι).map (rawPB f) ≫ (SiteMultiplication.e X M).hom =
      (SiteMultiplication.e Y N).hom ≫ rawSectionsPullback f M N := by
  have := toSite_iso Y
  apply (cancel_epi (toSite Y)).mp
  rw [← Category.assoc, toSite_post, Category.assoc, toSite_sections, ← Category.assoc,
    toSite_sections, rawSectionsPullback, Iso.hom_inv_id_assoc]

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. Evaluate the naturality
square on any chart pair. This formula uses the actual limit projection
and the map on affine cochains, with no comparison hypothesis. -/
public theorem rawPB_sections_pair (U : Y.obj.AffineEtale) (V : X.obj.AffineEtale)
    (u : (Descent.chartRings Y).obj (op U) ⟶ (Descent.chartRings X).obj (op V))
    (h : Spec.map u.hom ≫ U.hom = V.hom ≫ f.hom) :
    (ι).map (rawPB f) ≫ (SiteMultiplication.e X M).hom ≫ (Q).map (limit.π M.val (op V)) =
      rawChartProjection Y U ≫ (Q).map (habiroCohomologyComplex.map u) ≫
        (Q).map (M.unit.app (op V)) := by
  erw [← rawChartProjection_unit, ← Category.assoc, rawPB_chartProjection_pair f U V u h,
    Category.assoc]
  rfl

end Compatibility

/-! ## Comparison of the two natural identifications with the bar

The public interface of `RawSitePullback.rawIso` gives its naturality
square. Keep the change from that choice to the restriction cone explicit,
as a natural automorphism independent of every chart resolution.
-/

section
local notation "B" => (Descent.smoothSchemes.ι.op ⋙ (bar) ⋙ (Q))

private def siteIso (X : SmSch) : (Q).obj ((bar).obj (op X.obj)) ≅ (ι).obj (cohomology X) :=
  @asIso _ _ _ _ _ (toSite_iso X)

private theorem barChange_natural {X Y : SmSch} (f : X ⟶ Y) :
    (Q).map ((bar).map f.hom.op) ≫ ((rawIso X).symm ≪≫ (siteIso X).symm).hom =
      ((rawIso Y).symm ≪≫ (siteIso Y).symm).hom ≫ (Q).map ((bar).map f.hom.op) := by
  have h : (siteIso Y).hom ≫ (ι).map (rawPB f) =
      (Q).map ((bar).map f.hom.op) ≫ (siteIso X).hom := toSite_post f
  apply (cancel_epi (rawIso Y).hom).mp
  apply (cancel_mono (siteIso X).hom).mp
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc (rawIso Y).hom, ← raw_square f]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h, Iso.inv_hom_id_assoc]

/-- The natural automorphism of the additive bar changing the comparison
of `RawSitePullback` to the one built from the labelled restriction cone. -/
public def rawBarChange : B ≅ B :=
  NatIso.ofComponents (fun X => (rawIso X.unop).symm ≪≫ (siteIso X.unop).symm)
    (fun f => barChange_natural f.unop)

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56. With the same natural
change of comparison for every model, the bar identification on sections
recovers the geometric comparison. -/
public theorem rawIso_sections (X : SmSch) (M : HyperModel ⊥ (chartRule X)) :
    (rawIso X).hom ≫ rawBarChange.hom.app (op X) ≫ (allAffineSectionsIso X M).hom =
      (SiteMultiplication.e X M).hom := by
  have h : (siteIso X).hom ≫ (SiteMultiplication.e X M).hom =
      (allAffineSectionsIso X M).hom := toSite_sections X M
  change (rawIso X).hom ≫ ((rawIso X).inv ≫ (siteIso X).inv) ≫ _ = _
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← h, Iso.inv_hom_id_assoc]

/-- Paper: Complete Theorem I.2.1.2.1, p. 56. At a spectrum the same
change of comparison gives exactly the value at the identity chart. -/
public theorem rawIso_spec (A : SmoothZ) :
    (rawIso X(A)).hom ≫ rawBarChange.hom.app (op X(A)) ≫ allAffineSpecIso.hom.app A =
      (rawChartAffineIso A).hom := by
  let M := (exists_threeValues X(A)).some.site
  let U := ChartSite.AffineEtale.whole A.obj
  have h : (allAffineSectionsIso X(A) M).hom ≫ chartLimitProjection X(A) M (op U) =
      allAffineSpecIso.hom.app A := by
    erw [bar_projection, show U.hom = 𝟙 _ from rfl, op_id, (bar).map_id, (Q).map_id, Category.id_comp]
    rfl
  have hc := congrArg (· ≫ chartLimitProjection X(A) M (op U)) (rawIso_sections X(A) M)
  rw [Category.assoc, Category.assoc, h] at hc
  exact hc.trans ((rawChartProjection_model X(A) M U).trans (rawChartAffineIso_whole A).symm)

end

end Masullo.Complete.CrystallineSite
