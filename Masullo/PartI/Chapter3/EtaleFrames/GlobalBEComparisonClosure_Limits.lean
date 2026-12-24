module

public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Affine
import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Limits_Imports

/-! # Affine chart cones and the Taylor quotient tower

Complete I.3.2.1.4 and I.3.5.1.1. On a spectrum the whole chart gives a
contraction in the localization of diagrams. The powers of h give a
second cone in that localization, with no need to identify coproducts.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher Higher.IAlgebra
  Masullo.Complete.Crystals Masullo.Complete.Globalisation
  Masullo.Complete.CrystallineSite CrystallineSite.QOmegaAlgebra TaylorGlobal
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Sch" => Descent.smoothSchemes.FullSubcategory
local notation "Vg" => underlying ⋙ DerivedCategory.Q ⋙
  Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "Ht" => algebraMap S Habiro h
local notation "QH" => DerivedCategory.Q (C := (ModuleCat Habiro : Type 1))
local notation "Sp" => TaylorNatural.smoothSpec.rightOp
local notation "Specₛ(" A ")" => TaylorNatural.smoothSpec.obj (op A)

section Charts
variable {C J : Type*} [Category* C] [Category* J] {j : J}

private def fromInitial (hj : IsInitial j) (F : J ⥤ C) :
    (Functor.const J).obj (F.obj j) ⟶ F where
  app k := F.map (hj.to k)
  naturality k k' f := by
    erw [Category.id_comp, ← F.map_comp, hj.hom_ext (hj.to k ≫ f)]

/-- Evaluation at an initial object detects homotopy limit cones whenever
the component there is weak. The contraction is natural in the whole diagram. -/
theorem homotopyLimitAtInitial (W : MorphismProperty C) (wid : ∀ x, W (𝟙 x))
    (hj : IsInitial j) {X : C} {F : J ⥤ C} (π : (Functor.const J).obj X ⟶ F)
    (hp : W (π.app j)) : IsHomotopyLimitCone W π := by
  let T := (evaluation J C).obj j
  let u : 𝟭 C ⟶ Functor.const J ⋙ T :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm }
  let l : T ⋙ Functor.const J ⟶ 𝟭 (J ⥤ C) :=
    { app := fromInitial hj
      naturality := fun _ _ f => NatTrans.ext (funext fun k => (f.naturality (hj.to k)).symm) }
  refine Precision.criterion W T (𝟭 _) u l (𝟙 _) π (fun _ _ _ h => h j)
    (fun _ _ _ h => h) ?_ (fun k => wid _) ?_
  · intro B
    exact NatTrans.ext (funext fun _ => Category.id_comp _)
  · change W (𝟙 X ≫ π.app j)
    rwa [Category.id_comp]

private def whole (A : Sm) : (TaylorNatural.smoothSpec.obj (op A)).obj.AffineEtale :=
  Masullo.Foundations.ChartSite.AffineEtale.whole A.obj

private theorem whole_terminal (A : Sm) : Nonempty (IsTerminal (whole A)) := by
  refine ⟨IsTerminal.ofUniqueHom (fun V => MorphismProperty.CostructuredArrow.homMk
    (Spec.preimage V.hom).op trivial ?_) ?_⟩
  · exact (Category.comp_id _).trans (Spec.map_preimage _)
  · intro V m
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    apply Spec.map_injective
    exact ((Category.comp_id _).symm.trans
      (Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w m)).trans (Spec.map_preimage _).symm

variable {Y : Sch}

private def chartArrow (U : Y.obj.AffineEtaleᵒᵖ) :
    TaylorNatural.smoothSpec.obj (op ((Descent.chartRings Y).obj U)) ⟶ Y :=
  ObjectProperty.homMk U.unop.hom

/-- Restriction along all affine étale charts of a smooth scheme. -/
def schemeChartCone {C : Type*} [Category* C] (F : Schᵒᵖ ⥤ C) (Y : Sch) :
    (Functor.const Y.obj.AffineEtaleᵒᵖ).obj (F.obj (op Y)) ⟶ Descent.chartRings Y ⋙ Sp ⋙ F where
  app U := F.map (chartArrow U).op
  naturality U V f := by
    refine (Category.id_comp _).trans
      ((congrArg F.map ?_).trans (F.map_comp (chartArrow U).op ((Sp).map ((Descent.chartRings Y).map f))))
    exact Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w f.unop).symm)

/-- Paper: Complete I.3.2.1.4, p. 85. The affine case of the chart cone
condition, including the actual restriction maps for the given functor. -/
theorem affineChartCone (W : MorphismProperty C) (wid : ∀ x, W (𝟙 x))
    (F : Schᵒᵖ ⥤ C) (B : Sm) : IsHomotopyLimitCone W (schemeChartCone F Specₛ(B)) := by
  apply homotopyLimitAtInitial W wid (initialOpOfTerminal (whole_terminal B).some)
  change W (F.map (𝟙 (op Specₛ(B))))
  rw [F.map_id]
  apply wid

end Charts

/-- Paper: Complete I.3.2.1.4, p. 85. The given totalization on an affine
computes étale sections with its prescribed comparison on every chart. -/
theorem affineOmegaSections {P : DiscreteModel} (T : Totalization P)
    (a : algebraFunctor T ⋙ Vg ≅ qOmega) (M : PairedSite.HabiroModel) (B : Sm) :
    ∃ e : (Vg).obj ((algebraFunctor T).obj B) ≅ (etaleOmega M Specₛ(B)).sections,
      IsOmegaSections T a Specₛ(B) (etaleOmega M Specₛ(B)) e := by
  let Y := Specₛ(B)
  let j := op (whole B)
  let hj := initialOpOfTerminal (whole_terminal B).some
  let L := etaleOmega M Y
  let D := Descent.chartRings Y ⋙ algebraFunctor T
  let i : D ⋙ Vg ⟶ L.val ⋙ (QH) :=
    Functor.whiskerLeft (Descent.chartRings Y) a.hom ≫
      (qOmegaEtIso Y).hom ≫ Functor.whiskerRight L.unit (QH)
  have hi (U : Y.obj.AffineEtaleᵒᵖ) : IsIso (i.app U) :=
    IsIso.comp_isIso' (a.app _).isIso_hom (IsIso.comp_isIso' ((qOmegaEtIso Y).app U).isIso_hom
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (qOmegaEt_unit Y (M.model Y) U)))
  have := isIso_π_of_isInitial hj L.val
  let p := (QH).mapIso (asIso (limit.π L.val j))
  refine ⟨@asIso _ _ _ _ _ (hi j) ≪≫ p.symm, D, 𝟙 _, fromInitial hj D, ?_, ?_, fun U => ?_⟩
  · intro U
    change QuasiIso (underlying.map (𝟙 (D.obj U)))
    rw [underlying.map_id]
    infer_instance
  · apply homotopyLimitAtInitial weakEquivalences _ hj
    · change weakEquivalences (D.map (hj.to j))
      rw [hj.hom_ext (hj.to j) (𝟙 _), D.map_id]
      change QuasiIso (underlying.map (𝟙 _))
      rw [underlying.map_id]
      infer_instance
    · intro x
      change QuasiIso (underlying.map (𝟙 x))
      rw [underlying.map_id]
      infer_instance
  · refine ⟨asIso (i.app U), ?_, ?_⟩
    · change (Vg).map (𝟙 (D.obj U)) ≫ i.app U = _
      rw [(Vg).map_id, Category.id_comp]
      rfl
    · refine (i.naturality (hj.to U)).trans ?_
      change i.app j ≫ (QH).map (L.val.map (hj.to U)) =
        (i.app j ≫ p.inv) ≫ (QH).map (limit.π L.val U)
      erw [Category.assoc (i.app j) p.inv, ← limit.w L.val (hj.to U), Functor.map_comp, ← Category.assoc p.inv,
        p.inv_hom_id, Category.id_comp]

section Tower

private theorem preCone {C J : Type*} [Category* C] [Category* J] (W : MorphismProperty C)
    {A B : C} {D : J ⥤ C} (u : A ⟶ B) (hu : W u)
    {c : (Functor.const J).obj B ⟶ D} (hc : IsHomotopyLimitCone W c) :
    IsHomotopyLimitCone W ((Functor.const J).map u ≫ c) := by
  let Q := (diagramEquivalences W J).Q
  let fac : W.Q ⋙ derivedConst W J = Functor.const J ⋙ Q := Localization.Construction.fac _ _
  have hn : (derivedConst W J).map (W.Q.map u) ≫ eqToHom (Functor.congr_obj fac B) =
      eqToHom (Functor.congr_obj fac A) ≫ Q.map ((Functor.const J).map u) :=
    by simpa only [eqToHom_app, Functor.comp_map] using (eqToHom fac).naturality u
  have : IsIso (W.Q.map u) := W.Q_inverts u hu
  intro X
  have hb := ((asIso (W.Q.map u)).homToEquiv (Z := W.Q.obj X)).bijective
  simpa only [Function.comp_def, Iso.homToEquiv_apply, asIso_hom, Functor.map_comp,
    Category.assoc, reassoc_of% hn] using (hc X).comp hb

local notation "hs" => algebraMap S Sh h

/-- Paper: Complete I.3.5.1.1, p. 98. The homotopy limit part of the Taylor
condition on a regular model. All levels, including the empty level, are
strict quotients, and the transition maps are maps of algebras. -/
theorem regularTaylorTower {J : Type 1} [Category.{0} J] (Y : J ⥤ IAlgebra)
    (hr : ∀ X I i, IsSMulRegular (((presentation.functor.obj (Y.obj X)).level I).X i) (hs))
    (hc : ∀ X, IsDerivedCompleteAt ((Vg).obj (Y.obj X)) (Ht)) :
    ∃ (D : ℕᵒᵖ ⥤ J ⥤ IAlgebra) (π : (Functor.const ℕᵒᵖ).obj Y ⟶ D),
      IsHomotopyLimitCone (diagramEquivalences weakEquivalences J) π ∧
      ∀ (n : ℕ) j I i,
        let p := ((presentation.functor.map ((π.app (op n)).app j)).app I).f i
        Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, x = (hs)^n • y := by
  have hc' (X : J) : IsDerivedCompleteAt
      (DerivedCategory.Q.obj (underlying.obj (Y.obj X))) (hs) := by
    have e := (isIso_oneSubSmulShift_derived_restrictScalars_iff Habiro Sh taylor
      (DerivedCategory.Q.obj (underlying.obj (Y.obj X))) (Ht)).mp
      (isDerivedCompleteAt_iff_isIso.mp (hc X))
    rw [taylor_algebraMap] at e
    exact isDerivedCompleteAt_iff_isIso.mpr e
  obtain ⟨D, c, u, hu, hl, hq⟩ := TaylorQuotients.exists_tower Y hr hc'
  let π := (Functor.const ℕᵒᵖ).map u ≫ c.π
  refine ⟨D, π, ?_, hq⟩
  apply preCone _ u hu
  apply Precision.tower_family c.π (fun j => (hl j).some)
  intro j n
  have hp : Epi (underlying.map ((π.app (op n)).app j)) :=
    HomologicalComplex.epi_of_epi_f _ fun i =>
      (ModuleCat.epi_iff_surjective _).mpr (hq n j (FintypeCat.of (Fin 1)) i).1
  apply epi_of_epi_fac (f := underlying.map ((π.app (op (n+1))).app j))
    (h := underlying.map ((π.app (op n)).app j))
  erw [← Functor.map_comp, ← NatTrans.comp_app, ← π.naturality, Functor.const_obj_map,
    Category.id_comp]

end Tower

section Replacement

local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "ch(" X ")" => Descent.chartRings X ⋙ Sp

/-- The map from a scheme value to the sections of a chosen étale model. -/
@[expose] def etaleSectionsLift (E : Schᵒᵖ ⥤ CA) (X : Sch)
    (V : HyperModel (Scheme.AffineEtale.topology X.obj) (ch(X) ⋙ E ⋙ Ev)) :
    (Ev).obj (E.obj (op X)) ⟶ limit V.val :=
  limit.lift V.val ⟨_, schemeChartCone (E ⋙ Ev) X ≫ V.unit⟩

private theorem modelSections (E : Schᵒᵖ ⥤ CA) (X : Sch)
    (V : HyperModel (Scheme.AffineEtale.topology X.obj) (ch(X) ⋙ E ⋙ Ev)) (hV : ∀ U, QuasiIso (V.unit.app U)) :
    QuasiIso (Comparison.Replacement.algebraTest (equivSmallModel.{0} X.obj.AffineEtale).symm.op
      (schemeChartCone E X)) ↔ QuasiIso (etaleSectionsLift E X V) := by
  let k := (equivSmallModel.{0} X.obj.AffineEtale).symm.op
  obtain ⟨b, hb⟩ := V.bounded
  exact Comparison.Replacement.injective_iff k (schemeChartCone E X) V.unit hV b hb
    (fun n => (sheafificationAdjunction (Scheme.AffineEtale.topology X.obj) ModH).map_injective _ (V.injective n))
    _ (limit.isLimit V.val) _ (fun i => limit.lift_π _ _)

/-- Paper: Complete I.3.2.1.4, p. 85. The two tests on an étale algebra
replacement can be checked on one injective model. The same tests hold
for every other model, and the actual chart cone is a homotopy limit. -/
theorem etaleReplacement_test (E : Schᵒᵖ ⥤ CA) (X : Sch)
    (V : HyperModel (Scheme.AffineEtale.topology X.obj) (ch(X) ⋙ E ⋙ Ev))
    (hV : ∀ U, QuasiIso (V.unit.app U)) (hs : QuasiIso (etaleSectionsLift E X V)) :
    IsHomotopyLimitCone (WH) (schemeChartCone E X) ∧
    ∀ W : HyperModel (Scheme.AffineEtale.topology X.obj) (ch(X) ⋙ E ⋙ Ev),
      (∀ U, QuasiIso (W.unit.app U)) ∧ QuasiIso (etaleSectionsLift E X W) := by
  have ht := (modelSections E X V hV).mpr hs
  refine ⟨Comparison.Replacement.of_test _ _ ht, fun W => ?_⟩
  have hW (U) := AffineDescent.unit_quasiIso_of_model V W U (hV U)
  exact ⟨hW, (modelSections E X W hW).mp ht⟩

/-- Paper: Complete I.3.2.1.4, p. 85. On a smooth affine, the sections
condition follows from the unit on the whole affine chart alone. -/
theorem affineEtaleSectionsLift (E : Schᵒᵖ ⥤ CA) (B : Sm)
    (V : HyperModel (Scheme.AffineEtale.topology Specₛ(B).obj) (ch(Specₛ(B)) ⋙ E ⋙ Ev))
    (hV : QuasiIso (V.unit.app (op (Masullo.Foundations.ChartSite.AffineEtale.whole B.obj)))) :
    QuasiIso (etaleSectionsLift E Specₛ(B) V) := by
  let j := op (whole B)
  have := isIso_π_of_isInitial (initialOpOfTerminal (whole_terminal B).some) V.val
  apply (quasiIso_iff_comp_right _ (limit.π V.val j)).mp
  unfold etaleSectionsLift
  rw [limit.lift_π]
  change QuasiIso ((E ⋙ Ev).map (𝟙 (op Specₛ(B))) ≫ V.unit.app j)
  erw [(E ⋙ Ev).map_id, Category.id_comp]
  exact hV

end Replacement

end Masullo.Complete.EInfinity
