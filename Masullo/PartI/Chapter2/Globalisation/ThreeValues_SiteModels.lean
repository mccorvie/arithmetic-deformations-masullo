module

public import Masullo.PartI.Chapter2.Globalisation.Hypersheaves
public import Masullo.PartI.Chapter2.Crystals
public import Masullo.PartI.Chapter2.Crystals.Charts
import Masullo.PartI.Chapter2.Globalisation.ThreeValues_SiteModels_Imports

/-! Complete Theorem I.2.1.2.1, pp. 55–56: comparison of the affine rule
with the derived sections of the crystalline structure sheaf. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab
open Crystals Site.ChartLabels

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)

section ModelInfrastructure

private def tv336_asComplex {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) :
    CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  X := termPresheaf F
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModH (ComplexShape.up ℤ) i j)
  shape i j h := NatTrans.ext (funext fun U => (F.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k)

private def tv336_asComplexMap {C : Type*} [Category* C] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    tv336_asComplex F ⟶ tv336_asComplex G where
  f n := Functor.whiskerRight f (HomologicalComplex.eval _ _ n)
  comm' i j _ := NatTrans.ext (funext fun U => (f.app U).comm i j)

private theorem tv336_bottomQuasiIso {C : Type*} [Category* C] {F G : Cᵒᵖ ⥤ Cx}
    (f : F ⟶ G) (hf : IsLocalQuasiIso ⊥ f) (U : Cᵒᵖ) :
    QuasiIso (f.app U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (ObjectProperty.isLocal_iff_isIso _
    (Functor.whiskerRight f (HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n))
    (Presheaf.isSheaf_bot _) (Presheaf.isSheaf_bot _)).mp (hf n)
  exact (NatTrans.isIso_iff_isIso_app _).1 h U

private def tv336_diagramHomologyIso {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n) ≅
      (tv336_asComplex F).homology n :=
  NatIso.ofComponents
    (fun U => ((tv336_asComplex F).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
    (fun {X Y} f => by
      let short := (tv336_asComplex F).sc n
      let t := (evaluation _ ModH).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

private theorem tv336_localIff {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    IsLocalQuasiIso J f ↔ QuasiIso
      (((presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (tv336_asComplexMap f)) := by
  unfold IsLocalQuasiIso
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModH
  let H := HomologicalComplex.homologyFunctor ModH (ComplexShape.up ℤ) n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) (ComplexShape.up ℤ) n
  let φ := sc.map (tv336_asComplexMap f)
  have hn : (Functor.whiskerRight f H) ≫ (tv336_diagramHomologyIso G n).hom =
      (tv336_diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  have h : a.map (Functor.whiskerRight f H) ≫ a.map (tv336_diagramHomologyIso G n).hom =
      a.map (tv336_diagramHomologyIso F n).hom ≫ a.map (ShortComplex.homologyMap φ) := by
    rw [← a.map_comp, ← a.map_comp, hn]
  have h' := ShortComplex.mapHomologyIso_hom_naturality φ a
  change IsIso (a.map (Functor.whiskerRight f H)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  let x := a.map (Functor.whiskerRight f H)
  let y := a.map (ShortComplex.homologyMap φ)
  let eF := a.map (tv336_diagramHomologyIso F n).hom
  let eG := a.map (tv336_diagramHomologyIso G n).hom
  let bF := (((tv336_asComplex F).sc n).mapHomologyIso a).hom
  let bG := (((tv336_asComplex G).sc n).mapHomologyIso a).hom
  let z := ShortComplex.homologyMap (a.mapShortComplex.map φ)
  have hxy : x ≫ eG = eF ≫ y := h
  have hzy : z ≫ bG = bF ≫ y := h'
  exact (isIso_comp_right_iff x eG).symm.trans
    (( (congrArg IsIso hxy).to_iff.trans (isIso_comp_left_iff eF y)).trans
      ((isIso_comp_left_iff bF y).symm.trans
        ((congrArg IsIso hzy).symm.to_iff.trans (isIso_comp_right_iff z bG))))

private def tv336_modelAdjunction {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] :=
  (sheafificationAdjunction J ModH).mapHomologicalComplexAdjunction (ComplexShape.up ℤ)

private theorem tv336_isIsoComplexCounit {C : Type*} [Category* C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] (K : CochainComplex (Sheaf J ModH) ℤ) :
    IsIso ((tv336_modelAdjunction J).counit.app K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  change IsIso ((sheafificationAdjunction J ModH).counit.app (K.X n))
  infer_instance

private def tv336_limitComplexIso {C : Type*} [Category* C]
    [HasLimitsOfShape Cᵒᵖ Cx] [HasLimitsOfShape Cᵒᵖ ModH] (F : Cᵒᵖ ⥤ Cx) :
    limit F ≅ ((lim : (Cᵒᵖ ⥤ ModH) ⥤ ModH).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (tv336_asComplex F) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => preservesLimitIso (HomologicalComplex.eval _ _ n) F) (by
      intro i j _
      apply limit.hom_ext
      intro U
      let ei := HomologicalComplex.eval ModH (ComplexShape.up ℤ) i
      let ej := HomologicalComplex.eval ModH (ComplexShape.up ℤ) j
      let d := Functor.whiskerLeft F (HomologicalComplex.dNatTrans ModH (ComplexShape.up ℤ) i j)
      change ((preservesLimitIso ei F).hom ≫ lim.map d) ≫ limit.π (F ⋙ ej) U =
        ((limit F).d i j ≫ (preservesLimitIso ej F).hom) ≫ limit.π (F ⋙ ej) U
      rw [Category.assoc, limit.map_π, preservesLimitIso_hom_π_assoc,
        Category.assoc, preservesLimitIso_hom_π]
      exact (limit.π F U).comm i j)

end ModelInfrastructure

section SiteComparison

open Masullo.Foundations
open HomologicalComplex
local notation "upZ" => ComplexShape.up ℤ

attribute [local instance 2000] ChartSite.instHasSheafifyModule
  ChartSite.instHasLimitsModule ChartSite.instGrothendieckSheaf
  ChartSite.instGrothendieckDiagram ChartSite.instLimAdditive
  ChartSite.instGlobalSectionsAdditive

/-- The comparison from the ordinary to the derived value on a bounded below
complex of injectives. -/
private theorem tvSite_derivedUnit {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [EnoughInjectives A] (L : A ⥤ B) [L.Additive] (I : CochainComplex.Plus A)
    (hi : ∀ n, Injective (I.obj.X n)) :
    IsIso (L.rightDerivedFunctorPlusUnit.app I) := by
  obtain ⟨m, hm⟩ := I.property
  let K : CochainComplex (InjectiveObject A) ℤ := HomologicalComplex.liftObjectProperty (isInjective A) I.obj hi
  have hK : K.IsStrictlyGE m :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff K (InjectiveObject.ι A) m).mp hm
  let J : CochainComplex.Plus (InjectiveObject A) := ⟨K, m, hK⟩
  exact inferInstanceAs (IsIso (L.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι A).mapCochainComplexPlus.obj J)))

private theorem tvSite_filteredLan {C E : Type} [SmallCategory C] [SmallCategory E]
    (p : C ⥤ E) (hp : ∀ d, IsFiltered (CostructuredArrow p d)) :
    (p.lan : (C ⥤ ModH) ⥤ (E ⥤ ModH)).PreservesMonomorphisms := by
  let L : (C ⥤ ModH) ⥤ (E ⥤ ModH) := p.lan
  have : PreservesFiniteLimits L := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0}
    intro J _ _
    apply preservesLimitsOfShape_of_evaluation L J
    intro d
    have := hp d
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIsoColim ModH p d).symm
  exact inferInstanceAs L.PreservesMonomorphisms

private theorem tvSite_labelSections (Y : SmSch) (M : HyperModel ⊥ (Descent.chartRings Y ⋙ habiroCohomologyComplex)) :
    Nonempty (DerivedCategory.Plus.ι.obj
      (ChartSite.siteCohomology (chartAlgebras (etaleRings Y))) ≅ M.sections) := by
  let R := etaleRings Y
  let p₀ := projection R
  let e := equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)
  let p := p₀ ⋙ e.inverse
  have : p₀.Initial := etale_initial Y
  have : p.Initial := inferInstanceAs (p₀ ⋙ e.inverse).Initial
  let C := Label R
  let K := ChartSite.cechDiagram (chartAlgebras R)
  obtain ⟨k, hk⟩ := exists_labelComparison R
  let G := p ⋙ M.val
  let I : CochainComplex (C ⥤ ModH) ℤ :=
    { X := fun n => G ⋙ HomologicalComplex.eval _ _ n
      d := fun i j => Functor.whiskerLeft G (HomologicalComplex.dNatTrans _ _ i j)
      shape := fun i j h => NatTrans.ext (funext fun U => (G.obj U).shape i j h)
      d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun U => (G.obj U).d_comp_d i j k) }
  obtain ⟨m, hm⟩ := M.bounded
  let I' : CochainComplex.Plus (C ⥤ ModH) := ⟨I, m,
    (CochainComplex.isStrictlyGE_iff _ _).mpr (fun n hn =>
      (Functor.isZero_iff _).mpr fun U => hm n hn (p.obj U))⟩
  have hflat := tvSite_filteredLan p₀ (Masullo.ADII.Site.ChartLabels.filtered R)
  have hi (n : ℤ) : Injective (I'.obj.X n) :=
    (p₀.lanAdjunction ModH).map_injective _
      ((e.symm.toAdjunction.whiskerLeft ModH).map_injective _
        ((sheafificationAdjunction (⊥ : GrothendieckTopology Y.obj.AffineEtale) ModH).map_injective _
          (M.injective n)))
  let α : K.obj.asFunctor ⟶ G := k ≫ Functor.whiskerLeft p M.unit
  let f : K ⟶ I' := ObjectProperty.homMk
    { f := fun n => Functor.whiskerRight α (HomologicalComplex.eval _ _ n)
      comm' := fun i j _ => NatTrans.ext (funext fun U => (α.app U).comm i j) }
  have hq : QuasiIso f.hom := by
    apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
    intro U
    change QuasiIso (k.app U ≫ M.unit.app (p.obj U))
    let : QuasiIso (k.app U) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (hk U)
    exact (quasiIso_iff_comp_left _ _).mpr (tv336_bottomQuasiIso M.unit M.isLocal (p.obj U))
  have h : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hq
  let L : (C ⥤ ModH) ⥤ ModH := lim
  have hunit := tvSite_derivedUnit L I' hi
  obtain ⟨-, q, -, -⟩ := ChartSite.siteCohomology_iso_derivedLimit (chartAlgebras R)
    (chartAlgebras_surjectivePrecision R)
  let v : limit G ≅ (L.mapHomologicalComplex upZ).obj I :=
    (limit.isLimit G).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval G)
  exact ⟨DerivedCategory.Plus.ι.mapIso
      (q ≪≫ (ChartSite.derivedLimit Habiro C).mapIso (asIso (DerivedCategory.Plus.Q.map f)) ≪≫
        (@asIso _ _ _ _ (L.rightDerivedFunctorPlusUnit.app I') hunit).symm) ≪≫
    DerivedCategory.Q.mapIso v.symm ≪≫
    (DerivedCategory.Q.mapIso (asIso (limit.pre M.val p))).symm⟩

/-- The presheaf complex associated to a diagram concentrated in degree zero. -/
private def tvSite_singleIso {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ ModH) :
    tv336_asComplex (P ⋙ CochainComplex.singleFunctor ModH 0) ≅
      (CochainComplex.singleFunctor (Cᵒᵖ ⥤ ModH) 0).obj P :=
  HomologicalComplex.Hom.isoOfComponents (fun n => by
    by_cases hn : n = 0
    · subst n
      exact (Functor.isoWhiskerLeft P (HomologicalComplex.singleCompEvalIsoSelf ModH upZ 0)) ≪≫
        (HomologicalComplex.singleObjXSelf upZ 0 P).symm
    · exact IsZero.iso ((Functor.isZero_iff _).mpr fun U =>
        HomologicalComplex.isZero_single_obj_X upZ 0 (P.obj U) n hn)
        (HomologicalComplex.isZero_single_obj_X upZ 0 P n hn)) (fun i j _ => by
    have h₁ : (tv336_asComplex (P ⋙ CochainComplex.singleFunctor ModH 0)).d i j = 0 := by
      apply NatTrans.ext
      funext U
      exact HomologicalComplex.single_obj_d upZ 0 (P.obj U) i j
    rw [h₁, HomologicalComplex.single_obj_d, zero_comp, comp_zero])

/-- Restrict a resolution through an equivalence of sheaf categories whose
underlying presheaf functor is restriction along an initial functor. -/
private theorem tvSite_transportResolution {C : Type*} [Category.{0} C]
    {B : Type*} [Category.{0} B]
    [HasLimitsOfShape Cᵒᵖ ModH] [HasLimitsOfShape Bᵒᵖ ModH]
    [HasLimitsOfShape Cᵒᵖ Cx] [HasLimitsOfShape Bᵒᵖ Cx]
    (u : C ⥤ B) [u.op.Initial] (J : GrothendieckTopology C) (J' : GrothendieckTopology B)
    [HasSheafify J ModH] [HasSheafify J' ModH]
    (T : Sheaf J' ModH ⥤ Sheaf J ModH) [T.IsEquivalence]
    (hW : T ⋙ sheafToPresheaf J ModH ≅ sheafToPresheaf J' ModH ⋙
      (Functor.whiskeringLeft _ _ ModH).obj u.op)
    (P₀ : Sheaf J' ModH) (F₀ : Cᵒᵖ ⥤ ModH) (e : F₀ ≅ u.op ⋙ P₀.obj)
    (I : CochainComplex (Sheaf J' ModH) ℤ)
    (i : (CochainComplex.singleFunctor _ 0).obj P₀ ⟶ I) (hqi : QuasiIso i)
    (hinj : ∀ n, Injective (I.X n)) (m : ℤ) (hb : I.IsStrictlyGE m) :
    ∃ M : HyperModel J (F₀ ⋙ CochainComplex.singleFunctor _ (0 : ℤ)),
      Nonempty (limit (((sheafToPresheaf J' ModH).mapHomologicalComplex upZ).obj I).asFunctor ≅
        limit M.val) := by
  let R₀ := sheafToPresheaf J ModH
  let R₁ := sheafToPresheaf J' ModH
  let : T.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full T
  let : PreservesFiniteLimits T := inferInstance
  let : PreservesFiniteColimits T := inferInstance
  let : T.Additive := Functor.additive_of_preserves_binary_products T
  let W := T ⋙ R₀
  let W₀ := R₀.mapHomologicalComplex upZ
  let E₀ := T.mapHomologicalComplex upZ
  let L₀ := (presheafToSheaf J ModH).mapHomologicalComplex upZ
  let adj : L₀ ⊣ W₀ := tv336_modelAdjunction J
  let K := E₀.obj I
  let V := W₀.obj K
  let F := F₀ ⋙ CochainComplex.singleFunctor ModH 0
  let e' : F₀ ≅ W.obj P₀ := e ≪≫ (hW.app P₀).symm
  let ep : tv336_asComplex F ≅ W₀.obj (E₀.obj ((CochainComplex.singleFunctor _ 0).obj P₀)) :=
    tvSite_singleIso F₀ ≪≫ (CochainComplex.singleFunctor _ 0).mapIso e' ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex W upZ 0).app
        P₀).symm
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := Cᵒᵖ) (V := ModH) (c := upZ)
  let j := E₀.map i
  let : QuasiIso i := hqi
  let : T.PreservesHomology := inferInstance
  have hj : QuasiIso j :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology i T).mpr hqi
  let η := B.map (ep.hom ≫ W₀.map j)
  have hc := tv336_isIsoComplexCounit J K
  have hp := tv336_isIsoComplexCounit J (E₀.obj ((CochainComplex.singleFunctor _ 0).obj P₀))
  have hnat : L₀.map (W₀.map j) ≫ adj.counit.app K =
      adj.counit.app (E₀.obj ((CochainComplex.singleFunctor _ 0).obj P₀)) ≫ j :=
    adj.counit.naturality j
  let M : HyperModel J F :=
    { val := V.asFunctor
      isSheaf := fun n => (K.X n).property
      injective := fun n => T.injective_obj_of_injective (hinj n)
      bounded := by
        let : CochainComplex.IsStrictlyGE I m := hb
        exact ⟨m, fun n hn U =>
          ((evaluation _ ModH).obj U).map_isZero (R₀.map_isZero
            (T.map_isZero (I.isZero_of_isStrictlyGE m n hn)))⟩
      unit := η
      isLocal := (tv336_localIff J η).mpr (by
        change QuasiIso (L₀.map (ep.hom ≫ W₀.map j))
        rw [L₀.map_comp, quasiIso_iff_comp_left,
          ← quasiIso_iff_comp_right _ (adj.counit.app K), hnat,
          quasiIso_iff_comp_left]
        exact hj) }
  let V' := (R₁.mapHomologicalComplex upZ).obj I
  let eV : V.asFunctor ≅ u.op ⋙ V'.asFunctor :=
    B.mapIso ((NatIso.mapHomologicalComplex hW upZ).app I)
  let l : limit V'.asFunctor ≅ limit M.val :=
    asIso (limit.pre V'.asFunctor u.op) ≪≫ lim.mapIso eV.symm
  exact ⟨M, ⟨l⟩⟩

private theorem tvSite_modelOfEquivalence {C : Type} [SmallCategory C]
    {B : Type*} [Category.{0} B] [EssentiallySmall.{0} B] (e₀ : B ≌ C)
    (J' : GrothendieckTopology B) (P₀ : Sheaf J' ModH) (F₀ : Cᵒᵖ ⥤ ModH)
    (e : F₀ ≅ e₀.inverse.op ⋙ P₀.obj) :
    ∃ M : HyperModel (e₀.inverse.inducedTopology J') (F₀ ⋙ CochainComplex.singleFunctor _ (0 : ℤ)),
      Nonempty (DerivedCategory.Plus.ι.obj ((ChartSite.derivedGlobalSections Habiro J').obj
        (DerivedCategory.Plus.Q.obj (ChartSite.inDegreeZero P₀))) ≅ M.sections) := by
  let u := e₀.inverse
  let J := u.inducedTopology J'
  let : e₀.inverse.IsDenseSubsite J J' :=
    inferInstanceAs (e₀.inverse.IsDenseSubsite (e₀.inverse.inducedTopology J') J')
  let E : Sheaf J' ModH ≌ Sheaf J ModH := e₀.sheafCongr J' J ModH
  let hW : E.functor ⋙ sheafToPresheaf J ModH ≅
      sheafToPresheaf J' ModH ⋙ (Functor.whiskeringLeft _ _ ModH).obj u.op := Iso.refl _
  let : u.op.Initial := inferInstanceAs e₀.inverse.op.Initial
  let P := ChartSite.inDegreeZero P₀
  let : CochainComplex.IsStrictlyGE P.obj 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE ((CochainComplex.singleFunctor _ 0).obj P₀) 0)
  obtain ⟨I, i, hqi, hinj, hb⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective P.obj 0
  obtain ⟨M, ⟨l⟩⟩ := tvSite_transportResolution u J J' E.functor hW P₀ F₀ e I i hqi hinj 0 hb
  let I' : CochainComplex.Plus (Sheaf J' ModH) := ⟨I, 0, hb⟩
  let k : P ⟶ I' := ObjectProperty.homMk i
  let Γ := ChartSite.globalSections Habiro J'
  let hi : IsIso (DerivedCategory.Plus.Q.map k) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hqi
  let hu := tvSite_derivedUnit Γ I' hinj
  let g : (ChartSite.derivedGlobalSections Habiro J').obj (DerivedCategory.Plus.Q.obj P) ≅
      DerivedCategory.Plus.Q.obj (Γ.mapCochainComplexPlus.obj I') :=
    Γ.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map k)) ≪≫
      (@asIso _ _ _ _ (Γ.rightDerivedFunctorPlusUnit.app I') hu).symm
  let V' := ((sheafToPresheaf J' ModH).mapHomologicalComplex upZ).obj I
  let t : limit V'.asFunctor ≅ (Γ.mapCochainComplexPlus.obj I').obj :=
    tv336_limitComplexIso V'.asFunctor
  exact ⟨M, ⟨DerivedCategory.Plus.ι.mapIso g ≪≫ DerivedCategory.Q.mapIso (t.symm ≪≫ l)⟩⟩

private theorem tvSite_siteModel {C : Type} [SmallCategory C] (R : C ⥤ SmoothZ) :
    ∃ M : HyperModel (crisTopology R) (crisSheaf R ⋙ forget₂ _ (AlgCat.{0} Habiro) ⋙
        forget₂ _ (ModuleCat.{0} Habiro) ⋙ CochainComplex.singleFunctor _ (0 : ℤ)),
      Nonempty (DerivedCategory.Plus.ι.obj (ChartSite.siteCohomology (chartAlgebras R)) ≅ M.sections) :=
  tvSite_modelOfEquivalence (crisAffineFunctor R).asEquivalence.symm
    (ChartSite.EtaleChart.topology (chartAlgebras R))
    (ChartSite.EtaleChart.structureSheaf (chartAlgebras R))
    (crisSheaf R ⋙ forget₂ _ (AlgCat.{0} Habiro) ⋙ forget₂ _ ModH)
    (Functor.isoWhiskerLeft (crisAffineFunctor R).op
      (ChartSite.EtaleChart.algebraModulesIso (chartAlgebras R)))

end SiteComparison

/-- Paper: Complete Theorem I.2.1.2.1, pp. 55–56, and §I.2.3.1, p. 63.
The sections of any injective model of the affine rule are identified with the
sections of an injective model of the Habiro-linear crystalline structure sheaf. -/
theorem chartModel_site_sections {Y : SmSch}
    (M₀ : HyperModel ⊥ (Descent.chartRings Y ⋙ habiroCohomologyComplex)) :
    let R := etaleRings Y
    ∃ (J : GrothendieckTopology (CrisAffine R))
      (O : (CrisAffine R)ᵒᵖ ⥤ CommAlgCat.{0} Habiro)
      (e : O ⋙ forget₂ _ CommRingCat ≅ siteRings R),
      isChartTopology R J ∧
      (∀ (W : CrisAffine R) (x : Habiro) (s : S),
        proj W.i.chart.r.val x = Ideal.Quotient.mk _ s →
        (e.hom.app (op W)).hom (algebraMap Habiro (O.obj (op W)) x) =
          (Spec.preimage W.chart.hom).hom
            (W.i.res (algebraMap _ _ (algebraMap S
              (MvPolynomial (Fin ((W.i.a.len+1)*W.i.chart.label.generators.val.card)) S) s)))) ∧
      ∃ M : HyperModel J (O ⋙ forget₂ _ (AlgCat.{0} Habiro) ⋙
        forget₂ _ (ModuleCat.{0} Habiro) ⋙ CochainComplex.singleFunctor _ (0 : ℤ)),
        Nonempty (M₀.sections ≅ M.sections) := by
  let R := etaleRings Y
  refine ⟨crisTopology R, crisSheaf R, crisSheafRings R,
    crisTopology_isChartTopology R, crisSheaf_scalar R, ?_⟩
  obtain ⟨M, ⟨e⟩⟩ := tvSite_siteModel R
  obtain ⟨i⟩ := tvSite_labelSections Y M₀
  exact ⟨M, ⟨i.symm ≪≫ e⟩⟩

end Masullo.Complete.Globalisation
