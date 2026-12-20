module

public import Masullo.AppendixA.Globalisation.ResolutionDirectImage

/-! Complete Proposition A.5.8.13, p. 553, clause 2 (`A:prop:qindexedglobal`,
TeX lines 47715–47730). The projections to the chart fibres of the resolution site, and
 the Čech–Alexander comparison through the constant-index sequences and the chosen roof. -/

public section
noncomputable section

namespace Masullo.ADI.Globalization.ResolutionComparison

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h)
open Masullo.ADI Masullo.ADI.AffineDiagram
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {F : ResolutionCover f}

/-- Sections at an object of the resolution site with precisions, degree by degree. -/
@[expose] def precisionSections
    (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ) :
    (ResObj F × Precision)ᵒᵖ ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ where
  obj W := (((sheafSections _ _).obj W).mapHomologicalComplex (.up ℤ)).obj I
  map g := (NatTrans.mapHomologicalComplex ((sheafSections _ _).map g) (.up ℤ)).app I
  map_id W := by
    simp only [CategoryTheory.Functor.map_id, NatTrans.mapHomologicalComplex_id]; rfl
  map_comp g k := by
    simp only [CategoryTheory.Functor.map_comp, NatTrans.mapHomologicalComplex_comp]; rfl

/-- The derived direct image on a K-injective representative. -/
@[expose] def directImageComplex
    (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ) :=
  letI := precDirect_additive F
  ((precDirect F).mapHomologicalComplex (.up ℤ)).obj I

/-- The inclusion of a fibre with its geometric parameter fixed to `V`. -/
@[expose] def atGeometry {A B : Type*} [Category* A] [Category* B]
    (T : A × B ⥤ ResObj F) (V : A) : B ⥤ ResObj F :=
  ((Functor.const B).obj V).prod' (𝟭 B) ⋙ T

/-- All simplex or sequence sections of the resolution, with both positive precision indices. -/
@[expose] def fibreDiagram
    (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
    {B : Type*} [Category* B] (T : B ⥤ ResObj F) : (B × Precision)ᵒᵖ ⥤ CochainComplex (ModuleCat.{1} ShU) ℤ :=
  (T.prod (𝟭 Precision)).op ⋙ precisionSections I

/-- The map to a fibre limit induced by the adjunction counit at every sequence and precision. -/
@[expose] def IsCounitProjection
    (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
    {B : Type*} [Category* B] (T : B ⥤ ResObj F) (W : (EtaleSite.thickening f 0).Etale)
    (t : ∀ b, (T.obj b).proj ⟶ W)
    [HasLimit (fibreDiagram I T)]
    (a : Functor.obj (secFunctor ShU (directImageComplex I)) (op W) ⟶ limit (fibreDiagram I T)) : Prop :=
  letI := precProj_isContinuous F
  letI := precProj_isCocontinuous F
  letI := precProj_hasRan F
  let ε := ((precProj F).sheafAdjunctionCocontinuous (ModuleCat.{1} ShU) (precTopology F)
    (EtaleSite.thickening f 0).smallEtaleTopology).counit
  ∀ b i, (a ≫ limit.π (fibreDiagram I T) b).f i =
    ((directImageComplex I).X i).obj.map (t b.unop.1).op ≫
      (ε.app (I.X i)).hom.app ((T.prod (𝟭 Precision)).op.obj b)

/-- A map of fibre limits given on each projection by the indicated site arrow, preserving the
precision. Its components specify the map uniquely by the universal property of the limit. -/
@[expose] def IsFibreRestriction
    (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
    {B B' : Type*} [Category* B] [Category* B'] (T : B ⥤ ResObj F) (T' : B' ⥤ ResObj F)
    (α : B' ⥤ B) (t : ∀ b, T'.obj b ⟶ T.obj (α.obj b))
    [HasLimit (fibreDiagram I T)] [HasLimit (fibreDiagram I T')]
    (a : limit (fibreDiagram I T) ⟶ limit (fibreDiagram I T')) : Prop :=
  ∀ b : (B' × Precision)ᵒᵖ,
    a ≫ limit.π (fibreDiagram I T') b =
      limit.π (fibreDiagram I T) (op (α.obj b.unop.1, b.unop.2)) ≫
        (precisionSections I).map (op (t b.unop.1, 𝟙 b.unop.2))

section Chart

variable (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
variable (u : F.κ) (V : (fibreSpec (F.chart u).R).AffineEtale)

local notation "W" => Functor.obj (chartGeom (ResolutionCover.chart F u)) V
local notation "TG" => atGeometry (gTotal F) W
local notation "TB" => atGeometry (bTotal F u) V
local notation "TC" => atGeometry (cTotal F u) V
local notation "TS" => atGeometry (sTotal F u) V
local notation "TF" => atGeometry (fTotal F u) V
local notation "DG" => fibreDiagram I TG
local notation "DB" => fibreDiagram I TB
local notation "DC" => fibreDiagram I TC
local notation "DS" => fibreDiagram I TS
local notation "DF" => fibreDiagram I TF
local notation "P" => Functor.obj (secFunctor ShU (directImageComplex I)) (op W)

/-- Paper: Complete Proposition A.5.8.13, p. 553, clause 2, proof (A.5.8.8)–(A.5.8.12).
The maps between the five derived limits at a selected chart, computed from the resolution at
both precisions. The map `restrictFS` is the Čech–Alexander restriction to the repeated
polynomial presentation. The maps `restrictGB`, `restrictCB`, `restrictCS` are the maps of the
specified roof and its counit, as encoded by `IsPrecisionStructure`. The induced comparison
from the flag complex to the global fibre is characterized by the roof and by the restriction
from the direct image. -/
structure ChartComparison where
  projectionG : P ⟶ limit DG
  projectionF : P ⟶ limit DF
  restrictGB : limit DG ⟶ limit DB
  restrictCB : limit DC ⟶ limit DB
  restrictCS : limit DC ⟶ limit DS
  restrictFS : limit DF ⟶ limit DS
  projectionG_spec : IsCounitProjection I TG W (fun _ ↦ 𝟙 _) projectionG
  projectionF_spec : IsCounitProjection I TF W (fun _ ↦ 𝟙 _) projectionF
  restrictGB_spec : IsFibreRestriction I TG TB (𝟭 _) (fun n ↦ ResHom.BG (𝟙 W) (𝟙 n.unop)) restrictGB
  restrictCB_spec : IsFibreRestriction I TC TB (𝟭 _)
    (fun n ↦ ResHom.ch (ChartHom.BC (𝟙 V) (𝟙 n.unop))) restrictCB
  restrictCS_spec : IsFibreRestriction I TC TS deltaJ.op
    (fun k ↦ ResHom.ch (ChartHom.SC (𝟙 V) (𝟙 (deltaJ.obj k.unop)))) restrictCS
  restrictFS_spec : IsFibreRestriction I TF TS (constWords (F.chart u).D.star).op
    (fun k ↦ ResHom.ch (ChartHom.SF (𝟙 V) (𝟙 ((constWords (F.chart u).D.star).obj k.unop)))) restrictFS
  derivedG : IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (limit.cone DG).π
  derivedB : IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (limit.cone DB).π
  derivedC : IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (limit.cone DC).π
  derivedS : IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (limit.cone DS).π
  derivedF : IsHomotopyLimitCone (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (limit.cone DF).π
  projectionG_iso : IsIso (DerivedCategory.Q.map projectionG)
  projectionF_iso : IsIso (DerivedCategory.Q.map projectionF)
  restrictGB_iso : IsIso (DerivedCategory.Q.map restrictGB)
  restrictCB_iso : IsIso (DerivedCategory.Q.map restrictCB)
  restrictCS_iso : IsIso (DerivedCategory.Q.map restrictCS)
  restrictFS_iso : IsIso (DerivedCategory.Q.map restrictFS)
  roofMap : DerivedCategory.Q.obj (limit DS) ⟶ DerivedCategory.Q.obj (limit DB)
  roofMap_spec : DerivedCategory.Q.map restrictCS ≫ roofMap = DerivedCategory.Q.map restrictCB
  cechAlexander : DerivedCategory.Q.obj (limit DF) ⟶ DerivedCategory.Q.obj (limit DG)
  cechAlexander_spec : cechAlexander ≫ DerivedCategory.Q.map restrictGB = DerivedCategory.Q.map restrictFS ≫ roofMap
  cechAlexander_iso : IsIso cechAlexander
  restriction_comparison : DerivedCategory.Q.map projectionF ≫ cechAlexander = DerivedCategory.Q.map projectionG

end Chart

section Coordinates

variable {J : Type 1} [Category.{0} J]

/-- Restriction from the full small étale site to its affine basis is an equivalence, also
for diagrams of coefficient sheaves indexed by sequences and precision. -/
theorem chartBasisDiagramRestriction_isEquivalence {L : Type 1} (c : FlagChart f L) :
    ((Functor.whiskeringRight J _ _).obj
      ((Scheme.AffineEtale.Spec (fibreSpec c.R)).sheafPushforwardContinuous
        (ModuleCat.{1} ShU) (Scheme.AffineEtale.topology (fibreSpec c.R))
        (fibreSpec c.R).smallEtaleTopology)).IsEquivalence := by
  let T := Scheme.AffineEtale.Spec (fibreSpec c.R)
  let JA := Scheme.AffineEtale.topology (fibreSpec c.R)
  let JE := (fibreSpec c.R).smallEtaleTopology
  let : T.IsOneHypercoverDense.{0} JA JE := inferInstanceAs
    ((Scheme.AffineEtale.Spec (fibreSpec c.R)).IsOneHypercoverDense.{0}
      (Scheme.AffineEtale.topology (fibreSpec c.R)) (fibreSpec c.R).smallEtaleTopology)
  let : HasLimitsOfSize.{0, 0} (ModuleCat.{1} ShU) := hasLimitsOfSizeShrink.{0, 0, 1, 1} _
  let : (T.sheafPushforwardContinuous (ModuleCat.{1} ShU) JA JE).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense.{0} T JA JE (ModuleCat.{1} ShU)
  infer_instance

/-- The affine basis object `U₀ → U₀`. -/
@[expose] def chartTerminal {L : Type 1} (c : FlagChart f L) : (fibreSpec c.R).AffineEtale :=
  @Scheme.AffineEtale.mk _ (CommRingCat.of (c.R ⧸ hIdeal c.R)) (𝟙 (fibreSpec c.R)) (topEtale (fibreSpec c.R)).prop

/-- The selected chart, using the coordinates of its distinguished polynomial presentation. -/
@[expose] def etaleChart {L : Type 1} (c : FlagChart f L) : EtaleChartOver f :=
  ⟨c.R, c.D.dimStar, c.D.chart, c.chart, c.etale, c.over⟩

/-- The terminal affine test object of the chart maps to its special fibre in the global site. -/
@[expose] def chartTerminalIso {L : Type 1} (c : FlagChart f L) :
    (chartGeom c).obj (chartTerminal c) ≅ (etaleChart c).fibreObj :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    change 𝟙 (fibreSpec c.R) ≫ (etaleChart c).fibreTo = 𝟙 (fibreSpec c.R) ≫ c.toSpecial
    rfl)

local instance instLiftHatAdditiveWave360 : liftHat.Additive :=
  inferInstanceAs ((ModuleCat.uliftFunctor.{1, 0} Sh ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv (R := Sh)).toRingHom).Additive)

/-- The change of universe for completed base modules sends quasi-isomorphisms to isomorphisms
in the derived category. -/
theorem liftHat_inverts :
    (HomologicalComplex.quasiIso (ModuleCat.{0} Sh) (.up ℤ)).IsInvertedBy
      (liftHat.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) := by
  let : liftHat.PreservesHomology :=
    inferInstanceAs ((ModuleCat.uliftFunctor.{1, 0} Sh ⋙
      ModuleCat.restrictScalars (ULift.ringEquiv (R := Sh)).toRingHom).PreservesHomology)
  intro K L a ha
  let : QuasiIso a := (HomologicalComplex.mem_quasiIso_iff _).mp ha
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance

/-- The derived change of universe for modules over the same completed base. -/
@[expose] def liftHatDerived : DerivedCategory (ModuleCat.{0} Sh) ⥤ DerivedCategory (ModuleCat.{1} ShU) :=
  Localization.lift (liftHat.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) liftHat_inverts DerivedCategory.Q

/-- The derived change of universe is computed on cochain complexes by `liftHat`. -/
@[expose] def liftHatDerivedIso : DerivedCategory.Q ⋙ liftHatDerived ≅
    liftHat.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q := Localization.fac _ _ _

/-- Derived sections of the global complex on the selected chart, identified with the completed
Jackson complex by the specified `GlobalModel.chartIso` of the same chart. -/
@[expose] def coordinateIso (M : GlobalModel f) {L : Type 1} (c : FlagChart f L) :
    DerivedCategory.Q.obj ((secFunctor ShU ((hatCx _).obj M.I)).obj
      (op ((chartGeom c).obj (chartTerminal c)))) ≅ liftHatDerived.obj c.affineChart.object :=
  (liftHatDerivedIso.app ((secFunctor Sh M.I).obj (op ((chartGeom c).obj (chartTerminal c))))).symm ≪≫
    liftHatDerived.mapIso (((secFunctor Sh M.I) ⋙ DerivedCategory.Q).mapIso (chartTerminalIso c).symm.op ≪≫
      M.chartIso (etaleChart c))

/-- The cochain map on sections induced by a comparison with the direct image. -/
@[expose] def globalSectionMap (M : GlobalModel f)
    (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
    (g : (hatCx _).obj M.I ⟶ directImageComplex I) (W : (EtaleSite.thickening f 0).Etale) :=
  (((sheafSections _ _).obj (op W)).mapHomologicalComplex (.up ℤ)).map g

end Coordinates

/-- Paper: Complete Proposition A.5.8.13, p. 553, clause 2. On each selected étale chart the
counit restriction from the derived direct image, after taking both precision limits, is the
Čech–Alexander comparison with `q-Ω_{R,g}`. The maps from the flag fibre to the global fibre
are induced by restriction to the distinguished sequences and the specified comparison roof.
The diagram is valid over every affine étale test object of each selected chart; on the chart
itself its coordinate identification is the one specified in `GlobalModel.chartIso`. -/
theorem qindexedGlobal_cechAlexander (hf : Smooth f) (M : GlobalModel f)
    (D : ResolutionData F M) (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
    (hO : IsPrecisionStructure D O) (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
    (r : (HomologicalComplex.single _ (.up ℤ) 0).obj O ⟶ I) (hr : QuasiIso r)
    (hI : I.IsKInjective) :
    ∃ (g : (hatCx _).obj M.I ⟶ directImageComplex I)
      (B : ∀ (u : F.κ) (V : (fibreSpec (F.chart u).R).AffineEtale), ChartComparison I u V),
      QuasiIso g ∧ (∀ W, QuasiIso (globalSectionMap M I g W)) ∧
      ∀ u : F.κ,
        let c := F.chart u
        let V := chartTerminal c
        let W := (chartGeom c).obj V
        let K := B u V
        ∃ (eG : DerivedCategory.Q.obj (limit (fibreDiagram I (atGeometry (gTotal F) W))) ⟶
              liftHatDerived.obj c.affineChart.object)
          (eF : DerivedCategory.Q.obj (limit (fibreDiagram I (atGeometry (fTotal F u) V))) ⟶
              liftHatDerived.obj c.affineChart.object),
          IsIso eG ∧ IsIso eF ∧
          DerivedCategory.Q.map (globalSectionMap M I g W) ≫
            DerivedCategory.Q.map K.projectionG ≫ eG = (coordinateIso M c).hom ∧
          eF = K.cechAlexander ≫ eG ∧
          DerivedCategory.Q.map (globalSectionMap M I g W) ≫
            DerivedCategory.Q.map K.projectionF ≫ eF = (coordinateIso M c).hom := by
  sorry

/-- Joint non-vacuity for clause 2 on the affine line over `S`: use a selected chart with at
least two presentation labels, a nonzero coefficient at the off-diagonal precision `(1,2)`,
and a nonzero derived flag limit with the indicated comparison in the chosen coordinates. -/
theorem qindexedGlobal_cechAlexander_witness :
    let f := Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (Fin 1) S)))
    ∃ (M : GlobalModel f) (F : ResolutionCover f) (D : ResolutionData F M)
      (O : Sheaf (precTopology F) (ModuleCat.{1} ShU))
      (I : CochainComplex (Sheaf (precTopology F) (ModuleCat.{1} ShU)) ℤ)
      (r : (HomologicalComplex.single _ (.up ℤ) 0).obj O ⟶ I)
      (g : (hatCx _).obj M.I ⟶ directImageComplex I)
      (B : ∀ (u : F.κ) (V : (fibreSpec (F.chart u).R).AffineEtale), ChartComparison I u V)
      (u : F.κ) (i : F.I u),
      Smooth f ∧ IsPrecisionStructure D O ∧ QuasiIso r ∧ I.IsKInjective ∧ QuasiIso g ∧
      (∀ W, QuasiIso (globalSectionMap M I g W)) ∧
      i ≠ (F.chart u).D.star ∧
      let c := F.chart u
      let V := chartTerminal c
      let W := (chartGeom c).obj V
      Nontrivial (O.obj.obj (op (ResObj.ch u (.F V ⟨0, fun _ ↦ i⟩), Precision.mk 1 2))) ∧
      ¬ IsZero (DerivedCategory.Q.obj (limit (fibreDiagram I (atGeometry (fTotal F u) V)))) ∧
      ∃ eF : DerivedCategory.Q.obj (limit (fibreDiagram I (atGeometry (fTotal F u) V))) ⟶
          liftHatDerived.obj c.affineChart.object,
        IsIso eF ∧ DerivedCategory.Q.map (globalSectionMap M I g W) ≫
          DerivedCategory.Q.map (B u V).projectionF ≫ eF = (coordinateIso M c).hom := by
  sorry

end Masullo.ADI.Globalization.ResolutionComparison
