module

public import Masullo.PartI.Chapter3.EtaleFrames.MultiplicativeBEDecalagePeriods
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Selection
import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison_Imports

/-!
# Fixed frames and the comparison with formal AΩ

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS §9, Theorem 9.4(iii)
and Proposition 9.14. We distinguish the map to pro-étale sections
from the map induced by sheafification on the formal Zariski site.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber
open Analytification AnalyticSite ProEtale Stacks.DerivedFunctor Masullo.ADI.Scholze
open KummerTorus EtaleKummerTower EnlargedKummer
open AlgebraicGeometry (Scheme Spec)
open scoped TensorProduct NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Rigid

open PreAdicSpace AOmega.Specialization

private def openIso {X Y : AdicSpace.{0}} (f : X.obj ⟶ Y.obj)
    (hf : IsOpenImmersion f) (h : Function.Surjective f.base) : X ≅ Y := by
  let e : Y.obj ⟶ Y.obj := 𝟙 _
  have he : Set.range e.base ⊆ Set.range f.base := fun y _ => h y
  let g := IsOpenImmersion.lift f (𝟙 Y.obj) he
  have hg : g ≫ f = 𝟙 _ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨ObjectProperty.homMk f, ObjectProperty.homMk g,
    ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ hg⟩
  change f ≫ g = 𝟙 _
  rw [← cancel_mono f, Category.assoc, hg, Category.comp_id, Category.id_comp]

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}

/-- Change the cover of a fixed integral model by the formal map of its identity. -/
@[expose] def rigidChange (D E : ModelCover p) : D.rigid ≅ E.rigid :=
  Atlas.comparison (formalCovered D E (𝟙 Y) (Category.id_comp p))
    (formalCovered E D (𝟙 Y) (Category.id_comp p))

variable (E : smoothZ.FullSubcategory)
local notation "O" => 𝒪[Cyclo.C c]
local notation "coord" => Period.coordinates c E

/-- Choose the algebraic presentation used by the period coordinates.
This makes both identifications of the unit ball available on the same chart. -/
private def periodOpen : ModelOpen (frameModelMap E c) where
  R := O ⊗[ℤ] E.obj
  j := 𝟙 _
  base_eq := Category.id_comp _
  π := l.val
  hπ := by rw [Subring.coe_natCast]; exact Period.pseudo c
  A := (coord).D
  loc := by rw [map_natCast]; infer_instance
  P := (coord).P
  M := by rw [map_natCast]; exact (coord).M

private def coordinateModel : ModelCover (frameModelMap E c) where
  I := Unit
  U _ := periodOpen c E
  cover y := ⟨(), y, rfl⟩

private def periodChartIso : ((coord).P.chart 0).space ≅ (coordinateModel c E).rigid :=
  (periodOpen c E).chartIso ≪≫
    openIso (X := ((periodOpen c E).domain .formal).space) (Y := (coordinateModel c E).rigid)
      (inclusion (coordinateModel c E) ()) (inclusion_open _ _) (fun y => by
        obtain ⟨⟨⟩, hy⟩ := ((coordinateModel c E).atlas .formal).cover y
        exact hy)

private def coordinateIso : (coordinateModel c E).rigid ≅ affineGeneric c E :=
  (periodChartIso c E).symm ≪≫ (coord).iso

/-- Paper: Complete I.3.5.3.1, p. 102. Identify the glued formal fibre of
the smooth affine model with the affinoid of the p-completed tensor product. -/
def smoothModelRigidIso : (smoothModel c E).rigid ≅ affineGeneric c E :=
  rigidChange c (smoothModel c E) (coordinateModel c E) ≪≫ coordinateIso c E

/-- Integral scalars on the generic affinoid, obtained from the period chart. -/
def affineGenericScalars : O →+* adicPlus.obj (op (affineGeneric c E)) :=
  (adicPlus.map (coordinateIso c E).inv.op).hom.comp (scalars (coordinateModel c E))

theorem smoothModelRigidIso_scalars :
    (adicPlus.map (smoothModelRigidIso c E).hom.op).hom.comp (affineGenericScalars c E) =
      scalars (smoothModel c E) := by
  erw [affineGenericScalars, ← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Functor.map_comp,
    ← op_comp, smoothModelRigidIso, Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact PullbackClosure.formalMap_scalars c (smoothModel c E) (coordinateModel c E)
    (𝟙 _) (Category.id_comp _)

/-- The scalar map agrees with projection through the chosen affine chart. -/
theorem affineGenericScalars_coordinate :
    affineGenericScalars c E =
      (adicPlus.map (((coord).iso.inv ≫ (coord).P.incl 0) ≫ (coord).P.projection).op).hom.comp
        (groundScalars c.C) := by
  have he : (periodChartIso c E).hom ≫ rigidBase (coordinateModel c E) =
      (coord).P.incl 0 ≫ (coord).P.projection := by
    let U := periodOpen c E
    apply ObjectProperty.hom_ext
    change (U.chartIso.hom.hom ≫ inclusion (coordinateModel c E) ()) ≫
      (rigidBase (coordinateModel c E)).hom = (U.P.incl 0 ≫ U.P.projection).hom
    erw [Category.assoc, rigidBase_chart, chartBase_def]
    exact congrArg (fun r : (U.P.chart 0).space ⟶ (ground c.C).space => r.hom) (U.chartIso.hom_inv_id_assoc (U.P.incl 0 ≫ U.P.projection))
  erw [affineGenericScalars, scalars_eq, ← RingHom.comp_assoc, ← CommRingCat.hom_comp,
    ← Functor.map_comp, ← op_comp, coordinateIso, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, he, Category.assoc]
  rfl

variable {E} {B : smoothZ.FullSubcategory} (u : E ⟶ B)

local notation "X₀" => Period.coordinates c E
local notation "X₁" => Period.coordinates c B

private theorem boundedAlong :
    ((periodOpen c B).window .formal).patch.Along ((periodOpen c E).window .formal).patch
      (smoothModelMap c u) (periodOpen c B).chartIso.hom.hom
      (((X₀).boundedMap (X₁) u ≫ (periodOpen c E).chartIso.hom).hom) := by
  apply Patch.Along.of_eq (B := (X₁).P.chart 0)
  let v := (X₀).boundedMap (X₁) u
  let i := (periodOpen c E).chartIso
  let j := (periodOpen c B).chartIso
  change (Analytification.sp ((X₁).P.eval 0 (j.hom ≫ j.inv)) ≫ Analytification.sp (algebraMap (O ⊗[ℤ] B.obj) (X₁).D) ≫
      𝟙 _) ≫ smoothModelMap c u =
    Analytification.sp ((X₀).P.eval 0 ((v ≫ i.hom) ≫ i.inv)) ≫ Analytification.sp (algebraMap (O ⊗[ℤ] E.obj) (X₀).D) ≫ 𝟙 _
  have hv := congrArg ((X₀).P.functions (B := (X₁).P.chart 0)) ((X₀).boundedMap_incl (X₁) u)
  rw [Presentation.functions_incl, Presentation.functions_map, Presentation.functions_chart] at hv
  erw [j.hom_inv_id, Presentation.eval_id, Category.assoc v, i.hom_inv_id,
    Category.comp_id, Category.comp_id, Category.comp_id, hv, smoothModelMap,
    Category.assoc, ← sp_comp, ← sp_comp, ← sp_comp]
  apply congrArg Analytification.sp
  exact RingHom.ext fun z => congrArg ((X₁).P.point 0) (((X₀).genericMap_apply (X₁) u z).symm)

private theorem periodChart_natural :
    (periodChartIso c B).hom ≫
      formalMap (coordinateModel c B) (coordinateModel c E) _ (smoothModelMap_over c u) =
    (X₀).boundedMap (X₁) u ≫ (periodChartIso c E).hom := by
  have h := (formalCovered (coordinateModel c B) (coordinateModel c E) _
    (smoothModelMap_over c u)).over.restrict (i := ()) (j := ()) ((X₁).P.chart 0).space.property
      (boundedAlong c u)
  apply ObjectProperty.hom_ext
  erw [← Category.assoc, ObjectProperty.FullSubcategory.comp_hom, Category.assoc] at h
  erw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ← Category.assoc]
  exact h

private theorem coordinateIso_natural :
    formalMap (coordinateModel c B) (coordinateModel c E) _ (smoothModelMap_over c u) ≫
      (coordinateIso c E).hom =
    (coordinateIso c B).hom ≫ affineGenericMap c u := by
  rw [← cancel_epi (periodChartIso c B).hom, ← Category.assoc, periodChart_natural]
  change (_ ≫ (periodChartIso c E).hom) ≫ (periodChartIso c E).inv ≫ (X₀).iso.hom =
    (periodChartIso c B).hom ≫ ((periodChartIso c B).inv ≫ (X₁).iso.hom) ≫ _
  erw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc (periodChartIso c B).inv,
    Iso.hom_inv_id_assoc]
  exact ((X₀).natural (X₁) u).symm

/-- The rigid comparison intertwines all smooth algebra maps, in particular
the maps to principal opens. -/
theorem smoothModelRigidIso_natural :
    smoothFormalMap c u ≫ (smoothModelRigidIso c E).hom =
      (smoothModelRigidIso c B).hom ≫ affineGenericMap c u := by
  have h : smoothFormalMap c u ≫ (rigidChange c (smoothModel c E) (coordinateModel c E)).hom =
      (rigidChange c (smoothModel c B) (coordinateModel c B)).hom ≫
        formalMap (coordinateModel c B) (coordinateModel c E) _ (smoothModelMap_over c u) :=
    Atlas.comparison_natural _ _ _ _ (formalCovered _ _ _ (smoothModelMap_over c u))
      (formalCovered _ _ _ (smoothModelMap_over c u))
  change _ ≫ (rigidChange c (smoothModel c E) (coordinateModel c E)).hom ≫
      (coordinateIso c E).hom =
    ((rigidChange c (smoothModel c B) (coordinateModel c B)).hom ≫ (coordinateIso c B).hom) ≫ _
  erw [← Category.assoc, h, Category.assoc, Category.assoc, coordinateIso_natural]
  rfl

theorem affineGenericScalars_natural :
    (adicPlus.map (affineGenericMap c u).op).hom.comp (affineGenericScalars c E) =
      affineGenericScalars c B := by
  apply RingHom.ext
  intro x
  apply (ConcreteCategory.bijective_of_isIso
    (adicPlus.map (smoothModelRigidIso c B).hom.op)).injective
  have h := PullbackClosure.formalMap_scalars c (smoothModel c B) (smoothModel c E) _
    (smoothModelMap_over c u)
  rw [← smoothModelRigidIso_scalars c B, ← smoothModelRigidIso_scalars c E] at h
  erw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Functor.map_comp,
    ← op_comp, ← smoothFormalMap, smoothModelRigidIso_natural] at h
  exact DFunLike.congr_fun h x

/-- A principal open in the smooth affine model restricts to an open
immersion of the glued rigid fibres. -/
theorem smoothFormalMap_toAway_open (a : E.obj) :
    PreAdicSpace.IsOpenImmersion (smoothFormalMap c (affineGeneric.toAway E a)).hom := by
  let v := affineGeneric.toAway E a
  have h : smoothFormalMap c v = (smoothModelRigidIso c _).hom ≫
      affineGenericMap c v ≫ (smoothModelRigidIso c E).inv := by
    rw [← Category.assoc, ← smoothModelRigidIso_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [h]
  have : PreAdicSpace.IsOpenImmersion (affineGenericMap c v).hom :=
    affineGeneric.isOpenImmersion_toAway c E a
  infer_instance

end Rigid

section Nerve

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
    {X : C} {Y : (objects S).FullSubcategory} {f : Y ⟶ (ν S).obj X}
    {V : Stages Y.obj ℕᵒᵖ} {a : V.F ⟶ (baseStages X).F}
    (P : ∀ k, PowerPresentation S f V a k)

/-- Čech simplicial object associated to simultaneous presentations of the powers. -/
@[expose] def powerNerve : SimplicialObject (objects S).FullSubcategory where
  obj n := (P n.unop.len).Z
  map {n m} f := (P m.unop.len).select (P n.unop.len) f.unop.toOrderHom
  map_id n := by
    apply (P n.unop.len).power.ext
    intro i
    rw [PowerPresentation.select_proj, Category.id_comp]
    rfl
  map_comp {n m l} f g := by
    apply (P l.unop.len).power.ext
    intro i
    rw [PowerPresentation.select_proj, Category.assoc, PowerPresentation.select_proj,
      PowerPresentation.select_proj]
    rfl

private theorem powerNerve_proj {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (i : Fin (m.unop.len+1)) :
    (powerNerve P).map f ≫ (P m.unop.len).proj i =
      (P n.unop.len).proj (f.unop.toOrderHom i) :=
  PowerPresentation.select_proj _ _ _ i

end Nerve

section Kummer

private def invertEquiv (p : ℕ) {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    GenericRing p A ≃+* GenericRing p B := by
  refine RingEquiv.ofRingHom (localMap p _ _ e.toRingHom) (localMap p _ _ e.symm.toRingHom)
    (generic_ext p fun x => ?_) (generic_ext p fun x => ?_)
  · rw [RingHom.comp_apply, localMap_apply, localMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap B _) (e.apply_symm_apply x)
  · rw [RingHom.comp_apply, localMap_apply, localMap_apply, RingHom.id_apply]
    exact congrArg (algebraMap A _) (e.symm_apply_apply x)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "K" n:max => Kn(q, c, b, U, n)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)

/-- Scalar map from the coordinate ring of the generic fibre to the nth cover. -/
def frameMap (n : ℕ) : (affineChart c E).R →+* K n :=
  (localMap q (GenericRing q A) (K n) (base c b U n)).comp
    (invertEquiv q (EnlargedKummer.formalEquiv c F).symm).toRingHom

/-- The structural homomorphism on the formal model inside the generic limit. -/
theorem frameMap_model (n : ℕ) (x : Model) :
    intoK c b U n (frameMap c F n (algebraMap Model (GenericRing q Model) x)) =
      algebraMap A (GenericLimit c b U) ((EnlargedKummer.formalEquiv c F).symm x) := by
  change intoK c b U n (localMap q (GenericRing q A) (K n) (base c b U n)
    (localMap q (GenericRing q Model) (GenericRing q A) (EnlargedKummer.formalEquiv c F).symm.toRingHom
      (algebraMap Model _ x))) = _
  rw [localMap_apply, localMap_apply, ← modelToK_apply, modelToK_base]
  rfl

theorem frameMap_finiteEtale (n : ℕ) : (frameMap c F n).Finite ∧ (frameMap c F n).Etale :=
  let e := invertEquiv q (EnlargedKummer.formalEquiv c F).symm
  let h := generic_finiteEtale c b U n
  ⟨h.1.comp e.finite, RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective e.bijective) h.2⟩

theorem frameMap_faithfullyFlat (n : ℕ) : (frameMap c F n).FaithfullyFlat :=
  RingHom.FaithfullyFlat.stableUnderComposition _ _
    (.of_bijective (invertEquiv q (EnlargedKummer.formalEquiv c F).symm).bijective)
    (kummerBase_faithfullyFlat c b U n)

theorem frameMap_transition {m n : ℕ} (h : m ≤ n) :
    (transitionK c b U m n h).comp (frameMap c F m) = frameMap c F n := by
  erw [frameMap, ← RingHom.comp_assoc, transitionK_base c b U h]
  rfl

/-- The normalized finite analytic chart, including its projection to the base. -/
def frameModel (n : ℕ) : FiniteModel (affineChart c E) (frameMap c F n) :=
  letI : IsStronglyNoetherian (affineChart c E).R :=
    inferInstanceAs (IsStronglyNoetherian (GenericRing q Model))
  FiniteModel.realize _ (frameMap_finiteEtale c F n)

/-- The fixed-frame Kummer diagram on the small analytic étale site. -/
@[expose] def frameTower : ℕᵒᵖ ⥤ AnalyticEtale (affineGeneric c E) where
  obj n := (frameModel c F n.unop).obj
  map {n m} f := (frameModel c F m.unop).arrow (frameModel c F n.unop)
    (transitionK c b U _ _ (leOfHom f.unop)) (frameMap_transition c F _)
  map_id n := realize_id (frameModel c F n.unop) (transitionK c b U _ _ le_rfl)
    (frameMap_transition c F _) (RingHom.ext fun x => (directed c b U).map_self x)
  map_comp {n m l} f g := realize_comp (frameModel c F l.unop) (frameModel c F m.unop)
    (frameModel c F n.unop) (transitionK c b U _ _ (leOfHom g.unop))
    (transitionK c b U _ _ (leOfHom f.unop)) (transitionK c b U _ _ (leOfHom (f ≫ g).unop))
    (frameMap_transition c F _) (frameMap_transition c F _) (frameMap_transition c F _)
    (RingHom.ext fun x => ((directed c b U).map_map (leOfHom g.unop) (leOfHom f.unop) x).symm)

/-- Paper: Complete, I.3.5.3.1, p. 102. The Kummer charts with global functions,
finite étale morphisms of Huber pairs and surjections on valuations. -/
@[expose] def frameCharts :
    KummerCharts c b U
      (ProEtale.analyticData (affineGeneric c E) (affineGeneric_isLocallyNoetherianAnalytic c E))
      (frameTower c F) (analyticFunctions (affineGeneric c E)) where
  sections := NatIso.ofComponents (fun n => (frameModel c F n).functionsIso)
    (fun {m n} f => (frameModel c F m).functions_naturality (frameModel c F n)
      (transitionK c b U m n (leOfHom f)) (frameMap_transition c F _))
  criterion {m n} f _ _ := affinoidFiniteEtale_of_chart
    ((frameModel c F m).arrow_finite (frameModel c F n) f)
  surjective n := (frameModel c F n).arrow_surj (frameModel c F (n+1))
    (transitionK c b U _ _ n.le_succ) (frameMap_transition c F _) (kummerStep_faithfullyFlat c b U n)

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "S" => ProEtale.analyticData X hn

theorem frameStep (n : ℕ) :
    (S).transition ((frameTower c F).map (homOfLE n.le_succ).op) :=
  kummer_transitions c b U S _ _ (frameCharts c F) n

/-- The pro-étale object presented by the normalized finite Kummer levels. -/
@[expose] def frameObject :
    AnalyticProEtale (affineGeneric c E) (affineGeneric_isLocallyNoetherianAnalytic c E) :=
  ofTower S (frameTower c F) (sequence_transitions S _ (frameStep c F))

/-- Map from the zeroth normalized finite cover to the terminal étale object. -/
@[expose] def frameBaseMap : (frameTower c F).obj (op 0) ⟶ AnalyticEtale.base hn :=
  AnalyticEtale.homMk (frameModel c F 0).π (Category.comp_id _)

/-- The map from the Kummer pro-object to the actual generic fibre. -/
@[expose] def frameCover : frameObject c F ⟶ (ν_X X hn).obj (AnalyticEtale.base hn) :=
  sequenceProjection S (frameTower c F) (frameStep c F) ≫ (ν S).map (frameBaseMap c F)

/-- Paper: Complete, I.3.5.3.1, p. 102. The fixed-frame tower covers the affine
generic fibre in its analytic pro-étale topology. -/
theorem frameCover_mem :
    Sieve.generate (Presieve.singleton (frameCover c F)) ∈
      ProEtale.analyticTopology X hn ((ν_X X hn).obj (AnalyticEtale.base hn)) :=
  letI := AnalyticEtale.finiteLimits hn
  sequence_cover_base S (frameTower c F) (frameStep c F) (frameBaseMap c F)
    (AnalyticEtale.etale_map hn _) ((frameModel c F 0).π_surj (frameMap_faithfullyFlat c F 0))

theorem frameCover_isProEtale : IsProEtale S (frameCover c F).hom := by
  have h := affineGeneric_isLocallyNoetherianAnalytic c E
  have := AnalyticEtale.finiteLimits h
  exact (IsProEtale S).comp_mem (towerProjection (frameTower c F))
    ((constPro _).map (frameBaseMap c F))
    (projection_isProEtale (frameTower c F) S (sequence_transitions S _ (frameStep c F)))
    (const_isProEtale S (AnalyticEtale.etale_map h (frameBaseMap c F)))

local notation "V" => frameTower c F
local instance framePowerLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

/-- Finite structural projections to the affine generic fibre. -/
@[expose] def frameLegs : (V) ⟶ (baseStages (AnalyticEtale.base hn)).F where
  app _ := (AnalyticEtale.baseIsTerminal hn).from _
  naturality _ _ _ := (AnalyticEtale.baseIsTerminal hn).hom_ext _ _

theorem frameLegs_represents :
    (sequenceStages V).Represents (baseStages (AnalyticEtale.base hn))
      (frameCover c F).hom (frameLegs c F) := by
  intro i
  let t := (homOfLE (Nat.zero_le i.unop)).op
  have h := (Cone.mk _ (sequenceStages V).π).w t
  have e : (frameLegs c F).app i = (V).map t ≫ frameBaseMap c F :=
    (AnalyticEtale.baseIsTerminal hn).hom_ext _ _
  change (towerProjection V ≫ (constPro _).map (frameBaseMap c F)) ≫ 𝟙 _ = _
  erw [Category.comp_id, e, Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ (constPro _).map (frameBaseMap c F)) h.symm

/-- Paper: Complete I.3.5.3.1, p. 102. Every self-fibre power in the
analytic pro-étale site is presented by the self-fibre powers of the
finite analytic levels, with their actual projections. -/
def frameFibrePowers (k : ℕ) :
    PowerPresentation S (frameCover c F) (sequenceStages V) (frameLegs c F) k :=
  (simultaneousPowers S (frameCover c F) (sequenceStages V)
    (frameLegs c F) (analyticFibreProducts X hn) (frameCover_isProEtale c F)
    (frameLegs_represents c F) (AnalyticEtale.baseIsTerminal hn) k).some

local notation "P" k:max => frameFibrePowers c F k

/-- The Čech nerve of the fixed-frame pro-étale cover. All simplicial operators
are induced by the same vertex selections on the finite stages. -/
@[expose] def frameNerve : SimplicialObject (AnalyticProEtale X hn) :=
  powerNerve (frameFibrePowers c F)

theorem frameNerve_proj {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (i : Fin (m.unop.len+1)) :
    (frameNerve c F).map f ≫ (P m.unop.len).proj i =
      (P n.unop.len).proj (f.unop.toOrderHom i) :=
  powerNerve_proj (frameFibrePowers c F) f i

end Kummer

section Lift

open DerivedCategory Masullo.Complete.EInfinity.BEDecalage

variable {R : Type} [CommRing R] (x : R)

/-- The canonical comparison on small complexes. The resolution counit
identifies the two décalages with the pair model, which commutes with lift. -/
private def liftPairs (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    (largeModD R).obj (Q.obj ((leta x).obj K)) ≅
      (moduleLEta (largeUp R x)).obj ((largeModD R).obj (Q.obj K)) :=
  (largeModD R).mapIso ((moduleLEtaResolve x).app K ≪≫ (moduleLEtaFactors x).app K) ≪≫
    (largeMod R).mapDerivedCategoryFactors.app ((etaComplex x).obj K) ≪≫
    Q.mapIso ((enlargeEtaIso x).app K) ≪≫
    ((moduleLEtaFactors (largeUp R x)).app ((enlarge R).obj K)).symm ≪≫
    (moduleLEta (largeUp R x)).mapIso ((largeMod R).mapDerivedCategoryFactors.app K).symm

private def liftLower (R : Type) [CommRing R] :
    largeModD R ⋙ (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory ≅
      (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso (largeMod R) (ModuleCat.restrictScalars.{1} (largeUp R))

/-- Derived décalage commutes with raising the module universe. -/
def liftDecalage (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj (Q.obj ((leta x).obj K)) ≅
      (largeModuleLEta R x).obj ((ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory.obj
        (Q.obj K)) :=
  ((liftLower R).app (Q.obj ((leta x).obj K))).symm ≪≫
    (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory.mapIso (liftPairs x K) ≪≫
    ((largeModuleLEtaIso R (largeUp R x)).app ((largeModD R).obj (Q.obj K))).symm ≪≫
    (largeModuleLEta R x).mapIso ((liftLower R).app (Q.obj K))


/-- The canonical comparison with the pair model on lifted complexes. -/
def pairsViaLarge (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    (largeModD R).obj (Q.obj ((leta x).obj K)) ≅
      (moduleLEta (largeUp R x)).obj ((largeModD R).obj (Q.obj K)) :=
  liftPairs x K

theorem pairsViaLarge_hom (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    (pairsViaLarge x K).hom =
      (largeModD R).map ((moduleLEtaResolve x ≪≫ moduleLEtaFactors x).hom.app K) ≫
      (largeMod R).mapDerivedCategoryFactors.hom.app ((etaComplex x).obj K) ≫
      Q.map ((enlargeEtaIso x).hom.app K) ≫
      (moduleLEtaFactors (largeUp R x)).inv.app ((enlarge R).obj K) ≫
      (moduleLEta (largeUp R x)).map ((largeMod R).mapDerivedCategoryFactors.inv.app K) := by
  rfl

/-- Restrict scalars after lifting a small complex. -/
def cancelLift (R : Type) [CommRing R] :
    largeModD R ⋙ (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory ≅
      (ModuleCat.uliftFunctor.{1,0} R).mapDerivedCategory :=
  liftLower R

/-- The normalization used by the pair comparison is the canonical composition
isomorphism of derived scalar-change functors. -/
theorem cancelLift_eq (S : Type) [CommRing S] :
    cancelLift S = Functor.mapDerivedCategoryCompIso (largeMod S)
      (ModuleCat.restrictScalars.{1} (largeUp S)) := by
  rfl

theorem liftDecalage_hom (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    (liftDecalage x K).hom =
      (cancelLift R).inv.app (Q.obj ((leta x).obj K)) ≫
      (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory.map (pairsViaLarge x K).hom ≫
      (largeModuleLEtaIso R (largeUp R x)).inv.app ((largeModD R).obj (Q.obj K)) ≫
      (largeModuleLEta R x).map ((cancelLift R).hom.app (Q.obj K)) := by
  rfl

end Lift

section Framed

open DerivedCategory FixedAssembly

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)

local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "ι₊" => ComplexShape.embeddingUpNat

/-- Paper: Complete I.3.5.3.1, p. 102. Lift the completed Jackson model of
qΩ to the universe of sheaf cohomology. -/
@[expose] def framedQOmega : DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory.obj
    (Q.obj ((completedQOmega c F).extend ι₊))

variable [Fact ¬IsUnit (l.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]

/-- Continuous cochains on the fixed Kummer tower, before décalage. -/
@[expose] def frameCochains : DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory.obj
    (Q.obj ((continuousCochains c b U).extend ι₊))

/-- Continuous décalage on that same tower. -/
@[expose] def frameDecalage : DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory.obj
    (Q.obj (continuousDecalage c b U))

local notation "D" => smoothModel c E
local notation "L" => largeModuleLEta (Ainf c) (ULift.down (periodMu c))

/-- Identify the fixed-frame source with décalage after the universe lift. -/
def frameDecalageIso : frameDecalage c E F ≅ (L).obj (frameCochains c E F) :=
  liftDecalage (periodMu c).down ((continuousCochains c b U).extend ι₊)

theorem frameDecalageIso_hom :
    (frameDecalageIso c E F).hom =
      (liftDecalage (periodMu c).down ((continuousCochains c b U).extend ι₊)).hom := by
  rfl

/-- Paper: BMS Proposition 9.14, pp. 77–78. Leg one applied to a
Čech-to-derived-sections morphism before décalage. -/
@[expose] def frameToProEtale (g : frameCochains c E F ⟶ formalProEtaleSections c D) :
    frameDecalage c E F ⟶ (L).obj (formalProEtaleSections c D) :=
  (frameDecalageIso c E F).hom ≫ (L).map g

/-- Paper: BMS Theorem 9.4(iii), p. 70. The two legs of the local map
for the supplied Čech-to-derived-sections morphism. -/
@[expose] def fixedFrameToFormalSections
    (g : frameCochains c E F ⟶ formalProEtaleSections c D) :
    frameDecalage c E F ⟶ formalSections c D :=
  frameToProEtale c E F g ≫ proEtaleToFormalSections c D

/-- Paper: Complete I.3.5.3.1, p. 102. Precompose the two legs with the
named completed qΩ map to the continuous tower. -/
@[expose] def framedComparison (g : frameCochains c E F ⟶ formalProEtaleSections c D) :
    framedQOmega c E F ⟶ formalSections c D :=
  (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory.map (qOmegaToTower c F) ≫
    fixedFrameToFormalSections c E F g

theorem framedComparison_isIso (g : frameCochains c E F ⟶ formalProEtaleSections c D)
    (h : IsIso (fixedFrameToFormalSections c E F g)) :
    IsIso (framedComparison c E F g) := by
  let G := (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory
  have hG : IsIso (G.map (qOmegaToTower c F)) :=
    @Functor.map_isIso _ _ _ _ _ _ G _ (qOmegaToTower_isIso c F)
  exact (isIso_comp_left_iff (G.map (qOmegaToTower c F)) _).mpr h

theorem framedComparison_isIso_of_legs (g : frameCochains c E F ⟶ formalProEtaleSections c D)
    (h : IsIso ((L).map g)) (k : IsIso (proEtaleToFormalSections c D)) :
    IsIso (framedComparison c E F g) := by
  apply framedComparison_isIso
  unfold fixedFrameToFormalSections frameToProEtale
  infer_instance

end Framed

section Empty

open DerivedCategory FixedAssembly
variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)

local notation "Z" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "D" => smoothModel c E
local notation "ι₊" => ComplexShape.embeddingUpNat

/-- The iterated completed Jackson model vanishes on the zero branch, before
any Kummer cover or nonunit witness is chosen. -/
theorem framedQOmega_zero [Subsingleton Z] : IsZero (framedQOmega c E F) := by
  have hz : IsZero (JacksonLog.periodJackson c F) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro n
    have := JacksonLog.zeroTerms c F (inferInstance : Subsingleton Z) n
    exact (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _
  have hc := hz.of_iso (completionComparison c F).symm
  exact (ModuleCat.uliftFunctor.{1,0} (Ainf c)).mapDerivedCategory.map_isZero
    (Q.map_isZero ((ComplexShape.Embedding.extendFunctor ι₊ _).map_isZero hc))

/-- The unique map on the zero branch uses the zero comparison on the
actual q-site and requires no tilt of a zero ring. -/
def emptyComparison [Subsingleton Z] : framedQOmega c E F ⟶ formalSections c D :=
  ((framedQOmega_zero c E F).iso (zeroModel_qSections (.period c) E)).hom ≫
    (zeroComparison c E D).hom

theorem emptyComparison_isIso [Subsingleton Z] : IsIso (emptyComparison c E F) := by
  let i := (framedQOmega_zero c E F).iso (zeroModel_qSections (.period c) E)
  have hj := zeroComparison_isIso c E D (zeroComparison c E D).hom
  exact (i ≪≫ (@asIso _ _ _ _ _ hj)).isIso_hom

end Empty

section AllFrames

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
local notation "Z" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) E)
local notation "D" => smoothModel c E
local notation "T" => Completed c (EnlargedKummer.coeff c F) (frameUnits c F)

/-- Paper: Complete I.3.5.3.1, p. 102. Use the specified Čech arrow where
the tower admits the nonunit witness and the unique map on empty models. -/
def comparison
    (g : ∀ [Fact ¬IsUnit (l.val : T)], frameCochains c E F ⟶ formalProEtaleSections c D) :
    framedQOmega c E F ⟶ formalSections c D := by
  classical
  exact if h : Subsingleton Z then emptyComparison c E F else
    have : Nontrivial Z := not_subsingleton_iff_nontrivial.mp h
    have := frameModelNonunit c E F
    framedComparison c E F g

theorem comparison_isIso
    (g : ∀ [Fact ¬IsUnit (l.val : T)], frameCochains c E F ⟶ formalProEtaleSections c D)
    (h : ∀ [Fact ¬IsUnit (l.val : T)], IsIso (fixedFrameToFormalSections c E F g)) :
    IsIso (comparison c E F g) := by
  unfold comparison
  split
  · exact emptyComparison_isIso c E F
  · rename_i hn
    have : Nontrivial Z := not_subsingleton_iff_nontrivial.mp hn
    have := frameModelNonunit c E F
    exact framedComparison_isIso c E F g h

end AllFrames

section Normalized

open Masullo.Complete.EInfinity.BEPeriods Masullo.Foundations.ChartSite DerivedCategory

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
    (s t : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
    [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F t))]
    [d : SmallEnvelopes (.period c) E (framePolynomial (.period c) F)]

local notation "B" => QBase.period c
local notation "W" => Ainf c
local notation "P" => framePolynomial (QBase.period c) F

/-- Paper: Complete I.3.5.3.1, p. 102. Normalize the actual q-site augmentation
and apply the envelope evaluations before décalage. -/
@[expose] def qToNormalized :
    (qSections B).obj E ⟶ (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.obj (Q.obj (wittBE c F s).X) :=
  smallRes B E P ≫ (nerveTotalIso W).inv.app (smallNerve B E P) ≫
    (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map (Q.map (comparisonBE c F s).map)

theorem qToNormalized_fac :
    qToNormalized c F s ≫ (nerveTotalIso W).hom.app (wittCech c F s) = qToWittCech c F s := by
  erw [qToNormalized, Category.assoc, Category.assoc]
  exact comparisonBE_fromQ c F s

private theorem normalize_natural {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) {a b : C} (f : a ⟶ b) {X : D}
    (u : X ⟶ F.obj a) (v : X ⟶ F.obj b) {i : X ⟶ G.obj a} {j : X ⟶ G.obj b}
    (hu : u ≫ e.hom.app a = i) (hv : v ≫ e.hom.app b = j) (h : i ≫ G.map f = j) :
    u ≫ F.map f = v := by
  rw [← cancel_mono (e.hom.app b), hv, Category.assoc, e.hom.naturality, ← Category.assoc, hu, h]

/-- Unit enlargement on the normalized homogeneous Witt complex preserves
the specified map from the q-site. -/
theorem qToNormalized_enlarge (h : s ≤ t) :
    qToNormalized c F s ≫
      (ModuleCat.uliftFunctor.{1,0} W).mapDerivedCategory.map (Q.map ((cochainsBE W).map (cechEnlargement c F s t h)).map) =
    qToNormalized c F t := by
  exact normalize_natural (nerveTotalIso W) (cechEnlargement c F s t h)
    (qToNormalized c F s) (qToNormalized c F t) (qToNormalized_fac c F s)
    (qToNormalized_fac c F t) (qToWittCech_enlarge c F s t h)

end Normalized

section Localizations

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

/-- On every smooth integral affine the framed comparison applies on a finite
principal cover and on every further principal restriction of each member.
In particular this includes every multiple intersection in the cover. -/
theorem comparison_isIso_locally
    (g : ∀ (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
      [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))],
        frameCochains c E F ⟶ formalProEtaleSections c (smoothModel c E))
    (h : ∀ (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj)
      [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))],
        IsIso (fixedFrameToFormalSections c E F (g E F)))
    (E : smoothZ.FullSubcategory) :
    ∃ K : VerySmallCover E, ∀ i : K.opens,
      IsIso (comparison c _ (K.frame i) (g _ (K.frame i))) ∧
        ∀ a : E.obj, IsIso (comparison c _ (K.refine i a) (g _ (K.refine i a))) := by
  obtain ⟨K⟩ := exists_verySmallCover E
  exact ⟨K, fun i => ⟨comparison_isIso c _ _ _ (h _ (K.frame i)),
    fun a => comparison_isIso c _ _ _ (h _ (K.refine i a))⟩⟩

end Localizations

section Reindexing

open TopRep Ideal Filter Topology JacksonLog FixedAssembly DerivedCategory

-- The cochain construction of ContinuousKoszulComparison is private there.
-- Here the source group is indexed by the frame itself, allowing repeated
-- labels, even if its finite set of units has smaller cardinality.
section Inflation

variable {k G H : Type} [CommRing k] [TopologicalSpace k] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  (X : TopRep.{0} k G) (Y : TopRep.{0} k H)

private def inflate (π : H →* G) (f : X.V →ₗ[k] Y.V)
    (hπ : Continuous π) (hf : Continuous f) (n : ℕ) :
    C(Fin n → G, X.V) →ₗ[k] C(Fin n → H, Y.V) where
  toFun x := ⟨fun u => f (x (π ∘ u)), hf.comp (x.continuous.comp
    (continuous_pi fun j => hπ.comp (continuous_apply j)))⟩
  map_add' x y := ContinuousMap.ext fun u => map_add f (x (π ∘ u)) (y (π ∘ u))
  map_smul' a x := ContinuousMap.ext fun u => map_smul f a (x (π ∘ u))

private def inflation (hx : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (hy : Continuous fun z : H × Y.V => Y.ρ z.1 z.2)
    (π : H →* G) (f : X.V →ₗ[k] Y.V) (hπ : Continuous π) (hf : Continuous f)
    (e : ∀ t x, f (X.ρ (π t) x) = Y.ρ t (f x)) :
    continuousInhomogeneousCochains X hx ⟶ continuousInhomogeneousCochains Y hy :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (inflate X Y π f hπ hf n)) (by
    intro n
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun u => ?_)
    change f (((continuousInhomogeneousCochains X hx).d n (n+1)).hom x (π ∘ u)) =
      ((continuousInhomogeneousCochains Y hy).d n (n+1)).hom (inflate X Y π f hπ hf n x) u
    rw [continuousInhomogeneousCochains_d_apply, continuousInhomogeneousCochains_d_apply,
      map_add, map_sum]
    congr 1
    · exact e _ _
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, ← Fin.comp_contractNth (· * ·) (· * ·) (map_mul π)]
      rfl)

end Inflation

attribute [local instance] scalarTopology scalarDiscrete

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "G" n:max => gamma q n O

section Reindex

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d e : ℕ} (U : Fin d → Aˣ) (V : Fin e → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)] [Fact ¬IsUnit (p.val : Completed c b V)]
  (j : Fin d → Fin e) (f : TowerMap c b U V)

local notation "W" x:max => WittVector q (PreTilt (Completed c b x) q)
local notation "Rep" x:max => kummerRepresentation c b x
local notation "w" => EtaleKummerTower.periodMap q (TowerMap.completed f)

private theorem projection_cont : Continuous (project c j) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun n => continuous_pi fun i => ?_
  simp only [Function.comp_def, project_apply]
  exact (continuous_apply (j i)).comp ((continuous_apply n).comp continuous_subtypeVal)

private theorem completed_cont :
    Continuous (show (Rep U).V → (Rep V).V from w) := by
  let : TopologicalSpace (ModP (Completed c b U) q) := ⊥
  let : DiscreteTopology (ModP (Completed c b U) q) := ⟨rfl⟩
  let : TopologicalSpace (ModP (Completed c b V) q) := ⊥
  let : DiscreteTopology (ModP (Completed c b V) q) := ⟨rfl⟩
  let R := fun x : W U => fun i l => PreTilt.coeff l (x.coeff i)
  have hr : Continuous (show (Rep U).V → _ from R) := continuous_induced_dom
  have eq : w = WittVector.map (PreTilt.map q f.completed) := by
    apply WittVector.ringHom_ext_teichmuller
    intro x
    rw [periodMap_teich, WittVector.map_teichmuller]
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun l => ?_
  change Continuous (fun x : (Rep U).V => PreTilt.coeff l ((w x).coeff i))
  have he (x : W U) : PreTilt.coeff l ((w x).coeff i) =
      ModP.map q f.completed (R x i l) := by
    rw [eq, WittVector.map_coeff, PreTilt.coeff_map]
  refine Continuous.congr (g := fun x : (Rep U).V => PreTilt.coeff l ((w x).coeff i))
    ((show Continuous (ModP.map q f.completed) from
       continuous_of_discreteTopology).comp ((continuous_apply l).comp
         ((continuous_apply i).comp hr))) (fun x => (he x).symm)

end Reindex

variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" x:max => periodUnits c F x
local notation "W" x:max => WittVector q (PreTilt (Completed c b x) q)
local notation "Rep" x:max => kummerRepresentation c b x

/-- The scalar and transition equations for enlargement, from the Kummer tower. -/
def formulas : WittFormulas c F where
  scalars s := towerScalars_eq c b (V s)
  enlarge s t _ _ h := enlargeWitt_eq c F s t h

variable (s t : Set.Ici (F.completedUnits (.period c)))
  [hf : Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F t))]

local notation "π" x:max => EnlargedKummer.reindex c b U (V x) _ (periodUnits_frame c F x)

theorem reindexWitt_enlarge (h : s ≤ t) :
    (enlargeWitt c F s t h).comp (reindexWitt c F s) = reindexWitt c F t := by
  have e : (EnlargedKummer.enlarge c F s t h).comp (π s) = π t := by
    apply TowerMap.ext_roots
    intro n i
    rw [EnlargedKummer.enlarge_eq, TowerMap.comp_apply, reindex_root, reindex_root, reindex_root]
    exact congrArg (unitRoot c b (V t) n) (congrFun (slots_frame c F s t h) i)
  rw [enlargeWitt_eq, reindexWitt, reindexWitt, ← EtaleKummerTower.periodMap_comp]
  apply congrArg (EtaleKummerTower.periodMap q)
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, ← TowerMap.completed_comp, e]

private def frameLinear : (Rep U).V →ₗ[W₀] (Rep (V s)).V where
  toFun := reindexWitt c F s
  map_add' := map_add _
  map_smul' a x := by
    change reindexWitt c F s (towerScalars c b U a * (show W U from x)) =
      towerScalars c b (V s) a * reindexWitt c F s x
    rw [map_mul, reindexWitt_scalars]

/-- Inflation from the coordinate tower to the tower for any enlarged unit list. -/
def frameInflate : continuousCochains c b U ⟶ continuousCochains c b (V s) :=
  inflation (Rep U) (Rep (V s)) (jointAction c b U) (jointAction c b (V s))
    (project c (frameSlots c F s)) (frameLinear c F s) (projection_cont c _)
    (completed_cont c b U (V s) (π s)) (fun u x => reindexWitt_action c F s u x)

theorem frameInflate_apply (n : ℕ)
    (x : C(Fin n → G (F.d), (Rep U).V)) (u : Fin n → G (s.val.card)) :
    (show C(Fin n → G (s.val.card), (Rep (V s)).V) from
      ((frameInflate c F s).f n).hom x) u =
    reindexWitt c F s (x (project c (frameSlots c F s) ∘ u)) := by rfl

theorem frameInflate_enlarge (h : s ≤ t) :
    frameInflate c F s ≫ enlargeCochains c F (formulas c F) s t h = frameInflate c F t := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun x => ContinuousMap.ext fun u => ?_)
  refine (enlargeCochains_apply c F (formulas c F) s t h n
    (((frameInflate c F s).f n).hom x) u).trans ?_
  refine (congrArg (enlargeWitt c F s t h)
    (frameInflate_apply c F s n x (project c (slots (s := s.val) (t := t.val) h) ∘ u))).trans ?_
  refine (DFunLike.congr_fun (reindexWitt_enlarge c F s t h) _).trans ?_
  refine Eq.trans ?_ (frameInflate_apply c F t n x u).symm
  apply congrArg (reindexWitt c F t)
  apply congrArg (fun z => (show C(Fin n → G (F.d), (Rep U).V) from x) z)
  funext i
  apply Subtype.ext
  funext m j
  simp only [Function.comp_apply, project_apply]
  exact congrArg ((u i).val m) (congrFun (slots_frame c F s t h) j)

/-- Paper: Complete I.3.5.3.1, p. 102. The specified Jackson comparison
followed by inflation on the actual continuous complex and décalage. -/
@[expose] def qOmegaToEnlarged :
    Q.obj ((completedQOmega c F).extend ComplexShape.embeddingUpNat) ⟶
      Q.obj (continuousDecalage c b (V s)) :=
  qOmegaToTower c F ≫ (PeriodChart.decalage (.period c) ⋙ Q).map (frameInflate c F s)

theorem qOmegaToEnlarged_enlarge (h : s ≤ t) :
    qOmegaToEnlarged c F s ≫
      (PeriodChart.decalage (.period c) ⋙ Q).map (enlargeCochains c F (formulas c F) s t h) =
    qOmegaToEnlarged c F t := by
  erw [qOmegaToEnlarged, Category.assoc, ← Functor.map_comp, frameInflate_enlarge]
  rfl

section Evaluations

local notation "μ" => WittVector.teichmuller q (Cyclo.ε c) - 1
local notation "B" => QBase.period c
local notation "Y" => W (V s)
local notation "Γ" => G (Finset.card (Subtype.val s))

variable {m : SimplexCategory} (D : SmallEnvelope (.period c) E (framePolynomial (.period c) F) m)
    (k : Fin (m.len+1))

local instance valueScalars : Algebra W₀ Y := (towerScalars c b (V s)).toAlgebra

include hf

/-- The homogeneous evaluation at an integral vertex is continuous, in
the weak topology used to define continuous Kummer cochains. -/
theorem vertex_continuous (a : E.obj) :
    letI := weakTopology c b (V s)
    Continuous (fun g : Fin (m.len+1) → Γ =>
      envelopePoint c F s D g (vertex B F D k a)) := by
  let := weakTopology c b (V s)
  simp only [vertex_square, reindexWitt_action]
  exact (continuousWitt c b (V s)).comp
    (f := fun g : Fin (m.len+1) → Γ => (g k, reindexWitt c F s (fixedPoint c F a)))
    ((continuous_apply k).prodMk continuous_const)

/-- In every exterior degree the evaluation of the scaled Jackson
coefficient for a vertex is a continuous function on the nerve. -/
theorem jackson_continuous (n : ℕ) (x : (periodJackson c F).X n) (K : Fin n ↪o Fin F.d) :
    letI := weakTopology c b (V s)
    Continuous (fun g : Fin (m.len+1) → Γ =>
      (μ) ^ n • fromEnvelope c F s D g k ((jacksonIso c F).hom.f n x K)) := by
  let := weakTopology c b (V s)
  simp only [← jackson_square, changeTower_apply, reindexWitt_action]
  exact (continuousWitt c b (V s)).comp
    (f := fun g : Fin (m.len+1) → Γ =>
      (g k, reindexWitt c F s ((jacksonToTower c F).f n x K)))
    ((continuous_apply k).prodMk continuous_const)

/-- Enlargement on the continuous coefficients agrees with the change
of labels in the homogeneous Jackson formula. -/
theorem changeTower_enlarge (h : s ≤ t) (u : G (t.val.card)) (x : W U) :
    enlargeWitt c F s t h
      (changeTower c F s (project c (slots (s := s.val) (t := t.val) h) u) x) =
    changeTower c F t u x := by
  rw [changeTower_apply, changeTower_apply, ← RingHom.comp_apply, reindexWitt_enlarge]
  apply congrArg (reindexWitt c F t)
  have e : project c (frameSlots c F s) (project c (slots (s := s.val) (t := t.val) h) u) =
      project c (frameSlots c F t) u := by
    apply Subtype.ext
    funext m j
    simp only [project_apply]
    exact congrArg (u.val m) (congrFun (slots_frame c F s t h) j)
  rw [e]

end Evaluations

end Reindexing

end Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
