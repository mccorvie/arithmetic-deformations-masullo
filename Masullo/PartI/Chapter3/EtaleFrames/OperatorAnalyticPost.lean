module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalModelMorphisms
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_SpecFunctions
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Cover
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Stages
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite

/-!
# Extension of analytic charts along an open immersion

Paper: Complete I.3.5.3.1, pp. 102–103, BMS §§5, 9 and Sch1 §§3–4.
Postcomposition changes only the base of a chart. We lift the adjunction
with restriction through the constant presentations of pro-objects.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace
open AnalyticSite AnalyticEtale ProEtale FixedCech.Rigid
open Masullo.Complete.BettiLattices.FormalGluing (specFunctionsChart)

section Presentations

variable {C : Type 1} [Category.{0} C] {D : Type*} [Category* D]
  {I : Type} [SmallCategory I] [IsCofiltered I] {X : Pro C}

private def Computes (G : Pro C ⥤ D) : Prop :=
  ∀ {K : Type} [SmallCategory K] [IsCofiltered K] (U : K ⥤ C),
    PreservesLimit (U ⋙ constPro C) G

private theorem present (X : Pro C) :
    ∃ (K : Type) (_ : SmallCategory K) (_ : IsCofiltered K), Nonempty (Stages X K) := by
  obtain ⟨K, _, _, U, ⟨e⟩⟩ := Pro.exists_presentation X
  let i : X ≅ (constantsCone U).pt := e
  exact ⟨K, inferInstance, inferInstance,
    ⟨⟨U, _, (constantsLimit U).extendIso i.hom⟩⟩⟩

private theorem throughStage (A : Stages X I) {T : C} (a : X ⟶ (constPro C).obj T) :
    ∃ (i : I) (b : A.F.obj i ⟶ T), A.π.app i ≫ (constPro C).map b = a := by
  have ht := isColimitCoconeLeftOpOfCone _ A.lim
  obtain ⟨i, b, hb⟩ := Tower.factor ht a.unop
  refine ⟨i.unop, (constPro C).preimage b.op, ?_⟩
  erw [Functor.map_preimage]
  exact congrArg Quiver.Hom.op hb

variable {L M : Pro C ⥤ D}

private theorem fromStages (hM : Computes M) {T : D} {f g : T ⟶ M.obj X}
    (h : ∀ {U : C} (a : X ⟶ (constPro C).obj U), f ≫ M.map a = g ≫ M.map a) :
    f = g := by
  obtain ⟨K, _, _, ⟨A⟩⟩ := present X
  have := hM A.F
  exact (isLimitOfPreserves M A.lim).hom_ext fun i => h (A.π.app i)

private theorem liftStages (hM : Computes M) (e : constPro C ⋙ L ⟶ constPro C ⋙ M)
    (X : Pro C) : ∃ f : L.obj X ⟶ M.obj X, ∀ {U : C} (a : X ⟶ (constPro C).obj U),
      f ≫ M.map a = L.map a ≫ e.app U := by
  obtain ⟨K, _, _, ⟨A⟩⟩ := present X
  have := hM A.F
  let t := (Cone.postcompose (Functor.whiskerLeft A.F e)).obj (L.mapCone (Cone.mk X A.π))
  let l := isLimitOfPreserves M A.lim
  refine ⟨l.lift t, ?_⟩
  intro U a
  obtain ⟨i, b, rfl⟩ := throughStage A a
  have hf : l.lift t ≫ M.map (A.π.app i) = L.map (A.π.app i) ≫ e.app _ := l.fac t i
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hf, Category.assoc, Category.assoc]
  exact congrArg (L.map (A.π.app i) ≫ ·) (e.naturality b).symm

private def extendStages (hM : Computes M) (e : constPro C ⋙ L ⟶ constPro C ⋙ M) :
    L ⟶ M where
  app X := (liftStages hM e X).choose
  naturality X Y f := by
    apply fromStages hM
    intro U a
    rw [Category.assoc, Category.assoc, ← M.map_comp, (liftStages hM e X).choose_spec,
      (liftStages hM e Y).choose_spec, L.map_comp, Category.assoc]

private theorem extendStages_app (hM : Computes M) (e : constPro C ⋙ L ⟶ constPro C ⋙ M)
    (T : C) : (extendStages hM e).app ((constPro C).obj T) = e.app T := by
  have h := (liftStages hM e ((constPro C).obj T)).choose_spec (𝟙 _)
  rw [M.map_id, L.map_id, Category.comp_id, Category.id_comp] at h
  exact h

private theorem stagesIso (hL : Computes L) (hM : Computes M) (α : L ⟶ M)
    (A : Stages X I) (h : ∀ i, IsIso (α.app ((constPro C).obj (A.F.obj i)))) :
    IsIso (α.app X) := by
  have := hL A.F
  have := hM A.F
  let b := Functor.whiskerLeft (A.F ⋙ constPro C) α
  have : IsIso b := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ b h
  let p := (IsLimit.postcomposeHomEquiv (asIso b) _).symm (isLimitOfPreserves L A.lim)
  let f : (Cone.postcompose (asIso b).hom).obj (L.mapCone (Cone.mk X A.π)) ⟶
      M.mapCone (Cone.mk X A.π) :=
    ⟨α.app X, fun i => (α.naturality (A.π.app i)).symm⟩
  have := p.hom_isIso (isLimitOfPreserves M A.lim) f
  exact (Cone.forget _).map_isIso f

end Presentations

section ProAdjunction

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  {F : C ⥤ B} {G : B ⥤ C}

private theorem computesMap (F : C ⥤ B) : Computes (Pro.map F) :=
  fun U => extend_preserves U (F ⋙ constPro B)

private theorem computesPair (F : C ⥤ B) (G : B ⥤ C) :
    Computes (Pro.map F ⋙ Pro.map G) :=
  fun U => change_preserves U F (G ⋙ constPro C)

private theorem computesId : Computes (𝟭 (Pro C)) := fun _ => inferInstance

private def leg (F : C ⥤ B) {X : Pro C} {T : C} (a : X ⟶ (constPro C).obj T) :
    (Pro.map F).obj X ⟶ (constPro B).obj (F.obj T) :=
  (Pro.map F).map a ≫ (Pro.mapConst F).hom.app T

private theorem leg_pre (F : C ⥤ B) {X Y : Pro C} {T : C} (f : X ⟶ Y)
    (a : Y ⟶ (constPro C).obj T) :
    (Pro.map F).map f ≫ leg F a = leg F (f ≫ a) := by
  rw [leg, leg, Functor.map_comp, Category.assoc]

private theorem leg_post (F : C ⥤ B) {X : Pro C} {T U : C} (a : X ⟶ (constPro C).obj T)
    (b : T ⟶ U) :
    leg F (a ≫ (constPro C).map b) = leg F a ≫ (constPro B).map (F.map b) := by
  rw [leg, leg, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((Pro.map F).map a ≫ ·) ((Pro.mapConst F).hom.naturality b)

private theorem leg_ext (F : C ⥤ B) {X : Pro C} {T : Pro B}
    {f g : T ⟶ (Pro.map F).obj X}
    (h : ∀ {U : C} (a : X ⟶ (constPro C).obj U), f ≫ leg F a = g ≫ leg F a) : f = g := by
  apply fromStages (computesMap F)
  intro U a
  rw [← cancel_mono ((Pro.mapConst F).hom.app U), Category.assoc, Category.assoc]
  exact h a

private def pairIso (F : C ⥤ B) (G : B ⥤ C) :
    constPro C ⋙ (Pro.map F ⋙ Pro.map G) ≅ (F ⋙ G) ⋙ constPro C :=
  Functor.isoWhiskerRight (Pro.mapConst F) (Pro.map G) ≪≫
    Functor.isoWhiskerLeft F (Pro.mapConst G)

variable (d : F ⊣ G)

private def towerUnit : 𝟭 (Pro C) ⟶ Pro.map F ⋙ Pro.map G :=
  extendStages (computesPair F G)
    (Functor.whiskerRight d.unit (constPro C) ≫ (pairIso F G).inv)

private def towerCounit : Pro.map G ⋙ Pro.map F ⟶ 𝟭 (Pro B) :=
  extendStages computesId ((pairIso G F).hom ≫ Functor.whiskerRight d.counit (constPro B))

private theorem towerUnit_leg {X : Pro C} {U : C} (a : X ⟶ (constPro C).obj U) :
    (towerUnit d).app X ≫ leg G (leg F a) = a ≫ (constPro C).map (d.unit.app U) := by
  have e : leg G (leg F a) =
      (Pro.map F ⋙ Pro.map G).map a ≫ (pairIso F G).hom.app U := by
    rw [leg, leg, Functor.map_comp, Category.assoc]
    rfl
  rw [e, ← Category.assoc, ← NatTrans.naturality, towerUnit, extendStages_app,
    NatTrans.comp_app, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

private theorem towerCounit_leg {X : Pro B} {U : B} (a : X ⟶ (constPro B).obj U) :
    (towerCounit d).app X ≫ a =
      leg F (leg G a) ≫ (constPro B).map (d.counit.app U) := by
  have e := (towerCounit d).naturality a
  rw [Functor.id_map, towerCounit, extendStages_app, NatTrans.comp_app] at e
  refine e.symm.trans ?_
  have ep : (pairIso G F).hom.app U = (Pro.map F).map ((Pro.mapConst G).hom.app U) ≫
      (Pro.mapConst F).hom.app (G.obj U) := rfl
  rw [ep, Category.assoc, leg, leg, Functor.map_comp, Category.assoc, Category.assoc]
  rfl

private def towerAdj : Pro.map F ⊣ Pro.map G where
  unit := towerUnit d
  counit := towerCounit d
  left_triangle_components X := by
    apply leg_ext F
    intro U a
    rw [Category.assoc, towerCounit_leg, ← Category.assoc, leg_pre, towerUnit_leg,
      leg_post, Category.assoc, ← Functor.map_comp, d.left_triangle_components,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  right_triangle_components X := by
    apply leg_ext G
    intro U a
    rw [Category.assoc, leg_pre, towerCounit_leg, leg_post, ← Category.assoc,
      towerUnit_leg, Category.assoc, ← Functor.map_comp, d.right_triangle_components,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

private theorem towerUnitIso [F.Full] [F.Faithful] : IsIso (towerAdj d).unit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => ?_
  obtain ⟨K, _, _, ⟨A⟩⟩ := present X
  apply stagesIso computesId (computesPair F G) (towerUnit d) A
  intro i
  rw [towerUnit, extendStages_app, NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

end ProAdjunction

variable {Y X : AdicSpace.{0}} (j : Y ⟶ X) [PreAdicSpace.IsOpenImmersion j.hom]

section Charts

/-- Postcompose each étale structure map with the open immersion. -/
@[expose] def analyticPost (hX : X.IsLocallyNoetherianAnalytic) :
    AnalyticEtale Y ⥤ AnalyticEtale X :=
  specFunctionsChart hX j

instance analyticPostFull (hX : X.IsLocallyNoetherianAnalytic) : (analyticPost j hX).Full where
  map_surjective {U V} f := by
    have h : (toAdic X).map f ≫ V.π = U.π :=
      (cancel_mono j).mp ((Category.assoc _ _ _).trans (AnalyticEtale.w f))
    exact ⟨homMk _ h, (toAdic X).map_injective rfl⟩

instance analyticPostFaithful (hX : X.IsLocallyNoetherianAnalytic) :
    (analyticPost j hX).Faithful where
  map_injective h := (toAdic Y).map_injective (congrArg (toAdic X).map h)

private def chartUnit (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (U : AnalyticEtale Y) :
    U ⟶ (baseChange j hY).obj ((analyticPost j hX).obj U) :=
  let V := (analyticPost j hX).obj U
  have e : U.π ≫ j = 𝟙 _ ≫ V.π := (Category.id_comp V.π).symm
  homMk _ ((changeSquare j hY V).lift_fst _ _ e)

private theorem chartUnit_proj (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (U : AnalyticEtale Y) :
    (toAdic Y).map (chartUnit j hX hY U) ≫ proj j hY ((analyticPost j hX).obj U) = 𝟙 _ :=
  (changeSquare j hY _).lift_snd _ _ _

private def chartCounit (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X) :
    (analyticPost j hX).obj ((baseChange j hY).obj V) ⟶ V :=
  homMk (proj j hY V) (changeSquare j hY V).w.symm

private theorem chartTriangle (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X) :
    chartUnit j hX hY ((baseChange j hY).obj V) ≫
      (baseChange j hY).map (chartCounit j hX hY V) = 𝟙 _ := by
  apply (toAdic Y).map_injective
  apply (changeSquare j hY V).hom_ext
  · exact (w _).trans (w _).symm
  · let U := (baseChange j hY).obj V
    let p (W : AnalyticEtale X) : (toAdic Y).obj ((baseChange j hY).obj W) ⟶
        (toAdic X).obj W := proj j hY W
    have hp : (toAdic Y).map ((baseChange j hY).map (chartCounit j hX hY V)) ≫ p V =
        p ((analyticPost j hX).obj U) ≫ (toAdic X).map (chartCounit j hX hY V) :=
      baseChange_proj j hY _
    have he : (toAdic Y).map (chartUnit j hX hY U) ≫ p ((analyticPost j hX).obj U) = 𝟙 _ :=
      chartUnit_proj j hX hY U
    change (toAdic Y).map (_ ≫ _) ≫ p V = (toAdic Y).map (𝟙 U) ≫ p V
    rw [Functor.map_comp, Category.assoc, hp, ← Category.assoc, he,
      CategoryTheory.Functor.map_id]
    rfl

/-- Postcomposition is left adjoint to analytic base change. -/
def analyticPostAdj (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : analyticPost j hX ⊣ baseChange j hY where
  unit :=
    { app := chartUnit j hX hY
      naturality := by
        intro U V a
        apply (toAdic Y).map_injective
        apply (changeSquare j hY ((analyticPost j hX).obj V)).hom_ext
        · exact (w _).trans (w _).symm
        · dsimp only [Functor.id_map, Functor.comp_map]
          erw [Functor.map_comp, Functor.map_comp, Category.assoc, chartUnit_proj,
            Category.comp_id, Category.assoc, baseChange_proj, ← Category.assoc,
            chartUnit_proj, Category.id_comp]
          rfl }
  counit :=
    { app := chartCounit j hX hY
      naturality := by
        intro U V a
        apply (toAdic X).map_injective
        rw [Functor.map_comp, Functor.map_comp]
        exact baseChange_proj j hY a }
  left_triangle_components U := by
    apply (toAdic X).map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact chartUnit_proj j hX hY U
  right_triangle_components := chartTriangle j hX hY

/-- The unit is the diagonal into the pullback. -/
theorem analyticPostAdj_unit_apply (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (U : AnalyticEtale Y) :
    (toAdic Y).map ((analyticPostAdj j hX hY).unit.app U) ≫
      proj j hY ((analyticPost j hX).obj U) = 𝟙 _ :=
  chartUnit_proj j hX hY U

/-- On underlying spaces the counit is the second projection. -/
theorem analyticPostAdj_counit_apply (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X) :
    (toAdic X).map ((analyticPostAdj j hX hY).counit.app V) = proj j hY V := by rfl

theorem analyticPostAdj_unit_iso (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : IsIso (analyticPostAdj j hX hY).unit := inferInstance

end Charts

local notation "S" h:max => ProEtale.analyticData Y h
local notation "T" h:max => ProEtale.analyticData X h

/-- The underlying finite étale morphism and its surjectivity test are unchanged. -/
theorem analyticPost_transition (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : AnalyticEtale Y} (f : U ⟶ V) :
    (T hX).transition ((analyticPost j hX).map f) ↔ (S hY).transition f := Iff.rfl

/-- Joint surjectivity on the points of a family of stages is unchanged. -/
theorem analyticPost_jointlySurjective (hX : X.IsLocallyNoetherianAnalytic)
    {I : Type*} {U : I → AnalyticEtale Y} {V : AnalyticEtale Y} (a : ∀ i, U i ⟶ V) :
    (∀ x, ∃ i, x ∈ Set.range ((toAdic X).map ((analyticPost j hX).map (a i))).hom.base) ↔
    (∀ x, ∃ i, x ∈ Set.range ((toAdic Y).map (a i)).hom.base) := Iff.rfl

/-- Postcomposition on the full subcategory of pro-étale objects. -/
@[expose] def analyticProPost (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : AnalyticProEtale Y hY ⥤ AnalyticProEtale X hX :=
  (objects (T hX)).lift ((objects (S hY)).ι ⋙ Pro.map (analyticPost j hX)) (by
    intro V
    obtain ⟨I, _, _, U, h, ⟨e⟩⟩ := V.property
    exact ⟨I, inferInstance, inferInstance, U ⋙ analyticPost j hX,
      fun a => (analyticPost_transition j hX hY _).mpr (h a),
      ⟨(Pro.map (analyticPost j hX)).mapIso e ≪≫ Pro.mapIso _ U⟩⟩)

/-- The adjunction restricts because both functors preserve the object predicate. -/
def analyticProPostAdj (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : analyticProPost j hX hY ⊣ proChange j hX hY :=
  let d := towerAdj (analyticPostAdj j hX hY)
  { unit := { app := fun U => ObjectProperty.homMk (d.unit.app U.obj)
              naturality := fun _ _ a => InducedCategory.hom_ext (d.unit.naturality a.hom) }
    counit := { app := fun V => ObjectProperty.homMk (d.counit.app V.obj)
                naturality := fun _ _ a => InducedCategory.hom_ext (d.counit.naturality a.hom) }
    left_triangle_components := fun U => InducedCategory.hom_ext (d.left_triangle_components U.obj)
    right_triangle_components := fun V =>
      InducedCategory.hom_ext (d.right_triangle_components V.obj) }

/-- The unit is computed on each projection into a constant chart. -/
theorem analyticProPostAdj_unit_apply (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (U : AnalyticProEtale Y hY) {W : AnalyticEtale Y}
    (a : U.obj ⟶ (constPro _).obj W) :
    ((analyticProPostAdj j hX hY).unit.app U).hom ≫
      (Pro.map (baseChange j hY)).map ((Pro.map (analyticPost j hX)).map a ≫
        (Pro.mapConst (analyticPost j hX)).hom.app W) ≫
      (Pro.mapConst (baseChange j hY)).hom.app ((analyticPost j hX).obj W) =
    a ≫ (constPro _).map ((analyticPostAdj j hX hY).unit.app W) :=
  towerUnit_leg (analyticPostAdj j hX hY) a

/-- On every stage of every presentation the counit uses the chart projection. -/
theorem analyticProPostAdj_counit_apply (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (V : AnalyticProEtale X hX) {W : AnalyticEtale X}
    (a : V.obj ⟶ (constPro _).obj W) :
    ((analyticProPostAdj j hX hY).counit.app V).hom ≫ a =
      ((Pro.map (analyticPost j hX)).map ((Pro.map (baseChange j hY)).map a ≫
        (Pro.mapConst (baseChange j hY)).hom.app W) ≫
      (Pro.mapConst (analyticPost j hX)).hom.app ((baseChange j hY).obj W)) ≫
        (constPro _).map ((analyticPostAdj j hX hY).counit.app W) :=
  towerCounit_leg (analyticPostAdj j hX hY) a

instance analyticProPostUnitIso (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : IsIso (analyticProPostAdj j hX hY).unit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun U => ?_
  apply ((objects (S hY)).isIso_hom_iff _).mp
  have := towerUnitIso (analyticPostAdj j hX hY)
  exact inferInstanceAs (IsIso ((towerAdj (analyticPostAdj j hX hY)).unit.app U.obj))

instance analyticProPostFull (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : (analyticProPost j hX hY).Full :=
  (analyticProPostAdj j hX hY).fullyFaithfulLOfIsIsoUnit.full

instance analyticProPostFaithful (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : (analyticProPost j hX hY).Faithful :=
  (analyticProPostAdj j hX hY).fullyFaithfulLOfIsIsoUnit.faithful

/-- The comparison with the constant tower functors. -/
@[expose] def analyticProPostConstant (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    ν_X Y hY ⋙ analyticProPost j hX hY ≅ analyticPost j hX ⋙ ν_X X hX :=
  NatIso.ofComponents (fun U => ObjectProperty.isoMk _ ((Pro.mapConst (analyticPost j hX)).app U))
    (fun a => InducedCategory.hom_ext ((Pro.mapConst (analyticPost j hX)).hom.naturality a))

/-- The image of any terminal pro-object is the constant tower of the open immersion. -/
@[expose] def analyticProPostTerminal (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U : AnalyticProEtale Y hY} (t : IsTerminal U) :
    (analyticProPost j hX hY).obj U ≅
      (ν_X X hX).obj (AnalyticEtale.mk j (.of_isOpenImmersion j hX.isAnalytic)) :=
  (analyticProPost j hX hY).mapIso
    (t.uniqueUpToIso ((baseIsTerminal hY).isTerminalObj (ν_X Y hY) _)) ≪≫
    (analyticProPostConstant j hX hY).app (base hY) ≪≫
    (ν_X X hX).mapIso (ObjectProperty.isoMk (etaleObjects X)
      (Over.isoMk (Iso.refl _) (Category.id_comp j |>.trans (Category.id_comp j).symm)))

section Support

private theorem onChart (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U : AnalyticEtale Y} {V : AnalyticEtale X}
    (f : V ⟶ (analyticPost j hX).obj U) : IsIso ((analyticPostAdj j hX hY).counit.app V) := by
  let a : (toAdic X).obj V ⟶ Y := (toAdic X).map f ≫ U.π
  have e : a ≫ j = V.π := (Category.assoc _ _ _).trans (AnalyticEtale.w f)
  have ha : IsEtaleLocalDescription a := etale_cancel hX (e.symm ▸ V.etale)
    (.of_isOpenImmersion j hX.isAnalytic)
  apply (analyticPostAdj j hX hY).isIso_counit_app_iff_mem_essImage.mpr
  refine ⟨AnalyticEtale.mk a ha, ⟨?_⟩⟩
  exact ObjectProperty.isoMk (etaleObjects X)
    (Over.isoMk (Iso.refl _) ((Category.id_comp V.π).trans e.symm))

private theorem supported {C B : Type 1} [Category.{0} C] [Category.{0} B]
    {F : C ⥤ B} {G : B ⥤ C} (d : F ⊣ G)
    (h : ∀ {U V}, (V ⟶ F.obj U) → IsIso (d.counit.app V))
    {U : Pro C} {V : Pro B} (f : V ⟶ (Pro.map F).obj U) :
    IsIso ((towerAdj d).counit.app V) := by
  obtain ⟨I, _, _, ⟨A⟩⟩ := present U
  obtain ⟨J, _, _, ⟨D⟩⟩ := present V
  let i : I := Classical.choice IsCofiltered.nonempty
  obtain ⟨k, b, _⟩ := throughStage D (f ≫ leg F (A.π.app i))
  apply stagesIso (computesPair G F) computesId (towerCounit d) (D.reindex (Over.forget k))
  intro r
  have : IsIso (d.counit.app ((D.reindex (Over.forget k)).F.obj r)) :=
    h (D.F.map r.hom ≫ b)
  rw [towerCounit, extendStages_app, NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

private theorem preservesNonempty {C B : Type*} [Category* C] [Category* B]
    (F : C ⥤ B) [F.Full] [F.Faithful]
    (h : ∀ {U V}, (V ⟶ F.obj U) → F.essImage V)
    (J : Type*) [Category* J] [Nonempty J] : PreservesLimitsOfShape J F where
  preservesLimit {K} := by
    constructor
    intro c hc
    refine ⟨IsLimit.ofExistsUnique fun s => ?_⟩
    obtain ⟨W, ⟨e⟩⟩ := h (U := K.obj (Classical.arbitrary J)) (V := s.pt)
      (s.π.app (Classical.arbitrary J))
    let t : Cone K :=
      { pt := W
        π :=
          { app := fun i => F.preimage (e.hom ≫ s.π.app i)
            naturality := by
              intro i k r
              erw [Functor.const_obj_map, Category.id_comp]
              apply F.map_injective
              rw [F.map_comp, F.map_preimage, F.map_preimage, Category.assoc]
              exact congrArg (e.hom ≫ ·) (s.w r).symm } }
    have ht (i : J) : F.map (t.π.app i) = e.hom ≫ s.π.app i := F.map_preimage _
    refine ⟨e.inv ≫ F.map (hc.lift t), fun i => ?_, fun m hm => ?_⟩
    · change (_ ≫ _) ≫ F.map (c.π.app i) = _
      rw [Category.assoc, ← F.map_comp, hc.fac, ht, e.inv_hom_id_assoc]
    · have hmapped : F.preimage (e.hom ≫ m) = hc.lift t := by
        refine hc.uniq t _ ?_
        intro i
        apply F.map_injective
        rw [F.map_comp, F.map_preimage, ht, Category.assoc]
        exact congrArg (e.hom ≫ ·) (hm i)
      rw [← hmapped, F.map_preimage, e.inv_hom_id_assoc]

end Support

/-- Every pro-object mapping into the open chart is recovered by restriction
and postcomposition. The factorization through one stage suffices, since
all stages over that stage still present the original pro-object. -/
theorem analyticProPost_counit_iso (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U : AnalyticProEtale Y hY} {V : AnalyticProEtale X hX}
    (f : V ⟶ (analyticProPost j hX hY).obj U) :
    IsIso ((analyticProPostAdj j hX hY).counit.app V) := by
  apply ((objects (T hX)).isIso_hom_iff _).mp
  exact supported (analyticPostAdj j hX hY) (onChart j hX hY) (U := U.obj) (V := V.obj) f.hom

/-- In particular all nonempty limits used by covering nerves over the open
chart are preserved, including each wide pullback. -/
instance analyticProPostLimits (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (J : Type*) [Category* J] [Nonempty J] :
    PreservesLimitsOfShape J (analyticProPost j hX hY) :=
  preservesNonempty (analyticProPost j hX hY) (fun f =>
    ⟨_, ⟨@asIso _ _ _ _ _ (analyticProPost_counit_iso j hX hY f)⟩⟩) J

private theorem ambientLimits (hX : X.IsLocallyNoetherianAnalytic)
    (J : Type*) [Category* J] [Nonempty J] :
    PreservesLimitsOfShape J (Pro.map (analyticPost j hX)) := by
  let d := analyticPostAdj j hX (hX.of_isOpenImmersion j)
  have := towerUnitIso d
  have := (towerAdj d).fullyFaithfulLOfIsIsoUnit.full
  have := (towerAdj d).fullyFaithfulLOfIsIsoUnit.faithful
  exact preservesNonempty (Pro.map (analyticPost j hX)) (fun f => ⟨_, ⟨@asIso _ _ _ _ _
    (supported d (onChart j hX _) f)⟩⟩) J

section Towers

private theorem postRelative {C B : Type 1} [Category.{0} C] [Category.{0} B]
    [HasFiniteLimits C] (F : C ⥤ B) [PreservesLimitsOfShape WalkingCospan (Pro.map F)]
    {P : MorphismProperty C} {Q : MorphismProperty B}
    (h : ∀ {U V : C} {a : U ⟶ V}, P a → Q (F.map a))
    {U V : Pro C} {a : U ⟶ V} (ha : Relative P a) :
    Relative Q ((Pro.map F).map a) := by
  obtain ⟨A, D, d, r, s, hd, sq⟩ := (relative_iff P a).mp ha
  let e := Pro.mapConst F
  refine (relative_iff Q _).mpr ⟨F.obj A, F.obj D, F.map d, leg F r, leg F s, h hd, ?_⟩
  exact (sq.map (Pro.map F)).of_iso (Iso.refl _) (e.app A) (Iso.refl _) (e.app D)
    (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
    (e.hom.naturality d) (Category.id_comp _).symm

private theorem postBlocks {C B : Type 1} [Category.{0} C] [Category.{0} B]
    [HasPushouts B] (H : C ⥤ B)
    (p : ∀ (I : Type) [SmallCategory I] [Nonempty I], PreservesColimitsOfShape I H)
    {P : MorphismProperty C} {Q : MorphismProperty B} (h : P ≤ Q.inverseImage H)
    {U V : C} {f : U ⟶ V} (hf : Tower.blocks P f) : Tower.blocks Q (H.map f) := by
  have one {A D : C} {a : A ⟶ D} (ha : P.transfiniteCompositions.{0} a) :
      Tower.blocks Q (H.map a) := by
    obtain ⟨J, _, _, _, _, ⟨t⟩⟩ := (MorphismProperty.transfiniteCompositions_iff _ _).mp ha
    have := p J
    have : PreservesWellOrderContinuousOfShape J H :=
      { preservesColimitsOfShape := fun k hk => by
          have : Nonempty (Set.Iio k) := ⟨⟨⊥, hk.bot_lt⟩⟩
          exact p _ }
    exact Tower.block (t.ofLE h).map
  change (P.transfiniteCompositions.{0}).multiplicativeClosure f at hf
  induction hf with
  | of a ha => exact one ha
  | id =>
    rw [H.map_id]
    exact (Tower.blocks Q).id_mem _
  | comp_of a b _ hb ih =>
    rw [H.map_comp]
    exact (Tower.blocks Q).comp_mem _ _ ih (one hb)

end Towers

/-- The full BMS tower condition is preserved, including the inverse limits
at nonzero limit ordinals. -/
theorem analyticPost_isProEtale (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : Pro (AnalyticEtale Y)} {a : U ⟶ V}
    (ha : IsProEtale (S hY) a) :
    IsProEtale (T hX) ((Pro.map (analyticPost j hX)).map a) := by
  have := AnalyticEtale.finiteLimits hX
  have := AnalyticEtale.finiteLimits hY
  have := ambientLimits j hX WalkingCospan
  let F := analyticPost j hX
  let H := Functor.unop (Pro.map F :
    (Ind (AnalyticEtale Y)ᵒᵖ)ᵒᵖ ⥤ (Ind (AnalyticEtale X)ᵒᵖ)ᵒᵖ)
  have p (I : Type) [SmallCategory I] [Nonempty I] : PreservesColimitsOfShape I H := by
    exact @preservesColimitsOfShape_unop _ _ _ _ I _ (Pro.map F) (ambientLimits j hX Iᵒᵖ)
  have ht {W Z : Pro (AnalyticEtale Y)} {b : W ⟶ Z} (hb : Relative (S hY).transition b) :
      Relative (T hX).transition ((Pro.map F).map b) :=
    postRelative F (fun hx => hx) hb
  obtain ⟨W, t, e, h₁, h₂, rfl⟩ := (isProEtale_iff _ a).mp ha
  refine (isProEtale_iff _ _).mpr ⟨_, _, _, ?_, postRelative F (fun hx => hx) h₂,
    (Functor.map_comp _ t e).symm⟩
  exact postBlocks H p (P := Tower.step (S hY).transition.op)
    (Q := Tower.step (T hX).transition.op) (fun {_ _} b hb => ht (b := b.op) hb)
    (f := t.unop) h₁

section Points

private def postSpaces {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (F : C ⥤ B) (G : B ⥤ TopCat.{0}) :
    Pro.map F ⋙ Pro.extend G ≅ Pro.extend (F ⋙ G) := by
  let e : constPro C ⋙ (Pro.map F ⋙ Pro.extend G) ≅ constPro C ⋙ Pro.extend (F ⋙ G) :=
    Functor.isoWhiskerRight (Pro.mapConst F) (Pro.extend G) ≪≫
      Functor.isoWhiskerLeft F (Pro.extendConst G) ≪≫ (Pro.extendConst (F ⋙ G)).symm
  have h : Computes (Pro.extend (F ⋙ G)) := fun U => extend_preserves U _
  let α := extendStages h e.hom
  have : IsIso α := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X => ?_
    obtain ⟨I, _, _, ⟨A⟩⟩ := present X
    refine stagesIso (fun U => change_preserves U F G) h α A fun i => ?_
    dsimp only [α]
    rw [extendStages_app]
    infer_instance
  exact asIso α

private theorem postSpaces_const {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (F : C ⥤ B) (G : B ⥤ TopCat.{0}) (U : C) :
    (postSpaces F G).hom.app ((constPro C).obj U) ≫ (Pro.extendConst (F ⋙ G)).hom.app U =
      (Pro.extend G).map ((Pro.mapConst F).hom.app U) ≫ (Pro.extendConst G).hom.app (F.obj U) := by
  dsimp only [postSpaces, asIso_hom]
  erw [extendStages_app]
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc, Iso.symm_hom,
    Iso.inv_hom_id_app, Category.comp_id, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app]

end Points

/-- Postcomposition preserves the inverse limits of point spaces naturally. -/
def analyticProPostPoints (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    analyticProPost j hX hY ⋙ proPoints (T hX) ≅ proPoints (S hY) :=
  Functor.isoWhiskerLeft (objects (S hY)).ι
    (Functor.isoWhiskerRight (postSpaces (analyticPost j hX) (T hX).space) (forget TopCat))

/-- On constant towers the identification is the identity on the points of the chart. -/
theorem analyticProPostPoints_constant_apply (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (U : AnalyticEtale Y) :
    (analyticProPostPoints j hX hY).hom.app ((ν_X Y hY).obj U) ≫
        (forget TopCat).map ((Pro.extendConst (S hY).space).hom.app U) =
      (proPoints (T hX)).map ((analyticProPostConstant j hX hY).hom.app U) ≫
        (forget TopCat).map ((Pro.extendConst (T hX).space).hom.app ((analyticPost j hX).obj U)) :=
by
  have h := congrArg (forget TopCat).map (postSpaces_const (analyticPost j hX) (T hX).space U)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

/-- A lift through the original point map gives a lift through its image. -/
theorem analyticProPostPoints_apply (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : AnalyticProEtale Y hY} (a : U ⟶ V)
    (x : (proPoints (S hY)).obj U) :
    (proPoints (T hX)).map ((analyticProPost j hX hY).map a)
        ((analyticProPostPoints j hX hY).inv.app U x) =
      (analyticProPostPoints j hX hY).inv.app V ((proPoints (S hY)).map a x) :=
  ConcreteCategory.congr_hom ((analyticProPostPoints j hX hY).inv.naturality a).symm x

/-- Every generating pro-étale family remains an admissible jointly surjective family. -/
theorem analyticProPost_families (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {V : AnalyticProEtale Y hY} {R : Presieve V}
    (h : R ∈ families (arrows (S hY)) (proPoints (S hY)) V) :
    R.map (analyticProPost j hX hY) ∈
      families (arrows (T hX)) (proPoints (T hX)) ((analyticProPost j hX hY).obj V) := by
  have := AnalyticEtale.finiteLimits hX
  erw [mem_families] at h ⊢
  constructor
  · rintro _ _ ⟨hd⟩
    apply (arrows_iff _ (analyticClosure X hX) _).mpr
    exact analyticPost_isProEtale j hX hY (arrows_isProEtale _ (h.1 hd))
  · intro x
    let e := analyticProPostPoints j hX hY
    obtain ⟨U, a, ha, y, hy⟩ := h.2 (e.hom.app V x)
    refine ⟨_, _, Presieve.map_map ha, e.inv.app U y, ?_⟩
    exact (analyticProPostPoints_apply j hX hY a y).trans
      ((congrArg (e.inv.app V) hy).trans (ConcreteCategory.congr_hom (e.hom_inv_id_app V) x))

/-- Postcomposition carries covering sieves to covering sieves. -/
theorem analyticProPost_coverPreserving (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    CoverPreserving (ProEtale.analyticTopology Y hY) (ProEtale.analyticTopology X hX)
      (analyticProPost j hX hY) := by
  have := AnalyticEtale.finiteLimits hX
  have := AnalyticEtale.finiteLimits hY
  constructor
  intro U R hR
  apply (refinement _ (analyticFibreProducts X hX) _).mpr
  intro x
  let e := analyticProPostPoints j hX hY
  obtain ⟨V, a, ha, ht, y, hy⟩ :=
    (refinement _ (analyticFibreProducts Y hY) R).mp hR (e.hom.app U x)
  refine ⟨_, (analyticProPost j hX hY).map a, R.image_mem_functorPushforward _ ha,
    analyticPost_isProEtale j hX hY ht, e.inv.app V y, ?_⟩
  exact (analyticProPostPoints_apply j hX hY a y).trans
    ((congrArg (e.inv.app U) hy).trans (ConcreteCategory.congr_hom (e.hom_inv_id_app U) x))

/-- Restriction of sheaves along open postcomposition preserves the sheaf condition. -/
instance analyticProPostContinuous (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) :
    (analyticProPost j hX hY).IsContinuous (ProEtale.analyticTopology Y hY)
      (ProEtale.analyticTopology X hX) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ (analyticProPost j hX hY)
      (fun f => ⟨_, @asIso _ _ _ _ _ (analyticProPost_counit_iso j hX hY f)⟩))
    (analyticProPost_coverPreserving j hX hY)

section Nerve

open AlgebraicTopology

private theorem transportSingleton {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {A B D : C} {f : A ⟶ B} (e : B ≅ D) (h : Sieve.generate (Presieve.singleton f) ∈ J B) :
    Sieve.generate (Presieve.singleton (f ≫ e.hom)) ∈ J D := by
  refine J.superset_covering ?_ (J.pullback_stable e.inv h)
  intro Z a ha
  obtain ⟨W, b, g, hg, hb⟩ := ha
  cases hg
  exact ⟨_, b, _, Presieve.singleton_self _, by
    rw [← Category.assoc, hb, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

private theorem transportPower {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) {I : Type} [PreservesLimitsOfShape (WidePullbackShape I) F]
    {A B Z : C} {W : D} (t : IsTerminal B) (e : F.obj B ≅ W) (f : A ⟶ B)
    (p : I → (Z ⟶ A)) (h : ∀ V : C, ∀ q : I → (V ⟶ A), ∃! v : V ⟶ Z, ∀ a, v ≫ p a = q a)
    (V : D) (b : V ⟶ W) (q : I → (V ⟶ F.obj A))
    (w : ∀ a, q a ≫ F.map f ≫ e.hom = b) :
    ∃! v : V ⟶ F.obj Z, v ≫ F.map (t.from Z) ≫ e.hom = b ∧
      ∀ a, v ≫ F.map (p a) = q a := by
  let c : WidePullbackCone (fun _ : I => f) :=
    WidePullbackCone.mk (t.from Z) p (fun _ => t.hom_ext _ _)
  have l : IsLimit c :=
    WidePullbackCone.IsLimit.mk c (fun s => (h s.pt s.π).choose)
      (fun _ => t.hom_ext _ _) (fun s => (h s.pt s.π).choose_spec.1)
      (fun s m _ hm => (h s.pt s.π).choose_spec.2 m hm)
  let r := isLimitOfPreserves F l
  have hw (i : I) : q i ≫ F.map f = b ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, w, Category.assoc, e.inv_hom_id, Category.comp_id]
  let s := WidePullbackShape.mkCone
    (F := (WidePullbackShape.wideCospan B (fun _ : I => A) (fun _ => f)) ⋙ F)
    (b ≫ e.inv) q hw
  refine ⟨r.lift s, ⟨?_, fun a => r.fac s (some a)⟩, ?_⟩
  · have hb : r.lift s ≫ F.map (t.from Z) = b ≫ e.inv := r.fac s none
    erw [← Category.assoc, hb, Category.assoc, e.inv_hom_id, Category.comp_id]
  · rintro m ⟨hb, hm⟩
    refine r.uniq s m ?_
    rintro (_ | a)
    · change m ≫ F.map (t.from Z) = b ≫ e.inv
      rw [← cancel_mono e.hom, Category.assoc, hb, Category.assoc, e.inv_hom_id, Category.comp_id]
    · exact hm a

/-- A Čech cover of the terminal tower becomes a covering of the constant
open chart. Its projections remain simplicially natural and each level has
the universal property of the fibre power over that chart. -/
theorem analyticProPostNerve (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    {U : SimplexCategory ⥤ (AnalyticProEtale Y hY)ᵒᵖ}
    {A B : AnalyticProEtale Y hY} {f : A ⟶ B}
    (P : TiltedCech.Cover (ProEtale.analyticTopology Y hY) U f) :
    let F := analyticProPost j hX hY
    let e := analyticProPostTerminal j hX hY P.top
    Sieve.generate (Presieve.singleton (F.map f ≫ e.hom)) ∈ ProEtale.analyticTopology X hX _ ∧
    (∀ {i k : SimplexCategory} (g : i ⟶ k) (a : Fin (i.len + 1)),
      F.map (U.map g).unop ≫ F.map (P.proj i a) = F.map (P.proj k (g.toOrderHom a))) ∧
    (∀ (i : SimplexCategory) (a : Fin (i.len + 1)),
      F.map (P.proj i a) ≫ F.map f ≫ e.hom = F.map (P.top.from _) ≫ e.hom) ∧
    ∀ (i : SimplexCategory) (V : AnalyticProEtale X hX) (b : V ⟶ _)
      (q : Fin (i.len + 1) → (V ⟶ F.obj A)), (∀ a, q a ≫ F.map f ≫ e.hom = b) →
      ∃! v : V ⟶ F.obj (U.obj i).unop, v ≫ F.map (P.top.from _) ≫ e.hom = b ∧
        ∀ a, v ≫ F.map (P.proj i a) = q a := by
  let F := analyticProPost j hX hY
  let e := analyticProPostTerminal j hX hY P.top
  refine ⟨transportSingleton _ e ?_, ?_, ?_, fun i => transportPower F P.top e f _ (P.power i)⟩
  · have h := (analyticProPost_coverPreserving j hX hY).cover_preserve P.covers
    rw [← Sieve.generate_map_eq_functorPushforward, Presieve.map_singleton] at h
    exact h
  · intro i k g a
    exact (F.map_comp _ _).symm.trans (congrArg F.map (P.natural g a))
  · intro i a
    rw [← Category.assoc, ← F.map_comp, P.top.hom_ext (P.proj i a ≫ f) (P.top.from _)]

end Nerve

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
