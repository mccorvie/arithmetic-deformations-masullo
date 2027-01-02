module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Witt

/-!
# Coherence of base change on the analytic pro-étale site

Paper: Complete, Theorem I.3.5.3.1, pp. 102–103. For the functoriality of the
period comparison, test the change of a tower against every map to a constant
chart. The two bracketings then agree by uniqueness in the chart pullback.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale FormalLeg FormalLeg.PushComposition FixedCech.Rigid

variable {X Y Z T : AdicSpace.{0}}

section Towers

variable {C : Type 1} [Category.{0} C]

private theorem constant_ext {A B : Pro C} {f g : A ⟶ B}
    (h : ∀ (W : C) (a : B ⟶ (constPro C).obj W), f ≫ a = g ≫ a) : f = g := by
  obtain ⟨I, _, _, U, ⟨e⟩⟩ := Pro.exists_presentation B
  rw [← cancel_mono e.hom]
  apply (constantsLimit U).hom_ext
  intro i
  change (f ≫ e.hom) ≫ Pro.π U i = (g ≫ e.hom) ≫ Pro.π U i
  rw [Category.assoc, Category.assoc]
  exact h _ _

private theorem projection_exists (F : C ⥤ C) (s : F ≅ 𝟭 C) (V : Pro C) :
    ∃ e : (Pro.map F).obj V ≅ V, ∀ (W : C) (a : V ⟶ (constPro C).obj W),
      e.hom ≫ a = (Pro.map F).map a ≫ (Pro.mapConst F).hom.app W ≫
        (constPro C).map (s.hom.app W) := by
  obtain ⟨I, _, _, U, ⟨p⟩⟩ := Pro.exists_presentation V
  let L := Pro.map F
  let t : constPro C ⋙ L ≅ constPro C :=
    Pro.mapConst F ≪≫ Functor.isoWhiskerRight s (constPro C)
  have : PreservesLimit (U ⋙ constPro C) L := extend_preserves U _
  let q := (IsLimit.postcomposeHomEquiv (Functor.isoWhiskerLeft U t) _).symm
    (isLimitOfPreserves L (constantsLimit U))
  let d : L.obj (Pro.ofDiagram U) ≅ Pro.ofDiagram U := q.conePointUniqueUpToIso (constantsLimit U)
  have hd (i : I) : d.hom ≫ Pro.π U i = L.map (Pro.π U i) ≫ t.hom.app (U.obj i) :=
    q.conePointUniqueUpToIso_hom_comp (constantsLimit U) i
  refine ⟨L.mapIso p ≪≫ d ≪≫ p.symm, fun W a => ?_⟩
  obtain ⟨i, b, hb⟩ := Tower.factor (colimit.isColimit (U.op ⋙ Ind.yoneda))
    (A := op W) (p.inv ≫ a).unop
  obtain ⟨u, rfl⟩ := Ind.yoneda.map_surjective b
  have hu : p.inv ≫ a = Pro.π U i.unop ≫ (constPro C).map u.unop :=
    congrArg Quiver.Hom.op hb.symm
  change (L.map p.hom ≫ d.hom ≫ p.inv) ≫ a = L.map a ≫ t.hom.app W
  rw [Category.assoc, Category.assoc, hu, ← Category.assoc d.hom, hd, Category.assoc,
    ← t.hom.naturality, Functor.comp_map, ← Category.assoc (L.map (Pro.π U _)),
    ← L.map_comp, ← hu, ← Category.assoc, ← L.map_comp, Iso.hom_inv_id_assoc]

end Towers

local notation "B" => baseChange
local notation "P" => proChange

/-- The comparison with a constant chart, using the specified pro-object projection. -/
@[expose] def proConstant (m : Y ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (W : AnalyticEtale X) :
    (P m hX hY).obj ((ν_X X hX).obj W) ≅ (ν_X Y hY).obj ((B m hY).obj W) :=
  ObjectProperty.isoMk _ ((Pro.mapConst (B m hY)).app W)

/-- Base change of any map to a constant chart. -/
@[expose] def proStage (m : Y ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {V : AnalyticProEtale X hX} {W : AnalyticEtale X}
    (a : V ⟶ (ν_X X hX).obj W) :
    (P m hX hY).obj V ⟶ (ν_X Y hY).obj ((B m hY).obj W) :=
  (P m hX hY).map a ≫ (proConstant m hX hY W).hom

theorem proStage_precomp (m : Y ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {U V : AnalyticProEtale X hX} {W : AnalyticEtale X}
    (f : U ⟶ V) (a : V ⟶ (ν_X X hX).obj W) :
    (P m hX hY).map f ≫ proStage m hX hY a = proStage m hX hY (f ≫ a) := by
  rw [proStage, proStage, Functor.map_comp, Category.assoc]

theorem proStage_postcomp (m : Y ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {V : AnalyticProEtale X hX} {W D : AnalyticEtale X}
    (a : V ⟶ (ν_X X hX).obj W) (f : W ⟶ D) :
    proStage m hX hY (a ≫ (ν_X X hX).map f) =
      proStage m hX hY a ≫ (ν_X Y hY).map ((B m hY).map f) := by
  rw [proStage, proStage, Functor.map_comp, Category.assoc, Category.assoc]
  congr 1
  apply InducedCategory.hom_ext
  exact (Pro.mapConst (B m hY)).hom.naturality f

/-- Stages jointly detect maps to a changed tower. -/
theorem proStage_ext (m : Y ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {V : AnalyticProEtale X hX}
    {U : AnalyticProEtale Y hY} {f g : U ⟶ (P m hX hY).obj V}
    (h : ∀ (W : AnalyticEtale X) (a : V ⟶ (ν_X X hX).obj W),
      f ≫ proStage m hX hY a = g ≫ proStage m hX hY a) : f = g := by
  have aux (W : AnalyticEtale X) (a : V ⟶ (ν_X X hX).obj W) :
      f ≫ (P m hX hY).map a = g ≫ (P m hX hY).map a := by
    rw [← cancel_mono (proConstant m hX hY W).hom, Category.assoc, Category.assoc]
    exact h W a
  apply InducedCategory.hom_ext
  obtain ⟨I, _, _, D, _, ⟨e⟩⟩ := V.property
  let L := Pro.map (B m hY)
  have : PreservesLimit (D ⋙ constPro _) L := extend_preserves D _
  apply (cancel_mono (L.map e.hom)).mp
  apply (isLimitOfPreserves L (constantsLimit D)).hom_ext
  intro i
  change (f.hom ≫ L.map e.hom) ≫ L.map (Pro.π D i) = (g.hom ≫ L.map e.hom) ≫ L.map (Pro.π D i)
  erw [Category.assoc, Category.assoc, ← L.map_comp]
  have hh := aux (D.obj i) (ObjectProperty.homMk (e.hom ≫ Pro.π D i))
  exact congrArg InducedCategory.Hom.hom hh

/-- The projection from a chart changed along the identity. -/
@[expose] def chartIdentity (hX : X.IsLocallyNoetherianAnalytic) :
    B (𝟙 X) hX ≅ 𝟭 (AnalyticEtale X) :=
  NatIso.ofComponents (fun W =>
    let p := proj (𝟙 X) hX W
    have hp : p ≫ W.π = (changeObj (𝟙 X) hX W).π :=
      (changeSquare (𝟙 X) hX W).w.symm.trans (Category.comp_id _)
    letI hpIso : IsIso p := (changeSquare (𝟙 X) hX W).isIso_snd_of_isIso
    { hom := homMk p hp
      inv := homMk (@CategoryTheory.inv _ _ _ _ p hpIso) (by
        erw [← hp, IsIso.inv_hom_id_assoc]
        rfl)
      hom_inv_id := by
        apply (toAdic X).map_injective
        erw [Functor.map_comp, map_homMk, map_homMk, IsIso.hom_inv_id, (toAdic X).map_id]
      inv_hom_id := by
        apply (toAdic X).map_injective
        erw [Functor.map_comp, map_homMk, map_homMk, IsIso.inv_hom_id, (toAdic X).map_id] })
    (by
      intro U V f
      apply (toAdic X).map_injective
      rw [Functor.map_comp, Functor.map_comp]
      exact baseChange_proj (𝟙 X) hX f)

section

private def unitAt (hX : X.IsLocallyNoetherianAnalytic) (V : AnalyticProEtale X hX) :
    (P (𝟙 X) hX hX).obj V ≅ V :=
  ObjectProperty.isoMk _ (projection_exists _ (chartIdentity hX) V.obj).choose

private theorem unitAt_stage (hX : X.IsLocallyNoetherianAnalytic)
    {V : AnalyticProEtale X hX} {W : AnalyticEtale X} (a : V ⟶ (ν_X X hX).obj W) :
    (unitAt hX V).hom ≫ a =
      proStage (𝟙 X) hX hX a ≫ (ν_X X hX).map ((chartIdentity hX).hom.app W) := by
  rw [proStage, Category.assoc]
  apply InducedCategory.hom_ext
  exact (projection_exists _ (chartIdentity hX) V.obj).choose_spec W a.hom

/-- The identity change acts by the projection from the identity pullback. -/
def proChangeId (hX : X.IsLocallyNoetherianAnalytic) :
    P (𝟙 X) hX hX ≅ 𝟭 (AnalyticProEtale X hX) :=
  NatIso.ofComponents (unitAt hX) (by
    intro U V f
    change (P (𝟙 X) hX hX).map f ≫ (unitAt hX V).hom = (unitAt hX U).hom ≫ f
    apply InducedCategory.hom_ext
    apply constant_ext
    intro W a
    let r : V ⟶ (ν_X X hX).obj W := ObjectProperty.homMk a
    have h : ((P (𝟙 X) hX hX).map f ≫ (unitAt hX V).hom) ≫ r =
        ((unitAt hX U).hom ≫ f) ≫ r := by
      rw [Category.assoc, Category.assoc, unitAt_stage, unitAt_stage,
        ← Category.assoc, proStage_precomp]
    exact congrArg InducedCategory.Hom.hom h)

end

/-- Every stage of the identity comparison is the projection of the chart. -/
theorem proChangeId_stage (hX : X.IsLocallyNoetherianAnalytic)
    {V : AnalyticProEtale X hX} {W : AnalyticEtale X} (a : V ⟶ (ν_X X hX).obj W) :
    (proChangeId hX).hom.app V ≫ a =
      proStage (𝟙 X) hX hX a ≫ (ν_X X hX).map ((chartIdentity hX).hom.app W) :=
  unitAt_stage hX a

/-- The stage equations determine the identity projection at a tower. -/
theorem proChangeId_apply (hX : X.IsLocallyNoetherianAnalytic) (V : AnalyticProEtale X hX)
    (f : (P (𝟙 X) hX hX).obj V ⟶ V) :
    f = (proChangeId hX).hom.app V ↔
      ∀ (W : AnalyticEtale X) (a : V ⟶ (ν_X X hX).obj W),
        f ≫ a = proStage (𝟙 X) hX hX a ≫ (ν_X X hX).map ((chartIdentity hX).hom.app W) := by
  constructor
  · rintro rfl W a
    exact proChangeId_stage hX a
  intro h
  apply InducedCategory.hom_ext
  apply constant_ext
  intro W a
  let b : V ⟶ (ν_X X hX).obj W := ObjectProperty.homMk a
  exact congrArg InducedCategory.Hom.hom ((h W b).trans (proChangeId_stage hX b).symm)

/-- Identity projection for any given representative of the identity. -/
@[expose] def proChangeIdOf (m : X ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (h : m = 𝟙 X) : P m hX hX ≅ 𝟭 (AnalyticProEtale X hX) :=
  eqToIso (congrArg (fun a => P a hX hX) h) ≪≫ proChangeId hX

/-- The projection for a literal identity has no transport factor. -/
theorem proChangeIdOf_refl (hX : X.IsLocallyNoetherianAnalytic) :
    proChangeIdOf (𝟙 X) hX rfl = proChangeId hX :=
  Iso.ext (Category.id_comp _)

/-- Chart comparison for a specified composite. -/
@[expose] def chartComposition (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (h : n ≫ m = k) : B m hY ⋙ B n hZ ≅ B k hZ :=
  baseChangeComp m n hY hZ ≪≫ eqToIso (congrArg (fun a => B a hZ) h)

section

private def chartProjection (m : Y ⟶ X) (hY : Y.IsLocallyNoetherianAnalytic)
    (W : AnalyticEtale X) : (toAdic Y).obj ((B m hY).obj W) ⟶ (toAdic X).obj W :=
  proj m hY W

private theorem chartProjection_map (m : Y ⟶ X) (hY : Y.IsLocallyNoetherianAnalytic)
    {W D : AnalyticEtale X} (a : W ⟶ D) :
    (toAdic Y).map ((B m hY).map a) ≫ chartProjection m hY D =
      chartProjection m hY W ≫ (toAdic X).map a :=
  baseChange_proj m hY a

private theorem chartProjection_ext (m : Y ⟶ X) (hY : Y.IsLocallyNoetherianAnalytic)
    {U : AnalyticEtale Y} {W : AnalyticEtale X} {a b : U ⟶ (B m hY).obj W}
    (h : (toAdic Y).map a ≫ chartProjection m hY W =
      (toAdic Y).map b ≫ chartProjection m hY W) : a = b :=
  (toAdic Y).map_injective ((changeSquare m hY W).hom_ext ((w a).trans (w b).symm) h)

private theorem chartProjection_comp (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (h : n ≫ m = k) (W : AnalyticEtale X) :
    (toAdic Z).map ((chartComposition m n k hY hZ h).hom.app W) ≫ chartProjection k hZ W =
      chartProjection n hZ ((B m hY).obj W) ≫ chartProjection m hY W := by
  subst k
  have he : chartComposition m n (n ≫ m) hY hZ rfl = baseChangeComp m n hY hZ :=
    Iso.ext (Category.comp_id _)
  rw [he]
  exact baseChangeComp_proj m n hY hZ W

private theorem chart_assoc (m : Y ⟶ X) (n : Z ⟶ Y) (l : T ⟶ Z)
    (k : Z ⟶ X) (r : T ⟶ Y) (s : T ⟶ X)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (hT : T.IsLocallyNoetherianAnalytic)
    (hk : n ≫ m = k) (hr : l ≫ n = r) (hs : l ≫ k = s) (ht : r ≫ m = s)
    (W : AnalyticEtale X) :
    (B l hT).map ((chartComposition m n k hY hZ hk).hom.app W) ≫
        (chartComposition k l s hZ hT hs).hom.app W =
      (chartComposition n l r hZ hT hr).hom.app ((B m hY).obj W) ≫
        (chartComposition m r s hY hT ht).hom.app W := by
  apply chartProjection_ext
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    chartProjection_comp, chartProjection_comp, reassoc_of% chartProjection_map,
    chartProjection_comp, reassoc_of% chartProjection_comp]
  rfl

end

section

variable (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)

private def towerComparison (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) :
    Pro.map (B m hY) ⋙ Pro.map (B n hZ) ⟶ Pro.map (B k hZ) :=
  stageChange (B m hY) (B n hZ ⋙ constPro _) (B k hZ ⋙ constPro _)
    (Functor.whiskerRight (chartComposition m n k hY hZ h).hom (constPro _))

private theorem towerConstant (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) (W : AnalyticEtale X) :
    (towerComparison m n k hY hZ h).app ((constPro _).obj W) ≫
        (Pro.mapConst (B k hZ)).hom.app W =
      (Pro.map (B n hZ)).map ((Pro.mapConst (B m hY)).hom.app W) ≫
        (Pro.mapConst (B n hZ)).hom.app ((B m hY).obj W) ≫
          (constPro _).map ((chartComposition m n k hY hZ h).hom.app W) := by
  rw [Pro.mapConst_hom_app, Pro.mapConst_hom_app, Pro.mapConst_hom_app]
  exact stageChange_constant _ _ _ _ W

private theorem towerIso (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) :
    IsIso (Functor.whiskerLeft (objects (ProEtale.analyticData X hX)).ι
      (towerComparison m n k hY hZ h)) := by
  refine detectConstants (ProEtale.analyticData X hX)
    (Pro.map (B m hY) ⋙ Pro.map (B n hZ)) (Pro.map (B k hZ))
    (fun W => change_preserves W _ _) (fun W => extend_preserves W _) _ fun W => ?_
  apply (isIso_comp_right_iff ((towerComparison m n k hY hZ h).app ((constPro _).obj W))
    ((Pro.mapConst (B k hZ)).hom.app W)).mp
  rw [towerConstant]
  infer_instance

/-- The composition isomorphism constructed by extending the given chart comparison.
Its stage formula characterizes it uniquely, including for a nonliteral composite. -/
def proComposition (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) :
    P m hX hY ⋙ P n hY hZ ≅ P k hX hZ :=
  have := towerIso m n k hX hY hZ h
  let e := asIso (Functor.whiskerLeft (objects (ProEtale.analyticData X hX)).ι
    (towerComparison m n k hY hZ h))
  NatIso.ofComponents (fun V => ObjectProperty.isoMk _ (e.app V)) (by
    intro U V f
    apply InducedCategory.hom_ext
    exact e.hom.naturality f)

/-- On underlying pro-objects this is the extension of the transported chart map. -/
theorem proComposition_apply (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (h : n ≫ m = k) (V : AnalyticProEtale X hX) :
    ((proComposition m n k hX hY hZ h).hom.app V).hom =
      (stageChange (B m hY) (B n hZ ⋙ constPro _) (B k hZ ⋙ constPro _)
        (Functor.whiskerRight (chartComposition m n k hY hZ h).hom (constPro _))).app V.obj := by
  rfl

/-- The component on the constant tower is induced by the comparison of charts. -/
theorem proComposition_constant (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (h : n ≫ m = k) (W : AnalyticEtale X) :
    (proComposition m n k hX hY hZ h).hom.app ((ν_X X hX).obj W) ≫
        (proConstant k hX hZ W).hom =
      (P n hY hZ).map (proConstant m hX hY W).hom ≫
        (proConstant n hY hZ ((B m hY).obj W)).hom ≫
          (ν_X Z hZ).map ((chartComposition m n k hY hZ h).hom.app W) := by
  apply InducedCategory.hom_ext
  exact towerConstant m n k hY hZ h W

/-- By naturality the formula holds for every map into a constant tower. -/
theorem proComposition_stage (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (h : n ≫ m = k) {V : AnalyticProEtale X hX} {W : AnalyticEtale X}
    (a : V ⟶ (ν_X X hX).obj W) :
    (proComposition m n k hX hY hZ h).hom.app V ≫ proStage k hX hZ a =
      proStage n hY hZ (proStage m hX hY a) ≫
        (ν_X Z hZ).map ((chartComposition m n k hY hZ h).hom.app W) := by
  rw [proStage, ← Category.assoc, ← NatTrans.naturality, Category.assoc,
    proComposition_constant, Functor.comp_map, proStage, proStage, Functor.map_comp,
    Category.assoc, Category.assoc]

end

/-- The two bracketings of a triple base change agree for any prescribed composites. -/
theorem proComposition_assoc (m : Y ⟶ X) (n : Z ⟶ Y) (l : T ⟶ Z)
    (k : Z ⟶ X) (r : T ⟶ Y) (s : T ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (hT : T.IsLocallyNoetherianAnalytic)
    (hk : n ≫ m = k) (hr : l ≫ n = r) (hs : l ≫ k = s) (ht : r ≫ m = s) :
    Functor.isoWhiskerRight (proComposition m n k hX hY hZ hk) (P l hZ hT) ≪≫
        proComposition k l s hX hZ hT hs =
      Functor.associator (P m hX hY) (P n hY hZ) (P l hZ hT) ≪≫
        Functor.isoWhiskerLeft (P m hX hY) (proComposition n l r hY hZ hT hr) ≪≫
          proComposition m r s hX hY hT ht := by
  apply Iso.ext
  apply NatTrans.ext
  funext V
  change (P l hZ hT).map ((proComposition m n k hX hY hZ hk).hom.app V) ≫
      (proComposition k l s hX hZ hT hs).hom.app V =
    𝟙 _ ≫ (proComposition n l r hY hZ hT hr).hom.app ((P m hX hY).obj V) ≫
      (proComposition m r s hX hY hT ht).hom.app V
  rw [Category.id_comp]
  apply proStage_ext
  intro W a
  rw [Category.assoc, Category.assoc, proComposition_stage, proComposition_stage,
    ← Category.assoc, proStage_precomp, proComposition_stage, proStage_postcomp,
    Category.assoc, ← Functor.map_comp, chart_assoc m n l k r s hY hZ hT hk hr hs ht,
    Functor.map_comp, ← Category.assoc _ (proStage r _ _ _), proComposition_stage,
    Category.assoc]

section

private theorem chart_left (m : Y ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (W : AnalyticEtale X) :
    (chartComposition (𝟙 X) m m hX hY (Category.comp_id m)).hom.app W =
      (B m hY).map ((chartIdentity hX).hom.app W) := by
  apply chartProjection_ext
  exact (chartProjection_comp (𝟙 X) m m hX hY (Category.comp_id m) W).trans
    (chartProjection_map m hY ((chartIdentity hX).hom.app W)).symm

private theorem chart_right (m : Y ⟶ X) (hY : Y.IsLocallyNoetherianAnalytic)
    (W : AnalyticEtale X) :
    (chartComposition m (𝟙 Y) m hY hY (Category.id_comp m)).hom.app W =
      (chartIdentity hY).hom.app ((B m hY).obj W) := by
  apply chartProjection_ext
  rw [chartProjection_comp]
  rfl

end

/-- Removing the first identity change agrees with the composition comparison. -/
theorem proComposition_left (m : Y ⟶ X) (u : X ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hu : u = 𝟙 X) (h : m ≫ u = m) :
    proComposition u m m hX hX hY h =
      Functor.isoWhiskerRight (proChangeIdOf u hX hu) (P m hX hY) ≪≫
        Functor.leftUnitor (P m hX hY) := by
  subst u
  rw [proChangeIdOf_refl]
  apply Iso.ext
  apply NatTrans.ext
  funext V
  change (proComposition (𝟙 X) m m hX hX hY h).hom.app V =
    (P m hX hY).map ((proChangeId hX).hom.app V) ≫ 𝟙 _
  rw [Category.comp_id]
  apply proStage_ext
  intro W a
  rw [proComposition_stage, proStage_precomp, proChangeId_stage, proStage_postcomp, chart_left]

/-- Removing the second identity change agrees with the composition comparison. -/
theorem proComposition_right (m : Y ⟶ X) (u : Y ⟶ Y)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hu : u = 𝟙 Y) (h : u ≫ m = m) :
    proComposition m u m hX hY hY h =
      Functor.isoWhiskerLeft (P m hX hY) (proChangeIdOf u hY hu) ≪≫
        Functor.rightUnitor (P m hX hY) := by
  subst u
  rw [proChangeIdOf_refl]
  apply Iso.ext
  apply NatTrans.ext
  funext V
  change (proComposition m (𝟙 Y) m hX hY hY h).hom.app V =
    (proChangeId hY).hom.app ((P m hX hY).obj V) ≫ 𝟙 _
  rw [Category.comp_id]
  apply proStage_ext
  intro W a
  rw [proComposition_stage, proChangeId_stage, chart_right]

/-- Changing the representative of a composite only transports the target functor. -/
theorem proComposition_transport (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) :
    proComposition m n k hX hY hZ h =
      proComposition m n (n ≫ m) hX hY hZ rfl ≪≫
        eqToIso (congrArg (fun a => P a hX hZ) h) := by
  subst k
  exact Iso.ext (Category.comp_id _).symm

/-- The underlying pro-object map for a literal composite is the stage extension. -/
theorem proComposition_hom_app (m : Y ⟶ X) (n : Z ⟶ Y)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (V : AnalyticProEtale X hX) :
    ((proComposition m n (n ≫ m) hX hY hZ rfl).hom.app V).hom =
      (stageChange (B m hY) (B n hZ ⋙ constPro _) (B (n ≫ m) hZ ⋙ constPro _)
        (Functor.whiskerRight (baseChangeComp m n hY hZ).hom (constPro _))).app V.obj := by
  have he : chartComposition m n (n ≫ m) hY hZ rfl = baseChangeComp m n hY hZ :=
    Iso.ext (Category.comp_id _)
  rw [proComposition_apply, he]

/-- To identify the Witt comparison it suffices to compute it on constants.
The comparison is then fixed on every stage of every tower. -/
theorem proChangeOf_eq_iff (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) :
    proChangeOf m n k hX hY hZ h = proComposition m n k hX hY hZ h ↔
      ∀ W : AnalyticEtale X,
        (proChangeOf m n k hX hY hZ h).hom.app ((ν_X X hX).obj W) ≫
            (proConstant k hX hZ W).hom =
          (P n hY hZ).map (proConstant m hX hY W).hom ≫
            (proConstant n hY hZ ((B m hY).obj W)).hom ≫
              (ν_X Z hZ).map ((chartComposition m n k hY hZ h).hom.app W) := by
  constructor
  · intro e
    rw [e]
    exact proComposition_constant m n k hX hY hZ h
  intro hc
  apply Iso.ext
  apply NatTrans.ext
  funext V
  apply proStage_ext
  intro W a
  rw [proStage, ← Category.assoc, ← Category.assoc, ← NatTrans.naturality,
    ← NatTrans.naturality, Category.assoc, Category.assoc, hc, proComposition_constant]

/-- Identification with the literal comparison in the pro-étale pushforward. -/
theorem proChangeComp_eq (m : Y ⟶ X) (n : Z ⟶ Y)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) :
    proChangeComp m n hX hY hZ = proComposition m n (n ≫ m) hX hY hZ rfl := by
  apply Iso.ext
  apply NatTrans.ext
  funext V
  apply InducedCategory.hom_ext
  exact (proChangeComp_apply m n hX hY hZ V).trans (proComposition_hom_app m n hX hY hZ V).symm

/-- Identification with the comparison used by Witt modules. -/
theorem proChangeOf_eq (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) :
    proChangeOf m n k hX hY hZ h = proComposition m n k hX hY hZ h := by
  rw [proChangeOf_def, proChangeComp_eq, ← proComposition_transport]

/-- By naturality the formula holds for every map into a constant tower. -/
theorem proChangeOf_stage (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (h : n ≫ m = k) {V : AnalyticProEtale X hX} {W : AnalyticEtale X}
    (a : V ⟶ (ν_X X hX).obj W) :
    (proChangeOf m n k hX hY hZ h).hom.app V ≫ proStage k hX hZ a =
      proStage n hY hZ (proStage m hX hY a) ≫
        (ν_X Z hZ).map ((chartComposition m n k hY hZ h).hom.app W) := by
  simp only [proChangeOf_eq]
  exact proComposition_stage m n k hX hY hZ h a

/-- The two bracketings of a triple base change agree for any prescribed composites. -/
theorem proChangeOf_assoc (m : Y ⟶ X) (n : Z ⟶ Y) (l : T ⟶ Z)
    (k : Z ⟶ X) (r : T ⟶ Y) (s : T ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (hT : T.IsLocallyNoetherianAnalytic)
    (hk : n ≫ m = k) (hr : l ≫ n = r) (hs : l ≫ k = s) (ht : r ≫ m = s) :
    Functor.isoWhiskerRight (proChangeOf m n k hX hY hZ hk) (P l hZ hT) ≪≫
        proChangeOf k l s hX hZ hT hs =
      Functor.associator (P m hX hY) (P n hY hZ) (P l hZ hT) ≪≫
        Functor.isoWhiskerLeft (P m hX hY) (proChangeOf n l r hY hZ hT hr) ≪≫
          proChangeOf m r s hX hY hT ht := by
  simp only [proChangeOf_eq]
  exact proComposition_assoc m n l k r s hX hY hZ hT hk hr hs ht

/-- Removing the first identity change agrees with the composition comparison. -/
theorem proChangeOf_left (m : Y ⟶ X) (u : X ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hu : u = 𝟙 X) (h : m ≫ u = m) :
    proChangeOf u m m hX hX hY h =
      Functor.isoWhiskerRight (proChangeIdOf u hX hu) (P m hX hY) ≪≫
        Functor.leftUnitor (P m hX hY) := by
  simp only [proChangeOf_eq]
  exact proComposition_left m u hX hY hu h

/-- Removing the second identity change agrees with the composition comparison. -/
theorem proChangeOf_right (m : Y ⟶ X) (u : Y ⟶ Y)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hu : u = 𝟙 Y) (h : u ≫ m = m) :
    proChangeOf m u m hX hY hY h =
      Functor.isoWhiskerLeft (P m hX hY) (proChangeIdOf u hY hu) ≪≫
        Functor.rightUnitor (P m hX hY) := by
  simp only [proChangeOf_eq]
  exact proComposition_right m u hX hY hu h

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
