module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAnalyticPost
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorProComposition
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison_Sheafify

/-!
# Restricting integral and Witt sections along an open immersion

Paper: Complete, Theorem I.3.5.3.1, pp. 102–103, BMS §§5, 9 and Sch1 §§3–4.
The mate of integral pullback is invertible on constant charts, hence on all
towers. Its restriction square is computed before completion or sheafification.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace
open AnalyticSite AnalyticEtale ProEtale FormalLeg.PushComposition FixedCech.Rigid
open LocalizedTower PrincipalCech

variable {X Y Z T : AdicSpace.{0}}

local notation "Γ" A:max => (Functor.op (toAdic A) ⋙ adicPlus)
local notation "I(" A ", " h ")" => integralPresheaf (ProEtale.analyticData A h) (Γ A)
local notation "P" => proChange

/-- Pull integral sections along a map of towers over an arbitrary base morphism. -/
@[expose] def postIntegralPull (m : Y ⟶ X) {hX : X.IsLocallyNoetherianAnalytic}
    {hY : Y.IsLocallyNoetherianAnalytic} {U : AnalyticProEtale X hX}
    {V : AnalyticProEtale Y hY} (a : V ⟶ (P m hX hY).obj U) :
    I(X, hX).obj (op U) ⟶ I(Y, hY).obj (op V) :=
  (integralChange m hX hY).app (op U) ≫ I(Y, hY).map a.op

section Stages

private def fromChart {hX : X.IsLocallyNoetherianAnalytic} {U : AnalyticProEtale X hX}
    {W : AnalyticEtale X} (a : U ⟶ (ν_X X hX).obj W) :
    (Γ X).obj (op W) ⟶ I(X, hX).obj (op U) :=
  (Pro.atConstant (Γ X).rightOp W).unop ≫ I(X, hX).map a.op

private theorem fromChart_pre {hX : X.IsLocallyNoetherianAnalytic}
    {U V : AnalyticProEtale X hX} {W : AnalyticEtale X}
    (a : U ⟶ (ν_X X hX).obj W) (b : V ⟶ U) :
    fromChart a ≫ I(X, hX).map b.op = fromChart (b ≫ a) := by
  erw [fromChart, fromChart, op_comp, Functor.map_comp, Category.assoc]

private theorem fromChart_post {hX : X.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale X hX} {W D : AnalyticEtale X}
    (a : U ⟶ (ν_X X hX).obj W) (b : W ⟶ D) :
    fromChart (a ≫ (ν_X X hX).map b) = (Γ X).map b.op ≫ fromChart a := by
  have e : (Pro.atConstant (Γ X).rightOp D).unop ≫ I(X, hX).map ((ν_X X hX).map b).op =
      (Γ X).map b.op ≫ (Pro.atConstant (Γ X).rightOp W).unop :=
    congrArg Quiver.Hom.unop ((Pro.extendConst (Γ X).rightOp).hom.naturality b)
  erw [fromChart, fromChart, op_comp, Functor.map_comp, ← Category.assoc, e, Category.assoc]

private theorem fromChart_change (m : Y ⟶ X) (hY : Y.IsLocallyNoetherianAnalytic)
    {hX : X.IsLocallyNoetherianAnalytic} {U : AnalyticProEtale X hX}
    {W : AnalyticEtale X} (a : U ⟶ (ν_X X hX).obj W) :
    fromChart a ≫ (integralChange m hX hY).app (op U) =
      (chartSectionsChange m hY).app (op W) ≫ fromChart (proStage m hX hY a) := by
  erw [fromChart, Category.assoc, (integralChange m hX hY).naturality a.op,
    ← Category.assoc]
  erw [integralChange_constant, Category.assoc, Category.assoc]
  erw [fromChart, proStage, op_comp, Functor.map_comp]
  rw [← Pro.mapConst_hom_app (baseChange m hY) W]
  rfl

private theorem chart_comp (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (h : n ≫ m = k) (W : AnalyticEtale X) :
    (chartSectionsChange m hY).app (op W) ≫
        (chartSectionsChange n hZ).app (op ((baseChange m hY).obj W)) =
      (chartSectionsChange k hZ).app (op W) ≫
        (Γ Z).map ((chartComposition m n k hY hZ h).hom.app W).op := by
  subst k
  have he : chartComposition m n (n ≫ m) hY hZ rfl = baseChangeComp m n hY hZ :=
    Iso.ext (Category.comp_id _)
  rw [he]
  exact (adicPlus.map_comp _ _).symm.trans
    ((congrArg (fun f => adicPlus.map (Quiver.Hom.op f))
      (baseChangeComp_proj m n hY hZ W).symm).trans (adicPlus.map_comp _ _))

private theorem stage_paste {A B C D E F G H : CommRingCat.{0}}
    {a : A ⟶ B} {m : B ⟶ C} {n : C ⟶ D} {k : B ⟶ E} {t : E ⟶ D}
    {u : A ⟶ F} {v : F ⟶ H} {w : A ⟶ G} {e : G ⟶ H}
    {b : F ⟶ C} {c : H ⟶ D} {d : G ⟶ E}
    (hm : a ≫ m = u ≫ b) (hn : b ≫ n = v ≫ c) (hk : a ≫ k = w ≫ d)
    (hu : u ≫ v = w ≫ e) (hd : d ≫ t = e ≫ c) :
    a ≫ m ≫ n = a ≫ k ≫ t := by
  rw [← Category.assoc, hm, Category.assoc, hn, ← Category.assoc, hu, Category.assoc,
    ← Category.assoc a, hk, Category.assoc, hd]

private theorem fromChart_comp (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k)
    {U : AnalyticProEtale X hX} {W : AnalyticEtale X} (a : U ⟶ (ν_X X hX).obj W) :
    fromChart a ≫ (integralChange m hX hY).app (op U) ≫
        (integralChange n hY hZ).app (op ((P m hX hY).obj U)) =
      fromChart a ≫ (integralChange k hX hZ).app (op U) ≫
        I(Z, hZ).map ((proComposition m n k hX hY hZ h).hom.app U).op := by
  refine stage_paste (fromChart_change m hY a)
    (fromChart_change n hZ (proStage m hX hY a)) (fromChart_change k hZ a)
    (chart_comp m n k hY hZ h W) ?_
  erw [fromChart_pre, proComposition_stage, fromChart_post]
  rfl

/-- Integral pullback composes with the specified comparison on all ordinary stages. -/
theorem integralChange_proComposition (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) :
    integralChange m hX hY ≫ Functor.whiskerLeft (P m hX hY).op (integralChange n hY hZ) =
      integralChange k hX hZ ≫
        Functor.whiskerRight (NatTrans.op (proComposition m n k hX hY hZ h).hom) I(Z, hZ) := by
  refine sections_ext (ProEtale.analyticData X hX) (Pro.extend (Γ X).rightOp)
    (fun W => extend_preserves W _) fun W => ?_
  let U := (ν_X X hX).obj W
  have : IsIso (fromChart (𝟙 U)) := by
    erw [fromChart, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
    exact isIso_unop (Pro.atConstant (Γ X).rightOp W)
  apply (cancel_epi (fromChart (𝟙 U))).mp
  exact fromChart_comp m n k hX hY hZ h (𝟙 U)

end Stages

/-- Composition for two maps of towers, with any chosen representative of the composite. -/
theorem postIntegralPull_comp (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {hZ : Z.IsLocallyNoetherianAnalytic} (h : n ≫ m = k)
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY} {W : AnalyticProEtale Z hZ}
    (a : V ⟶ (P m hX hY).obj U) (b : W ⟶ (P n hY hZ).obj V) :
    postIntegralPull m a ≫ postIntegralPull n b =
      postIntegralPull k (b ≫ (P n hY hZ).map a ≫
        (proComposition m n k hX hY hZ h).hom.app U) := by
  have e : (integralChange m hX hY).app (op U) ≫
      (integralChange n hY hZ).app (op ((P m hX hY).obj U)) =
    (integralChange k hX hZ).app (op U) ≫
      I(Z, hZ).map ((proComposition m n k hX hY hZ h).hom.app U).op :=
    NatTrans.congr_app (integralChange_proComposition m n k hX hY hZ h) (op U)
  erw [postIntegralPull, postIntegralPull, postIntegralPull, Category.assoc,
    ← Category.assoc (I(Y, hY).map _), (integralChange n hY hZ).naturality a.op,
    Category.assoc, ← Category.assoc, e, Category.assoc, op_comp, op_comp,
    Functor.map_comp, Functor.map_comp, Category.assoc]
  rfl

section Isomorphisms

private theorem isoAt {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (d : F ⟶ G) {U V : C} (e : U ≅ V) (h : IsIso (d.app U)) :
    IsIso (d.app V) := by
  apply (isIso_comp_left_iff (F.map e.hom) _).mp
  rw [d.naturality]
  infer_instance

private theorem mapOpIso {C D : Type*} [Category* C] [Category* D]
    (F : Cᵒᵖ ⥤ D) {U V : C} (f : U ⟶ V) (h : IsIso f) : IsIso (F.map f.op) :=
  inferInstance

end Isomorphisms

section Post

variable (j : Y ⟶ X) [PreAdicSpace.IsOpenImmersion j.hom]

/-- The restriction to the open, given by integral change followed by the unit. -/
@[expose] def integralPost
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    (analyticProPost j hX hY).op ⋙ I(X, hX) ⟶ I(Y, hY) :=
  Functor.whiskerLeft (analyticProPost j hX hY).op (integralChange j hX hY) ≫
    Functor.whiskerRight (NatTrans.op (analyticProPostAdj j hX hY).unit) I(Y, hY)

private theorem chart_iso
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (W : AnalyticEtale Y) :
    IsIso ((chartSectionsChange j hY).app (op ((analyticPost j hX).obj W))) := by
  have := analyticPostAdj_unit_iso j hX hY
  have := isIso_of_hom_comp_eq_id ((toAdic Y).map ((analyticPostAdj j hX hY).unit.app W))
    (analyticPostAdj_unit_apply j hX hY W)
  exact mapOpIso adicPlus _ this

private theorem integral_constant_iso
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (W : AnalyticEtale Y) :
    IsIso ((integralChange j hX hY).app (op ((ν_X X hX).obj ((analyticPost j hX).obj W)))) := by
  let D := (analyticPost j hX).obj W
  have := chart_iso j hX hY W
  apply (isIso_comp_left_iff (Pro.atConstant (Γ X).rightOp D).unop _).mp
  erw [integralChange_constant]
  let f := (Pro.atConstant (Γ Y).rightOp ((baseChange j hY).obj D)).unop
  let g := ((Pro.extend (Γ Y).rightOp).map
    (Pro.atConstant (baseChange j hY ⋙ constPro _) D)).unop
  change IsIso ((chartSectionsChange j hY).app (op D) ≫ f ≫ g)
  have : IsIso f := by unfold f; infer_instance
  have : IsIso g := by unfold g; infer_instance
  infer_instance

private theorem post_constant_iso
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (W : AnalyticEtale Y) :
    IsIso ((integralPost j hX hY).app (op ((ν_X Y hY).obj W))) := by
  let e := (analyticProPostConstant j hX hY).app W
  let d := integralChange j hX hY
  let U := (ν_X Y hY).obj W
  let V := (analyticProPost j hX hY).obj U
  have h : IsIso (d.app (op V)) :=
    isoAt d e.op (integral_constant_iso j hX hY W)
  exact IsIso.comp_isIso' h (mapOpIso (C := AnalyticProEtale Y hY) I(Y, hY)
    ((analyticProPostAdj j hX hY).unit.app U)
    (NatIso.isIso_app_of_isIso (analyticProPostAdj j hX hY).unit U))

/-- The unit mate is invertible on the filtered colimits of integral sections. -/
theorem integralPost_iso
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    IsIso (integralPost j hX hY) := by
  let S := ProEtale.analyticData Y hY
  let L := Pro.extend (Γ Y).rightOp
  let M := Pro.map (analyticPost j hX) ⋙ Pro.extend (Γ X).rightOp
  let α : (objects S).ι ⋙ L ⟶ (objects S).ι ⋙ M := NatTrans.rightOp (integralPost j hX hY)
  have a (W : AnalyticEtale Y) : IsIso (α.app ((ν S).obj W)) := by
    have := post_constant_iso j hX hY W
    exact inferInstanceAs (IsIso ((integralPost j hX hY).app (op ((ν_X Y hY).obj W))).op)
  have := detectConstants S L M (fun U => extend_preserves U _)
    (fun U => change_preserves U _ _) α a
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun U => ?_
  exact (isIso_unop_iff (α.app U.unop)).mpr (NatIso.isIso_app_of_isIso α _)

end Post

section Operations

variable (F : CommRingCat.{0} ⥤ CommRingCat.{0})

/-- Whisker the raw change of integral sections, then restrict along the given tower map. -/
@[expose] def postPull (m : Y ⟶ X) {hX : X.IsLocallyNoetherianAnalytic}
    {hY : Y.IsLocallyNoetherianAnalytic} {U : AnalyticProEtale X hX}
    {V : AnalyticProEtale Y hY} (a : V ⟶ (P m hX hY).obj U) :
    (I(X, hX) ⋙ F).obj (op U) ⟶ (I(Y, hY) ⋙ F).obj (op V) :=
  (Functor.whiskerRight (integralChange m hX hY) F).app (op U) ≫
    (I(Y, hY) ⋙ F).map a.op

/-- Applying the operation to the whole integral pullback gives the same map. -/
theorem postPull_eq (m : Y ⟶ X) {hX : X.IsLocallyNoetherianAnalytic}
    {hY : Y.IsLocallyNoetherianAnalytic} {U : AnalyticProEtale X hX}
    {V : AnalyticProEtale Y hY} (a : V ⟶ (P m hX hY).obj U) :
    postPull F m a = F.map (postIntegralPull m a) :=
  (F.map_comp _ _).symm

variable (j : Y ⟶ X) [PreAdicSpace.IsOpenImmersion j.hom]

/-- The mate of the raw change on sections after applying a ring functor. -/
@[expose] def postRestriction
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    (analyticProPost j hX hY).op ⋙ I(X, hX) ⋙ F ⟶ I(Y, hY) ⋙ F :=
  Functor.whiskerLeft (analyticProPost j hX hY).op
      (Functor.whiskerRight (integralChange j hX hY) F) ≫
    Functor.whiskerRight (NatTrans.op (analyticProPostAdj j hX hY).unit) (I(Y, hY) ⋙ F)

/-- Each component is the raw change followed by restriction along the unit. -/
theorem postRestriction_app
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (U : AnalyticProEtale Y hY) :
    (postRestriction F j hX hY).app (op U) =
      postPull F j ((analyticProPostAdj j hX hY).unit.app U) := by rfl

/-- Every operation on rings preserves the integral comparison isomorphism. -/
theorem postRestriction_iso
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    IsIso (postRestriction F j hX hY) := by
  have := integralPost_iso j hX hY
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun U => ?_
  obtain ⟨U⟩ := U
  rw [postRestriction_app, postPull_eq]
  have hi := NatIso.isIso_app_of_isIso (integralPost j hX hY) (op U)
  exact F.map_isIso ((integralPost j hX hY).app (op U))

/-- The restriction at an individual tower is an isomorphism. -/
theorem postRestriction_app_iso
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (U : AnalyticProEtale Y hY) : IsIso ((postRestriction F j hX hY).app (op U)) := by
  have := postRestriction_iso F j hX hY
  exact NatIso.isIso_app_of_isIso (postRestriction F j hX hY) (op U)

end Operations

local notation "Tₚ" p:max => (completeRing p ⋙ specialTilt p)
local notation "Wₚ" p:max => (completeRing p ⋙ specialTilt p ⋙ fullWitt p)

/-- On every tower the raw Witt change followed by the unit is invertible. -/
theorem wittPost_iso (j : Y ⟶ X) [PreAdicSpace.IsOpenImmersion j.hom]
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (U : AnalyticProEtale Y hY) (p : ℕ) [Fact p.Prime] :
    IsIso ((Functor.whiskerRight (integralChange j hX hY) (Wₚ p)).app
        (op ((analyticProPost j hX hY).obj U)) ≫
      (completedColimit (ProEtale.analyticData Y hY) (Γ Y) p ⋙ specialTilt p ⋙ fullWitt p).map
        ((analyticProPostAdj j hX hY).unit.app U).op) :=
  postRestriction_app_iso (Wₚ p) j hX hY U

section Square

variable (f : Z ⟶ X) (g : T ⟶ Y) (j : Y ⟶ X) (k : T ⟶ Z)
    [PreAdicSpace.IsOpenImmersion j.hom] [PreAdicSpace.IsOpenImmersion k.hom]
    (r : T ⟶ X)

/-- A tower arrow over the global map and a local arrow are mates if the two
unit composites agree after transport to the same base change. -/
@[expose] def PostTranspose
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {hZ : Z.IsLocallyNoetherianAnalytic} {hT : T.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale Y hY} {V : AnalyticProEtale T hT}
    (hf : k ≫ f = r) (hg : g ≫ j = r)
    (a : (analyticProPost k hZ hT).obj V ⟶
      (P f hX hZ).obj ((analyticProPost j hX hY).obj U))
    (b : V ⟶ (P g hY hT).obj U) : Prop :=
  (analyticProPostAdj k hZ hT).unit.app V ≫ (P k hZ hT).map a ≫
      (proComposition f k r hX hZ hT hf).hom.app ((analyticProPost j hX hY).obj U) =
    b ≫ (P g hY hT).map ((analyticProPostAdj j hX hY).unit.app U) ≫
      (proComposition j g r hX hY hT hg).hom.app ((analyticProPost j hX hY).obj U)

variable {f g j k r}

/-- The restriction square on integral sections for arbitrary towers. -/
theorem PostTranspose.integral_square
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {hZ : Z.IsLocallyNoetherianAnalytic} {hT : T.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale Y hY} {V : AnalyticProEtale T hT}
    {hf : k ≫ f = r} {hg : g ≫ j = r}
    {a : (analyticProPost k hZ hT).obj V ⟶
      (P f hX hZ).obj ((analyticProPost j hX hY).obj U)}
    {b : V ⟶ (P g hY hT).obj U} (h : PostTranspose f g j k r hf hg a b) :
    postIntegralPull f a ≫ (integralPost k hZ hT).app (op V) =
      (integralPost j hX hY).app (op U) ≫ postIntegralPull g b :=
  (postIntegralPull_comp f k r hf a ((analyticProPostAdj k hZ hT).unit.app V)).trans
    ((congrArg (postIntegralPull r) h).trans
      (postIntegralPull_comp j g r hg ((analyticProPostAdj j hX hY).unit.app U) b).symm)

/-- The same square for any functor applied to the integral presheaf. -/
theorem PostTranspose.square
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {hZ : Z.IsLocallyNoetherianAnalytic} {hT : T.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale Y hY} {V : AnalyticProEtale T hT}
    {hf : k ≫ f = r} {hg : g ≫ j = r}
    {a : (analyticProPost k hZ hT).obj V ⟶
      (P f hX hZ).obj ((analyticProPost j hX hY).obj U)}
    {b : V ⟶ (P g hY hT).obj U} (h : PostTranspose f g j k r hf hg a b)
    (F : CommRingCat.{0} ⥤ CommRingCat.{0}) :
    postPull F f a ≫ (postRestriction F k hZ hT).app (op V) =
      (postRestriction F j hX hY).app (op U) ≫ postPull F g b := by
  erw [postRestriction_app, postRestriction_app, postPull_eq, postPull_eq, postPull_eq,
    postPull_eq, ← F.map_comp, ← F.map_comp]
  exact congrArg F.map h.integral_square

/-- The restriction square for completed integral sections. -/
theorem PostTranspose.completed_square
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {hZ : Z.IsLocallyNoetherianAnalytic} {hT : T.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale Y hY} {V : AnalyticProEtale T hT}
    {hf : k ≫ f = r} {hg : g ≫ j = r}
    {a : (analyticProPost k hZ hT).obj V ⟶
      (P f hX hZ).obj ((analyticProPost j hX hY).obj U)}
    {b : V ⟶ (P g hY hT).obj U} (h : PostTranspose f g j k r hf hg a b)
    (p : ℕ) :
    postPull (completeRing p) f a ≫ (postRestriction (completeRing p) k hZ hT).app (op V) =
      (postRestriction (completeRing p) j hX hY).app (op U) ≫ postPull (completeRing p) g b :=
  h.square _

/-- The restriction square for the special tilt. -/
theorem PostTranspose.tilt_square
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {hZ : Z.IsLocallyNoetherianAnalytic} {hT : T.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale Y hY} {V : AnalyticProEtale T hT}
    {hf : k ≫ f = r} {hg : g ≫ j = r}
    {a : (analyticProPost k hZ hT).obj V ⟶
      (P f hX hZ).obj ((analyticProPost j hX hY).obj U)}
    {b : V ⟶ (P g hY hT).obj U} (h : PostTranspose f g j k r hf hg a b)
    (p : ℕ) [Fact p.Prime] :
    postPull (Tₚ p) f a ≫ (postRestriction (Tₚ p) k hZ hT).app (op V) =
      (postRestriction (Tₚ p) j hX hY).app (op U) ≫ postPull (Tₚ p) g b :=
  h.square _

/-- The restriction square for Witt vectors of the special tilt. -/
theorem PostTranspose.witt_square
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {hZ : Z.IsLocallyNoetherianAnalytic} {hT : T.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale Y hY} {V : AnalyticProEtale T hT}
    {hf : k ≫ f = r} {hg : g ≫ j = r}
    {a : (analyticProPost k hZ hT).obj V ⟶
      (P f hX hZ).obj ((analyticProPost j hX hY).obj U)}
    {b : V ⟶ (P g hY hT).obj U} (h : PostTranspose f g j k r hf hg a b)
    (p : ℕ) [Fact p.Prime] :
    postPull (Wₚ p) f a ≫ (postRestriction (Wₚ p) k hZ hT).app (op V) =
      (postRestriction (Wₚ p) j hX hY).app (op U) ≫ postPull (Wₚ p) g b :=
  h.square _

end Square

section Scalars

open scoped NormedField Valued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "O" => 𝒪[Cyclo.C c]
local notation "q" => p.val
local notation "S" A:max h:max => ProEtale.analyticData A h

private theorem base_chart (x : O →+* adicPlus.obj (op X))
    {hX : X.IsLocallyNoetherianAnalytic} {U : AnalyticProEtale X hX}
    {W : AnalyticEtale X} (a : U ⟶ (ν_X X hX).obj W) :
    letI := finiteLimits hX
    (integralBase (S X hX) (Γ X) c (analyticScalars c x hX)).app (op U) =
      CommRingCat.ofHom x ≫ adicPlus.map W.π.op ≫ fromChart a := by
  let := finiteLimits hX
  let t := IsTerminal.isTerminalObj (ν (S X hX)) _ (terminalIsTerminal (C := AnalyticEtale X))
  have ht : t.from U = a ≫ (ν_X X hX).map (terminal.from W) := t.hom_ext _ _
  rw [integralBase_app]
  change (CommRingCat.ofHom (analyticScalars c x hX) ≫ _) ≫ I(X, hX).map (t.from U).op = _
  erw [Category.assoc, ht]
  change (CommRingCat.ofHom x ≫ adicPlus.map (⊤_ (AnalyticEtale X)).π.op) ≫
      fromChart (a ≫ (ν_X X hX).map (terminal.from W)) = _
  rw [fromChart_post]
  change (_ ≫ _) ≫ adicPlus.map ((toAdic X).map (terminal.from W)).op ≫ _ = _
  erw [Category.assoc, ← Category.assoc (adicPlus.map _), ← adicPlus.map_comp,
    ← op_comp, AnalyticEtale.w]

private theorem base_projection (m : Y ⟶ X) (hY : Y.IsLocallyNoetherianAnalytic)
    (x : O →+* adicPlus.obj (op X)) (y : O →+* adicPlus.obj (op Y))
    (e : (adicPlus.map m.op).hom.comp x = y) (W : AnalyticEtale X) :
    (CommRingCat.ofHom x ≫ adicPlus.map W.π.op) ≫ (chartSectionsChange m hY).app (op W) =
      CommRingCat.ofHom y ≫ adicPlus.map ((baseChange m hY).obj W).π.op := by
  subst y
  have h : adicPlus.map W.π.op ≫ adicPlus.map (proj m hY W).op =
      adicPlus.map m.op ≫ adicPlus.map (changeObj m hY W).π.op :=
    (adicPlus.map_comp _ _).symm.trans
      ((congrArg (fun f => adicPlus.map (Quiver.Hom.op f))
        (changeSquare m hY W).w.symm).trans (adicPlus.map_comp _ _))
  exact (Category.assoc (CommRingCat.ofHom x) _ _).trans
    ((congrArg (CommRingCat.ofHom x ≫ ·) h).trans (Category.assoc _ _ _).symm)

private theorem base_paste {A B C D E F G : CommRingCat.{0}}
    {x : A ⟶ B} {u : B ⟶ C} {b : C ⟶ D} {m : D ⟶ E} {a : E ⟶ F}
    {d : C ⟶ G} {l : G ⟶ E} {r : G ⟶ F} {y : A ⟶ G}
    (h : (x ≫ u) ≫ d = y) (hb : b ≫ m = d ≫ l) (ha : l ≫ a = r) :
    (x ≫ u ≫ b) ≫ m ≫ a = y ≫ r := by
  rw [Category.assoc, Category.assoc, ← Category.assoc b, hb, Category.assoc, ha,
    ← h, Category.assoc, Category.assoc]

variable (m : Y ⟶ X) (x : 𝒪[c.C] →+* adicPlus.obj (op X))
    (y : 𝒪[c.C] →+* adicPlus.obj (op Y))

/-- Compatibility of integral constants along any tower map over a scalar-preserving map. -/
theorem postIntegralPull_base (e : (adicPlus.map m.op).hom.comp x = y)
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY} (a : V ⟶ (P m hX hY).obj U) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    (integralBase (S X hX) (Γ X) c (analyticScalars c x hX)).app (op U) ≫
      postIntegralPull m a =
    (integralBase (S Y hY) (Γ Y) c (analyticScalars c y hY)).app (op V) := by
  let := finiteLimits hX
  let := finiteLimits hY
  let W := ⊤_ (AnalyticEtale X)
  let t := IsTerminal.isTerminalObj (ν (S X hX)) _ (terminalIsTerminal (C := AnalyticEtale X))
  let b : U ⟶ (ν_X X hX).obj W := t.from U
  erw [base_chart c x b, base_chart c y (a ≫ proStage m hX hY b),
    ← Category.assoc (CommRingCat.ofHom y)]
  exact base_paste (base_projection c m hY x y e W) (fromChart_change m hY b)
    (fromChart_pre (proStage m hX hY b) a)

/-- Pullback on completed integral sections respects the given map from the valuation ring. -/
theorem postPull_completed_base (e : (adicPlus.map m.op).hom.comp x = y)
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY} (a : V ⟶ (P m hX hY).obj U) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    (postPull (completeRing q) m a).hom.comp
        (siteCompletedBase (S X hX) (Γ X) c (analyticScalars c x hX) (op U)) =
      siteCompletedBase (S Y hY) (Γ Y) c (analyticScalars c y hY) (op V) := by
  let := finiteLimits hX
  let := finiteLimits hY
  rw [postPull_eq]
  refine RingHom.ext fun z => (KummerTorus.extend_of q
    (postIntegralPull m a).hom.toIntAlgHom _).trans (congrArg (algebraMap _ _) ?_)
  exact ConcreteCategory.congr_hom (postIntegralPull_base c m x y e a) z

/-- The tilted pullback respects the constants in the special tilt. -/
theorem postPull_tilt_base (e : (adicPlus.map m.op).hom.comp x = y)
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY} (a : V ⟶ (P m hX hY).obj U) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    (postPull (Tₚ q) m a).hom.comp
        (tiltMap q (siteCompletedBase (S X hX) (Γ X) c (analyticScalars c x hX) (op U))) =
      tiltMap q (siteCompletedBase (S Y hY) (Γ Y) c (analyticScalars c y hY) (op V)) := by
  let := finiteLimits hX
  let := finiteLimits hY
  have h := postPull_completed_base c m x y e a
  rw [postPull_eq] at h ⊢
  exact (tiltMap_comp _ _).symm.trans (congrArg (tiltMap q) h)

/-- The raw Witt pullback preserves the actual period scalars, including along the unit. -/
theorem postPull_witt_base (e : (adicPlus.map m.op).hom.comp x = y)
    {hX : X.IsLocallyNoetherianAnalytic} {hY : Y.IsLocallyNoetherianAnalytic}
    {U : AnalyticProEtale X hX} {V : AnalyticProEtale Y hY} (a : V ⟶ (P m hX hY).obj U) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    (postPull (Wₚ q) m a).hom.comp
        (siteAinfBase (S X hX) (Γ X) c (analyticScalars c x hX) (op U)) =
      siteAinfBase (S Y hY) (Γ Y) c (analyticScalars c y hY) (op V) := by
  let := finiteLimits hX
  let := finiteLimits hY
  have h := postPull_tilt_base c m x y e a
  rw [postPull_eq] at h ⊢
  change (WittVector.map (((Tₚ q).map (postIntegralPull m a)).hom)).comp (WittVector.map _) = _
  erw [← WittVector.map_comp, ← RingHom.comp_assoc, h]
  rfl

/-- The vertical comparison for an open immersion is a map over the period ring. -/
theorem wittPost_base [PreAdicSpace.IsOpenImmersion m.hom]
    (e : (adicPlus.map m.op).hom.comp x = y)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (U : AnalyticProEtale Y hY) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    ((postRestriction (Wₚ q) m hX hY).app (op U)).hom.comp
        (siteAinfBase (S X hX) (Γ X) c (analyticScalars c x hX)
          (op ((analyticProPost m hX hY).obj U))) =
      siteAinfBase (S Y hY) (Γ Y) c (analyticScalars c y hY) (op U) :=
  postPull_witt_base c m x y e ((analyticProPostAdj m hX hY).unit.app U)

end Scalars

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
