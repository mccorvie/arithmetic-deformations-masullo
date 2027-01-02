module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorOpenChart_Completed
import Masullo.PartI.Chapter3.EtaleFrames.OperatorWittPost

/-!
# Inverse image of the Witt sheaf on an analytic open

Paper: Complete I.3.5.3.1, pp. 102–103. Restrict along the open at the level
of integral sections, sheafify the reductions, and pass to the Frobenius
limit. All the isomorphism tests concern the actual coefficient morphism.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.OpenRows

open CategoryTheory Limits Opposite TauCeti TauCeti.AdicSpace
open AnalyticSite AnalyticEtale ProEtale FixedCech FormalLeg
open ProperPullback PrincipalOpens
open scoped NormedField Valued
attribute [local instance 10000] directSheafify
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Sheaf

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    {L : B ⥤ C} {U : C ⥤ B} [L.IsContinuous K J] [U.IsContinuous J K]
    (a : L ⊣ U)
    {W : Type 2} [Category.{1} W] [HasWeakSheafify J W] [HasWeakSheafify K W]

include a in
private theorem restrictedUnit (P : Cᵒᵖ ⥤ W) :
    IsIso ((presheafToSheaf K W).map
      ((Functor.obj (Functor.whiskeringLeft _ _ W) L.op).map (toSheafify J P))) := by
  let c := (a.op.whiskerLeft W).comp (sheafificationAdjunction K W)
  let d := (sheafificationAdjunction J W).comp (a.sheafPushforwardContinuous (E := W) K J)
  have h := (J.W_iff _).mp (J.W_toSheafify P)
  exact (NatIso.isIso_map_iff (c.leftAdjointUniq d) (toSheafify J P)).mpr
    ((L.sheafPushforwardContinuous W K J).map_isIso ((presheafToSheaf J W).map (toSheafify J P)))

private theorem postUnit {P : Cᵒᵖ ⥤ W} {Q : Bᵒᵖ ⥤ W}
    (α : P ⟶ U.op ⋙ Q)
    (f : (presheafToSheaf J W).obj P ⟶
      (U.sheafPushforwardContinuous W J K).obj ((presheafToSheaf K W).obj Q))
    (e : toSheafify J P ≫ f.hom = α ≫ Functor.whiskerLeft U.op (toSheafify K Q)) :
    (Functor.obj (Functor.whiskeringLeft _ _ W) L.op).map (toSheafify J P) ≫
      (((a.sheafPushforwardContinuous (E := W) K J).homEquiv _ _).symm f).hom =
      (Functor.whiskerLeft L.op α ≫ Functor.whiskerRight (NatTrans.op a.unit) Q) ≫
        toSheafify K Q := by
  rw [Adjunction.homEquiv_counit]
  apply NatTrans.ext
  funext i
  have h := NatTrans.congr_app e (L.op.obj i)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h
  change (toSheafify J P).app (L.op.obj i) ≫ f.hom.app (L.op.obj i) ≫
    (𝟙 _ ≫ (sheafify K Q).map (a.unit.app i.unop).op ≫ 𝟙 _) =
      (α.app (L.op.obj i) ≫ Q.map (a.unit.app i.unop).op) ≫ (toSheafify K Q).app i
  erw [Category.id_comp, Category.comp_id, ← Category.assoc, h, Category.assoc,
    ← (toSheafify K Q).naturality, Category.assoc]
  rfl

private theorem postSections {P : Cᵒᵖ ⥤ W} {Q : Bᵒᵖ ⥤ W}
    (α : P ⟶ U.op ⋙ Q)
    (f : (presheafToSheaf J W).obj P ⟶
      (U.sheafPushforwardContinuous W J K).obj ((presheafToSheaf K W).obj Q))
    (e : toSheafify J P ≫ f.hom = α ≫ Functor.whiskerLeft U.op (toSheafify K Q))
    (h : IsIso (Functor.whiskerLeft L.op α ≫ Functor.whiskerRight (NatTrans.op a.unit) Q)) :
    IsIso (((a.sheafPushforwardContinuous (E := W) K J).homEquiv _ _).symm f) := by
  have := restrictedUnit J K a P
  have := (K.W_iff _).mp (K.W_toSheafify Q)
  rw [← K.W_sheafToPresheaf_map_iff_isIso, K.W_iff]
  apply (isIso_comp_left_iff ((presheafToSheaf K W).map
      ((Functor.obj (Functor.whiskeringLeft _ _ W) L.op).map (toSheafify J P))) _).mp
  erw [← (presheafToSheaf K W).map_comp, postUnit J K a α f e, (presheafToSheaf K W).map_comp]
  infer_instance

end Sheaf

section Towers

private theorem postLimit {C B : Type*} [Category* C] [Category* B]
    {L : C ⥤ B} {U : B ⥤ C} (a : L ⊣ U)
    (F : ℕᵒᵖ ⥤ C) (G : ℕᵒᵖ ⥤ B)
    [HasLimit F] [HasLimit G] [PreservesLimit F L]
    (δ : F ⟶ G ⋙ U) (f : limit F ⟶ U.obj (limit G))
    (e : ∀ n, f ≫ U.map (limit.π G n) = limit.π F n ≫ δ.app n)
    (h : ∀ n, IsIso ((a.homEquiv _ _).symm (δ.app n))) :
    IsIso ((a.homEquiv _ _).symm f) := by
  let d : F ⋙ L ⟶ G :=
    { app n := (a.homEquiv _ _).symm (δ.app n)
      naturality i j g := by
        erw [← a.homEquiv_naturality_left_symm, δ.naturality, a.homEquiv_naturality_right_symm] }
  have : IsIso d := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ d h
  let p := (IsLimit.postcomposeHomEquiv (asIso d) _).symm (isLimitOfPreserves L (limit.isLimit F))
  let t := p.conePointUniqueUpToIso (limit.isLimit G)
  have ht : (a.homEquiv _ _).symm f = t.hom := by
    apply limit.hom_ext
    intro n
    erw [← a.homEquiv_naturality_right_symm, e, a.homEquiv_naturality_left_symm]
    exact (p.conePointUniqueUpToIso_hom_comp (limit.isLimit G) n).symm
  rw [ht]
  infer_instance

private theorem postAdjoint {C B : Type*} [Category* C] [Category* B]
    {L H : C ⥤ B} {U : B ⥤ C} (a : L ⊣ U) (b : H ⊣ U)
    {X : C} {Y : B} (f : X ⟶ U.obj Y)
    (h : IsIso ((b.homEquiv _ _).symm f)) :
    IsIso ((a.homEquiv _ _).symm f) := by
  have e : (a.homEquiv _ _).symm f = (a.leftAdjointUniq b).hom.app X ≫
      (b.homEquiv _ _).symm f := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, ← Category.assoc,
      ← (a.leftAdjointUniq b).hom.naturality, Category.assoc,
      Adjunction.leftAdjointUniq_hom_app_counit]
  rw [e]
  infer_instance

end Towers

section Analytic

attribute [local instance 1] Sheaf.hasWeakSheafifyCommRingCat

variable {X Y : AdicSpace.{0}} (j : Y ⟶ X) [PreAdicSpace.IsOpenImmersion j.hom]

local notation "J(" h ")" => ProEtale.analyticTopology X h
local notation "K(" h ")" => ProEtale.analyticTopology Y h
local notation "L(" hX "," hY ")" => analyticProPost j hX hY
local notation "U(" hX "," hY ")" => proChange j hX hY
local notation "a(" hX "," hY ")" => analyticProPostAdj j hX hY
local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "S" Z:max h:max => ProEtale.analyticData Z h
local notation "A(" hX "," hY ")" =>
  Adjunction.sheafPushforwardContinuous (E := (CommRingCat : Type 2)) (a(hX,hY)) (K(hY)) (J(hX))

private theorem postReduction (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (T : CommRingCat.{0} ⥤ CommRingCat.{0}) :
    IsIso (((A(hX,hY)).homEquiv _ _).symm
      ((sectionsChange (J(hX)) (K(hY)) (U(hX,hY)) (integralChange j hX hY)).app T)) := by
  refine postSections (J(hX)) (K(hY)) (a(hX,hY)) _ _
    (sectionsChange_unit (J(hX)) (K(hY)) (U(hX,hY)) (integralChange j hX hY) T) ?_
  have := postRestriction_iso T j hX hY
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun i => ?_
  let d := (postRestriction T j hX hY).app i
  have hd : IsIso d := NatIso.isIso_app_of_isIso _ _
  have e : liftRing.map d = liftRing.map ((Functor.whiskerRight (integralChange j hX hY) T).app
      ((L(hX,hY)).op.obj i)) ≫ liftRing.map
      (((integralPresheaf (S Y hY) (Γ Y)) ⋙ T).map ((a(hX,hY)).unit.app i.unop).op) :=
    liftRing.map_comp _ _
  have := liftRing.map_isIso d
  rw [e] at this
  exact this

private theorem postTilt (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (p : ℕ) [Fact p.Prime] :
    IsIso (((A(hX,hY)).homEquiv _ _).symm (tiltedChange j hX hY p)) := by
  let F := tiltTower (S X hX) (Γ X) p
  let G := tiltTower (S Y hY) (Γ Y) p
  let H := (L(hX,hY)).sheafPushforwardContinuous CommRingCat.{1} (K(hY)) (J(hX))
  let V := (U(hX,hY)).sheafPushforwardContinuous CommRingCat.{1} (J(hX)) (K(hY))
  have : HasLimitsOfShape ℕᵒᵖ CommRingCat.{1} := inferInstance
  have : HasLimitsOfShape ℕᵒᵖ (Sheaf (J(hX)) CommRingCat.{1}) := inferInstance
  have : HasLimitsOfShape ℕᵒᵖ (Sheaf (K(hY)) CommRingCat.{1}) := inferInstance
  have : PreservesLimitsOfShape ℕᵒᵖ (H ⋙ sheafToPresheaf (K(hY)) CommRingCat.{1}) :=
    preservesLimitsOfShape_of_natIso
      ((L(hX,hY)).sheafPushforwardContinuousCompSheafToPresheafIso CommRingCat.{1} (K(hY)) (J(hX))).symm
  have preserves : PreservesLimitsOfShape ℕᵒᵖ H :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf (K(hY)) _)
  let d : onSections (S X hX) (Γ X) ⟶ onSections (S Y hY) (Γ Y) ⋙ V :=
    sectionsChange (J(hX)) (K(hY)) (U(hX,hY)) (integralChange j hX hY)
  let δ : F ⟶ G ⋙ V := NatTrans.ofOpSequence (fun _ => d.app (reduction p)) (by
    intro n
    erw [CategoryTheory.Functor.comp_map G]
    simp only [G, F, tiltTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact d.naturality (specialFrob p))
  have hf : HasLimit F := inferInstance
  have hg : HasLimit G := inferInstance
  have hp : PreservesLimit F H := preserves.preservesLimit
  exact @postLimit _ _ _ _ _ _ (A(hX,hY)) F G hf hg hp δ (tiltedChange j hX hY p)
    (fun n => tiltedChange_proj j hX hY p n.unop) (fun _ => postReduction j hX hY (reduction p))

private theorem postWitt (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (p : ℕ) [Fact p.Prime] :
    IsIso (((A(hX,hY)).homEquiv _ _).symm (wittChange j hX hY p)) := by
  have h := postTilt j hX hY p
  let t := ((A(hX,hY)).homEquiv _ _).symm (tiltedChange j hX hY p)
  have hi : IsIso t.hom := (sheafToPresheaf (K(hY)) CommRingCat.{1}).map_isIso t
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafToPresheaf (K(hY)) CommRingCat.{1}) ?_ _
  change IsIso (((A(hX,hY)).homEquiv _ _).symm (wittChange j hX hY p)).hom
  have e : (((A(hX,hY)).homEquiv _ _).symm (wittChange j hX hY p)).hom =
      Functor.whiskerRight t.hom (witt p) := by
    unfold t
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    apply NatTrans.ext
    funext i
    change (wittChange j hX hY p).hom.app ((L(hX,hY)).op.obj i) ≫
        (𝟙 _ ≫ (analyticWitt hY p).obj.map ((a(hX,hY)).unit.app i.unop).op ≫ 𝟙 _) =
      (witt p).map ((tiltedChange j hX hY p).hom.app ((L(hX,hY)).op.obj i) ≫
        (𝟙 _ ≫ (analyticTilted hY p).obj.map ((a(hX,hY)).unit.app i.unop).op ≫ 𝟙 _))
    erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id,
      wittChange_hom, (witt p).map_comp]
    rfl
  rw [e]
  exact (Functor.isoWhiskerRight (asIso t.hom) (witt p)).isIso_hom

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The named change of Witt
modules restricts to an isomorphism on an analytic open immersion. -/
theorem wittOnOpen (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    (x : 𝒪[c.C] →+* adicPlus.obj (op X)) (y : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (e : (adicPlus.map j.op).hom.comp x = y) :
    WittOnOpen c j hX hY x y e := by
  let b := (a(hX,hY)).sheafPushforwardContinuous
    (E := (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)) (K(hY)) (J(hX))
  let w := wittModuleChange c j hX hY x y e
  apply postAdjoint ((U(hX,hY)).sheafAdjunctionContinuous
    (ModuleCat (ULift (Ainf c) : Type 1) : Type 2) (J(hX)) (K(hY))) b w
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _
    (sheafToPresheaf (K(hY)) (ModuleCat (ULift (Ainf c) : Type 1) : Type 2)) ?_ _
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun i => ?_
  let t := ((A(hX,hY)).homEquiv _ _).symm (wittChange j hX hY l.val)
  have := postWitt j hX hY l.val
  have ht : IsIso t.hom := (sheafToPresheaf (K(hY)) CommRingCat.{1}).map_isIso t
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have ht₁ := ConcreteCategory.bijective_of_isIso (t.hom.app i)
  apply (show ∀ f g : ((analyticWitt hX l.val).obj.obj ((L(hX,hY)).op.obj i)) →
      (analyticWitt hY l.val).obj.obj i, Function.Bijective g →
        (∀ z, f z = g z) → Function.Bijective f from fun f g hg e => (funext e).symm ▸ hg) _ _ ht₁
  intro z
  change ((wittModuleChange c j hX hY x y e).hom.app ((L(hX,hY)).op.obj i) ≫
    (𝟙 _ ≫ (analyticPeriodModule c y hY).obj.map ((a(hX,hY)).unit.app i.unop).op ≫ 𝟙 _)) z =
    ((wittChange j hX hY l.val).hom.app ((L(hX,hY)).op.obj i) ≫
    (𝟙 _ ≫ (analyticWitt hY l.val).obj.map ((a(hX,hY)).unit.app i.unop).op ≫ 𝟙 _)) z
  erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  exact congrArg ((analyticWitt hY l.val).obj.map ((a(hX,hY)).unit.app i.unop).op).hom
    (wittModuleChange_apply c j hX hY x y e _ z)

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.OpenRows
