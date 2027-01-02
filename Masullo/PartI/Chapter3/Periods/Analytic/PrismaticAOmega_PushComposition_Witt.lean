module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Pro
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure

/-!
# Composition of the change of Witt sheaves

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Definition 5.4.
The pullback of integral functions is compatible with composition. Hence so are its
sheafification, the inverse limit along Frobenius and Witt vectors.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale FixedCech.Rigid

section Sections

variable {C B T : Type 1} [Category.{0} C] [Category.{0} B] [Category.{0} T]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B) (L : GrothendieckTopology T)
    (u : C ⥤ B) (v : B ⥤ T) (w : C ⥤ T) [u.IsContinuous J K] [v.IsContinuous K L]
    [w.IsContinuous J L] (κ : u ⋙ v ≅ w)

/-- The comparison of direct images on sections is restriction along the comparison of sites. -/
theorem pushComp_inv_app {E : Type*} [Category* E] (N : Sheaf L E) (X : Cᵒᵖ) :
    ((Functor.sheafPushforwardContinuousComp' κ E J K L).inv.app N).hom.app X =
      N.obj.map (κ.hom.app X.unop).op := by
  exact Category.comp_id _

private theorem hexagon_eq {D : Type*} [Category* D] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : D}
    {t : A₀ ⟶ A₁} {a : A₁ ⟶ A₂} {a' : A₀ ⟶ A₃} {tK : A₃ ⟶ A₂} {b : A₂ ⟶ A₄} {b' : A₃ ⟶ A₅}
    {tL : A₅ ⟶ A₄} {c : A₁ ⟶ A₆} {c' : A₀ ⟶ A₇} {tL' : A₇ ⟶ A₆} {n : A₆ ⟶ A₄} {n' : A₇ ⟶ A₅}
    (ha : t ≫ a = a' ≫ tK) (hb : tK ≫ b = b' ≫ tL) (hc : t ≫ c = c' ≫ tL')
    (hn : tL' ≫ n = n' ≫ tL) (hh : a' ≫ b' = c' ≫ n') : t ≫ a ≫ b = t ≫ c ≫ n := by
  rw [reassoc_of% ha, hb, reassoc_of% hh, reassoc_of% hc, hn]

variable {P : Cᵒᵖ ⥤ CommRingCat.{0}} {Q : Bᵒᵖ ⥤ CommRingCat.{0}} {R : Tᵒᵖ ⥤ CommRingCat.{0}}
    (α : P ⟶ u.op ⋙ Q) (β : Q ⟶ v.op ⋙ R) (γ : P ⟶ w.op ⋙ R)

/-- Sheafified changes of rings compose. -/
theorem sectionsChange_comp
    (h : α ≫ Functor.whiskerLeft u.op β = γ ≫ Functor.whiskerRight (NatTrans.op κ.hom) R)
    (S : CommRingCat.{0} ⥤ CommRingCat.{0}) :
    (sectionsChange J K u α).app S ≫
        (u.sheafPushforwardContinuous CommRingCat.{1} J K).map ((sectionsChange K L v β).app S) =
      (sectionsChange J L w γ).app S ≫
        (Functor.sheafPushforwardContinuousComp' κ CommRingCat.{1} J K L).inv.app _ := by
  let lift (F : CommRingCat.{0} ⥤ CommRingCat.{0}) := F ⋙ liftRing
  let tJ := toSheafify J ((P ⋙ S) ⋙ liftRing)
  let tK := toSheafify K ((Q ⋙ S) ⋙ liftRing)
  let tL := toSheafify L ((R ⋙ S) ⋙ liftRing)
  let a := (sectionsChange J K u α).app S
  let b := (sectionsChange K L v β).app S
  let c := (sectionsChange J L w γ).app S
  let N := presheafToSheaf L CommRingCat.{1} |>.obj ((R ⋙ S) ⋙ liftRing)
  apply ((sheafificationAdjunction J CommRingCat.{1}).homEquiv _ _).injective
  apply NatTrans.ext
  funext X
  have ha : tJ.app X ≫ a.hom.app X = (lift S).map (α.app X) ≫ tK.app (u.op.obj X) :=
    NatTrans.congr_app (sectionsChange_unit J K u α S) X
  have hb : tK.app (u.op.obj X) ≫ b.hom.app (u.op.obj X) =
      (lift S).map (β.app (u.op.obj X)) ≫ tL.app (v.op.obj (u.op.obj X)) :=
    NatTrans.congr_app (sectionsChange_unit K L v β S) (u.op.obj X)
  have hc : tJ.app X ≫ c.hom.app X = (lift S).map (γ.app X) ≫ tL.app (w.op.obj X) :=
    NatTrans.congr_app (sectionsChange_unit J L w γ S) X
  have hn : tL.app (w.op.obj X) ≫ N.obj.map (κ.hom.app X.unop).op =
      (lift S).map (R.map (κ.hom.app X.unop).op) ≫ tL.app (v.op.obj (u.op.obj X)) :=
    (tL.naturality (κ.hom.app X.unop).op).symm
  have hh : (lift S).map (α.app X) ≫ (lift S).map (β.app (u.op.obj X)) =
      (lift S).map (γ.app X) ≫ (lift S).map (R.map (κ.hom.app X.unop).op) := by
    rw [← (lift S).map_comp, ← (lift S).map_comp]
    exact congrArg (lift S).map (NatTrans.congr_app h X)
  have hp := pushComp_inv_app J K L u v w κ N X
  refine (hexagon_eq ha hb hc hn hh).trans ?_
  exact congrArg (fun g => tJ.app X ≫ c.hom.app X ≫ g) hp.symm

variable {A : Type 1} [CommRing A] {R₁ : Sheaf J CommRingCat.{1}} {R₂ : Sheaf K CommRingCat.{1}}
    {R₃ : Sheaf L CommRingCat.{1}}
    (a₁ : (Functor.const Cᵒᵖ).obj (CommRingCat.of A) ⟶ R₁.obj)
    (a₂ : (Functor.const Bᵒᵖ).obj (CommRingCat.of A) ⟶ R₂.obj)
    (a₃ : (Functor.const Tᵒᵖ).obj (CommRingCat.of A) ⟶ R₃.obj)

/-- Linearized maps of ring sheaves compose when the maps of rings do. -/
theorem scalarModuleMap_push
    (t : R₁ ⟶ (u.sheafPushforwardContinuous CommRingCat.{1} J K).obj R₂)
    (s : R₂ ⟶ (v.sheafPushforwardContinuous CommRingCat.{1} K L).obj R₃)
    (z : R₁ ⟶ (w.sheafPushforwardContinuous CommRingCat.{1} J L).obj R₃)
    (ht : a₁ ≫ t.hom = Functor.whiskerLeft u.op a₂)
    (hs : a₂ ≫ s.hom = Functor.whiskerLeft v.op a₃)
    (hz : a₁ ≫ z.hom = Functor.whiskerLeft w.op a₃)
    (h : ∀ X : Cᵒᵖ, t.hom.app X ≫ s.hom.app (u.op.obj X) =
      z.hom.app X ≫ R₃.obj.map (κ.hom.app X.unop).op) :
    scalarModuleMap (G := (w.sheafPushforwardContinuous CommRingCat.{1} J L).obj R₃) a₁
        (Functor.whiskerLeft w.op a₃) z hz ≫
      (Functor.sheafPushforwardContinuousComp' κ (ModuleCat.{1} A) J K L).inv.app
        (scalarModule a₃) =
    scalarModuleMap (G := (u.sheafPushforwardContinuous CommRingCat.{1} J K).obj R₂) a₁
        (Functor.whiskerLeft u.op a₂) t ht ≫
      (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).map
        (scalarModuleMap (G := (v.sheafPushforwardContinuous CommRingCat.{1} K L).obj R₃) a₂
          (Functor.whiskerLeft v.op a₃) s hs) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  let mz := scalarModuleMap (G := (w.sheafPushforwardContinuous CommRingCat.{1} J L).obj R₃) a₁
    (Functor.whiskerLeft w.op a₃) z hz
  refine Eq.trans (congrArg (fun g => mz.hom.app X ≫ g)
    (pushComp_inv_app J K L u v w κ (scalarModule a₃) X)) ?_
  apply ConcreteCategory.hom_ext
  intro x
  have e₁ : (mz.hom.app X).hom x = (z.hom.app X).hom x := scalarModuleMap_apply _ _ _ _ _ _
  have e₂ := scalarModuleMap_apply (G := (u.sheafPushforwardContinuous CommRingCat.{1} J K).obj R₂)
    a₁ (Functor.whiskerLeft u.op a₂) t ht X x
  have e₃ := scalarModuleMap_apply (G := (v.sheafPushforwardContinuous CommRingCat.{1} K L).obj R₃)
    a₂ (Functor.whiskerLeft v.op a₃) s hs (u.op.obj X)
  have ew := (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (h X)) x).symm
  refine (congrArg (((scalarModule a₃).obj.map (κ.hom.app X.unop).op).hom) e₁).trans
    (Eq.trans ew ?_)
  exact ((e₃ _).trans (congrArg _ e₂)).symm

end Sections

section Site

variable {X Y Z : AdicSpace.{0}} (m : Y ⟶ X) (n : Z ⟶ Y) (k : Z ⟶ X)

local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)

/-- Base change of pro-étale objects along a given composite, in two steps. -/
def proChangeOf
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) :
    proChange m hX hY ⋙ proChange n hY hZ ≅ proChange k hX hZ :=
  proChangeComp m n hX hY hZ ≪≫ eqToIso (by rw [h])

private theorem proChangeOf_rfl
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) :
    proChangeOf m n (n ≫ m) hX hY hZ rfl = proChangeComp m n hX hY hZ := by
  apply Iso.ext
  exact Category.comp_id _

private theorem tilt_eq {D : Type*} [Category* D] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : D}
    {tm : A₀ ⟶ A₁} {tn : A₁ ⟶ A₂} {πZ : A₂ ⟶ A₃} {πY : A₁ ⟶ A₄} {sn : A₄ ⟶ A₃} {πX : A₀ ⟶ A₅}
    {sm : A₅ ⟶ A₄} {sk : A₅ ⟶ A₆} {N : A₆ ⟶ A₃} {tk : A₀ ⟶ A₇} {πZ' : A₇ ⟶ A₆} {N' : A₇ ⟶ A₂}
    (h₁ : tn ≫ πZ = πY ≫ sn) (h₂ : tm ≫ πY = πX ≫ sm) (h₃ : sm ≫ sn = sk ≫ N)
    (h₄ : tk ≫ πZ' = πX ≫ sk) (h₅ : πZ' ≫ N = N' ≫ πZ) :
    (tm ≫ tn) ≫ πZ = (tk ≫ N') ≫ πZ := by
  rw [Category.assoc, h₁, reassoc_of% h₂, h₃, ← reassoc_of% h₄, h₅, Category.assoc]

private theorem tiltedChange_comp
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (p : ℕ) [Fact p.Prime] :
    tiltedChange m hX hY p ≫
        ((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1}
          (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)).map
          (tiltedChange n hY hZ p) =
      tiltedChange (n ≫ m) hX hZ p ≫ (Functor.sheafPushforwardContinuousComp'
        (proChangeComp m n hX hY hZ) CommRingCat.{1}
        (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)
        (ProEtale.analyticTopology Z hZ)).inv.app (analyticTilted hZ p) := by
  let JX := ProEtale.analyticTopology X hX
  let JY := ProEtale.analyticTopology Y hY
  let JZ := ProEtale.analyticTopology Z hZ
  let u := proChange m hX hY
  let v := proChange n hY hZ
  let w := proChange (n ≫ m) hX hZ
  let κ := proChangeComp m n hX hY hZ
  let TZ := tiltTower (ProEtale.analyticData Z hZ) (Γ Z) p
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext P
  let Q : (objects (ProEtale.analyticData Z hZ)).FullSubcategoryᵒᵖ := v.op.obj (u.op.obj P)
  let q := isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite (ProEtale.analyticData Z hZ)) CommRingCat.{1} ⋙
      (evaluation _ _).obj Q) (limit.isLimit TZ)
  apply q.hom_ext
  rintro ⟨j⟩
  have h₁ := NatTrans.congr_app (congrArg (fun f => f.hom) (tiltedChange_proj n hY hZ p j))
    (u.op.obj P)
  have h₂ := NatTrans.congr_app (congrArg (fun f => f.hom) (tiltedChange_proj m hX hY p j)) P
  have h₄ := NatTrans.congr_app (congrArg (fun f => f.hom)
    (tiltedChange_proj (n ≫ m) hX hZ p j)) P
  have h₃ := NatTrans.congr_app (congrArg (fun f => f.hom) (sectionsChange_comp JX JY JZ u v w κ
    (integralChange m hX hY) (integralChange n hY hZ) (integralChange (n ≫ m) hX hZ)
    (integralChange_comp m n hX hY hZ) (reduction p))) P
  have h₅ := (limit.π TZ (op j)).hom.naturality (κ.hom.app P.unop).op
  have h₆ := pushComp_inv_app JX JY JZ u v w κ (analyticTilted hZ p) P
  have h₇ := pushComp_inv_app JX JY JZ u v w κ
    ((onSections (ProEtale.analyticData Z hZ) (Γ Z)).obj (reduction p)) P
  have h₃' := h₃.trans (congrArg (fun g => ((sectionsChange JX JZ w
    (integralChange (n ≫ m) hX hZ)).app (reduction p)).hom.app P ≫ g) h₇)
  have h₈ := tilt_eq h₁ h₂ h₃' h₄ h₅.symm
  exact h₈.trans (congrArg (fun g => ((tiltedChange (n ≫ m) hX hZ p).hom.app P ≫ g) ≫
    (limit.π TZ (op j)).hom.app Q) h₆.symm)

private theorem wittChange_comp_rfl
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (p : ℕ) [Fact p.Prime] (P : (AnalyticProEtale X hX)ᵒᵖ) :
    (wittChange m hX hY p).hom.app P ≫
        (wittChange n hY hZ p).hom.app ((proChange m hX hY).op.obj P) =
      (wittChange (n ≫ m) hX hZ p).hom.app P ≫
        (analyticWitt hZ p).obj.map ((proChangeComp m n hX hY hZ).hom.app P.unop).op := by
  let JX := ProEtale.analyticTopology X hX
  let JY := ProEtale.analyticTopology Y hY
  let JZ := ProEtale.analyticTopology Z hZ
  have h := NatTrans.congr_app (congrArg (fun f => f.hom) (tiltedChange_comp m n hX hY hZ p)) P
  have h' := h.trans (congrArg (fun g => (tiltedChange (n ≫ m) hX hZ p).hom.app P ≫ g)
    (pushComp_inv_app JX JY JZ _ _ _ (proChangeComp m n hX hY hZ) (analyticTilted hZ p) P))
  rw [wittChange_hom, wittChange_hom, wittChange_hom]
  refine ((witt p).map_comp _ _).symm.trans ?_
  exact (congrArg (witt p).map h').trans ((witt p).map_comp _ _)

/-- The maps of Witt sheaves compose along a composite of adic spaces. -/
theorem wittChange_comp
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (h : n ≫ m = k) (p : ℕ) [Fact p.Prime]
    (P : (AnalyticProEtale X hX)ᵒᵖ) :
    (wittChange m hX hY p).hom.app P ≫
        (wittChange n hY hZ p).hom.app ((proChange m hX hY).op.obj P) =
      (wittChange k hX hZ p).hom.app P ≫
        (analyticWitt hZ p).obj.map ((proChangeOf m n k hX hY hZ h).hom.app P.unop).op := by
  subst h
  rw [proChangeOf_rfl]
  exact wittChange_comp_rfl m n hX hY hZ p P

/-- A specified composite transports the comparison along its defining equality. -/
theorem proChangeOf_def (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (hZ : Z.IsLocallyNoetherianAnalytic)
    (h : n ≫ m = k) :
    proChangeOf m n k hX hY hZ h = proChangeComp m n hX hY hZ ≪≫
      eqToIso (congrArg (fun a => proChange a hX hZ) h) := by rfl

end Site

section Module

open scoped NormedField Valued
open Analytification PullbackClosure
open AlgebraicGeometry (Scheme Spec)
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} {r : W ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q) (F : ModelCover r)

local notation "JP" D:max => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)

local notation "m" D:max E:max f:max h:max => (formalMap D E f h :
  ModelCover.rigid D ⟶ ModelCover.rigid E)
local notation "U" D:max E:max f:max h:max => proChange (X := ModelCover.rigid E)
  (Y := ModelCover.rigid D) (m D E f h) (rigid_analytic E) (rigid_analytic D)

local notation "κ[" D ", " E ", " F ", " f ", " hf ", " g ", " hg ", " hfg "]" =>
  proChangeOf (X := ModelCover.rigid F) (Y := ModelCover.rigid E) (Z := ModelCover.rigid D)
    (m E F g hg) (m D E f hf) (m D F (f ≫ g) hfg) (rigid_analytic F) (rigid_analytic E)
    (rigid_analytic D) (formalMap_comp D E F f g hf hg)

private theorem modelWitt_comp (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q)
    (hfg : (f ≫ g) ≫ r = p) (P : (AnalyticProEtale F.rigid (rigid_analytic F))ᵒᵖ) :
    (wittChange (X := F.rigid) (Y := E.rigid) (m E F g hg) (rigid_analytic F) (rigid_analytic E)
        l.val).hom.app P ≫
      (wittChange (X := E.rigid) (Y := D.rigid) (m D E f hf) (rigid_analytic E) (rigid_analytic D)
        l.val).hom.app ((U E F g hg).op.obj P) =
      (wittChange (X := F.rigid) (Y := D.rigid) (m D F (f ≫ g) hfg) (rigid_analytic F)
        (rigid_analytic D) l.val).hom.app P ≫ (analyticWitt (rigid_analytic D) l.val).obj.map
          (κ[D, E, F, f, hf, g, hg, hfg].hom.app P.unop).op := by
  exact wittChange_comp (X := F.rigid) (Y := E.rigid) (Z := D.rigid) (m E F g hg) (m D E f hf)
    (m D F (f ≫ g) hfg) (rigid_analytic F) (rigid_analytic E) (rigid_analytic D)
    (formalMap_comp D E F f g hf hg) l.val P

/-- Pullback of period modules composes, before derived completion. -/
theorem periodModule_pullback_comp (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q)
    (hfg : (f ≫ g) ≫ r = p) :
    periodModule_pullback c D F (f ≫ g) hfg ≫
        (Functor.sheafPushforwardContinuousComp' κ[D, E, F, f, hf, g, hg, hfg]
          (ModuleCat.{1} (ULift.{1} (Ainf c))) (JP F) (JP E) (JP D)).inv.app
            (formalPeriodModule c D) =
      periodModule_pullback c E F g hg ≫
        ((U E F g hg).sheafPushforwardContinuous (ModuleCat.{1} (ULift.{1} (Ainf c)))
            (JP F) (JP E)).map (periodModule_pullback c D E f hf) :=
  scalarModuleMap_push (JP F) (JP E) (JP D) (U E F g hg) (U D E f hf) (U D F (f ≫ g) hfg)
    κ[D, E, F, f, hf, g, hg, hfg]
    (formalWittBase c F) (formalWittBase c E) (formalWittBase c D)
    (wittChange (X := F.rigid) (Y := E.rigid) (m E F g hg) (rigid_analytic F) (rigid_analytic E)
      l.val)
    (wittChange (X := E.rigid) (Y := D.rigid) (m D E f hf) (rigid_analytic E) (rigid_analytic D)
      l.val)
    (wittChange (X := F.rigid) (Y := D.rigid) (m D F (f ≫ g) hfg) (rigid_analytic F)
      (rigid_analytic D) l.val)
    (wittChange_base c E F g hg) (wittChange_base c D E f hf) (wittChange_base c D F (f ≫ g) hfg)
    (modelWitt_comp c D E F f hf g hg hfg)

end Module

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
