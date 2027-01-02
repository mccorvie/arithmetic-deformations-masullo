module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Augmentation
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Reduction
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Sections
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Completion_Imports

/-!
# The completion unit and transport to the smooth model

Paper: Complete I.3.5.3.1, p. 102, via BMS Definition 5.4(vi).
The unit factors through the derived limit of the constant system. In the
Koszul presentation the second map is the inclusion into the cone.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti GlobalComparison
open AnalyticSite Analytification AnalyticEtale ConstantsArrow
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

attribute [local instance 2000] frameSheafify frameGrothendieck

section Unit

variable {C : Type 2} [Category.{1} C] [Abelian C] (p : ℕ) (M : C)

/-- The simultaneous map to all derived reductions, including their transitions. -/
def toKoszul : (inDegreeZero _).obj ((Functor.const ℕᵒᵖ).obj M) ⟶ pKoszulTower p M :=
  ObjectProperty.homMk (CochainComplex.mappingCone.inr
    ((CochainComplex.singleFunctor _ 0).map (pPowerDifferential p M)))

/-- For any quotient system presented by the Koszul differential,
the composite is the given quotient map in degree zero, as a map of towers. -/
theorem toKoszul_desc {T : ℕᵒᵖ ⥤ C} (q : (Functor.const ℕᵒᵖ).obj M ⟶ T)
    (hq : pPowerDifferential p M ≫ q = 0) :
    (toKoszul p M).hom ≫ CochainComplex.mappingCone.descShortComplex
        ((ShortComplex.mk _ _ hq).map (CochainComplex.singleFunctor _ 0)) =
      (CochainComplex.singleFunctor _ 0).map q :=
  CochainComplex.mappingCone.inr_descShortComplex
    ((ShortComplex.mk _ _ hq).map (CochainComplex.singleFunctor _ 0))

/-- The inclusion underlying the completion unit is the inclusion of
the constant tower in the simultaneous Koszul cone. -/
theorem toKoszul_hom : (toKoszul p M).hom =
    CochainComplex.mappingCone.inr
      ((CochainComplex.singleFunctor _ 0).map (pPowerDifferential p M)) := by
  unfold toKoszul
  rfl

end Unit

section Sheaf

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (R : Type 1) [CommRing R]

/-- Paper: BMS Definition 5.4(vi), p. 46. The canonical map from a sheaf
in degree zero into its derived p-completion. -/
def completionUnit (p : ℕ) (M : Sheaf J (ModuleCat.{1} R)) :
    (DerivedCategory.singleFunctor _ 0).obj M ⟶ completeDerived J R p M := by
  have := completeTowerInjectives J R
  have := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
  let L := (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} R)) ⥤ _)
  let N := (Functor.const ℕᵒᵖ).obj M
  let u : M ⟶ L.obj N := constLimAdj.unit.app M
  rw [completeDerived_eq]
  exact (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫
    DerivedCategory.Plus.ι.map
      (DerivedCategory.Plus.Q.map ((inDegreeZero _).map u) ≫
        (toDerivedPush L).app N ≫
        L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toKoszul p M)))

/-- Factor the completion unit through the constant tower, prior to
forgetting its structure maps. -/
theorem completionUnit_factor (p : ℕ) (X : Sheaf J (ModuleCat.{1} R)) :
    haveI := completeTowerInjectives J R
    haveI := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
    let L := (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} R)) ⥤ _)
    completionUnit J R p X ≫ eqToHom (completeDerived_eq J R p X) =
        (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app X ≫
          DerivedCategory.Plus.ι.map
            (DerivedCategory.Plus.Q.map ((inDegreeZero _).map (constLimAdj.unit.app X)) ≫
              (toDerivedPush L).app ((Functor.const ℕᵒᵖ).obj X) ≫
              L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toKoszul p X))) := by
    have := completeTowerInjectives J R
    have := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
    have hgen : ∀ (Y Z : DerivedCategory (Sheaf J (ModuleCat.{1} R))) (h : Y = Z)
        (g : (DerivedCategory.singleFunctor _ 0).obj X ⟶ Z),
        (by rw [h]; exact g : (DerivedCategory.singleFunctor _ 0).obj X ⟶ Y) ≫ eqToHom h = g := by
      rintro Y _ rfl g
      exact Category.comp_id g
    unfold completionUnit
    exact hgen _ _ (completeDerived_eq J R p X) _

end Sheaf

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

private theorem integralBase_constant (V : C) :
    (integralBase S Γ c b).app (op ((ν S).obj V)) =
      (CommRingCat.ofHom b ≫ Γ.map (terminal.from V).op) ≫
        (Pro.atConstant Γ.rightOp V).unop := by
  let t := IsTerminal.isTerminalObj (ν S) _ (terminalIsTerminal (C := C))
  have ht : t.from ((ν S).obj V) = (ν S).map (terminal.from V) := t.hom_ext _ _
  rw [integralBase_app]
  erw [ht, Category.assoc, Category.assoc]
  exact congrArg (fun g => CommRingCat.ofHom b ≫ g)
    (congrArg Quiver.Hom.unop ((Pro.extendConst Γ.rightOp).hom.naturality (terminal.from V)))

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    {X Y : AdicSpace.{0}}
local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "SX" h:max => ProEtale.analyticData X h
local notation "SY" h:max => ProEtale.analyticData Y h

private theorem chartBase_constant (hX : X.IsLocallyNoetherianAnalytic)
    (b : 𝒪[c.C] →+* adicPlus.obj (op X)) (V : AnalyticEtale X) :
    letI := finiteLimits hX
    (integralBase (SX hX) (Γ X) c (analyticScalars c b hX)).app (op ((ν (SX hX)).obj V)) =
      (CommRingCat.ofHom b ≫ adicPlus.map V.π.op) ≫ (Pro.atConstant (Γ X).rightOp V).unop := by
  let := finiteLimits hX
  rw [integralBase_constant]
  change ((CommRingCat.ofHom b ≫ adicPlus.map (⊤_ (AnalyticEtale X)).π.op) ≫
      adicPlus.map ((toAdic X).map (terminal.from V)).op) ≫ _ = _
  rw [Category.assoc (CommRingCat.ofHom b) _ (adicPlus.map _), ← adicPlus.map_comp,
    ← op_comp, AnalyticEtale.w]

private theorem integralScalars_natural (m : Y ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : ∀ V : AnalyticEtale X, (adicPlus.map (proj m hY V).op).hom.comp
        ((adicPlus.map V.π.op).hom.comp a) =
      (adicPlus.map (changeObj m hY V).π.op).hom.comp b) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    integralBase (SX hX) (Γ X) c (analyticScalars c a hX) ≫ integralChange m hX hY =
      Functor.whiskerLeft (proChange m hX hY).op
        (integralBase (SY hY) (Γ Y) c (analyticScalars c b hY)) := by
  let := finiteLimits hX
  let := finiteLimits hY
  let V := ⊤_ (AnalyticEtale X)
  let T := (ν (SX hX)).obj V
  let t := IsTerminal.isTerminalObj (ν (SX hX)) _ (terminalIsTerminal (C := AnalyticEtale X))
  let W := (baseChange m hY).obj V
  let F := proChange m hX hY
  let B := integralBase (SY hY) (Γ Y) c (analyticScalars c b hY)
  let A := integralBase (SX hX) (Γ X) c (analyticScalars c a hX) ≫ integralChange m hX hY
  have eq : A.app (op T) = B.app (op (F.obj T)) := by
    let ρ : F.obj T ⟶ (ν (SY hY)).obj W :=
      ObjectProperty.homMk (Pro.atConstant (baseChange m hY ⋙ constPro _) V)
    have r := B.naturality ρ.op
    erw [Functor.const_obj_map, Category.id_comp] at r
    have hc : (CommRingCat.ofHom a ≫ adicPlus.map V.π.op) ≫ (chartSectionsChange m hY).app (op V) =
        CommRingCat.ofHom b ≫ adicPlus.map W.π.op := CommRingCat.hom_ext (h V)
    refine Eq.trans ?_ r.symm
    dsimp only [A, B, NatTrans.comp_app, T]
    erw [chartBase_constant c hX a V, chartBase_constant c hY b W,
      Category.assoc (_ ≫ _), integralChange_constant,
      ← Category.assoc, hc, Category.assoc]
  apply NatTrans.ext
  funext P
  have u := A.naturality (t.from P.unop).op
  have v := B.naturality (F.map (t.from P.unop)).op
  erw [Functor.const_obj_map, Category.id_comp] at u v
  exact u.trans ((congrArg (fun g => g ≫ _) eq).trans v.symm)

end

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    {X Y : AdicSpace.{0}} (m : Y ⟶ X)
local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "SX" h:max => ProEtale.analyticData X h
local notation "SY" h:max => ProEtale.analyticData Y h
local notation "JX" h:max => ProEtale.analyticTopology X h
local notation "JY" h:max => ProEtale.analyticTopology Y h

private theorem tiltScalars_natural
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : ∀ V : AnalyticEtale X, (adicPlus.map (proj m hY V).op).hom.comp
        ((adicPlus.map V.π.op).hom.comp a) =
      (adicPlus.map (changeObj m hY V).π.op).hom.comp b)
    (P : (AnalyticProEtale X hX)ᵒᵖ) (z : PreTilt 𝒪[c.C] l.val) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    ((tiltedChange m hX hY l.val).hom.app P).hom
      (((tiltBase (SX hX) (Γ X) c (analyticScalars c a hX)).app P).hom (ULift.up z)) =
      ((tiltBase (SY hY) (Γ Y) c (analyticScalars c b hY)).app
        ((proChange m hX hY).op.obj P)).hom (ULift.up z) := by
  let := finiteLimits hX
  let := finiteLimits hY
  let F := proChange m hX hY
  let Q : (objects (SY hY)).FullSubcategoryᵒᵖ := F.op.obj P
  let a' := analyticScalars c a hX
  let b' := analyticScalars c b hY
  let d := integralChange m hX hY
  let r := (integralBase (SX hX) (Γ X) c a').app P
  let s := (integralBase (SY hY) (Γ Y) c b').app Q
  have hs : r ≫ d.app P = s :=
    NatTrans.congr_app (integralScalars_natural c m hX hY a b h) P
  apply Concrete.isLimit_ext _ (isLimitOfPreserves
    (sheafToPresheaf (ProEtaleSite (SY hY)) CommRingCat.{1} ⋙
      (evaluation _ _).obj Q) (limit.isLimit (tiltTower (SY hY) (Γ Y) l.val)))
  rintro ⟨n⟩
  let t := ((tiltBase (SX hX) (Γ X) c a').app P).hom (ULift.up z)
  let δ := (sectionsChange (JX hX) (JY hY) F d).app (reduction l.val)
  let x := PreTilt.coeff (O := 𝒪[c.C]) (p := l.val) n z
  have hπ := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (congrArg (fun v => v.hom.app P) (tiltedChange_proj m hX hY l.val n))) t
  refine hπ.trans (Eq.trans ?_ (tiltBase_proj (SY hY) (Γ Y) c b' Q z n).symm)
  refine (congrArg (δ.hom.app P).hom (tiltBase_proj (SX hX) (Γ X) c a' P z n)).trans ?_
  have hu := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (NatTrans.congr_app (sectionsChange_unit (JX hX) (JY hY) F d (reduction l.val)) P))
      (ULift.up (ModP.map l.val r.hom x))
  refine hu.trans ?_
  have hm : ModP.map l.val (d.app P).hom (ModP.map l.val r.hom x) = ModP.map l.val s.hom x := by
    rw [← hs, CommRingCat.hom_comp, ModP.map_comp, RingHom.comp_apply]
  exact congrArg (fun y => ((toSheafify (JY hY)
    ((integralPresheaf (SY hY) (Γ Y) ⋙ reduction l.val) ⋙ liftRing)).app Q).hom (ULift.up y)) hm

private theorem wittNaturality
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b) :
    letI := finiteLimits hX
    letI := finiteLimits hY
    wittBase (SX hX) (Γ X) c (analyticScalars c a hX) ≫ (wittChange m hX hY l.val).hom =
      Functor.whiskerLeft (proChange m hX hY).op
        (wittBase (SY hY) (Γ Y) c (analyticScalars c b hY)) := by
  let := finiteLimits hX
  let := finiteLimits hY
  have hc (V : AnalyticEtale X) : (adicPlus.map (proj m hY V).op).hom.comp
        ((adicPlus.map V.π.op).hom.comp a) =
      (adicPlus.map (changeObj m hY V).π.op).hom.comp b := by
    rw [← h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← CommRingCat.hom_comp,
      ← CommRingCat.hom_comp, ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      (changeSquare m hY V).w]
  erw [wittChange_hom m hX hY l.val]
  apply NatTrans.ext
  funext P
  apply CommRingCat.hom_ext
  apply RingHom.ext
  rintro ⟨w⟩
  refine WittVector.ext fun i => ?_
  let T := ((tiltedChange m hX hY l.val).hom.app P).hom
  have he := wittBase_coeff (SX hX) (Γ X) c (analyticScalars c a hX) P w i
  have hd := wittBase_coeff (SY hY) (Γ Y) c (analyticScalars c b hY)
    ((proChange m hX hY).op.obj P) w i
  exact (congrArg T he).trans
    ((tiltScalars_natural c m hX hY a b hc P (WittVector.coeff w i)).trans hd.symm)

private def wittPull
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b) :
    analyticPeriodModule c a hX ⟶
      ((proChange m hX hY).sheafPushforwardContinuous (ModuleCat.{1} (ULift.{1} (Ainf c)))
        (JX hX) (JY hY)).obj (analyticPeriodModule c b hY) := by
  letI := finiteLimits hX
  letI := finiteLimits hY
  exact scalarModuleMap (wittBase (SX hX) (Γ X) c (analyticScalars c a hX))
    (G := ((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1} (JX hX) (JY hY)).obj
      (analyticWitt hY l.val))
    (Functor.whiskerLeft (proChange m hX hY).op
      (wittBase (SY hY) (Γ Y) c (analyticScalars c b hY))) _ (wittNaturality c m hX hY a b h)

/-- The map of Witt modules induced by a morphism of analytic spaces over the
ground valuation ring, with its natural module structure. -/
def wittModuleChange
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b) :
    analyticPeriodModule c a hX ⟶
      ((proChange m hX hY).sheafPushforwardContinuous (ModuleCat.{1} (ULift.{1} (Ainf c)))
        (JX hX) (JY hY)).obj (analyticPeriodModule c b hY) :=
  wittPull c m hX hY a b h

theorem wittModuleChange_apply
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b)
    (P : (AnalyticProEtale X hX)ᵒᵖ) (x : (analyticWitt hX l.val).obj.obj P) :
    ((wittModuleChange c m hX hY a b h).hom.app P).hom x =
      ((wittChange m hX hY l.val).hom.app P).hom x := by
  letI := finiteLimits hX
  letI := finiteLimits hY
  exact scalarModuleMap_apply (wittBase (SX hX) (Γ X) c (analyticScalars c a hX))
    (G := ((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1} (JX hX) (JY hY)).obj
      (analyticWitt hY l.val))
    (Functor.whiskerLeft (proChange m hX hY).op
      (wittBase (SY hY) (Γ Y) c (analyticScalars c b hY))) (wittChange m hX hY l.val) (wittNaturality c m hX hY a b h) P x

private def periodPull
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b) :
    analyticPeriodComplex c a hX ⟶
      (derivedPush (JX hX) (JY hY) (ULift.{1} (Ainf c)) (proChange m hX hY)).obj
        (analyticPeriodComplex c b hY) := by
  have := completeTowerInjectives (JX hX) (ULift.{1} (Ainf c))
  have := completeTowerInjectives (JY hY) (ULift.{1} (Ainf c))
  have := towerLimitAdditive (M := Sheaf (JX hX) (ModuleCat.{1} (ULift.{1} (Ainf c))))
  have := towerLimitAdditive (M := Sheaf (JY hY) (ModuleCat.{1} (ULift.{1} (Ainf c))))
  rw [analyticPeriodComplex_eq, analyticPeriodComplex_eq, completeDerived_eq, completeDerived_eq]
  exact koszulCompletionPush (JX hX) (JY hY) _ (proChange m hX hY) l.val
    (wittPull c m hX hY a b h)

private theorem wittPull_isIso [IsIso m]
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b) :
    IsIso (wittPull c m hX hY a b h) := by
  letI := finiteLimits hX
  letI := finiteLimits hY
  have hw := Rigid.wittChange_iso m hX hY l.val
  exact @Rigid.scalarModuleMap_iso _ _ (JX hX) (ULift.{1} (Ainf c)) _ (analyticWitt hX l.val)
    (((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1} (JX hX) (JY hY)).obj
      (analyticWitt hY l.val))
    (wittBase (SX hX) (Γ X) c (analyticScalars c a hX))
    (Functor.whiskerLeft (proChange m hX hY).op
      (wittBase (SY hY) (Γ Y) c (analyticScalars c b hY))) (wittChange m hX hY l.val) hw
    (wittNaturality c m hX hY a b h)

private theorem periodPull_isIso [IsIso m]
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b) :
    IsIso (periodPull c m hX hY a b h) := by
  have := completeTowerInjectives (JX hX) (ULift.{1} (Ainf c))
  have := completeTowerInjectives (JY hY) (ULift.{1} (Ainf c))
  have := towerLimitAdditive (M := Sheaf (JX hX) (ModuleCat.{1} (ULift.{1} (Ainf c))))
  have := towerLimitAdditive (M := Sheaf (JY hY) (ModuleCat.{1} (ULift.{1} (Ainf c))))
  have := Rigid.proPushEquivalence m hX hY (ModuleCat.{1} (ULift.{1} (Ainf c)))
  have := wittPull_isIso c m hX hY a b h
  have step := Rigid.koszulCompletionPush_isIso (JX hX) (JY hY) _ (proChange m hX hY)
    l.val (wittPull c m hX hY a b h)
  let F := derivedPush (JX hX) (JY hY) (ULift.{1} (Ainf c)) (proChange m hX hY)
  have cast_iso : ∀ {X₁ X₂ X₃ : DerivedCategory (Sheaf (JX hX)
          (ModuleCat.{1} (ULift.{1} (Ainf c))))}
      {Y₁ Y₂ Y₃ : DerivedCategory (Sheaf (JY hY)
          (ModuleCat.{1} (ULift.{1} (Ainf c))))}
      (hx1 : X₁ = X₂) (hy1 : Y₁ = Y₂) (hx2 : X₂ = X₃) (hy2 : Y₂ = Y₃)
      (f : X₃ ⟶ F.obj Y₃), IsIso f →
      IsIso (by rw [hx1, hy1, hx2, hy2]; exact f : X₁ ⟶ F.obj Y₁) := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl f hf
    exact hf
  unfold periodPull
  exact cast_iso (analyticPeriodComplex_eq c a hX) (analyticPeriodComplex_eq c b hY)
    (completeDerived_eq _ _ l.val (analyticPeriodModule c a hX))
    (completeDerived_eq _ _ l.val (analyticPeriodModule c b hY)) _ step

end

private theorem sectionsMap_isIso {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]
    {X : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {Y : DerivedCategory (Sheaf K (ModuleCat.{1} A))}
    (f : X ⟶ (derivedPush J K A u).obj Y) (hf : IsIso f) :
    IsIso (PullbackFinal.sectionsMap J K A u f) := by
  unfold PullbackFinal.sectionsMap
  infer_instance

section

open Masullo.ADI.Scholze

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    (E : smoothZ.FullSubcategory)

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "D" => smoothModel c E
local notation "R" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology X hn
local notation "a" => affineGenericScalars c E

/-- The completion unit on derived global sections followed by pullback
along the rigid isomorphism of the smooth formal model. -/
def completeToModel :
    (RΓ J R).obj ((DerivedCategory.singleFunctor _ 0).obj (analyticPeriodModule c a hn)) ⟶
      (RΓ (ProEtale.analyticTopology (D).rigid (rigid_analytic D)) R).obj
        (formalPeriodComplex c D) :=
  (RΓ J R).map (completionUnit J R p.val (analyticPeriodModule c a hn) ≫
    eqToHom (analyticPeriodComplex_eq c a hn).symm) ≫
  PullbackFinal.sectionsMap J _ R (proChange (smoothModelRigidIso c E).hom hn (rigid_analytic D))
    (periodPull c (smoothModelRigidIso c E).hom hn (rigid_analytic D) a
      (Specialization.scalars D) (smoothModelRigidIso_scalars c E))

/-- Pullback on completed period sections along the rigid isomorphism
from the smooth model to its generic fibre. -/
def rigidPeriodTransport :
    (RΓ J R).obj (analyticPeriodComplex c a hn) ⟶
      (RΓ (ProEtale.analyticTopology (D).rigid (rigid_analytic D)) R).obj
        (formalPeriodComplex c D) :=
  PullbackFinal.sectionsMap J _ R (proChange (smoothModelRigidIso c E).hom hn (rigid_analytic D))
    (periodPull c (smoothModelRigidIso c E).hom hn (rigid_analytic D) a
      (Specialization.scalars D) (smoothModelRigidIso_scalars c E))

/-- The named rigid transport is the map on sections induced by completion of the
Witt pullback. Heterogeneous equality records the change of completion models. -/
theorem rigidPeriodTransport_completion :
    haveI := completeTowerInjectives J R
    haveI := completeTowerInjectives
      (ProEtale.analyticTopology (D).rigid (rigid_analytic D)) R
    haveI := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
    haveI := towerLimitAdditive (M := Sheaf
      (ProEtale.analyticTopology (D).rigid (rigid_analytic D)) (ModuleCat.{1} R))
    let K := ProEtale.analyticTopology (D).rigid (rigid_analytic D)
    let u := proChange (smoothModelRigidIso c E).hom hn (rigid_analytic D)
    ∃ f : analyticPeriodComplex c a hn ⟶ (derivedPush J K R u).obj (formalPeriodComplex c D),
      rigidPeriodTransport c E = PullbackFinal.sectionsMap J K R u f ∧
      HEq f (koszulCompletionPush J K R u p.val
        (wittModuleChange c (smoothModelRigidIso c E).hom hn (rigid_analytic D) a
          (Specialization.scalars D) (smoothModelRigidIso_scalars c E))) := by
  have := completeTowerInjectives J R
  have := completeTowerInjectives (ProEtale.analyticTopology (D).rigid (rigid_analytic D)) R
  have := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
  have := towerLimitAdditive (M := Sheaf
    (ProEtale.analyticTopology (D).rigid (rigid_analytic D)) (ModuleCat.{1} R))
  refine ⟨periodPull c (smoothModelRigidIso c E).hom hn (rigid_analytic D) a
    (Specialization.scalars D) (smoothModelRigidIso_scalars c E), rfl, ?_⟩
  unfold periodPull wittModuleChange
  simp only [eq_mpr_eq_cast, cast_cast]
  exact (cast_heq _ _).trans (cast_heq _ _)

/-- Paper: Complete I.3.5.3.1, p. 102. Pullback of the completed Witt complex
along the generic fibre isomorphism induces an isomorphism on derived sections. -/
theorem rigidPeriodTransport_isIso : IsIso (rigidPeriodTransport c E) := by
  unfold rigidPeriodTransport
  exact sectionsMap_isIso J _ R _ _ (periodPull_isIso c (smoothModelRigidIso c E).hom
    hn (rigid_analytic D) a (Specialization.scalars D) (smoothModelRigidIso_scalars c E))

/-- Separate the completion unit from the rigid transport in the specified map. -/
theorem completeToModel_factor :
    completeToModel c E =
      (RΓ J R).map (completionUnit J R p.val (analyticPeriodModule c a hn) ≫
        eqToHom (analyticPeriodComplex_eq c a hn).symm) ≫ rigidPeriodTransport c E := by
  unfold completeToModel rigidPeriodTransport
  rfl

end

section CompletionNaturality

private theorem toKoszul_natural {C : Type 2} [Category.{1} C] [Abelian C] (p : ℕ)
    {M M' : C} (f : M ⟶ M') :
    (inDegreeZero _).map ((Functor.const ℕᵒᵖ).map f) ≫ toKoszul p M' =
      toKoszul p M ≫ pKoszulTowerMap p f := by
  apply ObjectProperty.hom_ext
  have hcomm : (CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0).map (pPowerDifferential p M) ≫
        (CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0).map ((Functor.const ℕᵒᵖ).map f) =
      (CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0).map (pPowerTowerMap p f) ≫
        (CochainComplex.singleFunctor (ℕᵒᵖ ⥤ C) 0).map (pPowerDifferential p M') := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply NatTrans.ext
    funext i
    change (p ^ i.unop • 𝟙 M) ≫ f = f ≫ (p ^ i.unop • 𝟙 M')
    rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]
  change (CochainComplex.singleFunctor _ 0).map ((Functor.const ℕᵒᵖ).map f) ≫
      CochainComplex.mappingCone.inr _ =
    CochainComplex.mappingCone.inr _ ≫ CochainComplex.mappingCone.map _ _ _ _ hcomm
  ext n
  simp only [HomologicalComplex.comp_f, CochainComplex.mappingCone.map,
    CochainComplex.mappingCone.inr_f_desc_f]

private theorem completionUnit_natural {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (R : Type 1) [CommRing R] (p : ℕ)
    {M M' : Sheaf J (ModuleCat.{1} R)} (f : M ⟶ M') :
    haveI := completeTowerInjectives J R
    haveI := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
    (DerivedCategory.singleFunctor _ 0).map f ≫ completionUnit J R p M' =
      completionUnit J R p M ≫ eqToHom (completeDerived_eq J R p M) ≫
        koszulCompletionMap p f ≫ eqToHom (completeDerived_eq J R p M').symm := by
  have := completeTowerInjectives J R
  have := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
  let L := (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} R)) ⥤ _)
  have h1 : (DerivedCategory.singleFunctor _ 0).map f ≫
      (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M' =
    (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map ((inDegreeZero _).map f)) := by
    have hn := (DerivedCategory.singleFunctorIsoCompQ (Sheaf J (ModuleCat.{1} R)) 0).hom.naturality f
    have hq := (DerivedCategory.Plus.QCompιIso (Sheaf J (ModuleCat.{1} R))).hom.naturality
      ((inDegreeZero _).map f)
    dsimp only [Functor.comp_map] at hn hq
    rw [DerivedCategory.Plus.QCompιIso_hom_app, DerivedCategory.Plus.QCompιIso_hom_app] at hq
    erw [Category.id_comp, Category.comp_id] at hq
    exact hn.trans (congrArg _ hq.symm)
  have h2 : (inDegreeZero _).map f ≫ (inDegreeZero _).map (constLimAdj.unit.app M') =
      (inDegreeZero _).map (constLimAdj.unit.app M) ≫
        (inDegreeZero _).map (L.map ((Functor.const ℕᵒᵖ).map f)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact constLimAdj.unit.naturality f
  have h3 := (toDerivedPush L).naturality ((Functor.const ℕᵒᵖ).map f)
  dsimp only [Functor.comp_map] at h3
  have h4 := toKoszul_natural p f
  have heq := completionUnit_factor J R p
  have hR : (completionUnit J R p M ≫ eqToHom (completeDerived_eq J R p M) ≫
        koszulCompletionMap p f ≫ eqToHom (completeDerived_eq J R p M').symm) ≫
      eqToHom (completeDerived_eq J R p M') =
      (completionUnit J R p M ≫ eqToHom (completeDerived_eq J R p M)) ≫
        koszulCompletionMap p f := by
    have hgen : ∀ {A B C D E : DerivedCategory (Sheaf J (ModuleCat.{1} R))}
        (h1 : B = C) (h2 : D = E) (u : A ⟶ B) (g : C ⟶ E),
        (u ≫ eqToHom h1 ≫ g ≫ eqToHom h2.symm) ≫ eqToHom h2 = (u ≫ eqToHom h1) ≫ g := by
      rintro _ _ _ _ _ rfl rfl u g
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hgen (completeDerived_eq J R p M) (completeDerived_eq J R p M')
      (completionUnit J R p M) (koszulCompletionMap p f)
  have hinner : DerivedCategory.Plus.Q.map ((inDegreeZero _).map f) ≫
      (DerivedCategory.Plus.Q.map ((inDegreeZero _).map (constLimAdj.unit.app M')) ≫
        (toDerivedPush L).app ((Functor.const ℕᵒᵖ).obj M') ≫
        L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toKoszul p M'))) =
      (DerivedCategory.Plus.Q.map ((inDegreeZero _).map (constLimAdj.unit.app M)) ≫
        (toDerivedPush L).app ((Functor.const ℕᵒᵖ).obj M) ≫
        L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toKoszul p M))) ≫
        L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (pKoszulTowerMap p f)) := by
    have hs1 : DerivedCategory.Plus.Q.map ((inDegreeZero _).map f) ≫
        DerivedCategory.Plus.Q.map ((inDegreeZero _).map (constLimAdj.unit.app M')) =
        DerivedCategory.Plus.Q.map ((inDegreeZero _).map (constLimAdj.unit.app M)) ≫
        DerivedCategory.Plus.Q.map ((inDegreeZero _).map (L.map ((Functor.const ℕᵒᵖ).map f))) := by
      rw [← DerivedCategory.Plus.Q.map_comp, h2, DerivedCategory.Plus.Q.map_comp]
    have hs3 : (derivedSections L).map ((Functor.const ℕᵒᵖ).map f) ≫
        L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toKoszul p M')) =
        L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toKoszul p M)) ≫
        L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (pKoszulTowerMap p f)) := by
      change L.rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Q.map ((inDegreeZero _).map ((Functor.const ℕᵒᵖ).map f))) ≫
          L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toKoszul p M')) = _
      rw [← L.rightDerivedFunctorPlus.map_comp, ← DerivedCategory.Plus.Q.map_comp, h4,
        DerivedCategory.Plus.Q.map_comp, L.rightDerivedFunctorPlus.map_comp]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) hs1).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg _ ?_).trans (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) h3).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg _ hs3).trans (Category.assoc _ _ _).symm
  have hι : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map ((inDegreeZero _).map f)) ≫
      DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Q.map ((inDegreeZero _).map (constLimAdj.unit.app M')) ≫
          (toDerivedPush L).app ((Functor.const ℕᵒᵖ).obj M') ≫
          L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toKoszul p M'))) =
      DerivedCategory.Plus.ι.map
        (DerivedCategory.Plus.Q.map ((inDegreeZero _).map (constLimAdj.unit.app M)) ≫
          (toDerivedPush L).app ((Functor.const ℕᵒᵖ).obj M) ≫
          L.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toKoszul p M))) ≫
      koszulCompletionMap p f :=
    (DerivedCategory.Plus.ι.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Plus.ι.map hinner).trans
        (DerivedCategory.Plus.ι.map_comp _ _))
  rw [← cancel_mono (eqToHom (completeDerived_eq J R p M'))]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((DerivedCategory.singleFunctor _ 0).map f ≫ ·) (heq M')).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app M ≫ ·) hι).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ koszulCompletionMap p f) (heq M).symm).trans hR.symm))

private theorem periodPull_natural {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    {X Y : AdicSpace.{0}} (m : Y ⟶ X)
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b)
    (φX : analyticPeriodModule c a hX ⟶ analyticPeriodModule c a hX)
    (φY : analyticPeriodModule c b hY ⟶ analyticPeriodModule c b hY)
    (hφ : φX ≫ wittPull c m hX hY a b h =
      wittPull c m hX hY a b h ≫
        ((proChange m hX hY).sheafPushforwardContinuous (ModuleCat.{1} (ULift.{1} (Ainf c)))
          (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)).map φY) :
    haveI := completeTowerInjectives (ProEtale.analyticTopology X hX) (ULift.{1} (Ainf c))
    haveI := completeTowerInjectives (ProEtale.analyticTopology Y hY) (ULift.{1} (Ainf c))
    haveI := towerLimitAdditive
      (M := Sheaf (ProEtale.analyticTopology X hX) (ModuleCat.{1} (ULift.{1} (Ainf c))))
    haveI := towerLimitAdditive
      (M := Sheaf (ProEtale.analyticTopology Y hY) (ModuleCat.{1} (ULift.{1} (Ainf c))))
    (eqToHom (analyticPeriodComplex_eq c a hX) ≫
        eqToHom (completeDerived_eq _ _ l.val (analyticPeriodModule c a hX)) ≫
        koszulCompletionMap l.val φX ≫
        eqToHom (completeDerived_eq _ _ l.val (analyticPeriodModule c a hX)).symm ≫
        eqToHom (analyticPeriodComplex_eq c a hX).symm) ≫
      periodPull c m hX hY a b h =
    periodPull c m hX hY a b h ≫
      (derivedPush (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)
          (ULift.{1} (Ainf c)) (proChange m hX hY)).map
        (eqToHom (analyticPeriodComplex_eq c b hY) ≫
          eqToHom (completeDerived_eq _ _ l.val (analyticPeriodModule c b hY)) ≫
          koszulCompletionMap l.val φY ≫
          eqToHom (completeDerived_eq _ _ l.val (analyticPeriodModule c b hY)).symm ≫
          eqToHom (analyticPeriodComplex_eq c b hY).symm) := by
  have := completeTowerInjectives (ProEtale.analyticTopology X hX) (ULift.{1} (Ainf c))
  have := completeTowerInjectives (ProEtale.analyticTopology Y hY) (ULift.{1} (Ainf c))
  have := towerLimitAdditive
    (M := Sheaf (ProEtale.analyticTopology X hX) (ModuleCat.{1} (ULift.{1} (Ainf c))))
  have := towerLimitAdditive
    (M := Sheaf (ProEtale.analyticTopology Y hY) (ModuleCat.{1} (ULift.{1} (Ainf c))))
  let F := derivedPush (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)
    (ULift.{1} (Ainf c)) (proChange m hX hY)
  have hp : periodPull c m hX hY a b h =
      eqToHom (analyticPeriodComplex_eq c a hX) ≫
        eqToHom (completeDerived_eq _ _ l.val (analyticPeriodModule c a hX)) ≫
        koszulCompletionPush (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)
          (ULift.{1} (Ainf c)) (proChange m hX hY) l.val (wittPull c m hX hY a b h) ≫
        F.map (eqToHom (completeDerived_eq _ _ l.val (analyticPeriodModule c b hY)).symm ≫
          eqToHom (analyticPeriodComplex_eq c b hY).symm) := by
    have hgen : ∀ {X₁ X₂ X₃ : DerivedCategory (Sheaf (ProEtale.analyticTopology X hX)
            (ModuleCat.{1} (ULift.{1} (Ainf c))))}
        {Y₁ Y₂ Y₃ : DerivedCategory (Sheaf (ProEtale.analyticTopology Y hY)
            (ModuleCat.{1} (ULift.{1} (Ainf c))))}
        (hx1 : X₁ = X₂) (hy1 : Y₁ = Y₂) (hx2 : X₂ = X₃) (hy2 : Y₂ = Y₃)
        (f : X₃ ⟶ F.obj Y₃),
        (by rw [hx1, hy1, hx2, hy2]; exact f : X₁ ⟶ F.obj Y₁) =
          eqToHom hx1 ≫ eqToHom hx2 ≫ f ≫ F.map (eqToHom hy2.symm ≫ eqToHom hy1.symm) := by
      rintro _ _ _ _ _ _ rfl rfl rfl rfl f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, F.map_id]
      rfl
    unfold periodPull
    exact hgen (analyticPeriodComplex_eq c a hX) (analyticPeriodComplex_eq c b hY)
      (completeDerived_eq _ _ l.val (analyticPeriodModule c a hX))
      (completeDerived_eq _ _ l.val (analyticPeriodModule c b hY)) _
  have hconj : ∀ {A₁ A₂ A₃ : DerivedCategory (Sheaf (ProEtale.analyticTopology X hX)
          (ModuleCat.{1} (ULift.{1} (Ainf c))))}
      {B₁ B₂ B₃ : DerivedCategory (Sheaf (ProEtale.analyticTopology Y hY)
          (ModuleCat.{1} (ULift.{1} (Ainf c))))}
      (ha1 : A₁ = A₂) (ha2 : A₂ = A₃) (hb1 : B₁ = B₂) (hb2 : B₂ = B₃)
      (α : A₃ ⟶ A₃) (β : B₃ ⟶ B₃) (g : A₃ ⟶ F.obj B₃),
      α ≫ g = g ≫ F.map β →
      (eqToHom ha1 ≫ eqToHom ha2 ≫ α ≫ eqToHom ha2.symm ≫ eqToHom ha1.symm) ≫
        (eqToHom ha1 ≫ eqToHom ha2 ≫ g ≫ F.map (eqToHom hb2.symm ≫ eqToHom hb1.symm)) =
      (eqToHom ha1 ≫ eqToHom ha2 ≫ g ≫ F.map (eqToHom hb2.symm ≫ eqToHom hb1.symm)) ≫
        F.map (eqToHom hb1 ≫ eqToHom hb2 ≫ β ≫ eqToHom hb2.symm ≫ eqToHom hb1.symm) := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl α β g hsq
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, F.map_id]
    exact hsq
  have hnat := koszulCompletionPush_natural (ProEtale.analyticTopology X hX)
    (ProEtale.analyticTopology Y hY) (ULift.{1} (Ainf c)) (proChange m hX hY) l.val
    φX φY (wittPull c m hX hY a b h) (wittPull c m hX hY a b h) hφ
  rw [hp]
  exact hconj (analyticPeriodComplex_eq c a hX)
    (completeDerived_eq _ _ l.val (analyticPeriodModule c a hX))
    (analyticPeriodComplex_eq c b hY)
    (completeDerived_eq _ _ l.val (analyticPeriodModule c b hY))
    (koszulCompletionMap l.val φX) (koszulCompletionMap l.val φY)
    (koszulCompletionPush _ _ _ _ l.val (wittPull c m hX hY a b h)) hnat

open Masullo.ADI.Scholze in
/-- Naturality of `completeToModel` under compatible endomorphisms of the analytic and model
Witt module sheaves. -/
theorem completeToModel_natural {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
    (E : smoothZ.FullSubcategory)
    (φX : analyticPeriodModule c (affineGenericScalars c E)
        (affineGeneric_isLocallyNoetherianAnalytic c E) ⟶
      analyticPeriodModule c (affineGenericScalars c E)
        (affineGeneric_isLocallyNoetherianAnalytic c E))
    (φD : formalPeriodModule c (smoothModel c E) ⟶ formalPeriodModule c (smoothModel c E))
    (hφ : ∀ (P : (ProEtale.AnalyticProEtale (affineGeneric c E)
        (affineGeneric_isLocallyNoetherianAnalytic c E))ᵒᵖ)
      (x : (analyticPeriodModule c (affineGenericScalars c E)
        (affineGeneric_isLocallyNoetherianAnalytic c E)).obj.obj P),
      ((wittChange (smoothModelRigidIso c E).hom
        (affineGeneric_isLocallyNoetherianAnalytic c E)
        (rigid_analytic (smoothModel c E)) p.val).hom.app P).hom ((φX.hom.app P).hom x) =
      (φD.hom.app ((proChange (smoothModelRigidIso c E).hom
        (affineGeneric_isLocallyNoetherianAnalytic c E)
        (rigid_analytic (smoothModel c E))).op.obj P)).hom
        (((wittChange (smoothModelRigidIso c E).hom
          (affineGeneric_isLocallyNoetherianAnalytic c E)
          (rigid_analytic (smoothModel c E)) p.val).hom.app P).hom x)) :
    haveI := completeTowerInjectives
      (ProEtale.analyticTopology (smoothModel c E).rigid (rigid_analytic (smoothModel c E)))
      (ULift (Ainf c))
    (RΓ (ProEtale.analyticTopology (affineGeneric c E)
        (affineGeneric_isLocallyNoetherianAnalytic c E)) (ULift (Ainf c))).map
        ((DerivedCategory.singleFunctor _ 0).map φX) ≫
      completeToModel c E =
    completeToModel c E ≫
      (RΓ (ProEtale.analyticTopology (smoothModel c E).rigid
        (rigid_analytic (smoothModel c E))) (ULift (Ainf c))).map
        (eqToHom (ConstantsAssembly.period_eq c (smoothModel c E)) ≫
          koszulCompletionMap p.val φD ≫
          eqToHom (ConstantsAssembly.period_eq c (smoothModel c E)).symm) := by
  let X := affineGeneric c E
  let hn := affineGeneric_isLocallyNoetherianAnalytic c E
  let D := smoothModel c E
  let hD := rigid_analytic D
  let R := (ULift (Ainf c) : Type 1)
  let J := ProEtale.analyticTopology X hn
  let JD := ProEtale.analyticTopology D.rigid hD
  let a := affineGenericScalars c E
  let u := proChange (smoothModelRigidIso c E).hom hn hD
  have := completeTowerInjectives J R
  have := completeTowerInjectives JD R
  have := towerLimitAdditive (M := Sheaf J (ModuleCat.{1} R))
  have := towerLimitAdditive (M := Sheaf JD (ModuleCat.{1} R))
  have hcomm : φX ≫ wittPull c (smoothModelRigidIso c E).hom hn hD a (Specialization.scalars D)
        (smoothModelRigidIso_scalars c E) =
      wittPull c (smoothModelRigidIso c E).hom hn hD a (Specialization.scalars D)
        (smoothModelRigidIso_scalars c E) ≫
      (u.sheafPushforwardContinuous (ModuleCat.{1} R) J JD).map φD := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext P
    apply ConcreteCategory.hom_ext
    intro x
    have hw (y : (analyticPeriodModule c a hn).obj.obj P) :
        ((wittPull c (smoothModelRigidIso c E).hom hn hD a (Specialization.scalars D)
          (smoothModelRigidIso_scalars c E)).hom.app P).hom y =
        ((wittChange (smoothModelRigidIso c E).hom hn hD p.val).hom.app P).hom y := by
      unfold wittPull
      let := AnalyticEtale.finiteLimits hn
      let := AnalyticEtale.finiteLimits hD
      exact scalarModuleMap_apply _ _ (wittChange (smoothModelRigidIso c E).hom hn hD p.val)
        (wittNaturality c (smoothModelRigidIso c E).hom hn hD a (Specialization.scalars D)
          (smoothModelRigidIso_scalars c E)) P y
    change ((wittPull c (smoothModelRigidIso c E).hom hn hD a (Specialization.scalars D)
        (smoothModelRigidIso_scalars c E)).hom.app P).hom ((φX.hom.app P).hom x) =
      (φD.hom.app (u.op.obj P)).hom (((wittPull c (smoothModelRigidIso c E).hom hn hD a
        (Specialization.scalars D) (smoothModelRigidIso_scalars c E)).hom.app P).hom x)
    rw [hw, hw]
    exact hφ P x
  have hcu := completionUnit_natural J R p.val φX
  have hpp := periodPull_natural c (smoothModelRigidIso c E).hom hn hD a
    (Specialization.scalars D) (smoothModelRigidIso_scalars c E) φX φD hcomm
  have hsec : ∀ (α : analyticPeriodComplex c a hn ⟶ analyticPeriodComplex c a hn)
      (β : formalPeriodComplex c D ⟶ formalPeriodComplex c D)
      (f : analyticPeriodComplex c a hn ⟶ (derivedPush J JD R u).obj (formalPeriodComplex c D)),
      α ≫ f = f ≫ (derivedPush J JD R u).map β →
      (RΓ J R).map α ≫ PullbackFinal.sectionsMap J JD R u f =
        PullbackFinal.sectionsMap J JD R u f ≫ (RΓ JD R).map β := by
    intro α β f hsq
    unfold PullbackFinal.sectionsMap
    have hnat := (PullbackFinal.sectionsPush J JD R u).inv.naturality β
    dsimp only [Functor.comp_map] at hnat
    rw [← Category.assoc, ← (RΓ J R).map_comp, hsq, (RΓ J R).map_comp, Category.assoc, hnat,
      Category.assoc]
  have hmid_gen : ∀ {A B C : DerivedCategory (Sheaf J (ModuleCat.{1} R))}
      (h1 : B = C) (h2 : A = B)
      (u₀ : (DerivedCategory.singleFunctor _ 0).obj (analyticPeriodModule c a hn) ⟶ B)
      (α : C ⟶ C),
      (u₀ ≫ eqToHom h1 ≫ α ≫ eqToHom h1.symm) ≫ eqToHom h2.symm =
        (u₀ ≫ eqToHom h2.symm) ≫
          (eqToHom h2 ≫ eqToHom h1 ≫ α ≫ eqToHom h1.symm ≫ eqToHom h2.symm) := by
    rintro _ _ _ rfl rfl u₀ α
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hmid := hmid_gen (completeDerived_eq J R p.val (analyticPeriodModule c a hn))
    (analyticPeriodComplex_eq c a hn)
    (completionUnit J R p.val (analyticPeriodModule c a hn)) (koszulCompletionMap p.val φX)
  have hpeq_gen : ∀ {A B C : DerivedCategory (Sheaf JD (ModuleCat.{1} R))}
      (h1 : A = B) (h2 : B = C) (h12 : A = C) (α : C ⟶ C),
      eqToHom h1 ≫ eqToHom h2 ≫ α ≫ eqToHom h2.symm ≫ eqToHom h1.symm =
        eqToHom h12 ≫ α ≫ eqToHom h12.symm := by
    rintro _ _ _ rfl rfl _ α
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hpeq := hpeq_gen (analyticPeriodComplex_eq c (Specialization.scalars D) hD)
    (completeDerived_eq JD R p.val (formalPeriodModule c D))
    (ConstantsAssembly.period_eq c D) (koszulCompletionMap p.val φD)
  unfold completeToModel
  let sMap := PullbackFinal.sectionsMap J JD R u
    (periodPull c (smoothModelRigidIso c E).hom hn hD a (Specialization.scalars D)
      (smoothModelRigidIso_scalars c E))
  have hs1 : (RΓ J R).map ((DerivedCategory.singleFunctor _ 0).map φX) ≫
      (RΓ J R).map (completionUnit J R p.val (analyticPeriodModule c a hn) ≫
        eqToHom (analyticPeriodComplex_eq c a hn).symm) ≫ sMap =
      (RΓ J R).map (((DerivedCategory.singleFunctor _ 0).map φX ≫
          completionUnit J R p.val (analyticPeriodModule c a hn)) ≫
        eqToHom (analyticPeriodComplex_eq c a hn).symm) ≫ sMap := by
    rw [← Category.assoc, ← (RΓ J R).map_comp, ← Category.assoc]
  have hs2 : ((DerivedCategory.singleFunctor _ 0).map φX ≫
        completionUnit J R p.val (analyticPeriodModule c a hn)) ≫
      eqToHom (analyticPeriodComplex_eq c a hn).symm =
      (completionUnit J R p.val (analyticPeriodModule c a hn) ≫
        eqToHom (analyticPeriodComplex_eq c a hn).symm) ≫
      (eqToHom (analyticPeriodComplex_eq c a hn) ≫
        eqToHom (completeDerived_eq J R p.val (analyticPeriodModule c a hn)) ≫
        koszulCompletionMap p.val φX ≫
        eqToHom (completeDerived_eq J R p.val (analyticPeriodModule c a hn)).symm ≫
        eqToHom (analyticPeriodComplex_eq c a hn).symm) :=
    (congrArg (· ≫ eqToHom (analyticPeriodComplex_eq c a hn).symm) hcu).trans hmid
  have hs3 : (RΓ J R).map ((completionUnit J R p.val (analyticPeriodModule c a hn) ≫
        eqToHom (analyticPeriodComplex_eq c a hn).symm) ≫
      (eqToHom (analyticPeriodComplex_eq c a hn) ≫
        eqToHom (completeDerived_eq J R p.val (analyticPeriodModule c a hn)) ≫
        koszulCompletionMap p.val φX ≫
        eqToHom (completeDerived_eq J R p.val (analyticPeriodModule c a hn)).symm ≫
        eqToHom (analyticPeriodComplex_eq c a hn).symm)) ≫ sMap =
      ((RΓ J R).map (completionUnit J R p.val (analyticPeriodModule c a hn) ≫
          eqToHom (analyticPeriodComplex_eq c a hn).symm) ≫ sMap) ≫
      (RΓ JD R).map (eqToHom (ConstantsAssembly.period_eq c D) ≫
        koszulCompletionMap p.val φD ≫
        eqToHom (ConstantsAssembly.period_eq c D).symm) := by
    refine (congrArg (· ≫ sMap) ((RΓ J R).map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg _ (hsec _ _ _ hpp)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg _ (congrArg (RΓ JD R).map hpeq)
  exact hs1.trans ((congrArg (fun g => (RΓ J R).map g ≫ sMap) hs2).trans hs3)

end CompletionNaturality

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech
