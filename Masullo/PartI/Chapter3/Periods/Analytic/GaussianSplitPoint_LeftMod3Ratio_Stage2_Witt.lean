module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_WittTowerFactor
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_DegreeZero
import StacksFrontier.AlgebraicGeometry.DerivedAcyclic.BoundedBelowComparison

/-!
# Multiplication by global Witt sections

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104; BMS Proposition 9.14.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.WittSection

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section KoszulZero

variable {M : Type*} [Category* M] [Abelian M] [HasLimitsOfShape ℕᵒᵖ M]
  [EnoughInjectives (ℕᵒᵖ ⥤ M)]

private theorem stage2ConeMapZero {N : Type*} [Category* N] [Abelian N]
    {K₁ L₁ K₂ L₂ : CochainComplex N ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) (ha : a = 0) (hb : b = 0) :
    CochainComplex.mappingCone.map φ₁ φ₂ a b comm = 0 := by
  subst ha hb
  ext n
  simp [CochainComplex.mappingCone.ext_from_iff _ (n + 1) n rfl, CochainComplex.mappingCone.map]

/-- Derived `p`-completion sends the zero map to zero. -/
theorem koszulCompletionMap_zero (p : ℕ) (X X' : M) :
    koszulCompletionMap p (0 : X ⟶ X') = 0 := by
  have h1 : pPowerTowerMap p (0 : X ⟶ X') = 0 := by ext; rfl
  have h2 : (Functor.const ℕᵒᵖ).map (0 : X ⟶ X') = 0 := by ext; rfl
  have h : pKoszulTowerMap p (0 : X ⟶ X') = 0 := by
    apply ObjectProperty.hom_ext
    refine (stage2ConeMapZero _ _ _ _
      (by simp only [h1, h2, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]) ?_ ?_).trans rfl
    · rw [h1, Functor.map_zero]
    · rw [h2, Functor.map_zero]
  unfold koszulCompletionMap
  rw [h]
  simp only [Functor.map_zero]
  rfl

end KoszulZero

section Mul

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c] {X : AdicSpace.{0}}

/-- A section of the analytic period module, read in the Witt ring of the same object. -/
@[expose] def toWitt (hX : X.IsLocallyNoetherianAnalytic) (b : 𝒪[c.C] →+* adicPlus.obj (op X))
    (U : (AnalyticProEtale X hX)ᵒᵖ) (x : (analyticPeriodModule c b hX).obj.obj U) :
    (analyticWitt hX l.val).obj.obj U :=
  x

/-- A Witt section, read as a section of the analytic period module. -/
@[expose] def ofWitt (hX : X.IsLocallyNoetherianAnalytic) (b : 𝒪[c.C] →+* adicPlus.obj (op X))
    (U : (AnalyticProEtale X hX)ᵒᵖ) (a : (analyticWitt hX l.val).obj.obj U) :
    (analyticPeriodModule c b hX).obj.obj U :=
  a

/-- Multiplication by a compatible family `σ` of Witt sections on the analytic period module. -/
@[expose] def mulSection (hX : X.IsLocallyNoetherianAnalytic) (b : 𝒪[c.C] →+* adicPlus.obj (op X))
    (σ : ∀ U : (AnalyticProEtale X hX)ᵒᵖ, (analyticWitt hX l.val).obj.obj U)
    (hσ : ∀ {U V : (AnalyticProEtale X hX)ᵒᵖ} (f : U ⟶ V),
      ((analyticWitt hX l.val).obj.map f).hom (σ U) = σ V) :
    analyticPeriodModule c b hX ⟶ analyticPeriodModule c b hX where
  hom :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun x => ofWitt c hX b U (σ U * toWitt c hX b U x)
          map_add' := fun x y => mul_add (σ U) (toWitt c hX b U x) (toWitt c hX b U y)
          map_smul' := fun r x => by
            change σ U * (_ * toWitt c hX b U x) = _ * (σ U * toWitt c hX b U x)
            exact mul_left_comm _ _ _ }
      naturality := fun {U V} f => by
        apply ConcreteCategory.hom_ext
        intro x
        change σ V * ((analyticWitt hX l.val).obj.map f).hom (toWitt c hX b U x) =
          ((analyticWitt hX l.val).obj.map f).hom (σ U * toWitt c hX b U x)
        rw [map_mul, hσ f] }

theorem mulSection_apply (hX : X.IsLocallyNoetherianAnalytic) (b : 𝒪[c.C] →+* adicPlus.obj (op X))
    (σ : ∀ U : (AnalyticProEtale X hX)ᵒᵖ, (analyticWitt hX l.val).obj.obj U)
    (hσ : ∀ {U V : (AnalyticProEtale X hX)ᵒᵖ} (f : U ⟶ V),
      ((analyticWitt hX l.val).obj.map f).hom (σ U) = σ V)
    (U : (AnalyticProEtale X hX)ᵒᵖ) (x : (analyticPeriodModule c b hX).obj.obj U) :
    toWitt c hX b U (((mulSection c hX b σ hσ).hom.app U).hom x) = σ U * toWitt c hX b U x :=
  rfl

end Mul

section Pull

variable {l : Nat.Primes} [Fact l.val.Prime] {X Y : AdicSpace.{0}} (m : Y ⟶ X)

/-- The pullback of the terminal pro-étale object is terminal. -/
def pulledTerminal (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    letI := AnalyticEtale.finiteLimits hX
    letI := AnalyticEtale.finiteLimits hY
    IsTerminal ((proChange m hX hY).obj
      ((ProEtale.ν (ProEtale.analyticData X hX)).obj (⊤_ AnalyticEtale X))) :=
  letI := AnalyticEtale.finiteLimits hX
  letI := AnalyticEtale.finiteLimits hY
  haveI := AnalyticEtale.baseChange_preservesFiniteLimits m hX hY
  (IsTerminal.isTerminalObj (ProEtale.ν (ProEtale.analyticData Y hY)) _
    (IsTerminal.isTerminalObj (AnalyticEtale.baseChange m hY) _ terminalIsTerminal)).ofIso
    ((νChange m hX hY).app (⊤_ AnalyticEtale X)).symm

/-- Pullback of a compatible family of Witt sections along `m`: pull back the value on the
terminal object and restrict. -/
@[expose] def pullSection
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (σ : ∀ U : (AnalyticProEtale X hX)ᵒᵖ, (analyticWitt hX l.val).obj.obj U) :
    ∀ W : (AnalyticProEtale Y hY)ᵒᵖ, (analyticWitt hY l.val).obj.obj W :=
  letI := AnalyticEtale.finiteLimits hX
  letI := AnalyticEtale.finiteLimits hY
  fun W => ((analyticWitt hY l.val).obj.map ((pulledTerminal m hX hY).from W.unop).op).hom
    (((wittChange m hX hY l.val).hom.app
      (op ((ProEtale.ν (ProEtale.analyticData X hX)).obj (⊤_ AnalyticEtale X)))).hom
      (σ (op ((ProEtale.ν (ProEtale.analyticData X hX)).obj (⊤_ AnalyticEtale X)))))

theorem pullSection_compat
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (σ : ∀ U : (AnalyticProEtale X hX)ᵒᵖ, (analyticWitt hX l.val).obj.obj U)
    {W₁ W₂ : (AnalyticProEtale Y hY)ᵒᵖ} (g : W₁ ⟶ W₂) :
    ((analyticWitt hY l.val).obj.map g).hom (pullSection m hX hY σ W₁) =
      pullSection m hX hY σ W₂ := by
  let := AnalyticEtale.finiteLimits hX
  let := AnalyticEtale.finiteLimits hY
  dsimp only [pullSection]
  rw [← (pulledTerminal m hX hY).hom_ext (g.unop ≫ (pulledTerminal m hX hY).from W₁.unop)
      ((pulledTerminal m hX hY).from W₂.unop), op_comp, Functor.map_comp]
  rfl

theorem pullSection_eq
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (σ : ∀ U : (AnalyticProEtale X hX)ᵒᵖ, (analyticWitt hX l.val).obj.obj U)
    (hσ : ∀ {U V : (AnalyticProEtale X hX)ᵒᵖ} (f : U ⟶ V),
      ((analyticWitt hX l.val).obj.map f).hom (σ U) = σ V)
    (U : (AnalyticProEtale X hX)ᵒᵖ) :
    ((wittChange m hX hY l.val).hom.app U).hom (σ U) =
      pullSection m hX hY σ ((proChange m hX hY).op.obj U) := by
  let := AnalyticEtale.finiteLimits hX
  let := AnalyticEtale.finiteLimits hY
  let topX := (ProEtale.ν (ProEtale.analyticData X hX)).obj (⊤_ AnalyticEtale X)
  let tX : IsTerminal topX :=
    IsTerminal.isTerminalObj (ProEtale.ν (ProEtale.analyticData X hX)) _ terminalIsTerminal
  rw [show σ U = _ from (hσ (tX.from U.unop).op).symm]
  have hn := ConcreteCategory.congr_hom
    ((wittChange m hX hY l.val).hom.naturality (tX.from U.unop).op) (σ (op topX))
  change ((wittChange m hX hY l.val).hom.app U).hom
      (((analyticWitt hX l.val).obj.map (tX.from U.unop).op).hom (σ (op topX))) =
    ((analyticWitt hY l.val).obj.map ((proChange m hX hY).map (tX.from U.unop)).op).hom
      (((wittChange m hX hY l.val).hom.app (op topX)).hom (σ (op topX))) at hn
  refine hn.trans ?_
  exact congrArg (fun k => ((analyticWitt hY l.val).obj.map k.op).hom _)
    ((pulledTerminal m hX hY).hom_ext ((proChange m hX hY).map (tX.from U.unop))
      ((pulledTerminal m hX hY).from ((proChange m hX hY).obj U.unop)))

/-- A section of the pushed-forward Witt sheaf, read on the image object. -/
@[expose] def pushWitt (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (U : (AnalyticProEtale X hX)ᵒᵖ)
    (x : (((proChange m hX hY).sheafPushforwardContinuous CommRingCat.{1}
      (ProEtale.analyticTopology X hX) (ProEtale.analyticTopology Y hY)).obj
        (analyticWitt hY l.val)).obj.obj U) :
    (analyticWitt hY l.val).obj.obj ((proChange m hX hY).op.obj U) :=
  x

/-- `wittChange` sends `σ * x` to `(pullSection σ) * wittChange x`. -/
theorem wittChange_mul
    (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (σ : ∀ U : (AnalyticProEtale X hX)ᵒᵖ, (analyticWitt hX l.val).obj.obj U)
    (hσ : ∀ {U V : (AnalyticProEtale X hX)ᵒᵖ} (f : U ⟶ V),
      ((analyticWitt hX l.val).obj.map f).hom (σ U) = σ V)
    (U : (AnalyticProEtale X hX)ᵒᵖ) (x : (analyticWitt hX l.val).obj.obj U) :
    pushWitt m hX hY U (((wittChange m hX hY l.val).hom.app U).hom (σ U * x)) =
      pullSection m hX hY σ ((proChange m hX hY).op.obj U) *
        pushWitt m hX hY U (((wittChange m hX hY l.val).hom.app U).hom x) := by
  rw [map_mul, pullSection_eq m hX hY σ hσ U]
  rfl

end Pull

section Models

open Analytification

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : AlgebraicGeometry.Scheme.{0}} {p : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z)

/-- Multiplication by a compatible family of Witt sections on the formal period module of `E`
commutes with `periodModule_pullback` and multiplication by the pulled-back family on `D`. -/
theorem mulSection_periodModule_pullback (hf : f ≫ q = p)
    (σ : ∀ U : (AnalyticProEtale E.rigid (rigid_analytic E))ᵒᵖ,
      (analyticWitt (rigid_analytic E) l.val).obj.obj U)
    (hσ : ∀ {U V : (AnalyticProEtale E.rigid (rigid_analytic E))ᵒᵖ} (g : U ⟶ V),
      ((analyticWitt (rigid_analytic E) l.val).obj.map g).hom (σ U) = σ V) :
    mulSection c (rigid_analytic E) (Specialization.scalars E) σ hσ ≫
        PullbackClosure.periodModule_pullback c D E f hf =
      PullbackClosure.periodModule_pullback c D E f hf ≫
        ((proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)).sheafPushforwardContinuous
          (ModuleCat.{1} (ULift.{1} (Ainf c))) _ _).map
          (mulSection c (rigid_analytic D) (Specialization.scalars D)
            (pullSection (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) σ)
            (pullSection_compat (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) σ)) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let M := mulSection c (rigid_analytic D) (Specialization.scalars D)
    (pullSection (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) σ)
    (pullSection_compat (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) σ)
  change ((PullbackClosure.periodModule_pullback c D E f hf).hom.app U).hom
      (((mulSection c (rigid_analytic E) (Specialization.scalars E) σ hσ).hom.app U).hom x) =
    (M.hom.app ((proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)).op.obj U)).hom
      (((PullbackClosure.periodModule_pullback c D E f hf).hom.app U).hom x)
  unfold PullbackClosure.periodModule_pullback
  erw [scalarModuleMap_apply, scalarModuleMap_apply]
  exact wittChange_mul (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) σ hσ U x

end Models

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))

private theorem stage2IntegralBase_constant (V : C) :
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

section BaseCompat

open Analytification

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    {X Y : AdicSpace.{0}}
local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)
local notation "SX" h:max => ProEtale.analyticData X h
local notation "SY" h:max => ProEtale.analyticData Y h
local notation "JX" h:max => ProEtale.analyticTopology X h
local notation "JY" h:max => ProEtale.analyticTopology Y h

private theorem stage2ChartBase_constant (hX : X.IsLocallyNoetherianAnalytic)
    (b : 𝒪[c.C] →+* adicPlus.obj (op X)) (V : AnalyticEtale X) :
    letI := finiteLimits hX
    (integralBase (SX hX) (Γ X) c (analyticScalars c b hX)).app (op ((ν (SX hX)).obj V)) =
      (CommRingCat.ofHom b ≫ adicPlus.map V.π.op) ≫ (Pro.atConstant (Γ X).rightOp V).unop := by
  let := finiteLimits hX
  rw [stage2IntegralBase_constant]
  change ((CommRingCat.ofHom b ≫ adicPlus.map (⊤_ (AnalyticEtale X)).π.op) ≫
      adicPlus.map ((toAdic X).map (terminal.from V)).op) ≫ _ = _
  rw [Category.assoc (CommRingCat.ofHom b) _ (adicPlus.map _), ← adicPlus.map_comp,
    ← op_comp, AnalyticEtale.w]

private theorem stage2IntegralScalars_natural (m : Y ⟶ X)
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
    erw [stage2ChartBase_constant c hX a V, stage2ChartBase_constant c hY b W,
      Category.assoc (_ ≫ _), integralChange_constant,
      ← Category.assoc, hc, Category.assoc]
  apply NatTrans.ext
  funext P
  have u := A.naturality (t.from P.unop).op
  have v := B.naturality (F.map (t.from P.unop)).op
  erw [Functor.const_obj_map, Category.id_comp] at u v
  exact u.trans ((congrArg (fun g => g ≫ _) eq).trans v.symm)


variable (m : Y ⟶ X)

private theorem stage2TiltScalars_natural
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
    NatTrans.congr_app (stage2IntegralScalars_natural c m hX hY a b h) P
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


/-- The Witt ring map along any morphism of locally noetherian analytic adic spaces is compatible
with the period bases, given compatible integral scalars (public copy of the private
`FixedCech.wittNaturality`). -/
theorem wittChange_wittBase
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
    ((stage2TiltScalars_natural c m hX hY a b hc P (WittVector.coeff w i)).trans hd.symm)

/-- Pull back a Witt section on the terminal pro-étale object of `X` along `m` and restrict to
the terminal pro-étale object of `Y`. -/
@[expose] def evTop (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic) :
    letI := AnalyticEtale.finiteLimits hX
    letI := AnalyticEtale.finiteLimits hY
    (analyticWitt hX l.val).obj.obj (op ((ProEtale.ν (SX hX)).obj (⊤_ AnalyticEtale X))) →+*
      (analyticWitt hY l.val).obj.obj (op ((ProEtale.ν (SY hY)).obj (⊤_ AnalyticEtale Y))) :=
  letI := AnalyticEtale.finiteLimits hX
  letI := AnalyticEtale.finiteLimits hY
  ((analyticWitt hY l.val).obj.map ((pulledTerminal m hX hY).from
    ((ProEtale.ν (SY hY)).obj (⊤_ AnalyticEtale Y))).op).hom.comp
    ((wittChange m hX hY l.val).hom.app (op ((ProEtale.ν (SX hX)).obj (⊤_ AnalyticEtale X)))).hom

/-- `pullSection` on the terminal object is `evTop` of the value on the terminal object. -/
theorem pullSection_top (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (σ : ∀ U : (AnalyticProEtale X hX)ᵒᵖ, (analyticWitt hX l.val).obj.obj U) :
    letI := AnalyticEtale.finiteLimits hX
    letI := AnalyticEtale.finiteLimits hY
    pullSection m hX hY σ (op ((ProEtale.ν (SY hY)).obj (⊤_ AnalyticEtale Y))) =
      evTop m hX hY (σ (op ((ProEtale.ν (SX hX)).obj (⊤_ AnalyticEtale X)))) :=
  rfl

/-- `evTop` is compatible with the period bases, given compatible integral scalars. -/
theorem evTop_wittBase (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (a : 𝒪[c.C] →+* adicPlus.obj (op X)) (b : 𝒪[c.C] →+* adicPlus.obj (op Y))
    (h : (adicPlus.map m.op).hom.comp a = b) (r : ULift.{1} (Ainf c)) :
    letI := AnalyticEtale.finiteLimits hX
    letI := AnalyticEtale.finiteLimits hY
    evTop m hX hY (((wittBase (SX hX) (Γ X) c (analyticScalars c a hX)).app
        (op ((ProEtale.ν (SX hX)).obj (⊤_ AnalyticEtale X)))).hom r) =
      ((wittBase (SY hY) (Γ Y) c (analyticScalars c b hY)).app
        (op ((ProEtale.ν (SY hY)).obj (⊤_ AnalyticEtale Y)))).hom r := by
  let := AnalyticEtale.finiteLimits hX
  let := AnalyticEtale.finiteLimits hY
  let topX := (ProEtale.ν (SX hX)).obj (⊤_ AnalyticEtale X)
  let topY := (ProEtale.ν (SY hY)).obj (⊤_ AnalyticEtale Y)
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (wittChange_wittBase c m hX hY a b h) (op topX)) r
  have h2 := ConcreteCategory.congr_hom
    ((wittBase (SY hY) (Γ Y) c (analyticScalars c b hY)).naturality
      ((pulledTerminal m hX hY).from topY).op) r
  change ((analyticWitt hY l.val).obj.map ((pulledTerminal m hX hY).from topY).op).hom
      (((wittChange m hX hY l.val).hom.app (op topX)).hom
        (((wittBase (SX hX) (Γ X) c (analyticScalars c a hX)).app (op topX)).hom r)) = _
  erw [h1, ← h2]
  rfl

/-- A pulled-back family vanishes once its value on the terminal object does. -/
theorem pullSection_eq_zero (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    (σ : ∀ U : (AnalyticProEtale X hX)ᵒᵖ, (analyticWitt hX l.val).obj.obj U)
    (h0 : letI := AnalyticEtale.finiteLimits hX
      evTop m hX hY (σ (op ((ProEtale.ν (SX hX)).obj (⊤_ AnalyticEtale X)))) = 0)
    (W : (AnalyticProEtale Y hY)ᵒᵖ) : pullSection m hX hY σ W = 0 := by
  let := AnalyticEtale.finiteLimits hX
  let := AnalyticEtale.finiteLimits hY
  let t := IsTerminal.isTerminalObj (ProEtale.ν (SY hY)) _ (terminalIsTerminal (C := AnalyticEtale Y))
  refine (pullSection_compat m hX hY σ (t.from W.unop).op).symm.trans ?_
  change ((analyticWitt hY l.val).obj.map (t.from W.unop).op).hom
    (evTop m hX hY (σ (op ((ProEtale.ν (SX hX)).obj (⊤_ AnalyticEtale X))))) = 0
  rw [h0]
  exact RingHom.map_zero _

end BaseCompat

section GlobalUnit

attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) {E : smoothZ.FullSubcategory}

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "J" => ProEtale.analyticTopology X hn

private theorem stage2Chain7 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ B₁ B₂ B₃ B₄ B₅ B₆ B₇ B₈ : C}
    {F₁ : A₁ ⟶ B₁} {F₂ : A₂ ⟶ B₂} {F₃ : A₃ ⟶ B₃} {F₄ : A₄ ⟶ B₄} {F₅ : A₅ ⟶ B₅} {F₆ : A₆ ⟶ B₆}
    {F₇ : A₇ ⟶ B₇} {G : A₈ ⟶ B₈}
    {i₁ : A₁ ⟶ A₂} {i₂ : A₂ ⟶ A₃} {i₃ : A₃ ⟶ A₄} {i₄ : A₄ ⟶ A₅} {i₅ : A₅ ⟶ A₆} {i₆ : A₆ ⟶ A₇}
    {i₇ : A₇ ⟶ A₈}
    {j₁ : B₁ ⟶ B₂} {j₂ : B₂ ⟶ B₃} {j₃ : B₃ ⟶ B₄} {j₄ : B₄ ⟶ B₅} {j₅ : B₅ ⟶ B₆} {j₆ : B₆ ⟶ B₇}
    {j₇ : B₇ ⟶ B₈}
    (s₁ : F₁ ≫ j₁ = i₁ ≫ F₂) (s₂ : F₂ ≫ j₂ = i₂ ≫ F₃) (s₃ : F₃ ≫ j₃ = i₃ ≫ F₄)
    (s₄ : F₄ ≫ j₄ = i₄ ≫ F₅) (s₅ : F₅ ≫ j₅ = i₅ ≫ F₆) (s₆ : F₆ ≫ j₆ = i₆ ≫ F₇)
    (s₇ : F₇ ≫ j₇ = i₇ ≫ G) :
    F₁ ≫ j₁ ≫ j₂ ≫ j₃ ≫ j₄ ≫ j₅ ≫ j₆ ≫ j₇ = i₁ ≫ i₂ ≫ i₃ ≫ i₄ ≫ i₅ ≫ i₆ ≫ i₇ ≫ G := by
  rw [reassoc_of% s₁, reassoc_of% s₂, reassoc_of% s₃, reassoc_of% s₄, reassoc_of% s₅,
    reassoc_of% s₆, s₇]

private theorem stage2MapSq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {P₁ P₂ P₃ P₄ : C} {a : P₁ ⟶ P₂} {b : P₂ ⟶ P₄} {c : P₁ ⟶ P₃} {e : P₃ ⟶ P₄}
    (h : a ≫ b = c ≫ e) :
    F.map a ≫ F.map b = F.map c ≫ F.map e := by
  rw [← F.map_comp, h, F.map_comp]

/-- The derived global-sections unit is natural in the sheaf of modules. -/
theorem globalSectionsUnit_natural (R : Type 1) [CommRing R] {M M' : Sheaf J (ModuleCat.{1} R)}
    (φ : M ⟶ M') {T : ModuleCat.{1} R}
    (g : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
         T ⟶ limit M.obj) :
    letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    PeriodCech.globalSectionsUnit c R M' (g ≫ limMap φ.hom) =
      PeriodCech.globalSectionsUnit c R M g ≫
        (RΓ J R).map ((DerivedCategory.singleFunctor (Sheaf J (ModuleCat.{1} R)) 0).map φ) := by
  let : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : ((AnalyticProEtale X hn)ᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let Γ := sheafToPresheaf J (ModuleCat.{1} R) ⋙ lim
  let K := (CochainComplex.singleFunctor (Sheaf J (ModuleCat.{1} R)) 0).map φ
  have h1 := (HomologicalComplex.singleMapHomologicalComplex Γ (.up ℤ) 0).inv.naturality φ
  have h2 := (DerivedCategory.quotientCompQhIso (ModuleCat.{1} R)).inv.naturality
    ((Γ.mapHomologicalComplex (.up ℤ)).map K)
  have h3 := (Γ.mapHomotopyCategoryFactors (.up ℤ)).inv.naturality K
  have h4 := ((Stacks.DerivedFunctor.homotopyMap Γ).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (.up ℤ))).naturality ((HomotopyCategory.quotient _ _).map K)
  have h5 := (DerivedCategory.quotientCompQhIso (Sheaf J (ModuleCat.{1} R))).hom.naturality K
  have h6 := (DerivedCategory.singleFunctorIsoCompQ (Sheaf J (ModuleCat.{1} R)) 0).inv.naturality φ
  have h7 := (eqToIso (RΓ_def J R)).symm.hom.naturality
    ((DerivedCategory.singleFunctor (Sheaf J (ModuleCat.{1} R)) 0).map φ)
  have hg : g ≫ limMap φ.hom = g ≫ Γ.map φ := rfl
  rw [hg, PeriodCech.globalSectionsUnit_eq, PeriodCech.globalSectionsUnit_eq]
  simp only [Category.assoc, Functor.map_comp]
  refine congrArg ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{1} R) 0).hom.app T ≫ ·)
    (congrArg (DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{1} R) 0).map g) ≫ ·)
      ?_)
  exact stage2Chain7 (stage2MapSq DerivedCategory.Q h1) h2 (stage2MapSq DerivedCategory.Qh h3) h4
    (stage2MapSq (Stacks.DerivedFunctor.totalRightDerived Γ) h5)
    (stage2MapSq (Stacks.DerivedFunctor.totalRightDerived Γ) h6) h7

end GlobalUnit

section SectionsZero

attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

/-- Derived global sections send zero morphisms to zero: they are a triangulated functor
(`Stacks.DerivedAcyclic.isTriangulated_of_isRightDerivedFunctor`). -/
theorem RΓ_map_zero {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (R : Type 1)
    [CommRing R] {K L : DerivedCategory (Sheaf J (ModuleCat.{1} R))} :
    (RΓ J R).map (0 : K ⟶ L) = 0 := by
  let : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R) := hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let Γ := sheafToPresheaf J (ModuleCat.{1} R) ⋙ lim
  let := Functor.IsRightDerivedFunctor.commShift (Stacks.DerivedFunctor.totalRightDerived Γ)
    ((Stacks.DerivedFunctor.homotopyMap Γ).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (.up ℤ))) (HomotopyCategory.quasiIso _ (.up ℤ)) ℤ
  have := Stacks.DerivedAcyclic.isTriangulated_of_isRightDerivedFunctor Γ
    (Stacks.DerivedFunctor.totalRightDerived Γ)
    ((Stacks.DerivedFunctor.homotopyMap Γ).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (.up ℤ)))
  have key : ∀ F : DerivedCategory (Sheaf J (ModuleCat.{1} R)) ⥤ DerivedCategory (ModuleCat.{1} R),
      F = Stacks.DerivedFunctor.totalRightDerived Γ → F.map (0 : K ⟶ L) = 0 := by
    rintro F rfl
    exact (Stacks.DerivedFunctor.totalRightDerived Γ).map_zero K L
  exact key _ (RΓ_def J R)

/-- Inverting `x` on large derived modules is additive: it is a composite of two functors induced
by exact functors. -/
theorem invertMu_additive {A : Type} [CommRing A] (x : ULift.{1} A) :
    (InvertMu.invertMu x).Additive := by
  have := InvertMu.localizationLex x (Localization.Away x)
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1}
    (algebraMap (ULift.{1} A) (Localization.Away x))).isLeftAdjoint
  exact (inferInstance : ((ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := A)).toRingHom).mapDerivedCategory ⋙
      (ModuleCat.extendScalars.{1,1,1}
        (algebraMap (ULift.{1} A) (Localization.Away x))).mapDerivedCategory).Additive)

end SectionsZero

section SectionsNatural

open Analytification PullbackClosure PullbackFinal

attribute [local instance] ConstantsArrow.enoughTowers
attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]

/-- Multiplication by a compatible family of Witt sections is zero when the family is zero. -/
theorem mulSection_eq_zero {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    (b : 𝒪[c.C] →+* adicPlus.obj (op X))
    (σ : ∀ U : (AnalyticProEtale X hX)ᵒᵖ, (analyticWitt hX l.val).obj.obj U)
    (hσ : ∀ {U V : (AnalyticProEtale X hX)ᵒᵖ} (f : U ⟶ V),
      ((analyticWitt hX l.val).obj.map f).hom (σ U) = σ V)
    (h0 : ∀ U, σ U = 0) : mulSection c hX b σ hσ = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  change ofWitt c hX b U (σ U * toWitt c hX b U x) = 0
  rw [h0 U, zero_mul]
  rfl

/-- Derived completion of multiplication by `σ` on the formal period module of `E` commutes with
the global-sections pullback along a model morphism, against multiplication by the pulled-back
family on `D`. -/
theorem koszulMulSection_sectionsMap
    {Y Z : AlgebraicGeometry.Scheme.{0}} {p : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z) (hf : f ≫ q = p)
    (σ : ∀ U : (AnalyticProEtale E.rigid (rigid_analytic E))ᵒᵖ,
      (analyticWitt (rigid_analytic E) l.val).obj.obj U)
    (hσ : ∀ {U V : (AnalyticProEtale E.rigid (rigid_analytic E))ᵒᵖ} (g : U ⟶ V),
      ((analyticWitt (rigid_analytic E) l.val).obj.map g).hom (σ U) = σ V) :
    (RΓ (ProEtale.analyticTopology E.rigid (rigid_analytic E)) (ULift (Ainf c))).map
        (koszulCompletionMap l.val (mulSection c (rigid_analytic E) (Specialization.scalars E) σ hσ)) ≫
      sectionsMap (ProEtale.analyticTopology E.rigid (rigid_analytic E))
        (ProEtale.analyticTopology D.rigid (rigid_analytic D)) (ULift (Ainf c))
        (proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
        (koszulCompletionPush (ProEtale.analyticTopology E.rigid (rigid_analytic E))
          (ProEtale.analyticTopology D.rigid (rigid_analytic D)) (ULift (Ainf c))
          (proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)) l.val
          (periodModule_pullback c D E f hf)) =
    sectionsMap (ProEtale.analyticTopology E.rigid (rigid_analytic E))
        (ProEtale.analyticTopology D.rigid (rigid_analytic D)) (ULift (Ainf c))
        (proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
        (koszulCompletionPush (ProEtale.analyticTopology E.rigid (rigid_analytic E))
          (ProEtale.analyticTopology D.rigid (rigid_analytic D)) (ULift (Ainf c))
          (proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)) l.val
          (periodModule_pullback c D E f hf)) ≫
      (RΓ (ProEtale.analyticTopology D.rigid (rigid_analytic D)) (ULift (Ainf c))).map
        (koszulCompletionMap l.val (mulSection c (rigid_analytic D) (Specialization.scalars D)
          (pullSection (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) σ)
          (pullSection_compat (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) σ))) := by
  have h := koszulCompletionPush_natural (ProEtale.analyticTopology E.rigid (rigid_analytic E))
    (ProEtale.analyticTopology D.rigid (rigid_analytic D)) (ULift (Ainf c))
    (proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)) l.val _ _ _ _
    (mulSection_periodModule_pullback c D E f hf σ hσ)
  have n := (sectionsPush (ProEtale.analyticTopology E.rigid (rigid_analytic E))
    (ProEtale.analyticTopology D.rigid (rigid_analytic D)) (ULift (Ainf c))
    (proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))).inv.naturality
    (koszulCompletionMap l.val (mulSection c (rigid_analytic D) (Specialization.scalars D)
      (pullSection (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) σ)
      (pullSection_compat (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) σ)))
  dsimp only [sectionsMap]
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) n

end SectionsNatural

end Masullo.Foundations.PrismaticSite.AOmega.WittSection
