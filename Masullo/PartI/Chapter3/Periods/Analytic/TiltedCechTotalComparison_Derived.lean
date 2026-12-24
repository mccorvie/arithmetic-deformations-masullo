module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Tower
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Derived_Imports

/-!
# Derived sections of the analytic period complex

Paper: BMS Definition 5.4(vi) and Lemma 5.5. Apply the derived
comparison square to inverse limit followed by evaluation. Extension
of scalars from the integers is exact, so forgetting module scalars
preserves injective towers.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open ConstantsArrow Stacks.DerivedFunctor Stacks.DerivedIndexing
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Square

open DerivedCategory

variable {C D B E : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} B] [Category.{1} E]
  [Abelian C] [Abelian D] [Abelian B] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (U : C ⥤ D) (V : B ⥤ E) [U.Additive] [V.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]

private def onSingle (K : CochainComplex.Plus C) (Y : D)
    (a : (U.mapHomologicalComplex (.up ℤ)).obj K.obj ⟶ (CochainComplex.singleFunctor D 0).obj Y)
    [QuasiIso a] :
    U.mapDerivedCategoryPlus.obj (Plus.Q.obj K) ≅ (Plus.singleFunctor D 0).obj Y :=
  ObjectProperty.isoMk _ (U.mapDerivedCategoryFactors.app K.obj ≪≫
    asIso (DerivedCategory.Q.map a) ≪≫ ((DerivedCategory.singleFunctorIsoCompQ D 0).app Y).symm)

variable [U.PreservesInjectiveObjects]

private def compare (F : C ⥤ B) (G : D ⥤ E) [F.Additive] [G.Additive]
    (e : F ⋙ V ≅ U ⋙ G) (K : CochainComplex.Plus C) (Y : D)
    (a : (U.mapHomologicalComplex (.up ℤ)).obj K.obj ⟶ (CochainComplex.singleFunctor D 0).obj Y)
    [QuasiIso a] :
    V.mapDerivedCategory.obj (Plus.ι.obj (F.rightDerivedFunctorPlus.obj (Plus.Q.obj K))) ≅
      Plus.ι.obj (G.rightDerivedFunctorPlus.obj ((Plus.singleFunctor _ 0).obj Y)) := by
  have h (I : C) (_ : Injective I) : G.rightAcyclic (U.obj I) :=
    G.rightAcyclic_of_injective _
  exact Plus.ι.mapIso ((Functor.rightDerivedFunctorPlusExactSquareIso e h).app (Plus.Q.obj K) ≪≫
    G.rightDerivedFunctorPlus.mapIso (onSingle U K Y a))

variable {H : Type 2} [Category.{1} H] [Abelian H] [IsGrothendieckAbelian.{1} H]

private def composite (L : C ⥤ H) (F : H ⥤ B) [L.Additive] [F.Additive]
    [L.PreservesInjectiveObjects] (K : CochainComplex.Plus C) :
    (totalRightDerived F).obj (Plus.ι.obj (L.rightDerivedFunctorPlus.obj (Plus.Q.obj K))) ≅
      Plus.ι.obj ((L ⋙ F).rightDerivedFunctorPlus.obj (Plus.Q.obj K)) :=
  ((rightDerivedFunctorPlusCompιIso F).app (L.rightDerivedFunctorPlus.obj (Plus.Q.obj K))).symm ≪≫
    Plus.ι.mapIso (((Functor.rightDerivedFunctorPlusCompIso L F).app (Plus.Q.obj K)).symm)

end Square

section Forget

variable {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D)
  (A : Type 1) [CommRing A]

private theorem extendLex [Module.Flat ℤ A] :
    PreservesFiniteLimits (ModuleCat.extendScalarsFromInt.{1} A) := by
  let L := ModuleCat.extendScalarsFromInt.{1} A
  have : L.IsLeftAdjoint := (ModuleCat.extendScalarsFromIntAdj A).isLeftAdjoint
  have : L.PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    exact (ModuleCat.mono_iff_injective _).mpr
      (Module.Flat.lTensor_preserves_injective_linearMap (M := A) f.hom.toIntLinearMap
        ((AddCommGrpCat.mono_iff_injective f).mp hf))
  have : L.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels L
  exact L.preservesFiniteLimits_of_preservesHomology

private theorem forget_injective [Module.Flat ℤ A] :
    (levelwise (moduleForget J A)).PreservesInjectiveObjects := by
  let L := Sheaf.composeAndSheafify J (ModuleCat.extendScalarsFromInt.{1} A)
  let adj : L ⊣ moduleForget J A := Stacks.Cohomology.ModuleSheaf.sheafExtendScalarsFromIntAdj J A
  have := extendLex A
  have : L.PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    let E := ModuleCat.extendScalarsFromInt.{1} A
    have (i : Dᵒᵖ) : Mono ((Functor.whiskerRight f.hom E).app i) :=
      E.map_mono (((sheafToPresheaf J AddCommGrpCat.{1} ⋙
        (evaluation Dᵒᵖ _).obj i)).map f)
    have : Mono (Functor.whiskerRight f.hom E) := NatTrans.mono_of_mono_app _
    exact (presheafToSheaf J (ModuleCat.{1} A)).map_mono (Functor.whiskerRight f.hom E)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (adj.whiskerRight ℕᵒᵖ)

local instance forgetLimits : PreservesFiniteLimits (moduleForget J A) :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteLimits_sheafCompose_forget₂.{1} J A

local instance forgetColimits : PreservesFiniteColimits (moduleForget J A) :=
  Stacks.Cohomology.ModuleSheaf.preservesFiniteColimits_sheafCompose_forget₂.{1} J A

local instance forgetAdditive : (moduleForget J A).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

local instance towerLimits : PreservesFiniteLimits (levelwise (moduleForget J A)) :=
  ⟨fun _ _ _ => by unfold levelwise; infer_instance⟩

local instance towerColimits : PreservesFiniteColimits (levelwise (moduleForget J A)) :=
  ⟨fun _ _ _ => by unfold levelwise; infer_instance⟩

local instance sheafGroth : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

local instance abGroth {B : Type*} [Category* B] [EssentiallySmall.{1} B]
    (J : GrothendieckTopology B) [HasSheafify J AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf J AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}

local instance towerAbInj : EnoughInjectives (ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{1}) :=
  Masullo.ADIV.CoefficientReduction.enoughDiagrams

attribute [local instance] ConstantsArrow.enoughTowers

/-- Sections over an object with coefficients in the period ring. -/
@[expose] def sectionsAt (Y : D) : Sheaf J (ModuleCat.{1} A) ⥤ ModuleCat.{1} A :=
  sheafToPresheaf J _ ⋙ (evaluation _ _).obj (op Y)

local instance sectionsAdditive (Y : D) : (sectionsAt J A Y).Additive := ⟨by intros; rfl⟩

/-- Unbounded derived sections over the given object. -/
@[expose] def derivedAt (Y : D) :
    DerivedCategory (Sheaf J (ModuleCat.{1} A)) ⥤ DerivedCategory (ModuleCat.{1} A) :=
  totalRightDerived (sectionsAt J A Y)

local notation "U" => levelwise (moduleForget J A)
local notation "towerAt" Y:max => towerSections
  (sheafToPresheaf J AddCommGrpCat ⋙ Functor.obj (evaluation _ _) (op Y))

private theorem compare_sections [Module.Flat ℤ A] (Y : D) (p : ℕ)
    (M : Sheaf J (ModuleCat.{1} A)) (T : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{1})
    (a : ((U).mapHomologicalComplex (.up ℤ)).obj (pKoszulTower p M).obj ⟶
      (CochainComplex.singleFunctor _ 0).obj T) [QuasiIso a] :
    Nonempty ((forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}).mapDerivedCategory.obj
      ((derivedAt J A Y).obj (completeDerived J A p M)) ≅
        DerivedCategory.Plus.ι.obj ((towerAt Y).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj T))) := by
  let L := (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _)
  let V₀ := forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  have : L.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (constLimAdj (J := ℕᵒᵖ) (C := Sheaf J (ModuleCat.{1} A)))
  have := forget_injective J A
  have he : PreservesLimitsOfShape ℕᵒᵖ (sectionsAt J A Y) := by
    unfold sectionsAt
    infer_instance
  let e : (L ⋙ sectionsAt J A Y) ⋙ V₀ ≅ (U) ⋙ towerAt Y :=
    preservesLimitNatIso (J := ℕᵒᵖ) (sectionsAt J A Y ⋙ V₀)
  rw [completeDerived_eq]
  exact ⟨V₀.mapDerivedCategory.mapIso (composite L (sectionsAt J A Y) (pKoszulTower p M)) ≪≫
    compare U V₀ (L ⋙ sectionsAt J A Y) (towerAt Y) e _ T a⟩

/-- At a terminal object the derived evaluation computes global sections. -/
def terminalSections (Y : D) (t : IsTerminal Y) : RΓ J A ≅ derivedAt J A Y := by
  rw [RΓ_def]
  letI : HasLimitsOfShape Dᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Dᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  apply totalRightDerivedIsoOfIso (sheafToPresheaf J _ ⋙ lim) (G := sectionsAt J A Y)
  refine NatIso.ofComponents (fun M => ?_) ?_
  · have hπ : IsIso (limit.π M.obj (op Y)) :=
      (limit.isLimit M.obj).isIso_π_app_of_isInitial _ (IsTerminal.op D t)
    exact @asIso _ _ _ _ (limit.π M.obj (op Y)) hπ
  · intro M N f
    exact limMap_π f.hom _

/-- The right derived inverse limit of sections as a complex of abelian groups. -/
@[expose] def derivedTower (Y : D) (T : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{1}) :
    DerivedCategory AddCommGrpCat.{1} :=
  DerivedCategory.Plus.ι.obj ((towerAt Y).rightDerivedFunctorPlus.obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj T))

/-- Its cohomology is computed by the right derived functors of tower sections. -/
def derivedTowerCohomology (Y : D) (T : ℕᵒᵖ ⥤ Sheaf J AddCommGrpCat.{1}) (i : ℕ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{1} i).obj (derivedTower J Y T) ≅
      (objectTowerCohomology J Y i).obj T :=
  ((rightDerivedIso (towerAt Y) i).app T).symm

end Forget

section Analytic

open AnalyticSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {X : AdicSpace.{0}} (b : 𝒪[c.C] →+* adicPlus.obj (op X))

local notation "q" => (p : ℕ)
local notation "J" hX:max => ProEtale.analyticTopology X hX
local notation "W" => (ULift (Ainf c) : Type 1)
local notation "T" hX:max => finiteWittTower q (analyticTilted hX q)

/-- Paper: BMS Lemma 5.5. The derived sections of the period complex
over any object, after forgetting scalars, are the derived Witt tower sections. -/
def periodSections (hX : X.IsLocallyNoetherianAnalytic) (Y : AnalyticProEtale X hX) :
    (forget₂ (ModuleCat.{1} W) AddCommGrpCat.{1}).mapDerivedCategory.obj
      ((derivedAt (J hX) W Y).obj (analyticPeriodComplex c b hX)) ≅ derivedTower (J hX) Y (T hX) := by
  have := periodFlatInt c
  rw [analyticPeriodComplex_eq]
  apply Classical.choice
  obtain ⟨a,ha⟩ := periodTower_quasiIso c b hX
  exact compare_sections (J hX) W Y q (analyticPeriodModule c b hX) (T hX) a

/-- Identification with the object cohomology functors of the finite Witt tower. -/
def periodCohomology (hX : X.IsLocallyNoetherianAnalytic) (Y : AnalyticProEtale X hX) (i : ℕ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{1} i).obj
      ((forget₂ (ModuleCat.{1} W) AddCommGrpCat.{1}).mapDerivedCategory.obj
        ((derivedAt (J hX) W Y).obj (analyticPeriodComplex c b hX))) ≅
      (objectTowerCohomology (J hX) Y i).obj (T hX) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{1} i).mapIso (periodSections c b hX Y) ≪≫
    derivedTowerCohomology (J hX) Y (T hX) i

/-- The global version at the terminal analytic pro-object. -/
def globalPeriodSections (hX : X.IsLocallyNoetherianAnalytic) :
    letI := AnalyticEtale.finiteLimits hX
    (forget₂ (ModuleCat.{1} W) AddCommGrpCat.{1}).mapDerivedCategory.obj
      ((RΓ (J hX) W).obj (analyticPeriodComplex c b hX)) ≅
      derivedTower (J hX) ((ν (ProEtale.analyticData X hX)).obj (AnalyticEtale.base hX)) (T hX) := by
  letI := AnalyticEtale.finiteLimits hX
  let t := IsTerminal.isTerminalObj (ν (ProEtale.analyticData X hX)) _
    (AnalyticEtale.baseIsTerminal hX)
  exact (forget₂ (ModuleCat.{1} W) AddCommGrpCat.{1}).mapDerivedCategory.mapIso
    ((terminalSections (J hX) W _ t).app _) ≪≫ periodSections c b hX _

end Analytic

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
