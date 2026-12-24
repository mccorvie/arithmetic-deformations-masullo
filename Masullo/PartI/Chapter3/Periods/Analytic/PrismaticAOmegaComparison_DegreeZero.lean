module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaComparison_Ready

/-!
# Degree-zero evaluation of the enlarged Čech comparison

Paper: Complete Theorem I.3.5.3.2 (c5), p. 104; BS Theorem 17.2 (`PrismaticAOmegaComp`),
p. 117; BMS Proposition 9.14, pp. 77–78.

On a chain map `f` out of a complex concentrated in degree `0` into the continuous cochains of
an enlarged frame, the canonical comparison `periodCechToModel c F s` is computed by the
ordinary global Witt section `g` lifting the degree-`0` evaluation of `f`: up to an explicit
isomorphism of sources it is the derived global-sections unit of `g`
(`PeriodCech.globalSectionsUnit`) followed by the derived completion unit and transport to the
smooth model (`FixedCech.completeToModel`). Through the `localized_eq` field of any
`PrismaticAOmegaComparisonData` this identifies the localized image of a degree-`0` q-site
cocycle restricting to `f`. No literature theorem is asserted in this module.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale GlobalComparison
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open InvertMu IntegralQPeriod Masullo.Foundations.ChartSite.NormalizedLimit Masullo.ADI.Scholze

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] FixedCech.frameSheafify FixedCech.frameGrothendieck

section GlobalUnit

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {E : smoothZ.FullSubcategory}

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "J" => ProEtale.analyticTopology X hn

/-- Paper: BMS Proposition 9.14, pp. 77–78. The derived global-sections unit attached to a map
`g : T ⟶ Γ(M)` into the ordinary global sections of a sheaf of modules on the pro-étale site of
`affineGeneric c E`: the class of `g` in degree `0`, followed by the canonical unit
`Γ ⟶ RΓ` of the total right derived functor of global sections. -/
def PeriodCech.globalSectionsUnit (R : Type 1) [CommRing R] (M : Sheaf J (ModuleCat.{1} R))
    {T : ModuleCat.{1} R}
    (g : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
         T ⟶ limit M.obj) :
    (DerivedCategory.singleFunctor (ModuleCat.{1} R) 0).obj T ⟶
      (RΓ J R).obj ((DerivedCategory.singleFunctor _ 0).obj M) :=
  letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  letI : (lim : ((AnalyticProEtale X hn)ᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let Γ := sheafToPresheaf J (ModuleCat.{1} R) ⋙ lim
  (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app T ≫
    DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map g ≫
      (HomologicalComplex.singleMapHomologicalComplex Γ (.up ℤ) 0).inv.app M) ≫
    ((DerivedCategory.quotientCompQhIso _).app _).symm.hom ≫
    (DerivedCategory.Qh.mapIso ((Γ.mapHomotopyCategoryFactors (.up ℤ)).app _)).symm.hom ≫
    ((Stacks.DerivedFunctor.homotopyMap Γ).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (.up ℤ))).app _ ≫
    (Stacks.DerivedFunctor.totalRightDerived Γ).map
      ((DerivedCategory.quotientCompQhIso _).hom.app _ ≫
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).inv) ≫
    ((eqToIso (RΓ_def J R)).symm.app _).hom

/-- Defining formula for `PeriodCech.globalSectionsUnit`. -/
theorem PeriodCech.globalSectionsUnit_eq (R : Type 1) [CommRing R] (M : Sheaf J (ModuleCat.{1} R))
    {T : ModuleCat.{1} R}
    (g : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
         T ⟶ limit M.obj) :
    letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    letI : (lim : ((AnalyticProEtale X hn)ᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    let Γ := sheafToPresheaf J (ModuleCat.{1} R) ⋙ lim
    PeriodCech.globalSectionsUnit c R M g =
      (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app T ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map g ≫
          (HomologicalComplex.singleMapHomologicalComplex Γ (.up ℤ) 0).inv.app M) ≫
        ((DerivedCategory.quotientCompQhIso _).app _).symm.hom ≫
        (DerivedCategory.Qh.mapIso ((Γ.mapHomotopyCategoryFactors (.up ℤ)).app _)).symm.hom ≫
        ((Stacks.DerivedFunctor.homotopyMap Γ).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso _ (.up ℤ))).app _ ≫
        (Stacks.DerivedFunctor.totalRightDerived Γ).map
          ((DerivedCategory.quotientCompQhIso _).hom.app _ ≫
            ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).inv) ≫
        ((eqToIso (RΓ_def J R)).symm.app _).hom := by
  rfl

end GlobalUnit

section DegreeZero

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "J" => ProEtale.analyticTopology X hn
local notation "R" => (ULift (Ainf c) : Type 1)
local notation "M" => analyticPeriodModule c (affineGenericScalars c E) hn
local notation "L" => largeMod (Ainf c)
local notation "V" => continuousCochains c (coeff c F) (periodUnits c F s)

local instance degreeZeroLimits : HasFiniteLimits (AnalyticEtale X) := AnalyticEtale.finiteLimits hn

/-- Paper: BMS Proposition 9.14, pp. 77–78. On the Čech augmentation of a global section,
`cechToSections` is the derived global-sections unit `PeriodCech.globalSectionsUnit`. -/
theorem PeriodCech.cechToSections_eq_globalSectionsUnit (R' : Type 1) [CommRing R']
    (N : Sheaf J (ModuleCat.{1} R')) {T : ModuleCat.{1} R'}
    (g : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R') :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
         T ⟶ limit N.obj)
    (α : (CochainComplex.single₀ (ModuleCat.{1} R')).obj T ⟶
        (PeriodCech.cech J (TiltedCech.periodDiagram c F s) R').obj N)
    (hα : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R') :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
          α.f 0 = g ≫ limit.π N.obj (op (periodFibrePowers c F s 0).Z)) :
    (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app T ≫
      DerivedCategory.Q.map ((HomologicalComplex.extendSingleIso
          ComplexShape.embeddingUpNat T 0 0 rfl).inv ≫
        HomologicalComplex.extendMap α ComplexShape.embeddingUpNat) ≫
      PeriodCech.cechToSections c F s R' N =
    PeriodCech.globalSectionsUnit c R' N g :=
  PeriodCech.cechToSections_augmentation c F s R' N g α hα

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]

/-- Paper: Complete Theorem I.3.5.3.2 (c5), p. 104; BMS Proposition 9.14, pp. 77–78.
Degree-zero evaluation of the enlarged Čech comparison. Let `f` be a chain map from the
complex `T[0]` into the continuous cochains of the enlarged frame, and let `g` be an ordinary
global section map of the analytic period module (through an identification `e` of the
lifted module) whose restriction to the base of the cover is the degree-`0` Witt evaluation of
`f`. Then `periodCechToModel c F s` restricted along `f` is, up to an explicit isomorphism of
sources, the restriction of scalars of the derived global-sections unit of `g` followed by
the derived completion unit and transport to the smooth model (`FixedCech.completeToModel`). -/
theorem periodCechToModel_comp_single (T : ModuleCat.{0} (Ainf c)) (T' : ModuleCat.{1} R)
    (e : (L).obj T ≅ T')
    (f : (CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T ⟶ V)
    (g : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
         T' ⟶ limit (M).obj)
    (hg : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
          ∀ x : T, (limit.π (M).obj (op (periodFibrePowers c F s 0).Z)).hom
              (g.hom (e.hom.hom (ULift.up x))) =
            cochainEvaluation c F s 0 ((f.f 0).hom x)) :
    ∃ src : (liftComplex (Ainf c)).obj ((CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T) ≅
        (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{1} R) 0).obj T'),
      (liftComplex (Ainf c)).map f ≫ periodCechToModel c F s =
        src.hom ≫ (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
          (PeriodCech.globalSectionsUnit c R (M) g ≫ FixedCech.completeToModel c E) := by
  let : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let hC : PeriodCech.PreservesConstants c F s :=
    PeriodCech.preservesConstants_of_integral c F s (periodNormalization c F s)
  let α : (CochainComplex.single₀ (ModuleCat.{1} R)).obj T' ⟶ PeriodCech.wittCech c F s :=
    (CochainComplex.single₀ (ModuleCat.{1} R)).map e.inv ≫
      (HomologicalComplex.singleMapHomologicalComplex (L) (.up ℕ) 0).inv.app T ≫
      ((L).mapHomologicalComplex (.up ℕ)).map f ≫ PeriodCech.toWittCech c F s hC
  have hsm : ∀ r, (((HomologicalComplex.singleMapHomologicalComplex (L) (.up ℕ) 0).inv.app
      T).f 0).hom r = r := fun r => by
    simp [HomologicalComplex.singleMapHomologicalComplex]
  have hα0 : ∀ y : T', (α.f 0).hom y =
      cochainEvaluation c F s 0 ((f.f 0).hom (e.inv.hom y).down) := by
    intro y
    change ((PeriodCech.toWittCech c F s hC).f 0).hom (((L).map (f.f 0)).hom
      ((((HomologicalComplex.singleMapHomologicalComplex (L) (.up ℕ) 0).inv.app T).f 0).hom
        ((((CochainComplex.single₀ (ModuleCat.{1} R)).map e.inv).f 0).hom y))) = _
    erw [CochainComplex.single₀_map_f_zero, hsm, PeriodCech.toWittCech_apply]
    rfl
  have hinv : ∀ x : T, e.inv.hom (e.hom.hom (ULift.up x)) = ULift.up x := fun x =>
    congrArg (fun φ => φ.hom (ULift.up x)) e.hom_inv_id
  have hα : ∀ x : T, (α.f 0).hom (e.hom.hom (ULift.up x)) =
      cochainEvaluation c F s 0 ((f.f 0).hom x) := fun x => by
    rw [hα0, hinv]
  have hαπ : α.f 0 = g ≫ limit.π (M).obj (op (periodFibrePowers c F s 0).Z) := by
    apply ConcreteCategory.hom_ext
    intro y
    have hy : e.hom.hom (ULift.up (e.inv.hom y).down) = y :=
      congrArg (fun φ => φ.hom y) e.inv_hom_id
    refine (hα0 y).trans ?_
    refine (hg (e.inv.hom y).down).symm.trans ?_
    rw [hy]
    rfl
  obtain ⟨src, hsrc⟩ :=
    PeriodCech.periodCechToModelOfConstants_comp_single_iso c F s hC T T' e f α hα
  refine ⟨src, ?_⟩
  have haug := PeriodCech.cechToSections_augmentation c F s R (M) g α hαπ
  rw [periodCechToModel_eq, periodCechToModelOfIntegral_eq, hsrc, PeriodCech.wittCechToModel_eq]
  congr 1
  erw [← Functor.map_comp]
  congr 1
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ FixedCech.completeToModel c E) ((Category.assoc _ _ _).trans haug))

/-- Paper: Complete Theorem I.3.5.3.2 (c5), p. 104; BS Theorem 17.2, p. 117.
Localized image of a degree-zero q-site cocycle. For comparison data `a` as in BS Theorem 17.2,
a morphism `x` from `T[0]` into the q-site sections of `E` whose restriction to the continuous
cochains of the enlarged frame is the chain map `f`, and a global section map `g` lifting the
degree-`0` Witt evaluation of `f`, the composite of `x` with the comparison and the localized
formal-to-pro-étale identification is, after inverting `μ`, the derived global-sections unit of
`g` followed by the derived completion unit and transport to the smooth model, up to an
explicit isomorphism of sources. -/
theorem PrismaticAOmegaComparisonData.localized_comp_single (a : PrismaticAOmegaComparisonData c)
    (T : ModuleCat.{0} (Ainf c)) (T' : ModuleCat.{1} R) (e : (L).obj T ≅ T')
    (f : (CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T ⟶ V)
    (x : (liftComplex (Ainf c)).obj ((CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T) ⟶
      (qSections (.period c)).obj E)
    (hx : x ≫ directContinuous c F s = (liftComplex (Ainf c)).map f)
    (g : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
         T' ⟶ limit (M).obj)
    (hg : letI : HasLimitsOfShape (AnalyticProEtale X hn)ᵒᵖ (ModuleCat.{1} R) :=
            hasLimitsOfShape_of_essentiallySmall.{1} _ _
          ∀ y : T, (limit.π (M).obj (op (periodFibrePowers c F s 0).Z)).hom
              (g.hom (e.hom.hom (ULift.up y))) =
            cochainEvaluation c F s 0 ((f.f 0).hom y)) :
    ∃ src : (liftComplex (Ainf c)).obj ((CochainComplex.single₀ (ModuleCat.{0} (Ainf c))).obj T) ≅
        (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{1} R) 0).obj T'),
      (invertMu (periodMu c)).map (x ≫ (a.iso E).hom) ≫ (formalToProEtaleLocalized c E).hom =
        (invertMu (periodMu c)).map (src.hom ≫
          (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
            (PeriodCech.globalSectionsUnit c R (M) g ≫ FixedCech.completeToModel c E)) := by
  obtain ⟨src, hsrc⟩ := periodCechToModel_comp_single c F s T T' e f g hg
  refine ⟨src, ?_⟩
  calc (invertMu (periodMu c)).map (x ≫ (a.iso E).hom) ≫ (formalToProEtaleLocalized c E).hom
      = (invertMu (periodMu c)).map x ≫ ((invertMu (periodMu c)).map (a.iso E).hom ≫
          (formalToProEtaleLocalized c E).hom) :=
        (congrArg (· ≫ (formalToProEtaleLocalized c E).hom)
          ((invertMu (periodMu c)).map_comp x (a.iso E).hom)).trans (Category.assoc _ _ _)
    _ = (invertMu (periodMu c)).map x ≫
          (invertMu (periodMu c)).map (directContinuous c F s ≫ periodCechToModel c F s) := by
        rw [a.localized_eq F s]
    _ = (invertMu (periodMu c)).map ((x ≫ directContinuous c F s) ≫ periodCechToModel c F s) :=
        ((invertMu (periodMu c)).map_comp _ _).symm.trans
          (congrArg (invertMu (periodMu c)).map (Category.assoc _ _ _).symm)
    _ = _ :=
        congrArg (invertMu (periodMu c)).map
          ((congrArg (· ≫ periodCechToModel c F s) hx).trans hsrc)

end DegreeZero

end Masullo.Foundations.PrismaticSite.AOmega
