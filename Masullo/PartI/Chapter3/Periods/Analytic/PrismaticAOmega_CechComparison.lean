module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison_Sheafify
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison_Lift
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_DerivedCechSections_Interface
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Modules

/-!
# The comparison of the Čech complex of `𝔸_inf` with the derived sections, on the level of complexes

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BS §17; BMS §§5 and 9 (Proposition 9.14). Let `F` be a
very small frame of `E`. The sections of `𝔸_inf`, before sheafification, on the Čech powers of the
localized Kummer towers form the cosimplicial presheaf `cechAinfModules`. We map it to the cosimplicial
complex `cechComplexes` of the sections of the resolution `periodModel`, for all principal opens and all
simplicial operators at once. The map has two factors:

* `cechAinfToSheaf`: the map from the presheaf to the Witt sheaf `analyticPeriodModule`. It is the
  restriction to the Čech powers of one map `ainfToSheaf` on the whole pro-étale site.
* `unitRepresentative`: one map of complexes from `analyticPeriodModule` in degree zero to `periodModel`,
  which represents the map `completionUnit`. Its restriction to the powers is `cechUnit`.

Further:

* `cechComparison`: the composite in the category of cosimplicial complexes.
* `cechAinfTotal`: the total complex of the source is `cechAinfCochains`.
* `cechAinfArrow`: the map from `cechAinfCochains` to `principalSections` in the derived category.
* `cechAinfArrow_unique`: it does not depend on the choice of the representative of `completionUnit`.
* `cechAinfArrow_augment`: compatibility with the augmentations.
* `cechAinfArrow_isIso_iff`: the exact condition for an isomorphism.

Scope: no statement on almost invertibility or on vanishing of cohomology is made or assumed. The
sections of the presheaf are not identified with the sections of the sheaf.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Simplicial TauCeti TauCeti.AdicSpace Huber
open TopologicalSpace DerivedCategory Stacks.DerivedFunctor Masullo.ADI.Scholze AlgebraicTopology
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric DerivedCech
open ProperPullback
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "q" => (p : ℕ)
local notation "A" => LargeRing (Ainf c)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "JX" => ProEtale.analyticTopology (affineGeneric c E) hX
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Γₓ" => analyticPlus (affineGeneric c E)
local notation "Ĉ" => completedColimit (ProEtale.analyticData (affineGeneric c E) hX) Γₓ (p : ℕ)
local notation "aₓ" => affineGenericScalars c E

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance comparisonLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

/-- Paper: BMS Definition 5.4(vi), p. 46. The Witt sheaf `analyticPeriodModule` of the affine generic
fibre, with coefficients written as in `principalSections`. -/
@[expose] def wittModule : Sheaf JX (ModuleCat.{1} A) := analyticPeriodModule c aₓ hX

local notation "Mₓ" => wittModule c E

section Site

/-- Paper: BMS Definition 5.4(vi), p. 46. The presheaf `𝔸_inf`, before sheafification, on all objects of
the pro-étale site of the affine generic fibre, as a presheaf of modules over the coefficient ring of
`principalSections`. -/
@[expose] def siteAinfModules : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ ⥤ ModuleCat.{1} A :=
  constantModules (Ĉ ⋙ specialTilt q ⋙ fullWitt q)
    (fun Y => (ainfBase c Y).comp (periodCoefficients c))
    (fun i => congrArg (fun r => r.comp (periodCoefficients c)) (ainfBase_map c i))

/-- The value on one object of the map to the Witt sheaf, linear over the scalar map `wittBase`. -/
private def ainfToSheafAt (Y : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ) :
    (siteAinfModules c E).obj Y ⟶ (Mₓ).obj.obj Y :=
  ConcreteCategory.ofHom (C := ModuleCat.{1} A) (X := (siteAinfModules c E).obj Y)
    (Y := (Mₓ).obj.obj Y)
    { toFun := fun x => show (Mₓ).obj.obj Y from ((wittToSheaf Dₓ Γₓ q).app Y).hom x
      map_add' := fun x y => map_add ((wittToSheaf Dₓ Γₓ q).app Y).hom x y
      map_smul' := fun r x => (map_mul ((wittToSheaf Dₓ Γₓ q).app Y).hom
        (ULift.up (ainfBase c Y (periodCoefficients c r))) x).trans
          (congrArg (· * ((wittToSheaf Dₓ Γₓ q).app Y).hom x)
            (wittToSheaf_base Dₓ Γₓ c (analyticScalars c aₓ hX) Y r.down)) }

/-- Paper: BMS Definition 5.4(vi), p. 46, and Proposition 9.14. The map from the presheaf `𝔸_inf` to the
sheaf `analyticPeriodModule` on the whole pro-étale site. -/
def ainfToSheaf : siteAinfModules c E ⟶ (Mₓ).obj where
  app Y := ainfToSheafAt c E Y
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((wittToSheaf Dₓ Γₓ q).naturality f) x)

/-- The map to the sheaf of modules is the map of rings `wittToSheaf`. -/
theorem ainfToSheaf_apply (Y : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ)
    (x : (Ĉ ⋙ specialTilt q ⋙ fullWitt q).obj Y) :
    ((ainfToSheaf c E).app Y).hom (ULift.up x) = ((wittToSheaf Dₓ Γₓ q).app Y).hom (ULift.up x) := by
  rfl

end Site

section Unit

/-- The map `completionUnit` with source the sheaf in degree zero as a complex. -/
def unitMap : DerivedCategory.Q.obj ((HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ)) ⟶
    periodObject c E :=
  (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.app (Mₓ) ≫ FixedCech.completionUnit JX A q (Mₓ)

theorem unitMap_eq : (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (Mₓ) ≫ unitMap c E =
    FixedCech.completionUnit JX A q (Mₓ) := Iso.hom_inv_id_app_assoc _ _ _

/-- Paper: BMS Definition 5.4(vi), p. 46, and Proposition 9.14. A map of complexes of sheaves from
`analyticPeriodModule` in degree zero to the resolution which represents `completionUnit`. -/
def unitRepresentative : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ (periodModel c E).complex :=
  (periodModel c E).lift _ (unitMap c E)

theorem unitRepresentative_spec : DerivedCategory.Q.map (unitRepresentative c E) ≫
    (periodModel c E).iso.hom = unitMap c E := (periodModel c E).lift_spec _ _

/-- Paper: BMS Definition 5.4(vi), p. 46. The image of the representative in the derived category,
followed by the identification of the resolution with the completed period complex, is `completionUnit`. -/
theorem unitRepresentative_completionUnit : (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (Mₓ) ≫
    DerivedCategory.Q.map (unitRepresentative c E) ≫ (periodModel c E).iso.hom =
      FixedCech.completionUnit JX A q (Mₓ) :=
  (congrArg (_ ≫ ·) (unitRepresentative_spec c E)).trans (unitMap_eq c E)

/-- Any two representatives of `completionUnit` are homotopic. -/
theorem unitRepresentative_homotopy
    (φ ψ : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ (periodModel c E).complex)
    (hφ : (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (Mₓ) ≫ DerivedCategory.Q.map φ ≫
      (periodModel c E).iso.hom = FixedCech.completionUnit JX A q (Mₓ))
    (hψ : (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (Mₓ) ≫ DerivedCategory.Q.map ψ ≫
      (periodModel c E).iso.hom = FixedCech.completionUnit JX A q (Mₓ)) :
    Nonempty (Homotopy φ ψ) :=
  (periodModel c E).lift_homotopy φ ψ ((cancel_epi
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (Mₓ))).mp (hφ.trans hψ.symm))

end Unit

variable {E} (F : VerySmallFrame E.obj)

section Powers

/-- The cosimplicial presheaf `cechAinfModules` consists of the sections over the Čech powers of the
presheaf `𝔸_inf` on the site. -/
theorem cechAinfModules_nerve : cechAinfModules c F (periodCoefficients c) =
    nerveModules (siteAinfModules c E) (cechPower c F) := by rfl

/-- The sections of the sheaf `analyticPeriodModule` on the Čech powers. -/
@[expose] def cechSheafModules : CosimplicialObject ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) :=
  nerveModules (Mₓ).obj (cechPower c F)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The map from the sections of
the presheaf `𝔸_inf` on the Čech powers to the sections of the Witt sheaf. It is natural for the
inclusions of principal opens and for all simplicial operators. -/
@[expose] def cechAinfToSheaf : cechAinfModules c F (periodCoefficients c) ⟶ cechSheafModules c F :=
  nerveModulesMap (ainfToSheaf c E) (cechPower c F)

/-- The value of the map at a principal open and a simplex. -/
theorem cechAinfToSheaf_apply (n : SimplexCategory) (b : (BasisOpens 𝓑)ᵒᵖ)
    (x : (cechAinf c F n).obj b) :
    (((cechAinfToSheaf c F).app n).app b).hom (ULift.up x) =
      ((wittToSheaf Dₓ Γₓ q).app (op (((cechPower c F).obj (op n)).obj b.unop))).hom (ULift.up x) :=
  ainfToSheaf_apply c E _ x

/-- The comparison of cosimplicial complexes attached to a representative of `completionUnit`. -/
@[expose] def comparisonOf
    (φ : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ (periodModel c E).complex) :
    degreeZero.obj (cechAinfModules c F (periodCoefficients c)) ⟶ cechComplexes c F :=
  degreeZero.map (cechAinfToSheaf c F) ≫ (nerveSingle (Mₓ).obj (cechPower c F)).hom ≫
    nerveSectionsMap (cechPower c F) (presheafLift φ)

/-- The sections over the Čech powers of the chosen representative of `completionUnit`. -/
@[expose] def cechUnit : degreeZero.obj (cechSheafModules c F) ⟶ cechComplexes c F :=
  (nerveSingle (Mₓ).obj (cechPower c F)).hom ≫
    nerveSectionsMap (cechPower c F) (presheafLift (unitRepresentative c E))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BS §17; BMS Proposition 9.14. The comparison of the
sections of `𝔸_inf` on the Čech powers, in degree zero at every simplex, with the sections of the
resolution of the completed period complex. It is a map of cosimplicial complexes of presheaves on the
principal opens. -/
@[expose] def cechComparison :
    degreeZero.obj (cechAinfModules c F (periodCoefficients c)) ⟶ cechComplexes c F :=
  comparisonOf c F (unitRepresentative c E)

/-- The comparison factors through the sections of the Witt sheaf. -/
theorem cechComparison_factor :
    cechComparison c F = degreeZero.map (cechAinfToSheaf c F) ≫ cechUnit c F := by rfl

/-- The map on the whole site from the presheaf `𝔸_inf` in degree zero to the resolution. -/
@[expose] def siteComparison
    (φ : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ (periodModel c E).complex) :
    (HomologicalComplex.single _ (.up ℤ) 0).obj (siteAinfModules c E) ⟶ (periodModel c E).presheaves :=
  (HomologicalComplex.single _ (.up ℤ) 0).map (ainfToSheaf c E) ≫ presheafLift φ

/-- The comparison is the restriction to the Čech powers of one map on the site. -/
theorem comparisonOf_site
    (φ : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ (periodModel c E).complex) :
    comparisonOf c F φ = (nerveSingle (siteAinfModules c E) (cechPower c F)).hom ≫
      nerveSectionsMap (cechPower c F) (siteComparison c φ) := by
  have h := nerveSingle_naturality (ainfToSheaf c E) (cechPower c F)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (nerveSectionsMap_comp _ _ _).symm)

end Powers

section Arrow

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5. The Čech complex of `𝔸_inf` is the total
complex of the cosimplicial complex in degree zero, with the same signs. -/
@[expose] def cechAinfTotal : cechAinfCochains c F (periodCoefficients c) ≅
    cechTotal.obj (degreeZero.obj (cechAinfModules c F (periodCoefficients c))) :=
  degreeZeroTotal (cechAinfModules c F (periodCoefficients c))

/-- The map from the Čech complex of `𝔸_inf` to the total complex of the sections of the resolution. -/
@[expose] def cechAinfToTotal : cechAinfCochains c F (periodCoefficients c) ⟶
    cechTotal.obj (cechComplexes c F) :=
  (cechAinfTotal c F).hom ≫ cechTotal.map (cechComparison c F)

/-- The map to `principalSections` attached to a representative of `completionUnit`. -/
@[expose] def arrowOf
    (φ : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ (periodModel c E).complex) :
    DerivedCategory.Q.obj (cechAinfCochains c F (periodCoefficients c)) ⟶
      principalSections c (smoothModel c E) :=
  DerivedCategory.Q.map (cechAinfTotal c F).hom ≫ cechModelMap c F (comparisonOf c F φ)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BS §17; BMS Proposition 9.14. The map from the Čech
complex of `𝔸_inf` to the derived sections on the principal formal opens. It is `cechModelMap` of the
comparison `cechComparison`. -/
@[expose] def cechAinfArrow : DerivedCategory.Q.obj (cechAinfCochains c F (periodCoefficients c)) ⟶
    principalSections c (smoothModel c E) :=
  DerivedCategory.Q.map (cechAinfTotal c F).hom ≫ cechModelMap c F (cechComparison c F)

theorem cechAinfArrow_eq : cechAinfArrow c F =
    DerivedCategory.Q.map (cechAinfToTotal c F) ≫ cechDescentInverse c F := by
  rw [cechAinfArrow, cechModelMap_eq, cechAinfToTotal, Functor.map_comp, Category.assoc]

/-- Paper: BMS Proposition 9.14. Homotopic maps to the resolution give the same map to
`principalSections`. -/
theorem arrowOf_homotopy
    {φ ψ : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ (periodModel c E).complex}
    (h : Homotopy φ ψ) : arrowOf c F φ = arrowOf c F ψ := by
  have hT := nerveSectionsHomotopy (presheafLiftHomotopy h) (cechPower c F)
  have e : DerivedCategory.Q.map (cechTotal.map (comparisonOf c F φ)) =
      DerivedCategory.Q.map (cechTotal.map (comparisonOf c F ψ)) := by
    have hm (χ : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ (periodModel c E).complex) :
        cechTotal.map (comparisonOf c F χ) = cechTotal.map (degreeZero.map (cechAinfToSheaf c F) ≫
          (nerveSingle (Mₓ).obj (cechPower c F)).hom) ≫
            cechTotal.map (nerveSectionsMap (cechPower c F) (presheafLift χ)) :=
      (congrArg cechTotal.map (Category.assoc _ _ _).symm).trans (cechTotal.map_comp _ _)
    rw [hm φ, hm ψ]
    exact DerivedCategory.Q_map_eq_of_homotopy _ (hT.compLeft _)
  rw [arrowOf, arrowOf, cechModelMap_eq, cechModelMap_eq, e]

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The map `cechAinfArrow` is
determined by `completionUnit`: every representative of `completionUnit` gives this map. -/
theorem cechAinfArrow_unique
    (φ : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ (periodModel c E).complex)
    (hφ : (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.app (Mₓ) ≫ DerivedCategory.Q.map φ ≫
      (periodModel c E).iso.hom = FixedCech.completionUnit JX A q (Mₓ)) :
    arrowOf c F φ = cechAinfArrow c F :=
  arrowOf_homotopy c F (unitRepresentative_homotopy c E φ (unitRepresentative c E) hφ
    (unitRepresentative_completionUnit c E)).some

/-- The map to `principalSections` is an isomorphism if and only if the map of complexes of presheaves is
a quasi-isomorphism. Neither condition is asserted. -/
theorem cechAinfArrow_isIso_iff : IsIso (cechAinfArrow c F) ↔ QuasiIso (cechAinfToTotal c F) := by
  rw [cechAinfArrow_eq, isIso_comp_right_iff, DerivedCategory.isIso_Q_map_iff_quasiIso]

end Arrow

section Augmentation

/-- The sections of the presheaf `𝔸_inf` over the opens `|f| = 1`. -/
@[expose] def openAinfModules : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A :=
  (chosenProDiagram c E).op ⋙ siteAinfModules c E

/-- The restriction maps from the sections of `𝔸_inf` over the opens `|f| = 1` to the sections over the
Čech powers, in degree zero. -/
@[expose] def cechAinfRestriction : (Functor.const SimplexCategory).obj
    ((HomologicalComplex.single _ (.up ℤ) 0).obj (openAinfModules c (E := E))) ⟶
      degreeZero.obj (cechAinfModules c F (periodCoefficients c)) :=
  singleAugmentation (siteAinfModules c E) (powerAugmentation c F) (powerAugmentation_map c F)

/-- The augmentation of the Čech complex of `𝔸_inf`. -/
@[expose] def cechAinfAugment :
    (HomologicalComplex.single _ (.up ℤ) 0).obj (openAinfModules c (E := E)) ⟶
      cechAinfCochains c F (periodCoefficients c) :=
  cechAugment (cechAinfRestriction c F) ≫ (cechAinfTotal c F).inv

/-- The map from the sections of `𝔸_inf` over the opens `|f| = 1` to the sections of the resolution. -/
@[expose] def openComparison : (HomologicalComplex.single _ (.up ℤ) 0).obj (openAinfModules c (E := E)) ⟶
    openComplex c E :=
  (singleSections (siteAinfModules c E) (chosenProDiagram c E)).hom ≫
    complexSectionsMap (siteComparison c (unitRepresentative c E)) (chosenProDiagram c E)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. On the sections over the opens
`|f| = 1` the map `cechAinfArrow` is the map to the sections of the resolution. -/
theorem cechAinfArrow_augment : DerivedCategory.Q.map (cechAinfAugment c F) ≫ cechAinfArrow c F =
    DerivedCategory.Q.map (openComparison c (E := E)) ≫ (openComplexIso c E).hom := by
  have h : cechAinfRestriction c F ≫ cechComparison c F =
      (Functor.const SimplexCategory).map (openComparison c (E := E)) ≫
        cechComplexesAugmentation c F :=
    (congrArg (cechAinfRestriction c F ≫ ·) (comparisonOf_site c F (unitRepresentative c E))).trans
      (singleAugmentation_nerve (siteAinfModules c E) (powerAugmentation c F)
        (powerAugmentation_map c F) (siteComparison c (unitRepresentative c E)))
  have e : DerivedCategory.Q.map (cechAinfAugment c F) ≫
      DerivedCategory.Q.map (cechAinfTotal c F).hom =
        DerivedCategory.Q.map (cechAugment (cechAinfRestriction c F)) := by
    rw [← Functor.map_comp, cechAinfAugment, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ cechModelMap c F (cechComparison c F)) e).trans ?_)
  exact cechModelMap_augment c F _ _ _ h

end Augmentation

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
