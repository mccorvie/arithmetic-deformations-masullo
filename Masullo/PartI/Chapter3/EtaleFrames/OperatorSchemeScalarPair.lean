module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsEta_Identification
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsTotal_Localization

/-!
# Scalar factors at an individual pair

Paper: Complete I.3.5.3.1, pp. 102–103. Under the coefficient identifications the original map on a single chart is precisely the raised pair comparison. Track the resolution isomorphism in both directions.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.ADI.Scholze Masullo.Complete.EInfinity
open FormalLeg.PushComposition

attribute [local instance] HasDerivedCategory.standard

namespace PointwiseEta

open BEDecalage OperatorEmpty.Boundary

variable {R : Type} [CommRing R] (μ : R) {I : Type} [SmallCategory I]

local notation "M" => (ModuleCat R : Type 1)
local notation "N" => (ModuleCat R : Type 2)
local notation "L" => (ModuleCat (LargeRing R) : Type 2)
local notation "U" => (ModuleCat.uliftFunctor R : M ⥤ N)
local notation "ν" => largeUp R μ
local notation "Lower" => (ModuleCat.restrictScalars (largeUp R) : L ⥤ N)
local notation "H" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "D" F:max => Functor.mapDerivedCategory F
local notation "φ" F:max => Functor.mapDerivedCategoryFactors F

open GlobalComparison

local notation "τ" => largeModuleLEtaIso R ν

theorem raised_factor (K : CochainComplex M ℤ) :
    (φ (U)).inv.app K ≫ (raised K).hom = (φ (Lower)).inv.app ((enlarge R).obj K) := by
  change (φ (largeMod R ⋙ Lower)).inv.app K ≫
    (cancelLift R).inv.app (Q.obj K) ≫ (D (Lower)).map ((φ (largeMod R)).hom.app K) = _
  erw [cancelLift_eq, ← CoverRows.factor_comp, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

theorem pair_factor (K : CochainComplex M ℤ) :
    Q.map ((H (Lower)).map ((enlargeEtaIso μ).hom.app K)) ≫
      (φ (Lower)).inv.app ((etaComplex ν).obj ((enlarge R).obj K)) ≫
        (D (Lower)).map ((moduleLEtaFactors ν).inv.app ((enlarge R).obj K)) =
    (φ (U)).inv.app ((etaComplex μ).obj K) ≫ (IntegralLift.raisePair μ K).hom ≫
        (largeModuleLEta R μ).map (raised K).hom ≫
        (τ).hom.app (Q.obj ((enlarge R).obj K)) := by
  erw [raisePair_eq, ← Category.assoc (Q.map _), ← CoverRows.factor_natural,
    Category.assoc, ← Functor.map_comp, ← Category.assoc ((φ (U)).inv.app _), raised_factor]
  rfl

theorem pair_factor_map (K : CochainComplex M ℤ) {B : DerivedCategory L}
    (a : Q.obj ((enlarge R).obj K) ⟶ B) :
    Q.map ((H (Lower)).map ((enlargeEtaIso μ).hom.app K)) ≫
      (φ (Lower)).inv.app ((etaComplex ν).obj ((enlarge R).obj K)) ≫
        (D (Lower)).map ((moduleLEtaFactors ν).inv.app ((enlarge R).obj K) ≫ (moduleLEta ν).map a) =
    (φ (U)).inv.app ((etaComplex μ).obj K) ≫ (IntegralLift.raisePair μ K).hom ≫
        (largeModuleLEta R μ).map ((raised K).hom ≫ (D (Lower)).map a) ≫
        (τ).hom.app B := by
  have h : (largeModuleLEta R μ).map ((D (Lower)).map a) ≫ (τ).hom.app B =
    (τ).hom.app _ ≫ (D (Lower)).map ((moduleLEta ν).map a) := (τ).hom.naturality a
  erw [Functor.map_comp, ← Category.assoc ((φ (Lower)).inv.app _), ← Category.assoc, pair_factor,
    Functor.map_comp _ (raised K).hom ((D (Lower)).map a), Category.assoc ((largeModuleLEta R μ).map (raised K).hom), h]
  erw [Category.assoc, Category.assoc (IntegralLift.raisePair μ K).hom,
    Category.assoc ((largeModuleLEta R μ).map (raised K).hom)]
  rfl

local notation "up" => H (U)
local notation "low" => H (Lower)
local notation "src" T:max => (padded T ⋙ enlarge R)
local notation "pairs" T:max => (padded (T ⋙ etaComplex μ))

theorem pair_at {C : Type*} [Category* C] (T : C ⥤ CochainComplex M ℤ)
    {m : WithTerminal C} {i : C} (hm : m = .of i) {B : DerivedCategory L}
    (a : Q.obj ((enlarge R).obj (T.obj i)) ⟶ B) :
    Q.map ((up).map ((padPairs μ T).hom.app m) ≫
      (low).map ((enlargeEtaIso μ).hom.app ((padded T).obj m))) ≫
      (φ (Lower)).inv.app ((etaComplex ν).obj ((src T).obj m)) ≫
        (D (Lower)).map ((moduleLEtaFactors ν).inv.app ((src T).obj m) ≫
          (moduleLEta ν).map (Q.map ((src T).map (eqToHom hm)) ≫ a)) =
    (Q.map ((up).map ((pairs T).map (eqToHom hm))) ≫
      (φ (U)).inv.app ((etaComplex μ).obj (T.obj i))) ≫ (IntegralLift.raisePair μ (T.obj i)).hom ≫
        (largeModuleLEta R μ).map ((raised (T.obj i)).hom ≫ (D (Lower)).map a) ≫
        (τ).hom.app B := by
  subst m
  erw [padPairs_of, (up).map_id, Category.id_comp, eqToHom_refl,
    (src T).map_id, Q.map_id, Category.id_comp, (pairs T).map_id, (up).map_id,
    Q.map_id, Category.id_comp]
  exact pair_factor_map μ (T.obj i) a

end PointwiseEta
end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
