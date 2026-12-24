module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Model
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Invert_Imports

/-!
# The localized period comparison under the BMS cone hypothesis
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
open Analytification AnalyticSite AnalyticEtale TauCeti
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open CategoryTheory.Pretriangulated InvertMu Masullo.Complete.BettiLattices
open CochainComplex.DerivedExtensionScalars

private def localizationComparison {R : Type 1} [CommRing R] (x : R) :
    (totalDerivedExtensionScalars.{1,1,1} (algebraMap R (Localization.Away x))).functor ≅
      localizeModules x (Localization.Away x) := by
  let f := algebraMap R (Localization.Away x)
  have := localizationLex x (Localization.Away x)
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).isLeftAdjoint
  exact RingTheory.TorIndependence.totalDerivedExtensionScalarsIsoMapDerivedCategory f
    (ModuleCat.extendScalars.{1,1,1} f) (Iso.refl _)

section

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)

/-- Paper: BMS Theorem 5.7, p. 47. The annihilation hypothesis on a
distinguished cone of the constructed map. -/
@[expose] def WittAnnihilation : Prop :=
  ∃ (Z : DerivedCategory (ModuleCat.{1} A))
    (g : (RΓ T A).obj (formalPeriodComplex c D) ⟶ Z)
    (h : Z ⟶ ((extendConstants c).obj (etaleLimit c D))⟦(1 : ℤ)⟧),
    Triangle.mk (canonicalArrow c D) g h ∈ distTriang _ ∧
    ∀ i : ℤ, ∀ x : A,
      (∀ n, ¬ IsUnit ((show WittVector l.val (PreTilt 𝒪[c.C] l.val) from x.down).coeff n)) →
      ∀ m : (DerivedCategory.homologyFunctor (ModuleCat.{1} A) i).obj Z, x • m = 0

theorem localized_isIso (h : WittAnnihilation c D) :
    IsIso ((localizeModules (periodMu c) (Localization.Away (periodMu c))).map
      (canonicalArrow c D)) := by
  obtain ⟨Z, g, h, hT, hw⟩ := h
  apply (NatIso.isIso_map_iff (localizationComparison (periodMu c)) _).mp
  exact period_invertMu_of_witt_annihilation c (Triangle.mk (canonicalArrow c D) g h) hT hw

/-- The derived scalar extension of the étale limit with μ inverted. -/
@[expose] def localizedSource : DerivedCategory (ModuleCat.{1} (Localization.Away (periodMu c))) :=
  (localizeModules (periodMu c) (Localization.Away (periodMu c))).obj
    ((extendConstants c).obj (etaleLimit c D))

variable [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]

/-- Paper: Complete I.3.5.3.2, p. 103. Compose BMS 5.7 with the inverse
of the comparison for AΩ after inverting μ. -/
@[expose] def localizedIso (h : WittAnnihilation c D) :
    localizedSource c D ≅ (invertMu (periodMu c)).obj (formalSections c D) :=
  @asIso _ _ _ _ ((localizeModules (periodMu c) (Localization.Away (periodMu c))).map
    (canonicalArrow c D)) (localized_isIso c D h) ≪≫ (formalGeneric c D).symm

end

section

variable {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime] (d : PeriodData N l)
    [PeriodPair (cyclo d)] {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
    (D : ModelCover p)

/-- Remove the universe lift of the period coefficients, then localize
over the original Witt ring. -/
@[expose] def largeLocalization :
    DerivedCategory (ModuleCat.{1} (ULift.{1} d.W)) ⥤
    DerivedCategory (ModuleCat.{1} (Localization.Away d.μ)) :=
  (ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := d.W)).symm.toRingHom).mapDerivedCategory ⋙ invertMuLarge d

/-- Localization agrees with first localizing over the lifted ring and then
changing coefficients along the induced ring isomorphism. -/
def largeLocalizationIso :
    largeLocalization d ≅ localizeModules (periodMu (cyclo d)) (Localization.Away (periodMu (cyclo d))) ⋙
      (ModuleCat.restrictScalars.{1} (localizationEquiv d.μ).toRingHom).mapDerivedCategory := by
  let e : ModuleCat.{1} d.W ≌ ModuleCat.{1} (ULift.{1} d.W) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv
  let U := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := d.W)).symm.toRingHom
  let V := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := d.W)).toRingHom
  exact Functor.isoWhiskerRight
    (Functor.mapDerivedCategoryCompIso U V ≪≫ InvertMu.derivedIso (U ⋙ V) (𝟭 _) e.counitIso ≪≫
      Functor.mapDerivedCategoryIdIso _)
    (localizeModules (periodMu (cyclo d)) (Localization.Away (periodMu (cyclo d))) ⋙
      (ModuleCat.restrictScalars.{1} (localizationEquiv d.μ).toRingHom).mapDerivedCategory)

/-- The localized source over the original coefficient ring of the period data. -/
@[expose] def localizedSourceLarge :
    DerivedCategory (ModuleCat.{1} (Localization.Away d.μ)) :=
  (largeLocalization d).obj ((extendConstants (cyclo d)).obj (etaleLimit (cyclo d) D))

/-- The canonical arrow becomes an isomorphism with the named generic endpoint. -/
theorem large_isIso (h : WittAnnihilation (cyclo d) D) :
    IsIso ((largeLocalization d).map (canonicalArrow (cyclo d) D)) := by
  apply (NatIso.isIso_map_iff (largeLocalizationIso d) _).mpr
  let i := @asIso _ _ _ _ ((localizeModules (periodMu (cyclo d))
    (Localization.Away (periodMu (cyclo d)))).map (canonicalArrow (cyclo d) D))
    (localized_isIso (cyclo d) D h)
  exact ((ModuleCat.restrictScalars.{1} (localizationEquiv d.μ).toRingHom).mapDerivedCategory.mapIso
    i).isIso_hom

/-- Paper: Complete I.3.5.3.2, p. 103. The comparison with named formal
sections in the coefficient universe of the large site. -/
@[expose] def localizedIsoLarge [AlgebraicGeometry.IsSeparated p]
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (h : WittAnnihilation (cyclo d) D) :
    localizedSourceLarge d D ≅ (invertMuLarge d).obj (formalSections (cyclo d) D) :=
  @asIso _ _ _ _ ((largeLocalization d).map (canonicalArrow (cyclo d) D))
    (large_isIso d D h) ≪≫ (formalGenericLarge d D).symm

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
