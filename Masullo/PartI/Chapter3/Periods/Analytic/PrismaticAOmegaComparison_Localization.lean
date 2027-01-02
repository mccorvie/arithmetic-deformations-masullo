module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Zero
public import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Endpoints

/-!
# Localization of the formal comparison on a smooth affine model

Paper: Complete I.3.5.3.1–2, pp. 102–103. The pro-étale endpoint is
the derived completion before décalage, over the original period ring.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open Masullo.ADI.Scholze CategoryTheory GlobalComparison InvertMu Analytification
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

/-- The integral affine model is of finite type by base change from ℤ. -/
theorem frameModelMap_locallyOfFiniteType :
    AlgebraicGeometry.LocallyOfFiniteType (frameModelMap E c) := by
  have : Algebra.Smooth ℤ E.obj := E.property
  rw [frameModelMap]
  apply AlgebraicGeometry.HasRingHomProperty.Spec_iff.mpr
  exact RingHom.finiteType_algebraMap.mpr
    (Algebra.FiniteType.baseChange (R := ℤ) (A := E.obj) 𝒪[c.C])

section

private def cancelRestriction (R : Type) [CommRing R] :
    (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{1} (largeDown R)).mapDerivedCategory ≅ 𝟭 _ :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{1} (largeUp R))
    (ModuleCat.restrictScalars.{1} (largeDown R)) ≪≫
    Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (LargeRing R))

end

/-- Paper: Complete I.3.5.3.2, p. 103. Invert μ and remove décalage
on the smooth formal model. Cancel the two changes of ring universe
on the pro-étale side. -/
def formalToProEtaleLocalized :
    (invertMu (periodMu c)).obj (formalSections c (smoothModel c E)) ≅
      (invertMu (periodMu c)).obj (formalProEtaleSections c (smoothModel c E)) := by
  have : AlgebraicGeometry.LocallyOfFiniteType (Analytification.sp
      (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] E.obj))) :=
    frameModelMap_locallyOfFiniteType c E
  have : AlgebraicGeometry.QuasiCompact (Analytification.sp
      (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] E.obj))) := by
    change AlgebraicGeometry.QuasiCompact (frameModelMap E c)
    rw [frameModelMap]
    infer_instance
  exact ConstantsAssembly.formalGeneric c (smoothModel c E) ≪≫
    (localizeModules (periodMu c) (Localization.Away (periodMu c))).mapIso
      ((cancelRestriction (Ainf c)).symm.app
        ((RΓ _ (LargeRing (Ainf c))).obj (formalPeriodComplex c (smoothModel c E))))

section

/-- After restricting scalars along `localizationEquiv d.μ`, `formalToProEtaleLocalized` agrees
with `formalGenericLarge` on `smoothModel (cyclo d) E`. -/
theorem formalToProEtaleLocalized_eq_formalGenericLarge
    {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime] (d : Masullo.Complete.BettiLattices.PeriodData N l)
    [PeriodPair (cyclo d)] (E : smoothZ.FullSubcategory) :
    have : AlgebraicGeometry.LocallyOfFiniteType (Analytification.sp
        (algebraMap 𝒪[(cyclo d).C] (𝒪[(cyclo d).C] ⊗[ℤ] E.obj))) :=
      frameModelMap_locallyOfFiniteType (cyclo d) E
    have : AlgebraicGeometry.QuasiCompact (Analytification.sp
        (algebraMap 𝒪[(cyclo d).C] (𝒪[(cyclo d).C] ⊗[ℤ] E.obj))) := by
      change AlgebraicGeometry.QuasiCompact (frameModelMap E (cyclo d))
      rw [frameModelMap]
      infer_instance
    (ModuleCat.restrictScalars.{1} (localizationEquiv d.μ).toRingHom).mapDerivedCategory.map
        (formalToProEtaleLocalized (cyclo d) E).hom =
      (ConstantsAssembly.formalGenericLarge d (smoothModel (cyclo d) E)).hom := by
  have : AlgebraicGeometry.LocallyOfFiniteType (Analytification.sp
      (algebraMap 𝒪[(cyclo d).C] (𝒪[(cyclo d).C] ⊗[ℤ] E.obj))) :=
    frameModelMap_locallyOfFiniteType (cyclo d) E
  have : AlgebraicGeometry.QuasiCompact (Analytification.sp
      (algebraMap 𝒪[(cyclo d).C] (𝒪[(cyclo d).C] ⊗[ℤ] E.obj))) := by
    change AlgebraicGeometry.QuasiCompact (frameModelMap E (cyclo d))
    rw [frameModelMap]
    infer_instance
  dsimp only
  have h1 : (formalToProEtaleLocalized (cyclo d) E).hom =
      (ConstantsAssembly.formalGeneric (cyclo d) (smoothModel (cyclo d) E)).hom ≫
        (localizeModules (periodMu (cyclo d)) (Localization.Away (periodMu (cyclo d)))).map
          ((cancelRestriction (Ainf (cyclo d))).symm.app
            ((RΓ _ (LargeRing (Ainf (cyclo d)))).obj
              (formalPeriodComplex (cyclo d) (smoothModel (cyclo d) E)))).hom := by
    rfl
  have h2 : (ConstantsAssembly.formalGeneric (cyclo d) (smoothModel (cyclo d) E)).hom =
      (formalSectionsComparison (cyclo d) (smoothModel (cyclo d) E)
        (ConstantsAssembly.decalage_eq _ _ _) (ConstantsAssembly.sections_eq _ _)
        (ConstantsAssembly.sections_eq _ _) (ConstantsAssembly.period_eq _ _)).hom :=
    congrArg (·.hom) (ConstantsAssembly.formalGeneric_eq (cyclo d) (smoothModel (cyclo d) E))
  have h3 : (ConstantsAssembly.formalGenericLarge d (smoothModel (cyclo d) E)).hom =
      (comparisonAtPeriodData d (smoothModel (cyclo d) E)
        (ConstantsAssembly.decalage_eq _ _ _) (ConstantsAssembly.sections_eq _ _)
        (ConstantsAssembly.sections_eq _ _) (ConstantsAssembly.period_eq _ _)).hom :=
    congrArg (·.hom) (ConstantsAssembly.formalGenericLarge_eq d (smoothModel (cyclo d) E))
  have h4 := comparisonAtPeriodData_eq d (smoothModel (cyclo d) E)
    (ConstantsAssembly.decalage_eq _ _ _) (ConstantsAssembly.sections_eq _ _)
    (ConstantsAssembly.sections_eq _ _) (ConstantsAssembly.period_eq _ _)
  exact (congrArg
    (ModuleCat.restrictScalars.{1} (localizationEquiv d.μ).toRingHom).mapDerivedCategory.map
    (h1.trans (congrArg (· ≫ _) h2))).trans (h4.symm.trans h3.symm)

end

/-- The formula defining `formalToProEtaleLocalized`. -/
theorem formalToProEtaleLocalized_eq {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
    [PeriodPair c] (E : smoothZ.FullSubcategory)
    [AlgebraicGeometry.LocallyOfFiniteType (Analytification.sp
      (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] E.obj)))]
    [AlgebraicGeometry.QuasiCompact (Analytification.sp
      (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] E.obj)))] :
    formalToProEtaleLocalized c E =
      ConstantsAssembly.formalGeneric c (smoothModel c E) ≪≫
        (localizeModules (periodMu c) (Localization.Away (periodMu c))).mapIso
          ((Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{1} (largeUp (Ainf c)))
              (ModuleCat.restrictScalars.{1} (largeDown (Ainf c))) ≪≫
            Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (LargeRing (Ainf c)))).symm.app
              ((RΓ _ (LargeRing (Ainf c))).obj (formalPeriodComplex c (smoothModel c E)))) := by
  rfl

end Masullo.Foundations.PrismaticSite.AOmega
