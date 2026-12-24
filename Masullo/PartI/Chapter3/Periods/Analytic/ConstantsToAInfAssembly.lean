module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Pullback
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Invert

/-!
# From p-adic étale constants to the formal period complex

Paper: Complete I.3.5.3.2, p. 103. The integral arrow `canonicalArrow`
uses the derived limit of finite coefficients and the adjunction for
derived scalar extension. Its naturality square is
`canonicalArrow_naturality`.

The comparison `formalGenericLarge` is unconditional. We transport
pullbacks on the localized generic complexes across this comparison
to give the pullbacks on localized formal sections. Under the BMS 5.7
cone hypothesis the comparison with the localized étale source is
`localizedIsoLarge`, with naturality proved below.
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

open InvertMu Masullo.Complete.BettiLattices

variable {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime] (d : PeriodData N l)
    [PeriodPair (cyclo d)] {Y Z : Scheme.{0}}
    {p : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
    (D : ModelCover p) (E : ModelCover q) [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z)

/-- The localized map on the derived scalar extension of the étale limit. -/
@[expose] def sourcePullback (hf : f ≫ q = p) :
    localizedSourceLarge d E ⟶ localizedSourceLarge d D :=
  (largeLocalization d).map
    ((extendConstants (cyclo d)).map (etalePullback (cyclo d) D E f hf))

/-- Generic pullback on the named complexes, after localization. -/
@[expose] def genericPullbackLarge (hf : f ≫ q = p) :
    (invertMuLarge d).obj (genericSections d E) ⟶
      (invertMuLarge d).obj (genericSections d D) :=
  (largeLocalization d).map (genericPullback (cyclo d) D E f hf)

variable [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]

/-- Pullback on AΩ sections after inverting μ, computed using the
identification with localized generic sections. -/
@[expose] def formalPullback (hf : f ≫ q = p) :
    (invertMuLarge d).obj (formalSections (cyclo d) E) ⟶
      (invertMuLarge d).obj (formalSections (cyclo d) D) :=
  (formalGenericLarge d E).hom ≫ genericPullbackLarge d D E f hf ≫ (formalGenericLarge d D).inv

/-- Paper: BMS Theorem 14.3(iv), p. 120. The named isomorphisms
intertwine pullbacks without a hypothesis on étale cohomology. -/
theorem formalGenericLarge_naturality (hf : f ≫ q = p) :
    formalPullback d D E f hf ≫ (formalGenericLarge d D).hom =
      (formalGenericLarge d E).hom ≫ genericPullbackLarge d D E f hf := by
  rw [formalPullback, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Paper: Complete I.3.5.3.2, p. 103. The isomorphism from the
localized derived extension of étale cohomology to localized AΩ sections
is natural in a proper model morphism under Witt annihilation at its
two endpoints. -/
theorem localizedIsoLarge_naturality (hf : f ≫ q = p)
    (hD : WittAnnihilation (cyclo d) D) (hE : WittAnnihilation (cyclo d) E) :
    sourcePullback d D E f hf ≫ (localizedIsoLarge d D hD).hom =
      (localizedIsoLarge d E hE).hom ≫ formalPullback d D E f hf := by
  have e := congrArg (largeLocalization d).map (canonicalArrow_naturality (cyclo d) D E f hf)
  erw [(largeLocalization d).map_comp _ (canonicalArrow (cyclo d) D),
    (largeLocalization d).map_comp (canonicalArrow (cyclo d) E) (genericPullback (cyclo d) D E f hf)] at e
  change (largeLocalization d).map ((extendConstants (cyclo d)).map (etalePullback (cyclo d) D E f hf)) ≫
      (largeLocalization d).map (canonicalArrow (cyclo d) D) ≫
      (formalGenericLarge d D).inv =
    ((largeLocalization d).map (canonicalArrow (cyclo d) E) ≫ (formalGenericLarge d E).inv) ≫
      (formalGenericLarge d E).hom ≫
        (largeLocalization d).map (genericPullback (cyclo d) D E f hf) ≫ (formalGenericLarge d D).inv
  erw [← Category.assoc, e, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
