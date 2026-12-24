module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure

/-!
# Testing localized formal pullbacks on the Witt limit

The two constructions of a pullback can be compared directly on the
derived limit of the truncated Witt sheaves.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory ProEtale ConstantsArrow ConstantsAssembly PullbackClosure
open Analytification AnalyticSite InvertMu Masullo.Complete.BettiLattices
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime] (d : PeriodData N l)
    [PeriodPair (cyclo d)] {Y Z : Scheme.{0}}
    {p : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
    (D : ModelCover p) (E : ModelCover q) [AlgebraicGeometry.IsProper q] (f : Y ⟶ Z)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]

/-- The comparison from localized formal sections to the localized
derived limit of Witt sections. -/
def formalToWittLimit :
    (invertMuLarge d).obj (formalSections (cyclo d) D) ≅
      (largeLocalization d).obj (wittLimit (cyclo d) D) :=
  formalGenericLarge d D ≪≫ (largeLocalization d).mapIso (targetIso (cyclo d) D).symm

/-- Transport of the assembled pullback all the way to the Witt limit. -/
theorem formalPullback_witt (hf : f ≫ q = p) :
    formalPullback d D E f hf ≫ (formalToWittLimit d D).hom =
      (formalToWittLimit d E).hom ≫ (largeLocalization d).map (wittPullback (cyclo d) D E f hf) := by
  change formalPullback d D E f hf ≫ (formalGenericLarge d D).hom ≫
      (largeLocalization d).map (targetIso (cyclo d) D).inv =
    ((formalGenericLarge d E).hom ≫ (largeLocalization d).map (targetIso (cyclo d) E).inv) ≫ _
  erw [← Category.assoc, formalGenericLarge_naturality d D E f hf, Category.assoc, Category.assoc]
  apply congrArg ((formalGenericLarge d E).hom ≫ ·)
  unfold genericPullbackLarge genericPullback
  erw [← Functor.map_comp, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Functor.map_comp]
  rfl

/-- Paper: Complete I.3.5.3.2, p. 103. Identifying the two pullbacks
amounts to proving the square on the derived Witt limit for the
independently constructed inverse-image pullback. -/
theorem formalSections_pullback_eq_iff (hf : f ≫ q = p) :
    (invertMuLarge d).map (formalSections_pullback (cyclo d) D E f hf) =
        formalPullback d D E f hf ↔
      (invertMuLarge d).map (formalSections_pullback (cyclo d) D E f hf) ≫
        (formalToWittLimit d D).hom =
      (formalToWittLimit d E).hom ≫ (largeLocalization d).map (wittPullback (cyclo d) D E f hf) := by
  rw [← formalPullback_witt d D E f hf, cancel_mono]

end Masullo.Foundations.PrismaticSite.AOmega
