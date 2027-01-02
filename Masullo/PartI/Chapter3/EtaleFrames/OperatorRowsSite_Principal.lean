module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsSite_Refinement
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Criterion

/-!
# Sheafified décalage on all the principal intersections

Paper: Complete I.3.5.3.1, pp. 102–103. Paper: BMS Proposition 9.14, pp. 77–80. Apply the principal-open descent criterion to the unit in the derived category of diagrams.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TopologicalSpace
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly Analytification ProEtale GlobalComparison FormalLeg
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

namespace PointwiseEta

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {R : Type} [CommRing R] {φ : 𝒪[c.C] →+* R} (D : ModelCover (Analytification.sp φ))
    [AlgebraicGeometry.LocallyOfFiniteType (Analytification.sp φ)]
    [AlgebraicGeometry.IsSeparated (Analytification.sp φ)] {I : Type} [SmallCategory I]

local notation "A" => LargeRing (Ainf c)
local notation "ZD" => formalZariski (Analytification.sp φ)
local notation "𝓑" => principalOpens φ
local notation "ι" => Functor.op (basisInclusion 𝓑)
local notation "X" => Functor.obj (RνFormal A D) (formalPeriodComplex c D)

/-- On every small diagram of principal formal opens, the comparison to the
sheafified décalage is an equivalence if the principal Mayer–Vietoris condition holds. -/
theorem principal_unit_isIso (h : PrincipalMayerVietoris c D) (w : I ⥤ (BasisOpens 𝓑)ᵒᵖ) :
    IsIso (siteUnit (periodMu c) ZD (w ⋙ ι) X) := by
  apply siteUnit_isIso
  intro i
  exact formalDecalage_unit_isIso c D h (formalBound_named c D) (w.obj i).unop

/-- The section comparison as an isomorphism in the derived category of diagrams. -/
@[expose] def principalUnitIso (h : PrincipalMayerVietoris c D) (w : I ⥤ (BasisOpens 𝓑)ᵒᵖ) :
    (derived (periodMu c) I).obj ((sectionsOn A ZD (w ⋙ ι)).obj X) ≅
      (sectionsOn A ZD (w ⋙ ι)).obj ((sheafifiedEta ZD A (periodMu c)).obj X) :=
  @asIso _ _ _ _ (siteUnit (periodMu c) ZD (w ⋙ ι) X) (principal_unit_isIso c D h w)

theorem principalUnitIso_hom (h : PrincipalMayerVietoris c D) (w : I ⥤ (BasisOpens 𝓑)ᵒᵖ) :
    (principalUnitIso c D h w).hom = siteUnit (periodMu c) ZD (w ⋙ ι) X := by
  unfold principalUnitIso
  exact @asIso_hom _ _ _ _ _ (principal_unit_isIso c D h w)

end PointwiseEta

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
