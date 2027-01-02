module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedPresentation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedScalarAgreement

/-!
# The algebra equivalences on marked presentations
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CanonicalComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.SmallModel
open Masullo.ADIV.Interpolation.HodgeTateSpectral
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic Prismatic.CrystallineFlatAlgebra CrystallineCoefficientAlgebras
open CrystallineTower.Marked MarkedDescent MarkedDescent.StringMaps
open SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open CrystallineEvaluationAlgebra CrystallineScalarAlgebra
open CrystallineTower.CechClosureAbelian CrystallineTower.Finite
open Masullo.PartII.Chapter2
attribute [local instance] HasDerivedCategory.standard uliftCategory diagram_injectives smoothJoint

section
variable {A : Type} [CommRing A] {G : GlobalPrism A} {p : Nat.Primes} [Fact p.val.Prime]
  {N : Normalization G} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  [Smooth f] (M : MarkedFamily p N f)

local notation "B" => CompletedBase G p
local notation "S" => B ⧸ Ideal.map (toCompletedBase G p) G.I
local notation "U" => algebraToDerived (CommRingCat.of S)
local notation "cmp" => toDelta (crystallineBP p N) (MarkedFamily.twistedTarget f p N)

theorem twisted_isIso : IsIso (twistedEvaluation M) := by
  let K := M.fibreResolution
  refine evaluationMap_isIso_of_sections M.twistedTests M.twistedTestsIso (middleModel cmp) K ?_
  rw [StringMaps.twisted_sections]
  exact (markedPresentation M K).isIso_hom

/-- The first algebra arrow starts at the marked algebra over the quotient,
which is the target of the scalar comparison markedTensor. -/
@[expose] def firstAlgebra :
    HomotopyCategory.mk (markedAlgebra M) ≅ HomotopyCategory.mk (middleAlgebra cmp) :=
  (@asIso _ _ _ _ (twistedEvaluation M) (twisted_isIso M)).symm

theorem firstAlgebra_sections (K : InjectiveResolution M.fibreModules) :
    (raise S).map ((U).map (firstAlgebra M).hom) ≫ (middleUnderlying cmp).hom ≫
      (markedPresentation M K).hom = (markedUnderlying M K).hom := by
  have h := twistedEvaluation_sections M K
  rw [StringMaps.twisted_sections] at h
  let F := (U) ⋙ raise S
  change F.map (firstAlgebra M).hom ≫ _ = _
  erw [← h]
  change F.map (firstAlgebra M).hom ≫ F.map (firstAlgebra M).inv ≫ _ = _
  rw [← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp]

/-- Paper: Complete II.3.8.2.1, p. 208. The second algebra comparison is
evaluation on the twisted tests followed by the marked PD comparison.
Its underlying map is the canonical comparison in every presentation. -/
theorem secondAlgebra_sections (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution (MarkedFamily.completedModules p N f)) :
    IsIso (crystallineEvaluation M) ∧
    (raise S).map ((U).map (crystallineEvaluation M)) ≫ (crystallineUnderlying M K L).hom =
      (middleUnderlying cmp).hom ≫ (canonicalComparison p N f).hom :=
  crystallineEvaluation_canonical M K L (StringMaps.twisted_sections M K)

/-- The second arrow in the homotopy category of coherent commutative algebras. -/
@[expose] def secondAlgebra :
    HomotopyCategory.mk (middleAlgebra cmp) ≅
      HomotopyCategory.mk (crystallineAlgebra p N f) :=
  @asIso _ _ _ _ (crystallineEvaluation M)
    (secondAlgebra_sections M M.fibreResolution (InjectiveResolution.of _)).1

end

section
variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] {N : AllOrders.Normalized G}
  {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}
  (k : AllOrders.Choice) (M : MarkedFamily p J.normalization (J.structureMap f))

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "U" => algebraToDerived (CommRingCat.of B)
local notation "F" => (U) ⋙ raise B
local notation "κ" => KpAlgebraUnderlying f N k p J
local notation "α" => adamsAlphaB f N k p J
local notation "η" => flatSiteAlphaDerived f N k p J

theorem adams_isIso : IsIso (adamsEvaluation M) :=
  adamsEvaluation_isIso M (InjectiveResolution.of _) (adams_sections M _)

theorem adams_integral :
    (F).map (adamsEvaluation M) =
      (flatSiteAlgebraUnderlying f N p J).hom ≫
        (markedSourceComparison M).hom ≫ (integralRow M).hom := by
  let K := InjectiveResolution.of (M.algebras ⋙ forgetMod (CompletedBase J.prism p))
  apply (cancel_mono (stringsUnderlying M.algebras K).hom).mp
  erw [adamsEvaluation_sections, adams_sections, Category.assoc, Category.assoc, integral_sections]
  rfl

/-- The integral change of model is the inverse of the existing primewise
algebra equivalence followed by multiplicative evaluation on the markings. -/
@[expose] def integralComparison :
    HomotopyCategory.mk (KpDerivedAlgebra f N k p J) ≅
      HomotopyCategory.mk (integralAlgebra M) :=
  (asIso (η)).symm ≪≫ @asIso _ _ _ _ (adamsEvaluation M) (adams_isIso M)

theorem integralComparison_underlying :
    (F).map (integralComparison k M).hom =
      (κ).hom ≫ (α).inv ≫ (markedSourceComparison M).hom ≫ (integralRow M).hom := by
  apply (cancel_epi ((F).map (η))).mp
  have h : (η) ≫ (integralComparison k M).hom = adamsEvaluation M :=
    (asIso (η)).hom_inv_id_assoc _
  erw [← Functor.map_comp, h, adams_integral M, ← Category.assoc ((F).map (η)) (κ).hom]
  erw [flatSiteAlphaDerived_underlying f N k p J, Category.assoc, Iso.hom_inv_id_assoc]

end
end Masullo.ADIV.PrimeComparison.CanonicalComparison
