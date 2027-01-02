module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedComparisonFinal
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricFrobenius

/-!
# Frobenius and both crystalline algebra equivalences

Paper: Complete Theorem II.3.8.2.1, pp. 208–209.
Apply the geometric Frobenius formula to the same marked family as the
full-chart descent calculation. Then choose the family and resolutions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CanonicalComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.PartII.Chapter2
open Prismatic CrystallineTower CrystallineTower.Marked CrystallineTower.CechClosureAbelian
open MarkedDescent MarkedDescent.StringMaps
attribute [local instance] HasDerivedCategory.standard smoothJoint instCocontinuous_of_bs_3_12
attribute [local instance] crystallineBaseFactPrime

universe u

section Frobenius
variable (p : Nat.Primes) {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (J : JointCompletion N) [Smooth f]

local notation "π" => crystallineProjection p J.normalization
local notation "𝐐" => crystallineBP p J.normalization
local notation "f̂" => J.structureMap f
local notation "Y" => MarkedFamily.twistedTarget f̂ p J.normalization
local notation "σ" => completedFrobenius p J.normalization
local notation "ρ" => basePhi p J.normalization
local notation "first" => globalPrimewiseProjection p f N k J
local notation "second" => canonicalComparison p J.normalization f̂
local notation "Φ" => chartCrystallineAction p J.normalization f̂
local notation "Δ" => StringMaps.action 𝐐 Y ρ (crystalline_phi p J.normalization)

local notation "Ψ" => extendedKpFrobenius p f N k J

/-- Paper: Complete II.3.8.2.1, pp. 208–209. Both printed arrows and their
composite commute with Frobenius, with the specified factorization on
every choice of marked diagrams and resolution. -/
theorem crystalline_pair_frobenius (M : MarkedFamily p J.normalization f̂)
    (K : InjectiveResolution M.fibreModules) :
    (Ψ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (first).hom = (first).hom ≫ (Δ) ∧
    (second).hom ≫ Φ = (Δ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (second).hom ∧
    (first ≪≫ second).hom ≫ Φ =
      (Ψ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (first ≪≫ second).hom ∧
    first ≪≫ second = (ext π).mapIso (adamsAlphaB f N k p J).symm ≪≫
      (ext π).mapIso (markedSourceComparison M) ≪≫ Fibre.sectionsIso M K ≪≫
        canonicalCrystallineIso K :=
  comparison_pair_frobenius p f N k J M K
    (canonicalCrystallineIso_chartCrystallineAction M K)

/-- Paper: Complete II.3.8.2.1, pp. 208–209. Frobenius equivariance
of the two named maps without any choice of markings in the statement. -/
theorem crystalline_arrows_frobenius :
    (Ψ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (first).hom = (first).hom ≫ (Δ) ∧
    (second).hom ≫ Φ = (Δ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (second).hom ∧
    (first ≪≫ second).hom ≫ Φ =
      (Ψ) ≫ (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (first ≪≫ second).hom := by
  obtain ⟨M⟩ := markedFamily_nonempty p J.normalization f̂
  obtain ⟨h₁, h₂, h₃, -⟩ := crystalline_pair_frobenius p f N k J M (InjectiveResolution.of _)
  exact ⟨h₁, h₂, h₃⟩

end Frobenius

section Algebras

open Masullo.ADIV.SmallModel Masullo.ADIV.Interpolation.HodgeTateSpectral
open Prismatic.CrystallineFlatAlgebra CrystallineCoefficientAlgebras
open SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open CrystallineEvaluationAlgebra CrystallineScalarAlgebra
open scoped Simplicial
attribute [local instance] uliftCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : AllOrders.Normalized G)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  (k : AllOrders.Choice)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "IB" => Ideal.map (toCompletedBase (JointCompletion.prism J) p)
  (GlobalPrism.I (JointCompletion.prism J))
local notation "S" => B ⧸ IB
local notation "π" => crystallineProjection p (JointCompletion.normalization J)
local notation "F" => algebraToDerived (CommRingCat.of B) ⋙ raise B
local notation "U" => algebraToDerived (CommRingCat.of S)
local notation "κ" => KpAlgebraUnderlying f N k p J
local notation "f̂" => JointCompletion.structureMap J f
local notation "cmp" => toDelta (crystallineBP p (JointCompletion.normalization J))
  (MarkedFamily.twistedTarget f̂ p (JointCompletion.normalization J))

/-- Paper: Complete II.3.8.2.1, pp. 208–209. Simultaneous realization of
the integral source, its extension of scalars, and both comparison arrows
as algebra equivalences with the specified underlying maps. -/
theorem crystalline_arrows_algebras :
    ∃ (M : MarkedFamily p J.normalization f̂) (K : InjectiveResolution M.fibreModules)
      (L : InjectiveResolution (MarkedFamily.completedModules p J.normalization f̂)),
    (∃ i : Edge (KpDerivedAlgebra f N k p J) (integralAlgebra M),
      i.IsEquivalence ∧ homMk i = (integralComparison k M).hom ∧
      (extAdj π).homEquiv _ _ (extendedUnderlying k M).inv =
        (κ).inv ≫ (F).map (homMk i) ≫ algebraProjection IB M.algebras) ∧
    ∃ (a : Edge (markedAlgebra M) (middleAlgebra cmp))
      (b : Edge (middleAlgebra cmp) (crystallineAlgebra p J.normalization f̂)),
      a.IsEquivalence ∧ b.IsEquivalence ∧
      homMk a = (firstAlgebra M).hom ∧ homMk b = crystallineEvaluation M ∧
      (raise S).map ((U).map (homMk a)) ≫ (middleUnderlying cmp).hom =
        (extendedUnderlying k M).hom ≫ (globalPrimewiseProjection p f N k J).hom ∧
      (raise S).map ((U).map (homMk b)) ≫ (crystallineUnderlying M K L).hom =
        (middleUnderlying cmp).hom ≫ (canonicalComparison p J.normalization f̂).hom := by
  obtain ⟨M⟩ := markedFamily_nonempty p J.normalization f̂
  let K : InjectiveResolution M.fibreModules := InjectiveResolution.of _
  let L : InjectiveResolution (MarkedFamily.completedModules p J.normalization f̂) :=
    InjectiveResolution.of _
  exact ⟨M, K, L, integralComparison_edge k M, comparison_pair_algebras k M K L⟩

end Algebras
end Masullo.ADIV.PrimeComparison.CanonicalComparison
