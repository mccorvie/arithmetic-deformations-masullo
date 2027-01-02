module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineCoherentNormalization_Strings
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineScalarSite_Normalized

/-!
# Coherent crystalline normalization across the coefficient quotient

Paper: Complete II.3.8.2.1, display (II.3.8.2.3), pp. 208–209.
The regular string calculation identifies the cochain unit with the
one coming from the derived scalar extension functor. In particular,
`coherent_algebra_pair` uses `moduleTensor` for the first edge and the
crystalline structure-sheaf comparison for the second.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineExtended

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.PartII.Chapter2
open Prismatic CrystallineTower CrystallineTower.Marked CrystallineTower.CechClosureAbelian
open MarkedDescent MarkedDescent.StringMaps CanonicalComparison
attribute [local instance] HasDerivedCategory.standard smoothJoint instCocontinuous_of_bs_3_12
attribute [local instance] crystallineBaseFactPrime

open Masullo.ADIV.SmallModel Masullo.ADIV.Interpolation.HodgeTateSpectral
open Prismatic.CrystallineFlatAlgebra CrystallineCoefficientAlgebras
open SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open CrystallineEvaluationAlgebra CrystallineScalarAlgebra
open scoped Simplicial
attribute [local instance] uliftCategory

open AlgebraScalar CrystallineSiteAlgebra

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (p : Nat.Primes) (J : JointCompletion N)
  (k : AllOrders.Choice)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "IB" => Ideal.map (toCompletedBase (JointCompletion.prism J) p)
  (GlobalPrism.I (JointCompletion.prism J))
local notation "S" => B ⧸ IB
local notation "U" => algebraToDerived (CommRingCat.of S)
local notation "f̂" => JointCompletion.structureMap J f
local notation "cmp" => toDelta (crystallineBP p (JointCompletion.normalization J))
  (MarkedFamily.twistedTarget f̂ p (JointCompletion.normalization J))

local notation "q" => Ideal.Quotient.mk (IB)
local notation "ex" => extend (q)
local notation "V" => (U) ⋙ raise S
local notation "X₀" => KpDerivedAlgebra f N k p J
local notation "X₁" => NatTrans.app (ex) (Opposite.op ⦋0⦌) (X₀)

local notation "mid" => middleAlgebra cmp
local notation "site" => siteAlgebra p (JointCompletion.normalization J) f̂
local notation "first" => globalPrimewiseProjection p f N k J
local notation "second" => canonicalComparison p (JointCompletion.normalization J) f̂

local notation "point" => moduleTensor (f := f) (J := J) (p := p) k

section Marking
variable {f N p J}
local notation "D" M:max => CrystallineTower.Marked.MarkedFamily.algebras M
local notation "Z" M:max => strings (D M)
local notation "W" M:max => strings ((D M) ⋙ cartierFibre (IB))
local notation "C" M:max => HomologicalComplex.extend (Functor.obj (cochains B) (Z M))
  ComplexShape.embeddingUpNat

/-- Paper: Complete (II.3.8.2.3), p. 208. Under the fixed normalization the
actual quotient arrow on a marked family induces the canonical cochain map. -/
theorem reduction_cochains [Smooth f] [Fact p.val.Prime]
    (M : MarkedFamily p J.normalization (J.structureMap f)) :
    (U).map (homMk (reduction M)) ≫ (derivedUnderlying (W M)).hom =
      toOrdinary (q) (X := C M) (derivedUnderlying (Z M)) ≫
        DerivedCategory.Q.map (ordinary (IB) M.algebras) := by
  rw [reduction_hom]
  exact scalar_on_strings (IB) M.algebras (marked_kernel M)

theorem moduleTensor_source [Smooth f] [Fact p.val.Prime]
    (M : MarkedFamily p J.normalization (J.structureMap f)) : (point).hom = (source k M).inv :=
  (moduleTensor_iff_cochains k M).mpr (reduction_cochains M)

theorem scalar_independent [Smooth f] [Fact p.val.Prime]
    (M : MarkedFamily p J.normalization (J.structureMap f)) (a : Edge (X₁) (mid))
    (ha : homMk a = (toMarked k M).hom ≫ (firstAlgebra M).hom) :
    (point).hom ≫ (V).map (homMk a) ≫ (middleUnderlying cmp).hom = (first).hom :=
  (scalar_independent_iff k M a ha).mpr (reduction_cochains M)

end Marking

/-- Paper: Complete II.3.8.2.1, p. 208. The point characterized by the
cochain unit is the canonical derived tensor identification. -/
theorem normalizedPoint_eq_moduleTensor [Smooth f] [Fact p.val.Prime] :
    normalizedPoint f N p J k = point := by
  obtain ⟨M⟩ := markedFamily_nonempty p J.normalization f̂
  exact Iso.ext ((normalizedPoint_at k M).trans (moduleTensor_source k M).symm)

/-- Paper: Complete II.3.8.2.1, display (II.3.8.2.3), pp. 208–209.
The two algebra equivalences from the scalar extension of the integral
algebra to the middle algebra and then to the crystalline site induce
the two specified derived comparisons under canonical scalar extension. -/
theorem coherent_algebra_pair [Smooth f] [Fact p.val.Prime] :
    normalizedPoint f N p J k = point ∧
    PresentsUnit f N p J k (point).hom ∧
    ∃ (a : Edge (X₁) (mid)) (b : Edge (mid) (site)),
      a.IsEquivalence ∧ b.IsEquivalence ∧
      (point).hom ≫ (V).map (homMk a) ≫ (middleUnderlying cmp).hom = (first).hom ∧
      (V).map (homMk b) ≫ (siteUnderlying p J.normalization f̂).hom =
        (middleUnderlying cmp).hom ≫ (second).hom := by
  have h := normalizedPoint_eq_moduleTensor f N p J k
  refine ⟨h, ?_⟩
  rw [← h]
  exact normalized_algebra_pair f N p J k

end Masullo.ADIV.PrimeComparison.CrystallineExtended
