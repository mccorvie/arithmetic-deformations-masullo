module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineScalarSite_Independent

/-!
# Both crystalline algebra maps under the cochain unit normalization

Paper: Complete II.3.8.2.1, display (II.3.8.2.3), pp. 208–209.
Neither marking data nor a choice of cochain resolution occurs in
the two named comparison formulas.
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

local notation "q" => Ideal.Quotient.mk (IB)
local notation "ex" => extend (q)
local notation "V" => (U) ⋙ raise S
local notation "X₀" => KpDerivedAlgebra f N k p J
local notation "X₁" => NatTrans.app (ex) (Opposite.op ⦋0⦌) (X₀)

local notation "mid" => middleAlgebra cmp
local notation "site" => siteAlgebra p (JointCompletion.normalization J) f̂
local notation "first" => globalPrimewiseProjection p f N k J
local notation "second" => canonicalComparison p (JointCompletion.normalization J) f̂


/-- Paper: Complete II.3.8.2.1, pp. 208–209. The two geometric
isomorphisms are induced by equivalences of commutative algebras.
The underlying identification on the scalar extension is normalized
by the unit at every marked diagram. -/
theorem normalized_algebra_pair :
    PresentsUnit f N p J k (normalizedPoint f N p J k).hom ∧
    ∃ (a : Edge (X₁) (mid)) (b : Edge (mid) (site)),
      a.IsEquivalence ∧ b.IsEquivalence ∧
      (normalizedPoint f N p J k).hom ≫ (V).map (homMk a) ≫ (middleUnderlying cmp).hom =
        (first).hom ∧
      (V).map (homMk b) ≫ (siteUnderlying p J.normalization f̂).hom =
        (middleUnderlying cmp).hom ≫ (second).hom := by
  obtain ⟨a, b, ha, hb, wb, M, _, _, wa⟩ := scalar_site_pair f N p J k
  refine ⟨normalizedPoint_unit f N p J k, a, b, ha, hb, ?_, wb⟩
  rw [normalizedPoint_at k M]
  exact (congrArg ((source k M).inv ≫ ·) wa).trans ((source k M).inv_hom_id_assoc _)

end Masullo.ADIV.PrimeComparison.CrystallineExtended
