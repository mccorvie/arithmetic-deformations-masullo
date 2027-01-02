module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra

/-!
# Extension of scalars and the crystalline structure sheaf

Paper: Complete II.3.8.2.1, display (II.3.8.2.3), pp. 208–209.
The algebra edges have the actual scalar extension and the crystalline
site algebra as endpoints. The formulas distinguish a cochain presentation
from the comparison obtained from the underlying module functor.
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

section Marking

variable {f N p J} (M : MarkedFamily p J.normalization (J.structureMap f))

/-- Paper: Complete II.3.8.2.1, pp. 208–209. For each marking, both
algebra equivalences, with the two named maps after passing to the
marked cochain presentation and to the crystalline structure sheaf.
The first edge factors through reduction on the strings. -/
theorem scalar_site_at :
    ∃ (a : Edge (X₁) (mid)) (b : Edge (mid) (site)),
      a.IsEquivalence ∧ b.IsEquivalence ∧
      homMk a = (toMarked k M).hom ≫ (firstAlgebra M).hom ∧
      (V).map (homMk a) ≫ (middleUnderlying cmp).hom =
        (source k M).hom ≫ (first).hom ∧
      (V).map (homMk b) ≫ (siteUnderlying p J.normalization f̂).hom =
        (middleUnderlying cmp).hom ≫ (second).hom ∧
      ∃ (r : Edge (X₁) (markedAlgebra M)) (t : Edge (markedAlgebra M) (mid)),
        r.IsEquivalence ∧ t.IsEquivalence ∧
        homMk r = (toMarked k M).hom ∧ homMk t = (firstAlgebra M).hom ∧
        Nonempty (r.CompStruct t a) := by
  obtain ⟨a, _, ha, _, ea, _, wa, _, h⟩ :=
    pair k M (InjectiveResolution.of _) (InjectiveResolution.of _)
  obtain ⟨b, hb, wb⟩ := crystalline_second_site f N p J
  exact ⟨a, b, ha, hb, ea, wa, wb, h⟩

/-- Check against the independent derived module tensor on this very
edge by testing the quotient square on small cochains. -/
theorem scalar_independent_iff (a : Edge (X₁) (mid))
    (ha : homMk a = (toMarked k M).hom ≫ (firstAlgebra M).hom) :
    (moduleTensor (f := f) (J := J) (p := p) k).hom ≫
        (V).map (homMk a) ≫ (middleUnderlying cmp).hom = (first).hom ↔
      (U).map (homMk (reduction M)) ≫
        (derivedUnderlying (strings (M.algebras ⋙ cartierFibre (IB)))).hom =
      toOrdinary (q)
        (X := HomologicalComplex.extend
          ((cochains B).obj (strings M.algebras)) ComplexShape.embeddingUpNat)
        (derivedUnderlying (strings M.algebras)) ≫
          DerivedCategory.Q.map (ordinary (IB) M.algebras) := by
  rw [ha]
  exact (first_module_iff k M).trans (moduleTensor_iff_cochains k M)

end Marking

/-- Paper: Complete II.3.8.2.1, display (II.3.8.2.3), pp. 208–209.
The extended integral algebra, the prismatic middle algebra and the
site algebra of the crystalline structure sheaf are related by two
algebra equivalences. The first formula is in the cochain presentation
with its specified adjoint on the integral diagrams. -/
theorem scalar_site_pair :
    ∃ (a : Edge (X₁) (mid)) (b : Edge (mid) (site)),
      a.IsEquivalence ∧ b.IsEquivalence ∧
      (V).map (homMk b) ≫ (siteUnderlying p J.normalization f̂).hom =
        (middleUnderlying cmp).hom ≫ (second).hom ∧
      ∃ M : MarkedFamily p J.normalization f̂,
        homMk a = (toMarked k M).hom ≫ (firstAlgebra M).hom ∧
        (extAdj π).homEquiv _ _ ((source k M).inv ≫ (V).map (toMarked k M).hom) =
          (κ).inv ≫ (F).map (integralComparison k M).hom ≫ algebraProjection IB M.algebras ∧
        (V).map (homMk a) ≫ (middleUnderlying cmp).hom = (source k M).hom ≫ (first).hom := by
  obtain ⟨M⟩ := markedFamily_nonempty p J.normalization f̂
  obtain ⟨a, b, ha, hb, ea, wa, wb, _⟩ := scalar_site_at k M
  exact ⟨a, b, ha, hb, wb, M, ea, toMarked_adjoint k M, wa⟩

end Masullo.ADIV.PrimeComparison.CrystallineExtended
