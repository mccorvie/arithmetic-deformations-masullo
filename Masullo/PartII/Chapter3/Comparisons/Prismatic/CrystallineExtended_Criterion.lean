module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended_Marked

/-!
# Comparing the two underlying tensor identifications

Paper: Complete II.3.8.2.1, pp. 208–209. One comparison is defined
uniformly for all algebras using the K-flat replacement. The other is
defined on regular presentations by the class map on cochains. Here
we reduce agreement at the integral source to an explicit equation of
maps of complexes in the derived category.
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

open AlgebraScalar

section Tests
variable {C D : Type*} [Category* C] [Category* D]

private theorem natural_test {P Q : C ⥤ D} (a : P ⟶ Q)
    {x y : C} (i : x ≅ y) {z : D} (j : P.obj x ≅ z) (t : P.obj y ⟶ Q.obj y) :
    j.inv ≫ a.app x = ((j.inv ≫ P.map i.hom) ≫ t) ≫ Q.map i.inv ↔ a.app y = t := by
  rw [← cancel_mono (Q.map i.hom), Category.assoc j.inv, ← a.naturality,
    Category.assoc _ (Q.map i.inv), ← Q.map_comp, Iso.inv_hom_id, Q.map_id,
    Category.comp_id, ← Category.assoc, cancel_epi]

private theorem adjoint_test {P : C ⥤ D} {Q : D ⥤ C} (a : P ⊣ Q)
    {x : C} {y z : D} (u v : P.obj x ⟶ y) (e : y ≅ z)
    {g : x ⟶ Q.obj z} (h : a.homEquiv _ _ (v ≫ e.hom) = g) :
    u = v ↔ a.homEquiv _ _ (u ≫ e.hom) = g := by
  rw [← h, Equiv.apply_eq_iff_eq, cancel_mono]

end Tests
variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] {N : AllOrders.Normalized G}
  {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}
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
local notation "fam" => MarkedFamily p (JointCompletion.normalization J) f̂

local notation "Y₀" => HomotopyCategory.mk (X₀)
local notation "Y₁" => HomotopyCategory.mk (X₁)

/-- Smallness of the scalar extension of the integral object for all the
bases in the statement, including both choices of fraction. -/
theorem tensor_kp_isIso (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
    (N : AllOrders.Normalized G) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
    (k : AllOrders.Choice) :
    IsIso ((tensor (Ideal.Quotient.mk (Ideal.map (toCompletedBase J.prism p) J.prism.I))).app
      (.mk (KpDerivedAlgebra f N k p J))) := by
  obtain ⟨M⟩ := markedFamily_nonempty p J.normalization (J.structureMap f)
  exact tensor_isIso _ _ ((ext (crystallineProjection p J.normalization)).mapIso
    ((algebraToDerived (CommRingCat.of (CompletedBase J.prism p)) ⋙
      raise (CompletedBase J.prism p)).mapIso (integralComparison k M)) ≪≫ markedTensor M)

/-- The identification obtained from the module functor alone. -/
@[expose] def moduleTensor :
    (ext π).obj (KpB f N k p J) ≅ (V).obj (Y₁) :=
  (ext π).mapIso (κ).symm ≪≫ @asIso _ _ _ _ ((tensor (q)).app (Y₀))
    (tensor_kp_isIso f N p J k)

variable (M : MarkedFamily p J.normalization (J.structureMap f))

/-- Functoriality across the integral comparison cancels the choice of
integral presentation from this test. -/
theorem source_iff :
    (moduleTensor (f := f) (J := J) (p := p) k).hom = (source k M).inv ↔
      (tensor (q)).app (.mk (integralAlgebra M)) = (cochainTensor M).hom :=
  natural_test (tensor (q)) (integralComparison k M) ((ext π).mapIso (κ)) (cochainTensor M).hom

/-- A necessary and sufficient condition stated solely at the string
algebra, with the specified projection and the actual reduction edge. -/
theorem source_iff_adjoint :
    (moduleTensor (f := f) (J := J) (p := p) k).hom = (source k M).inv ↔
      (extAdj π).homEquiv _ _ ((tensor (q)).app (.mk (integralAlgebra M)) ≫
        (V).map (homMk (reduction M))) = algebraProjection IB M.algebras := by
  erw [source_iff k M, reduction_hom M]
  have h := reduction_adjoint M
  erw [reduction_hom M] at h
  exact adjoint_test (extAdj π) _ (cochainTensor M).hom ((V).mapIso (reductionIso M)) h

/-- The very same test detects equality of the full Kp adjunction formula
for the identification obtained independently of any marking. -/
theorem moduleTensor_adjoint_iff :
    (extAdj π).homEquiv _ _ ((moduleTensor (f := f) (J := J) (p := p) k).hom ≫
        (V).map (toMarked k M).hom) =
      (κ).inv ≫ (F).map (integralComparison k M).hom ≫ algebraProjection IB M.algebras ↔
    (extAdj π).homEquiv _ _ ((tensor (q)).app (.mk (integralAlgebra M)) ≫
        (V).map (homMk (reduction M))) = algebraProjection IB M.algebras :=
  (adjoint_test (extAdj π) (moduleTensor (f := f) (J := J) (p := p) k).hom (source k M).inv
    ((V).mapIso (toMarked k M)) (toMarked_adjoint k M)).symm.trans (source_iff_adjoint k M)

end Masullo.ADIV.PrimeComparison.CrystallineExtended
