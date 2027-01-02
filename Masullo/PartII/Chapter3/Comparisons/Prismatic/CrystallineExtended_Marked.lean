module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended_Presentation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineComparisonOutright

/-!
# Derived extension from the integral algebra to each marking

Paper: Complete II.3.8.2.1, pp. 208–209. Extend the integral comparison
and compose with the map induced by the quotient diagram. All markings
now have the same source in the quasicategory of algebras over the quotient.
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

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f] {N : AllOrders.Normalized G}
  {p : Nat.Primes} [Fact p.val.Prime] {J : JointCompletion N}
  (k : AllOrders.Choice) (M : MarkedFamily p J.normalization (J.structureMap f))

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

/-- Reduction on the actual integral algebra of a marking. -/
@[expose] def reduction : Edge ((ex).app _ (integralAlgebra M)) (markedAlgebra M) :=
  (atStrings_edge (IB) M.algebras (marked_kernel M)).choose

theorem reduction_equiv : (reduction M).IsEquivalence :=
  (atStrings_edge (IB) M.algebras (marked_kernel M)).choose_spec.1

/-- The isomorphism in the homotopy category represented by reduction. -/
@[expose] def reductionIso :
    HomotopyCategory.mk ((ex).app _ (integralAlgebra M)) ≅ .mk (markedAlgebra M) :=
  atStrings (IB) M.algebras (marked_kernel M)

theorem reduction_hom : homMk (reduction M) = (reductionIso M).hom :=
  (atStrings_edge (IB) M.algebras (marked_kernel M)).choose_spec.2

/-- The common source of the marked algebra comparisons is obtained
by applying the algebra functor to the integral Kp object. -/
@[expose] def toMarked : HomotopyCategory.mk (X₁) ≅ .mk (markedAlgebra M) :=
  (mapHomotopyCategory (ex)).mapIso (integralComparison k M) ≪≫ reductionIso M

/-- Paper: Complete (II.3.8.2.3), p. 208. The comparison is the actual
composite of the extended integral edge with the quotient edge. -/
theorem toMarked_edge :
    ∃ (i : Edge (X₀) (integralAlgebra M)) (a : Edge (X₁) (markedAlgebra M)),
      i.IsEquivalence ∧ homMk i = (integralComparison k M).hom ∧
      a.IsEquivalence ∧ homMk a = (toMarked k M).hom ∧
      Nonempty ((i.map (ex)).CompStruct (reduction M) a) ∧
      (extAdj π).homEquiv _ _ (extendedUnderlying k M).inv =
        (κ).inv ≫ (F).map (homMk i) ≫ algebraProjection IB M.algebras := by
  have := (TotalLoc.derivedAlgebras (CommRingCat.of S)).property
  obtain ⟨i, hi, ei, hf⟩ := integralComparison_edge k M
  let a := (i.map (ex)).comp (reduction M)
  have ha : homMk a = (toMarked k M).hom := by
    rw [← homMk_comp_homMk (Edge.compStruct _ _), ← mapHomotopyCategory_map_homMk, ei,
      reduction_hom M]
    rfl
  exact ⟨i, a, hi, ei, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk a).mpr
    (by rw [ha]; infer_instance), ha, ⟨Edge.compStruct _ _⟩, hf⟩

/-- Change of marking through the common source. -/
@[expose] def changeMarking (M₂ : MarkedFamily p J.normalization (J.structureMap f)) :
    HomotopyCategory.mk (markedAlgebra M) ≅ .mk (markedAlgebra M₂) :=
  (toMarked k M).symm ≪≫ toMarked k M₂

theorem toMarked_change (M₂ : MarkedFamily p J.normalization (J.structureMap f)) :
    (toMarked k M).hom ≫ (changeMarking k M M₂).hom = (toMarked k M₂).hom :=
  Iso.hom_inv_id_assoc _ _

theorem changeMarking_trans (M₂ M₃ : MarkedFamily p J.normalization (J.structureMap f)) :
    (changeMarking k M M₂).hom ≫ (changeMarking k M₂ M₃).hom = (changeMarking k M M₃).hom := by
  apply (cancel_epi (toMarked k M).hom).mp
  rw [← Category.assoc, toMarked_change, toMarked_change, toMarked_change]

/-- The tensor presentation supplied by the cochain model of this marking.
This is an identification of underlying modules, made after constructing
the comparison in the category of algebras. -/
@[expose] def cochainTensor :
    (ext π).obj ((F).obj (.mk (integralAlgebra M))) ≅
      (V).obj (.mk ((ex).app _ (integralAlgebra M))) :=
  (presentation (IB) _).app ⟨M.algebras, marked_kernel M⟩

theorem cochainTensor_reduction :
    (cochainTensor M).hom ≫ (V).map (homMk (reduction M)) = (markedTensor M).hom := by
  rw [reduction_hom M]
  exact NatTrans.congr_app (presentation_comp (IB) _) ⟨M.algebras, marked_kernel M⟩

/-- The map between the integral and quotient string models is the adjoint
of the projection on the actual string cochains in this presentation. -/
theorem reduction_adjoint :
    (extAdj π).homEquiv _ _ ((cochainTensor M).hom ≫ (V).map (homMk (reduction M))) =
      algebraProjection IB M.algebras := by
  rw [cochainTensor_reduction M]
  exact markedTensor_adjoint M

/-- The source read using the cochain presentation of the marking. -/
@[expose] def source :
    (V).obj (.mk (X₁)) ≅ (ext π).obj (KpB f N k p J) :=
  (V).mapIso ((mapHomotopyCategory (ex)).mapIso (integralComparison k M)) ≪≫
    (cochainTensor M).symm ≪≫
      ((ext π).mapIso ((F).mapIso (integralComparison k M))).symm ≪≫ (ext π).mapIso (κ)

theorem source_toMarked :
    (source k M).inv ≫ (V).map (toMarked k M).hom = (extendedUnderlying k M).inv := by
  let i := (mapHomotopyCategory (ex)).mapIso (integralComparison k M)
  let j := (ext π).map (κ).inv ≫ (ext π).map ((F).map (integralComparison k M).hom)
  have h : (cochainTensor M).hom ≫ (V).map (reductionIso M).hom = (markedTensor M).hom :=
    (congrArg (fun x => (cochainTensor M).hom ≫ (V).map x) (reduction_hom M).symm).trans
      (cochainTensor_reduction M)
  change ((j ≫ (cochainTensor M).hom) ≫ ((V).mapIso i).inv) ≫
    (V).map (i.hom ≫ (reductionIso M).hom) = j ≫ (markedTensor M).hom
  erw [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, h]

/-- Paper: Complete II.3.8.2.1, p. 208. The underlying map of the
algebra equivalence in the marked cochain presentation. -/
theorem toMarked_adjoint :
    (extAdj π).homEquiv _ _ ((source k M).inv ≫ (V).map (toMarked k M).hom) =
      (κ).inv ≫ (F).map (integralComparison k M).hom ≫ algebraProjection IB M.algebras := by
  obtain ⟨i, _, hi, h⟩ := integralComparison_edge k M
  rw [hi] at h
  exact (congrArg ((extAdj π).homEquiv _ _) (source_toMarked k M)).trans h

end Masullo.ADIV.PrimeComparison.CrystallineExtended
