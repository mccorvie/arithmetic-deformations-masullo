module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineExtended_Complex

/-!
# The two comparison arrows with source the extended integral algebra

Paper: Complete II.3.8.2.1, pp. 208–209, (II.3.8.2.3).
The left endpoint is independent of markings and resolutions. We retain
the marked cochain presentation for the formulas on underlying complexes.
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
local notation "crys" => crystallineAlgebra p (JointCompletion.normalization J) f̂
local notation "first" => globalPrimewiseProjection p f N k J
local notation "second" => canonicalComparison p (JointCompletion.normalization J) f̂

section Marking

variable {f N p J}

private theorem source_formula {C : Type*} [Category* C] {a b c : C}
    (i : a ≅ c) (j : b ≅ c) (g : a ⟶ b) (h : i.inv ≫ g = j.inv) :
    g ≫ j.hom = i.hom := by
  apply (cancel_epi i.inv).mp
  rw [← Category.assoc, h, Iso.inv_hom_id, Iso.inv_hom_id]

theorem source_hom (M : MarkedFamily p J.normalization (J.structureMap f)) :
    (V).map (toMarked k M).hom ≫ (extendedUnderlying k M).hom = (source k M).hom :=
  source_formula (source k M) (extendedUnderlying k M) _ (source_toMarked k M)

/-- The first composite has the given underlying map in the cochain
presentation of the extended source. -/
theorem first_formula (M : MarkedFamily p J.normalization (J.structureMap f)) :
    (V).map ((toMarked k M).hom ≫ (firstAlgebra M).hom) ≫ (middleUnderlying cmp).hom =
      (source k M).hom ≫ (first).hom := by
  erw [Functor.map_comp, Category.assoc]
  exact (congrArg ((V).map (toMarked k M).hom ≫ ·) (firstAlgebra_underlying k M)).trans
    ((Category.assoc ((V).map (toMarked k M).hom) (extendedUnderlying k M).hom (first).hom).symm.trans
      (congrArg (· ≫ (first).hom) (source_hom k M)))

private theorem compare_formula {C : Type*} [Category* C] {a b c : C}
    (u : a ≅ b) (v : b ≅ a) (w : a ≅ c) (m : b ⟶ c) (h : m = v.hom ≫ w.hom) :
    u.hom ≫ m = w.hom ↔ u.hom = v.inv := by
  rw [h]
  constructor
  · intro e
    apply (cancel_mono (v.hom ≫ w.hom)).mp
    rw [e, Iso.inv_hom_id_assoc]
  · intro e
    rw [e, Iso.inv_hom_id_assoc]

/-- Exact criterion for using the identification from the module functor
alone in the first formula. See also `moduleTensor_iff_cochains`. -/
theorem first_module_iff (M : MarkedFamily p J.normalization (J.structureMap f)) :
    (moduleTensor (f := f) (J := J) (p := p) k).hom ≫
        (V).map ((toMarked k M).hom ≫ (firstAlgebra M).hom) ≫ (middleUnderlying cmp).hom =
      (first).hom ↔
      (moduleTensor (f := f) (J := J) (p := p) k).hom = (source k M).inv :=
  compare_formula (moduleTensor (f := f) (J := J) (p := p) k) (source k M) (first) _
    (first_formula k M)

/-- Paper: Complete (II.3.8.2.3), p. 208. Both edges for any marking,
including the triangle exhibiting the first as a composite. -/
theorem pair (M : MarkedFamily p J.normalization (J.structureMap f))
    (K : InjectiveResolution M.fibreModules)
    (L : InjectiveResolution (MarkedFamily.completedModules p J.normalization f̂)) :
    ∃ (a : Edge (X₁) (mid)) (b : Edge (mid) (crys)),
      a.IsEquivalence ∧ b.IsEquivalence ∧
      homMk a = (toMarked k M).hom ≫ (firstAlgebra M).hom ∧ homMk b = crystallineEvaluation M ∧
      (V).map (homMk a) ≫ (middleUnderlying cmp).hom =
        (source k M).hom ≫ (first).hom ∧
      (V).map (homMk b) ≫ (crystallineUnderlying M K L).hom =
        (middleUnderlying cmp).hom ≫ (second).hom ∧
      ∃ (c : Edge (X₁) (markedAlgebra M)) (d : Edge (markedAlgebra M) (mid)),
        c.IsEquivalence ∧ d.IsEquivalence ∧
        homMk c = (toMarked k M).hom ∧ homMk d = (firstAlgebra M).hom ∧
        Nonempty (c.CompStruct d a) := by
  have := (TotalLoc.derivedAlgebras (CommRingCat.of S)).property
  obtain ⟨_, c, _, _, hc, ec, _⟩ := toMarked_edge k M
  obtain ⟨d, b, hd, hb, ed, eb, _, gb⟩ := comparison_pair_algebras k M K L
  let a := c.comp d
  have e : homMk a = homMk c ≫ homMk d := (homMk_comp_homMk (c.compStruct d)).symm
  have ha : a.IsEquivalence := by
    apply (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk a).mpr
    rw [e, ec, ed]
    infer_instance
  refine ⟨a, b, ha, hb, by rw [e, ec, ed], eb, ?_, gb, c, d, hc, hd, ec, ed, ⟨c.compStruct d⟩⟩
  rw [e, ec, ed]
  exact first_formula k M

end Marking

/-- Paper: Complete II.3.8.2.1, pp. 208–209. No marking or resolution
is required to obtain the first algebra equivalence. -/
theorem first_equivalence :
    ∃ a : Edge (X₁) (mid), a.IsEquivalence ∧
      ∃ M : MarkedFamily p J.normalization f̂,
        homMk a = (toMarked k M).hom ≫ (firstAlgebra M).hom ∧
        (V).map (homMk a) ≫ (middleUnderlying cmp).hom =
          (source k M).hom ≫ (first).hom := by
  obtain ⟨M⟩ := markedFamily_nonempty p J.normalization f̂
  obtain ⟨a, _, ha, _, ea, _, ga, _⟩ :=
    pair k M (InjectiveResolution.of _) (InjectiveResolution.of _)
  exact ⟨a, ha, M, ea, ga⟩

/-- Paper: Complete II.3.8.2.1, pp. 208–209. Both comparison edges from
the actual extended algebra. The same cochain presentations give the
adjunction formula for the marked comparison and the two named maps.
The second edge retains its original target and homotopy class. -/
theorem crystalline_arrows :
    ∃ (a : Edge (X₁) (mid)) (b : Edge (mid) (crys)),
      a.IsEquivalence ∧ b.IsEquivalence ∧
      ∃ (M : MarkedFamily p J.normalization f̂) (K : InjectiveResolution M.fibreModules)
        (L : InjectiveResolution (MarkedFamily.completedModules p J.normalization f̂)),
        homMk a = (toMarked k M).hom ≫ (firstAlgebra M).hom ∧ homMk b = crystallineEvaluation M ∧
        (extAdj π).homEquiv _ _ ((source k M).inv ≫ (V).map (toMarked k M).hom) =
          (κ).inv ≫ (F).map (integralComparison k M).hom ≫ algebraProjection IB M.algebras ∧
        (V).map (homMk a) ≫ (middleUnderlying cmp).hom =
          (source k M).hom ≫ (first).hom ∧
        (V).map (homMk b) ≫ (crystallineUnderlying M K L).hom =
          (middleUnderlying cmp).hom ≫ (second).hom := by
  obtain ⟨M⟩ := markedFamily_nonempty p J.normalization f̂
  let K : InjectiveResolution M.fibreModules := InjectiveResolution.of _
  let L : InjectiveResolution (MarkedFamily.completedModules p J.normalization f̂) :=
    InjectiveResolution.of _
  obtain ⟨a, b, ha, hb, ea, eb, ga, gb, _⟩ := pair k M K L
  exact ⟨a, b, ha, hb, M, K, L, ea, eb, toMarked_adjoint k M, ga, gb⟩

end Masullo.ADIV.PrimeComparison.CrystallineExtended
