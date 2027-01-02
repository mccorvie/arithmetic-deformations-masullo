module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Cech
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteAlgebra_Restrictions
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineComparisonOutright

/-!
# The second crystalline comparison arrow with site coefficients

Paper: Complete II.3.8.2.1, (II.3.8.2.3), pp. 208–209. Compose
evaluation on the completed PD diagrams with the comparison induced
by restriction to the actual crystalline thickenings. The two arrows
use the same middle algebra and the same underlying identification.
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

open Masullo.ADIV.SmallModel Masullo.ADIV.Interpolation.HodgeTateSpectral
open Prismatic.CrystallineFlatAlgebra CrystallineCoefficientAlgebras
open SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.SectionLimit
open CrystallineEvaluationAlgebra CrystallineScalarAlgebra
open scoped Simplicial
attribute [local instance] uliftCategory

open CrystallineSiteAlgebra

section

private theorem compose_site (R : Type) [CommRing R]
    {X Y Z : (TotalLoc.derivedAlgebras (CommRingCat.of R)).obj _⦋0⦌}
    (a : Edge X Y) (b : Edge Y Z) (ha : a.IsEquivalence) (hb : b.IsEquivalence)
    {D : DerivedCategory (ModuleCat.{1} R)}
    (e : (raise R).obj ((algebraToDerived (CommRingCat.of R)).obj (.mk Z)) ⟶ D)
    (u : (raise R).obj ((algebraToDerived (CommRingCat.of R)).obj (.mk Y)) ⟶ D)
    (w : (raise R).map ((algebraToDerived (CommRingCat.of R)).map (homMk b)) ≫ e = u) :
    ∃ c : Edge X Z, Nonempty (a.CompStruct b c) ∧ c.IsEquivalence ∧
      (raise R).map ((algebraToDerived (CommRingCat.of R)).map (homMk c)) ≫ e =
        (raise R).map ((algebraToDerived (CommRingCat.of R)).map (homMk a)) ≫ u := by
  have : Quasicategory (TotalLoc.derivedAlgebras (CommRingCat.of R)).obj :=
    (TotalLoc.derivedAlgebras (CommRingCat.of R)).property
  have ea := ha.isIso_homotopyCategoryHomMk
  have eb := hb.isIso_homotopyCategoryHomMk
  refine ⟨a.comp b, ⟨a.compStruct b⟩, ?_, ?_⟩
  · apply (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    rw [← homMk_comp_homMk (a.compStruct b)]
    infer_instance
  · rw [← homMk_comp_homMk (a.compStruct b), CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, w]

end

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

/-- Paper: Complete II.3.8.2.1, (II.3.8.2.3), pp. 208–209. The simultaneous
algebra comparison with the actual site at the right. The triangle
exhibits the second edge as the composite with restriction to the
crystalline thickenings. Both choices of integral source are allowed. -/
theorem crystalline_arrows_site_algebras :
    ∃ (M : MarkedFamily p J.normalization f̂) (K : InjectiveResolution M.fibreModules)
      (L : InjectiveResolution (MarkedFamily.completedModules p J.normalization f̂)),
    (∃ i : Edge (KpDerivedAlgebra f N k p J) (integralAlgebra M),
      i.IsEquivalence ∧ homMk i = (integralComparison k M).hom ∧
      (extAdj π).homEquiv _ _ (extendedUnderlying k M).inv =
        (κ).inv ≫ (F).map (homMk i) ≫ algebraProjection IB M.algebras) ∧
    ∃ (a : Edge (markedAlgebra M) (middleAlgebra cmp))
      (b : Edge (middleAlgebra cmp) (crystallineAlgebra p J.normalization f̂))
      (c : Edge (middleAlgebra cmp) (siteAlgebra p J.normalization f̂)),
      a.IsEquivalence ∧ b.IsEquivalence ∧
      homMk a = (firstAlgebra M).hom ∧ homMk b = crystallineEvaluation M ∧
      (raise S).map ((U).map (homMk a)) ≫ (middleUnderlying cmp).hom =
        (extendedUnderlying k M).hom ≫ (globalPrimewiseProjection p f N k J).hom ∧
      (raise S).map ((U).map (homMk b)) ≫ (crystallineUnderlying M K L).hom =
        (middleUnderlying cmp).hom ≫ (canonicalComparison p J.normalization f̂).hom ∧
      Nonempty (b.CompStruct (siteEdge p J.normalization f̂) c) ∧ c.IsEquivalence ∧
      (raise S).map ((U).map (homMk c)) ≫ (siteUnderlying p J.normalization f̂).hom =
        (middleUnderlying cmp).hom ≫ (canonicalComparison p J.normalization f̂).hom := by
  obtain ⟨M, K, L, i, a, b, ha, hb, ea, eb, wa, wb⟩ := crystalline_arrows_algebras f N p J k
  obtain ⟨c, t, hc, wc⟩ := compose_site S b (siteEdge p J.normalization f̂) hb
    (siteEdge_isEquivalence p J.normalization f̂) (siteUnderlying p J.normalization f̂).hom
    (crystallineUnderlying M K L).hom (siteEdge_underlying M K L)
  exact ⟨M, K, L, i, a, b, c, ha, hb, ea, eb, wa, wb, t, hc, wc.trans wb⟩

/-- Paper: Complete II.3.8.2.1, pp. 208–209. The named comparison from the
middle term to the crystalline structure sheaf is induced by an equivalence
of derived commutative algebras, with no auxiliary data as hypotheses. -/
theorem crystalline_second_site :
    ∃ c : Edge (middleAlgebra cmp) (siteAlgebra p J.normalization f̂),
      c.IsEquivalence ∧
      (raise S).map ((U).map (homMk c)) ≫ (siteUnderlying p J.normalization f̂).hom =
        (middleUnderlying cmp).hom ≫ (canonicalComparison p J.normalization f̂).hom := by
  obtain ⟨_, _, _, _, _, _, c, _, _, _, _, _, _, _, hc, wc⟩ :=
    crystalline_arrows_site_algebras f N p J AllOrders.Choice.primePower
  exact ⟨c, hc, wc⟩

end Masullo.ADIV.PrimeComparison.CanonicalComparison
