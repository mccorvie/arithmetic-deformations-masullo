module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TestCategoryBridge

/-!
# The primewise comparison from the Adams pullback

Paper: Complete, Theorem II.3.7.1.2, pp. 202–204. Start at the
cohomology of the flat prismatic site of the Adams pullback. Use its
specified map to the totalization of all prism tests, then the evaluation
on strings of marked charts. The intervening identification of the Kan
extension cancels, with no uniqueness assumption about the isomorphisms.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "D" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))
local notation "P" => Functor.obj (prismaticSections (JointCompletion.structureMap J f)
  (JointCompletion.normalization J) p) (wholeSpace X)
local notation "T" => formerSectionsToTotal (JointCompletion.structureMap J f)
  (JointCompletion.normalization J) p
local notation "Rs" => restrictBase (JointCompletion.prism J) p

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The B-linear
equivalence with the totalization of the marked charts. -/
def adamsAlphaB [Smooth f] : D ≅ KpB f N k p J := by
  exact T ≪≫ @asIso _ _ _ _ ((total B).map (alphaAlgebra f N k p J))
    (alphaAlgebra_isIso f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The underlying
equivalence from prismatic cohomology of the Adams pullback to the
derived p-completion of the factorial-site object. The statement is
over Â after restriction of scalars and lifting universes. -/
def adamsAlpha [Smooth f] : (Rs).obj D ≅ (raise Â).obj (Kp f N k p) :=
  (Rs).mapIso (adamsAlphaB f N k p J) ≪≫ (KpUnderlying f N k p J).symm

/-- The comparison to the right Kan extension with the same
normalization as the chosen totalization map. -/
def adamsToSections : D ≅ P :=
  T ≪≫ (testTotal_exists f N p J).choose.symm

theorem adamsToSections_hom :
    (adamsToSections f N p J).hom = (T).hom ≫ (testTotal_exists f N p J).choose.inv := by
  rfl

/-- Going via the right Kan extension gives the original comparison
over B. This identity fixes the precise arrow, before forgetting scalars. -/
theorem adamsAlphaB_factor [Smooth f] :
    (adamsToSections f N p J).hom ≫ alphaB f N k p J =
      (adamsAlphaB f N k p J).hom := by
  unfold adamsToSections alphaB adamsAlphaB
  erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

theorem adamsAlpha_factor [Smooth f] :
    (Rs).map (adamsToSections f N p J).hom ≫ alpha f N k p J =
      (adamsAlpha f N k p J).hom := by
  unfold alpha adamsAlpha
  erw [← Category.assoc, ← Functor.map_comp, adamsAlphaB_factor]
  rfl

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. For any choice
of identification of the right Kan extension with the total test
complex, the two occurrences cancel. This concerns this intermediate
identification alone. -/
theorem adamsAlphaB_via_total [Smooth f]
    (e : P ≅ (total B).obj
      (replacement (PrismTest.rings (J.structureMap f) J.normalization p))) :
    ((T) ≪≫ e.symm).hom ≫ e.hom ≫ (total B).map (alphaAlgebra f N k p J) =
      (adamsAlphaB f N k p J).hom := by
  erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- The comparison on the Adams pullback carries the unit represented
by the total test complex to the marked total unit. -/
theorem adamsAlphaB_unit [Smooth f] :
    totalUnit (replacement (PrismTest.rings (J.structureMap f) J.normalization p)) ≫
        (T).inv ≫ (adamsAlphaB f N k p J).hom =
      totalUnit (KpAlgebra f N k p J) := by
  unfold adamsAlphaB
  erw [Iso.trans_hom, Iso.inv_hom_id_assoc]
  exact totalUnit_map (alphaAlgebra f N k p J)

/-- The same unit after descending to the actual Kₚ of the factorial site. -/
theorem adamsAlpha_unit [Smooth f] :
    degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
      (Rs).map
        (prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫
          (adamsToSections f N p J).inv) ≫ (adamsAlpha f N k p J).hom =
        (raise Â).map (KpUnit f N k p) := by
  rw [← adamsAlpha_factor]
  refine Eq.trans ?_ (alpha_multiplicative f N k p J).2.2.2.2.2
  apply congrArg (degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫ ·)
  erw [← Category.assoc, ← Functor.map_comp]
  erw [Category.assoc (prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X)),
    Iso.inv_hom_id, Category.comp_id]

end Masullo.ADIV.PrimewiseComparisonUncompleted
