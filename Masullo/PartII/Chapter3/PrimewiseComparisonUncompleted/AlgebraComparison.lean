module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Equivalence
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.Adams

/-!
# The primewise comparison as an equivalence of derived commutative algebras

Paper: Complete Theorem II.3.7.1.2, pp. 202–204. The first part removes the universe lift from the
underlying equivalence: prismatic cohomology of the Adams pullback and the totalization on marked
charts descend to the derived category of `B`-modules in the universe of the scheme, and so does the
comparison. The descent is unique, since the universe lift is fully faithful.

The second part takes the base ring in `Type`, the universe of the quasicategory
`TotalLoc.derivedAlgebras B` of commutative algebras in the derived category of `B`. The cochains on
all prism tests and the cochains on the marked charts have small models there, with the products of
the given cochains. Evaluation on the marked charts is an equivalence of their derived algebras,
whose underlying map is the comparison of Theorem II.3.7.1.2.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.SmallModel
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Assembly

variable {C E : Type*} [Category* C] [Category* E]

private theorem comp_of_eq_inv {a b c d : C} {x : a ⟶ b} {y : b ⟶ c} {e : d ≅ c} {z : a ⟶ d}
    (h : z = x ≫ y ≫ e.inv) : z ≫ e.hom = x ≫ y := by
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem map_square (F : C ⥤ E) {a b c d : C} {x : a ⟶ b} {y : b ⟶ c} {z : a ⟶ d}
    {w : d ⟶ c} (h : x ≫ y = z ≫ w) : F.map x ≫ F.map y = F.map z ≫ F.map w := by
  rw [← F.map_comp, h, F.map_comp]

private theorem map_pre_inv (F : C ⥤ E) {x q : E} {y z w : C} (a : x ⟶ F.obj y) (u : y ⟶ z)
    (e : w ≅ z) (r : q ≅ F.obj w) :
    (a ≫ F.map (u ≫ e.inv) ≫ r.inv) ≫ r.hom ≫ F.map e.hom = a ≫ F.map u := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, Iso.inv_hom_id, Category.comp_id]

private theorem paste {a b c a' b' c' d : E} {x : a ⟶ b} {r : b ⟶ b'} {r' : a ⟶ a'} {x' : a' ⟶ b'}
    {y : b' ⟶ c'} {i : c' ⟶ d} {u : a' ⟶ c} {v : c ⟶ c'} (h : x ≫ r = r' ≫ x')
    (h' : x' ≫ y = u ≫ v) : x ≫ r ≫ y ≫ i = r' ≫ u ≫ v ≫ i := by
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc x', h', Category.assoc]

end Assembly

section Descent

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "D" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))
local notation "T" => formerSectionsToTotal (JointCompletion.structureMap J f)
  (JointCompletion.normalization J) p
local notation "Rs" => restrictBase (JointCompletion.prism J) p

/-- The comparison over `Â` is the restriction of scalars of the comparison over `B`. -/
theorem adamsAlpha_hom [Smooth f] :
    (adamsAlpha f N k p J).hom =
      (Rs).map (adamsAlphaB f N k p J).hom ≫ (KpUnderlying f N k p J).inv := by
  refine (adamsAlpha_factor f N k p J).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (KpUnderlying f N k p J).inv) ?_)
  exact ((Rs).map_comp _ _).symm.trans (congrArg (Rs).map (adamsAlphaB_factor f N k p J))

/-- The comparison over `B` is evaluation of prismatic cochains on the marked charts. -/
theorem adamsAlphaB_hom [Smooth f] :
    (adamsAlphaB f N k p J).hom = (T).hom ≫ (total B).map (alphaAlgebra f N k p J) := by
  let e := (testTotal_exists f N p J).choose
  refine (adamsAlphaB_via_total f N k p J e).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg ((T).hom ≫ ·) e.inv_hom_id).trans (Category.comp_id _))

/-- The totalization on the marked charts has cohomology in the universe of the scheme. -/
theorem KpB_small [Smooth f] : HasSmallCohomology (KpB f N k p J) :=
  (hasSmallCohomology_restrict (toCompletedBase J.prism p) _).mp
    (.of_iso (KpUnderlying f N k p J) (hasSmallCohomology_raise _))

include k in
/-- Prismatic cohomology of the Adams pullback lies in the universe of the scheme. -/
theorem RGammaDelta_small [Smooth f] : HasSmallCohomology D :=
  .of_iso (adamsAlphaB f N k p J).symm (KpB_small f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Prismatic cohomology of the Adams pullback as a
complex of `B`-modules in the universe of the scheme. -/
def RGammaDeltaSmall [Smooth f] : DerivedCategory (ModuleCat.{u} B) :=
  ((mem_essImage_raise _).mpr (RGammaDelta_small f N .primePower p J)).witness

/-- The universe lift of the small prismatic cohomology is the prismatic cohomology of the site. -/
def raiseRGammaDelta [Smooth f] : (raise B).obj (RGammaDeltaSmall f N p J) ≅ D :=
  ((mem_essImage_raise _).mpr (RGammaDelta_small f N .primePower p J)).getIso

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The complex `Kₚ` with its `B`-linear structure, in the
universe of the scheme. -/
def KpSmall [Smooth f] : DerivedCategory (ModuleCat.{u} B) :=
  ((mem_essImage_raise _).mpr (KpB_small f N k p J)).witness

/-- The universe lift of the small `B`-linear `Kₚ` is the totalization on the marked charts. -/
def raiseKp [Smooth f] : (raise B).obj (KpSmall f N k p J) ≅ KpB f N k p J :=
  ((mem_essImage_raise _).mpr (KpB_small f N k p J)).getIso

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c1. The comparison over `B`, in the derived
category of `B`-modules in the universe of the scheme. -/
def alphaSmall [Smooth f] : RGammaDeltaSmall f N p J ≅ KpSmall f N k p J :=
  (raiseFullyFaithful B).preimageIso
    (raiseRGammaDelta f N p J ≪≫ adamsAlphaB f N k p J ≪≫ (raiseKp f N k p J).symm)

/-- The universe lift of the small comparison is the comparison of the site. -/
theorem raise_alphaSmall [Smooth f] :
    (raise B).map (alphaSmall f N k p J).hom ≫ (raiseKp f N k p J).hom =
      (raiseRGammaDelta f N p J).hom ≫ (adamsAlphaB f N k p J).hom := by
  exact comp_of_eq_inv ((raiseFullyFaithful B).map_preimage _)

/-- The small comparison is the only map with the given universe lift. -/
theorem alphaSmall_unique [Smooth f] (g : RGammaDeltaSmall f N p J ⟶ KpSmall f N k p J)
    (h : (raise B).map g ≫ (raiseKp f N k p J).hom =
      (raiseRGammaDelta f N p J).hom ≫ (adamsAlphaB f N k p J).hom) :
    g = (alphaSmall f N k p J).hom :=
  (raise B).map_injective ((cancel_mono (raiseKp f N k p J).hom).mp
    (h.trans (raise_alphaSmall f N k p J).symm))

/-- Restriction of scalars along `Â → B` on derived categories in the universe of the scheme. -/
@[expose] def restrictSmall : DerivedCategory (ModuleCat.{u} B) ⥤ DerivedCategory (ModuleCat.{u} Â) :=
  (ModuleCat.restrictScalars.{u} (toCompletedBase J.prism p)).mapDerivedCategory

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Over `Â` the small `B`-linear complex is the derived
`p`-completion `Kₚ` of the cohomology of the uncompleted site, with no universe lift. -/
def KpSmallUnderlying [Smooth f] :
    (restrictSmall N p J).obj (KpSmall f N k p J) ≅ Kp f N k p :=
  (raiseFullyFaithful Â).preimageIso
    ((restrictRaise (toCompletedBase J.prism p)).app _ ≪≫ (Rs).mapIso (raiseKp f N k p J) ≪≫
      (KpUnderlying f N k p J).symm)

theorem raise_KpSmallUnderlying [Smooth f] :
    (raise Â).map (KpSmallUnderlying f N k p J).hom =
      (restrictRaise (toCompletedBase J.prism p)).hom.app _ ≫
        (Rs).map (raiseKp f N k p J).hom ≫ (KpUnderlying f N k p J).inv :=
  (raiseFullyFaithful Â).map_preimage _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c1. The equivalence from prismatic cohomology
of the Adams pullback to `Kₚ`, over `Â` and with no universe lift. -/
def adamsAlphaSmall [Smooth f] :
    (restrictSmall N p J).obj (RGammaDeltaSmall f N p J) ≅ Kp f N k p :=
  (restrictSmall N p J).mapIso (alphaSmall f N k p J) ≪≫ KpSmallUnderlying f N k p J

/-- The small comparison over the original base uses restriction of scalars on
the small B-linear comparison followed by the specified identification with Kₚ. -/
theorem adamsAlphaSmall_hom [Smooth f] :
    (adamsAlphaSmall f N k p J).hom =
      (restrictSmall N p J).map (alphaSmall f N k p J).hom ≫
        (KpSmallUnderlying f N k p J).hom := by
  unfold adamsAlphaSmall
  exact Iso.trans_hom _ _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c1. The universe lift of the small equivalence
is `adamsAlpha`. -/
theorem raise_adamsAlphaSmall [Smooth f] :
    (raise Â).map (adamsAlphaSmall f N k p J).hom =
      (restrictRaise (toCompletedBase J.prism p)).hom.app _ ≫
        (Rs).map (raiseRGammaDelta f N p J).hom ≫ (adamsAlpha f N k p J).hom := by
  have n := (restrictRaise (toCompletedBase J.prism p)).hom.naturality (alphaSmall f N k p J).hom
  refine ((raise Â).map_comp _ _).trans
    ((congrArg (_ ≫ ·) (raise_KpSmallUnderlying f N k p J)).trans ?_)
  refine (paste n (map_square (Rs) (raise_alphaSmall f N k p J))).trans ?_
  exact congrArg (fun t => _ ≫ _ ≫ t) (adamsAlpha_hom f N k p J).symm

/-- The unit of the prismatic cohomology of the Adams pullback over `Â`, in the universe of the
scheme. -/
def prismaticUnitSmall [Smooth f] :
    (DerivedCategory.singleFunctor (ModuleCat.{u} Â) 0).obj (ModuleCat.of Â Â) ⟶
      (restrictSmall N p J).obj (RGammaDeltaSmall f N p J) :=
  (raiseFullyFaithful Â).preimage (degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
    (Rs).map ((prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫
      (adamsToSections f N p J).inv) ≫ (raiseRGammaDelta f N p J).inv) ≫
    (restrictRaise (toCompletedBase J.prism p)).inv.app _)

/-- The small unit is characterised by its universe lift, the unit of the prismatic site. -/
theorem raise_prismaticUnitSmall [Smooth f] :
    (raise Â).map (prismaticUnitSmall f N p J) ≫
        (restrictRaise (toCompletedBase J.prism p)).hom.app _ ≫
          (Rs).map (raiseRGammaDelta f N p J).hom =
      degreeZeroBaseMap J.prism p (baseUnitMap J.prism p) ≫
        (Rs).map (prismaticUnit (J.structureMap f) J.normalization p (wholeSpace X) ≫
          (adamsToSections f N p J).inv) :=
  (congrArg (· ≫ _) ((raiseFullyFaithful Â).map_preimage _)).trans
    (map_pre_inv (Rs) _ _ _ ((restrictRaise (toCompletedBase J.prism p)).app _))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c1. The small equivalence carries the unit of
prismatic cohomology to the unit of `Kₚ`. -/
theorem adamsAlphaSmall_unit [Smooth f] :
    prismaticUnitSmall f N p J ≫ (adamsAlphaSmall f N k p J).hom = KpUnit f N k p := by
  apply (raise Â).map_injective
  refine ((raise Â).map_comp _ _).trans
    ((congrArg (_ ≫ ·) (raise_adamsAlphaSmall f N k p J)).trans ?_)
  refine Eq.trans ?_ (adamsAlpha_unit f N k p J)
  refine Eq.trans ?_ ((congrArg (· ≫ (adamsAlpha f N k p J).hom)
    (raise_prismaticUnitSmall f N p J)).trans (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Descent

section Algebra

attribute [local instance] uliftCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of (CompletedBase (JointCompletion.prism J) p)
local notation "D" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))
local notation "T" => formerSectionsToTotal (JointCompletion.structureMap J f)
  (JointCompletion.normalization J) p
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "𝒞" => replacement (PrismTest.rings (JointCompletion.structureMap J f)
  (JointCompletion.normalization J) p)

/-- The cochains on all prism tests have cohomology in the universe of the scheme. -/
theorem tests_small [Smooth f] : HasSmallCohomology ((total B).obj 𝒞) :=
  .of_iso (T) (RGammaDelta_small f N .primePower p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. A small cosimplicial subalgebra of the prismatic
cochains with the same totalization. -/
def prismaticModel [Smooth f] : Model 𝒞 := (model_nonempty (tests_small f N p J)).some

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. A small cosimplicial subalgebra of the cochains on the
marked charts with the same totalization. -/
def KpModel [Smooth f] : Model (KpAlgebra f N k p J) := (model_nonempty (KpB_small f N k p J)).some

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Prismatic cohomology of the Adams pullback as a
commutative algebra in the derived category of `B`, with the product of prismatic cochains. -/
@[expose] def prismaticAlgebra [Smooth f] : (TotalLoc.derivedAlgebras Bc).obj _⦋0⦌ :=
  derivedAlgebra (prismaticModel f N p J).alg

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. `Kₚ` as a commutative algebra in the derived category
of `B`, with the product of the completed Adams envelopes of the marked diagonals. -/
@[expose] def KpDerivedAlgebra [Smooth f] : (TotalLoc.derivedAlgebras Bc).obj _⦋0⦌ :=
  derivedAlgebra (KpModel f N k p J).alg

/-- The complex underlying the prismatic algebra is the cohomology of the flat prismatic site of the
Adams pullback. -/
def prismaticAlgebraUnderlying [Smooth f] :
    (raise B).obj ((algebraToDerived Bc).obj (.mk (prismaticAlgebra f N p J))) ≅ D :=
  modelUnderlying (prismaticModel f N p J) ≪≫ (T).symm

/-- The complex underlying the algebra `Kₚ` is the totalization on the marked charts. -/
def KpAlgebraUnderlying [Smooth f] :
    (raise B).obj ((algebraToDerived Bc).obj (.mk (KpDerivedAlgebra f N k p J))) ≅ KpB f N k p J :=
  modelUnderlying (KpModel f N k p J)

private theorem alphaDerived_exists [Smooth f] :
    ∃ E : Edge (prismaticAlgebra f N p J) (KpDerivedAlgebra f N k p J), E.IsEquivalence ∧
      (∃ (L : Model (KpAlgebra f N k p J)) (g : (prismaticModel f N p J).alg ⟶ L.alg)
        (h : (KpModel f N k p J).alg ⟶ L.alg),
        (lift B).map g ≫ L.map = (prismaticModel f N p J).map ≫ alphaAlgebra f N k p J ∧
        (lift B).map h ≫ L.map = (KpModel f N k p J).map ∧
        homMk E ≫ homMk (derivedMap h) = homMk (derivedMap g)) ∧
      (raise B).map ((algebraToDerived Bc).map (homMk E)) ≫
          (modelUnderlying (KpModel f N k p J)).hom =
        (modelUnderlying (prismaticModel f N p J)).hom ≫ (total B).map (alphaAlgebra f N k p J) :=
  exists_equivalence _ _ _ (alphaAlgebra_isIso f N k p J) (KpB_small f N k p J)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. The multiplicative comparison: an edge from
prismatic cohomology of the Adams pullback to `Kₚ` in the quasicategory of commutative algebras in the
derived category of `B`. -/
def alphaDerived [Smooth f] : Edge (prismaticAlgebra f N p J) (KpDerivedAlgebra f N k p J) :=
  (alphaDerived_exists f N k p J).choose

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. The multiplicative comparison is an
equivalence of derived commutative `B`-algebras. The scheme is smooth, and nothing else is assumed. -/
theorem alphaDerived_isEquivalence [Smooth f] : (alphaDerived f N k p J).IsEquivalence :=
  (alphaDerived_exists f N k p J).choose_spec.1

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–203. The multiplicative comparison is evaluation of
prismatic cochains on the marked charts: it is represented by the homomorphisms of cosimplicial
`B`-algebras `alphaAlgebra` on the small models. -/
theorem alphaDerived_evaluation [Smooth f] :
    ∃ (L : Model (KpAlgebra f N k p J)) (g : (prismaticModel f N p J).alg ⟶ L.alg)
      (h : (KpModel f N k p J).alg ⟶ L.alg),
      (lift B).map g ≫ L.map = (prismaticModel f N p J).map ≫ alphaAlgebra f N k p J ∧
      (lift B).map h ≫ L.map = (KpModel f N k p J).map ∧
      homMk (alphaDerived f N k p J) ≫ homMk (derivedMap h) = homMk (derivedMap g) :=
  (alphaDerived_exists f N k p J).choose_spec.2.1

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. Forgetting the multiplication, the
comparison of algebras is the comparison `adamsAlphaB` over `B`. -/
theorem alphaDerived_underlying [Smooth f] :
    (raise B).map ((algebraToDerived Bc).map (homMk (alphaDerived f N k p J))) ≫
        (KpAlgebraUnderlying f N k p J).hom =
      (prismaticAlgebraUnderlying f N p J).hom ≫ (adamsAlphaB f N k p J).hom := by
  refine (alphaDerived_exists f N k p J).choose_spec.2.2.trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (adamsAlphaB_hom f N k p J).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) ((T).inv_hom_id_assoc _).symm

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c1 and c2. After restriction of scalars to `Â`
the comparison of algebras is the comparison `adamsAlpha` with `Kₚ` of the uncompleted site. -/
theorem alphaDerived_restrict [Smooth f] :
    (Rs).map ((raise B).map ((algebraToDerived Bc).map (homMk (alphaDerived f N k p J)))) ≫
        (Rs).map (KpAlgebraUnderlying f N k p J).hom ≫ (KpUnderlying f N k p J).inv =
      (Rs).map (prismaticAlgebraUnderlying f N p J).hom ≫ (adamsAlpha f N k p J).hom := by
  have h := map_square (Rs) (alphaDerived_underlying f N k p J)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (adamsAlpha_hom f N k p J).symm

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c1 and c2. Through the identification of the
Adams pullback with the sections of the prismatic site of `X`, the comparison of algebras is `alpha`,
the equivalence which proves `primewise_comparison_exists`. -/
theorem alphaDerived_sections [Smooth f] :
    (Rs).map ((raise B).map ((algebraToDerived Bc).map (homMk (alphaDerived f N k p J)))) ≫
        (Rs).map (KpAlgebraUnderlying f N k p J).hom ≫ (KpUnderlying f N k p J).inv =
      (Rs).map (prismaticAlgebraUnderlying f N p J).hom ≫
        (Rs).map (adamsToSections f N p J).hom ≫ alpha f N k p J :=
  (alphaDerived_restrict f N k p J).trans
    (congrArg (_ ≫ ·) (adamsAlpha_factor f N k p J).symm)

/-- The complex underlying the prismatic algebra, in the universe of the scheme. -/
def prismaticAlgebraSmall [Smooth f] :
    (algebraToDerived Bc).obj (.mk (prismaticAlgebra f N p J)) ≅ RGammaDeltaSmall f N p J :=
  (raiseFullyFaithful B).preimageIso
    (prismaticAlgebraUnderlying f N p J ≪≫ (raiseRGammaDelta f N p J).symm)

theorem raise_prismaticAlgebraSmall [Smooth f] :
    (raise B).map (prismaticAlgebraSmall f N p J).hom ≫ (raiseRGammaDelta f N p J).hom =
      (prismaticAlgebraUnderlying f N p J).hom :=
  (Iso.eq_comp_inv _).mp ((raiseFullyFaithful B).map_preimage _)

/-- The complex underlying the algebra `Kₚ`, in the universe of the scheme. -/
def KpAlgebraSmall [Smooth f] :
    (algebraToDerived Bc).obj (.mk (KpDerivedAlgebra f N k p J)) ≅ KpSmall f N k p J :=
  (raiseFullyFaithful B).preimageIso
    (KpAlgebraUnderlying f N k p J ≪≫ (raiseKp f N k p J).symm)

theorem raise_KpAlgebraSmall [Smooth f] :
    (raise B).map (KpAlgebraSmall f N k p J).hom ≫ (raiseKp f N k p J).hom =
      (KpAlgebraUnderlying f N k p J).hom :=
  (Iso.eq_comp_inv _).mp ((raiseFullyFaithful B).map_preimage _)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c1 and c2. The functor to `D(B)` takes the
comparison of algebras to the comparison of complexes, in the universe of the scheme. -/
theorem alphaDerived_small [Smooth f] :
    (algebraToDerived Bc).map (homMk (alphaDerived f N k p J)) ≫ (KpAlgebraSmall f N k p J).hom =
      (prismaticAlgebraSmall f N p J).hom ≫ (alphaSmall f N k p J).hom := by
  apply (raise B).map_injective
  refine (cancel_mono (raiseKp f N k p J).hom).mp ?_
  refine Eq.trans (congrArg (· ≫ _) ((raise B).map_comp _ _)) ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) ((raise B).map_comp _ _)).symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (_ ≫ ·) (raise_KpAlgebraSmall f N k p J)).trans ?_
  refine (alphaDerived_underlying f N k p J).trans (Eq.trans ?_
    (congrArg (_ ≫ ·) (raise_alphaSmall f N k p J)).symm)
  refine (congrArg (· ≫ _) (raise_prismaticAlgebraSmall f N p J)).symm.trans ?_
  exact Category.assoc _ _ _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c1 and c2. Over `Â` the comparison of algebras
is the equivalence with `Kₚ`, with no universe lift. -/
theorem alphaDerived_restrictSmall [Smooth f] :
    (restrictSmall N p J).map ((algebraToDerived Bc).map (homMk (alphaDerived f N k p J))) ≫
        (restrictSmall N p J).map (KpAlgebraSmall f N k p J).hom ≫ (KpSmallUnderlying f N k p J).hom =
      (restrictSmall N p J).map (prismaticAlgebraSmall f N p J).hom ≫
        (adamsAlphaSmall f N k p J).hom := by
  have h := map_square (restrictSmall N p J) (alphaDerived_small f N k p J)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact Category.assoc _ _ _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Prismatic cohomology is, as an algebra, the limit of
the discrete algebras of cochains of all levels. -/
theorem prismaticAlgebra_isLimit [Smooth f] :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Bc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Bc (prismaticModel f N p J).alg ∧ IsLimitCone c ∧
        apex c = prismaticAlgebra f N p J :=
  derivedAlgebra_isLimit _

/-- Paper: Complete Theorem II.3.7.1.2, p. 203. `Kₚ` is, as an algebra, the totalization of the
discrete algebras of cochains on the marked charts. -/
theorem KpDerivedAlgebra_isLimit [Smooth f] :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Bc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Bc (KpModel f N k p J).alg ∧ IsLimitCone c ∧
        apex c = KpDerivedAlgebra f N k p J :=
  derivedAlgebra_isLimit _

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clause c2. The comparison holds for every choice of
small models of the two cosimplicial algebras. With `model_independent` this shows that the choices
in `prismaticAlgebra` and `KpDerivedAlgebra` do not matter. -/
theorem alphaDerived_models [Smooth f] (M : Model 𝒞) (M' : Model (KpAlgebra f N k p J)) :
    ∃ E : Edge (derivedAlgebra M.alg) (derivedAlgebra M'.alg), E.IsEquivalence ∧
      (raise B).map ((algebraToDerived Bc).map (homMk E)) ≫ (modelUnderlying M').hom =
        ((modelUnderlying M).hom ≫ (T).inv) ≫ (adamsAlphaB f N k p J).hom := by
  obtain ⟨E, hE, -, h⟩ :=
    exists_equivalence M M' _ (alphaAlgebra_isIso f N k p J) (KpB_small f N k p J)
  refine ⟨E, hE, h.trans ?_⟩
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (adamsAlphaB_hom f N k p J).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) ((T).inv_hom_id_assoc _).symm

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, clauses c1 and c2. For every smooth `X` there is an
equivalence `RΓ_Δ(X_p^(1)/B) ≃ Kₚ(X)` of commutative algebras in the derived category of `B`. Its
underlying map in `D(B)` is `alphaSmall`. Over `Â` this gives the equivalence with the derived
`p`-completion of the cohomology of the uncompleted site, and it carries the prismatic unit to the
unit of `Kₚ`. No level of either cosimplicial algebra is assumed flat, and there is no
`I`-crystalline assumption.

Deviation: the base ring lies in `Type`, since `TotalLoc.derivedAlgebras` is defined there. The
algebra structure on `Kₚ(X)` is that of the totalization of the completed Adams envelopes, which is
how (II.3.7.1.8) defines the map of algebras; its complex is identified with that of the site by
`KpSmallUnderlying`. -/
theorem primewise_algebra_comparison [Smooth f] :
    ∃ E : Edge (prismaticAlgebra f N p J) (KpDerivedAlgebra f N k p J), E.IsEquivalence ∧
      (algebraToDerived Bc).map (homMk E) ≫ (KpAlgebraSmall f N k p J).hom =
        (prismaticAlgebraSmall f N p J).hom ≫ (alphaSmall f N k p J).hom ∧
      (restrictSmall N p J).map ((algebraToDerived Bc).map (homMk E)) ≫
          (restrictSmall N p J).map (KpAlgebraSmall f N k p J).hom ≫
            (KpSmallUnderlying f N k p J).hom =
        (restrictSmall N p J).map (prismaticAlgebraSmall f N p J).hom ≫
          (adamsAlphaSmall f N k p J).hom ∧
      prismaticUnitSmall f N p J ≫ (adamsAlphaSmall f N k p J).hom = KpUnit f N k p :=
  ⟨alphaDerived f N k p J, alphaDerived_isEquivalence f N k p J, alphaDerived_small f N k p J,
    alphaDerived_restrictSmall f N k p J, adamsAlphaSmall_unit f N k p J⟩

/-- Underlying identification before comparison with the flat-site sections. -/
theorem prismaticAlgebraUnderlying_total [Smooth f] :
    (prismaticAlgebraUnderlying f N p J).hom ≫ (T).hom =
      (modelUnderlying (prismaticModel f N p J)).hom := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (T).inv_hom_id).trans (Category.comp_id _))

/-- The underlying map for the algebra of the completed marked envelopes. -/
theorem KpAlgebraUnderlying_total [Smooth f] :
    (KpAlgebraUnderlying f N k p J).hom = (modelUnderlying (KpModel f N k p J)).hom := by
  unfold KpAlgebraUnderlying
  rfl

end Algebra

end Masullo.ADIV.PrimewiseComparisonUncompleted
