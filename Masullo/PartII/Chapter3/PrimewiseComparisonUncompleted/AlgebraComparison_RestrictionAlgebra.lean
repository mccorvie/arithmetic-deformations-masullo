module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Restriction
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Homotopy
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Restriction

/-!
# The algebra comparison commutes with étale restriction

Paper: Complete Theorem II.3.7.1.2, pp. 202–204. Both vertical arrows
are obtained by restricting cosimplicial cochains. Naturality holds in
the homotopy category of derived commutative algebras over B.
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
open Masullo.ADIV.PrimeComparison.Prismatic AdamsPullback Masullo.ADIV.SmallModel
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
attribute [local instance] uliftCategory

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{0}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice)
  (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "P₀" => completedBP p (JointCompletion.normalization J)
local notation "Â" => AdicCompletion (AllOrders.Prism.I G) A
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "TC" => total (CompletedBase (JointCompletion.prism J) p)
local notation "d" => deltaPullback P₀ (overMap π f N p J)


local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "M(" g ")" => markedCharts g N k p J

local notation "Bc" => CommRingCat.of (CompletedBase (JointCompletion.prism J) p)
local notation "Pr(" g ")" => prismaticModel g N p J
local notation "K(" g ")" => KpModel g N k p J
local notation "PM(" g ")" => HomotopyCategory.mk (prismaticAlgebra g N p J)
local notation "KM(" g ")" => HomotopyCategory.mk (KpDerivedAlgebra g N k p J)

/-- Evaluation of a prismatic cochain on all the restricted tests. -/
def prismaticAlgebraRestriction [Smooth f] : PM(f) ⟶ PM(π ≫ f) :=
  (Model.represents_exists Pr(f) Pr(π ≫ f) (restrictTests π f N p J)
    (tests_small (π ≫ f) N p J)).choose

theorem prismaticAlgebraRestriction_represents [Smooth f] :
    Model.Represents Pr(f) Pr(π ≫ f) (restrictTests π f N p J)
      (prismaticAlgebraRestriction π f N p J) :=
  (Model.represents_exists _ _ _ (tests_small (π ≫ f) N p J)).choose_spec

/-- Restrict markings and use the specified polynomial coordinates. -/
@[expose] def markedAlgebraRestriction [Smooth f] :
    KpAlgebra f N k p J ⟶ KpAlgebra (π ≫ f) N k p J :=
  let ρ := (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose
  (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose

/-- Pullback of the derived algebra of marked envelopes. -/
def KpAlgebraRestriction [Smooth f] : KM(f) ⟶ KM(π ≫ f) :=
  (Model.represents_exists K(f) K(π ≫ f) (markedAlgebraRestriction π f N k p J)
    (KpB_small (π ≫ f) N k p J)).choose

theorem KpAlgebraRestriction_represents [Smooth f] :
    Model.Represents K(f) K(π ≫ f) (markedAlgebraRestriction π f N k p J)
      (KpAlgebraRestriction π f N k p J) :=
  (Model.represents_exists _ _ _ (KpB_small (π ≫ f) N k p J)).choose_spec

theorem alphaDerived_represents [Smooth f] :
    Model.Represents Pr(f) K(f) (alphaAlgebra f N k p J)
      (homMk (alphaDerived f N k p J)) :=
  alphaDerived_evaluation f N k p J

/-- Paper: Complete II.3.7.1.2, p. 202. The same multiplicative equivalences
commute with étale pullback in commutative algebras over B. -/
theorem alphaDerived_etale [Smooth f] :
    homMk (alphaDerived f N k p J) ≫ KpAlgebraRestriction π f N k p J =
      prismaticAlgebraRestriction π f N p J ≫ homMk (alphaDerived (π ≫ f) N k p J) := by
  let ρ := (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose
  have hr := (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose_spec
  have hc := KpB_small (π ≫ f) N k p J
  have a := (alphaDerived_represents f N k p J).comp
    (KpAlgebraRestriction_represents π f N k p J) hc
  have b := (prismaticAlgebraRestriction_represents π f N p J).comp
    (alphaDerived_represents (π ≫ f) N k p J) hc
  exact Model.Represents.strings (PrismTest.rings (J.structureMap f) J.normalization p)
    _ _ ρ (alphaAlgebra f N k p J ≫ markedAlgebraRestriction π f N k p J)
    (fun a x s => hr a (((alphaAlgebra f N k p J).app a).hom x) s) a b hc

local notation "T(" g ")" => formerSectionsToTotal (JointCompletion.structureMap J g)
  (JointCompletion.normalization J) p

private theorem mono_hom {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) : Mono e.hom :=
  inferInstance

/-- The underlying arrow is the geometric pullback on the prismatic site. -/
theorem prismaticAlgebraRestriction_underlying [Smooth f] :
    (raise B).map ((algebraToDerived Bc).map (prismaticAlgebraRestriction π f N p J)) ≫
        (prismaticAlgebraUnderlying (π ≫ f) N p J).hom =
      (prismaticAlgebraUnderlying f N p J).hom ≫ d := by
  have := mono_hom T(π ≫ f)
  apply (cancel_mono (T(π ≫ f)).hom).mp
  have h := (prismaticAlgebraRestriction_represents π f N p J).underlying
  erw [Category.assoc, prismaticAlgebraUnderlying_total, h, Category.assoc,
    ← formerSections_natural π f N p J, ← Category.assoc, prismaticAlgebraUnderlying_total]
  rfl

/-- The underlying arrow is the restriction of marked totalizations. -/
theorem KpAlgebraRestriction_underlying [Smooth f] :
    (raise B).map ((algebraToDerived Bc).map (KpAlgebraRestriction π f N k p J)) ≫
        (KpAlgebraUnderlying (π ≫ f) N k p J).hom =
      (KpAlgebraUnderlying f N k p J).hom ≫ markedTotalRestriction π f N k p J := by
  rw [KpAlgebraUnderlying_total, KpAlgebraUnderlying_total, markedTotalRestriction_map]
  exact (KpAlgebraRestriction_represents π f N k p J).underlying

private theorem forget_square {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Faithful] {X Y Z W : C} {T U : D}
    {x : X ⟶ Y} {y : Z ⟶ W} {a : X ⟶ Z} {b : Y ⟶ W}
    {s : F.obj Z ⟶ T} {t : F.obj W ⟶ U} [Mono t]
    {m : F.obj X ⟶ T} {n : F.obj Y ⟶ U} {r : T ⟶ U}
    (ha : F.map a ≫ s = m) (hb : F.map b ≫ t = n)
    (hx : F.map x ≫ n = m ≫ r) (hy : F.map y ≫ t = s ≫ r) : x ≫ b = a ≫ y := by
  apply F.map_injective
  apply (cancel_mono t).mp
  rw [F.map_comp, F.map_comp, Category.assoc, hb, hx, Category.assoc, hy, ← Category.assoc, ha]

/-- Forgetting products gives the prescribed restriction over B without
a change of universe. -/
theorem prismaticAlgebraRestriction_small [Smooth f] :
    (algebraToDerived Bc).map (prismaticAlgebraRestriction π f N p J) ≫
        (prismaticAlgebraSmall (π ≫ f) N p J).hom =
      (prismaticAlgebraSmall f N p J).hom ≫ deltaPullbackSmall π f N p J :=
  let _ := mono_hom (raiseRGammaDelta (π ≫ f) N p J)
  forget_square (raise B) (raise_prismaticAlgebraSmall f N p J)
    (raise_prismaticAlgebraSmall (π ≫ f) N p J)
    (prismaticAlgebraRestriction_underlying π f N p J) (raise_deltaPullbackSmall π f N p J)

/-- The other vertical map gives the specified restriction of Kₚ over B. -/
theorem KpAlgebraRestriction_small [Smooth f] :
    (algebraToDerived Bc).map (KpAlgebraRestriction π f N k p J) ≫
        (KpAlgebraSmall (π ≫ f) N k p J).hom =
      (KpAlgebraSmall f N k p J).hom ≫ kpRestrictionSmall π f N k p J :=
  forget_square (raise B) (raise_KpAlgebraSmall f N k p J)
    (raise_KpAlgebraSmall (π ≫ f) N k p J)
    (KpAlgebraRestriction_underlying π f N k p J) (raise_kpRestrictionSmall π f N k p J)

end Masullo.ADIV.PrimewiseComparisonUncompleted
