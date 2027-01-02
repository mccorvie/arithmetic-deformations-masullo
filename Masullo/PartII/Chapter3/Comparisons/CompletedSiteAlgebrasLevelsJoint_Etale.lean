module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevelsJoint_Algebras
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Naturality
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Restriction

/-!
# Comparing transported pullbacks with restriction of the algebra diagrams

Paper: Complete Theorem II.3.7.1.4, pp. 205–206. For an étale map, the pullback on
factorial algebras agrees with restriction of marked cochains. To identify the pullback
on étale algebras, we check the first square on cosimplicial algebras, using the
uniqueness of extension at the last vertex of each string.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.LevelsJoint

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.SmallModel
open PrimewiseComparisonUncompleted CompletedEtaleComparison
attribute [local instance] HasDerivedCategory.standard uliftCategory SmoothOver.smooth
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

open PrimewiseComparisonUncompleted.FactorialProduct EtaleNorm
open Masullo.PartII.Chapter3.EtaleRestriction UncompletedSiteCompletion UncompletedProper

section Rings

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X U : Scheme.{0}}
  (π : U ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime]
  (J : JointCompletion N) [Smooth f]

local notation "L" => Masullo.PartII.Chapter2.Chart (π ≫ f) × SimplexCategory
local notation "v" => CategoryTheory.Functor.prod (restrictChart π f) (𝟭 SimplexCategory)
local notation "vi(" i ")" => CategoryTheory.Functor.obj v i
local notation "M(" g ")" => markedCharts g N k p J
local notation "ρ" => Exists.choose (marked_restriction_iso π f N k p J M(f) M(π ≫ f))
local notation "r(" i ")" => PrismTest.Hom.ring (NatTrans.app (Iso.hom ρ) i)
local notation "m(" g ")" => markedIso g N k p J M(g)
local notation "R" => rings f N k
local notation "u" => ringsRestriction π f N k
local notation "e" => etaleRingsRestriction π f N k
local notation "mc(" g ")" => markedCochains g N k p J

private def coefficient (i : L) :
    (completedRings f N k p J).obj vi(i) ⟶ (completedRings (π ≫ f) N k p J).obj i :=
  (m(f)).hom.app vi(i) ≫ r(i) ≫ (m(π ≫ f)).inv.app i

private theorem coefficient_marked (i : L) (x : (completedRings f N k p J).obj vi(i)) :
    ((m(π ≫ f)).hom.app i).hom ((coefficient π f N k p J i).hom x) =
      r(i).hom (((m(f)).hom.app vi(i)).hom x) := by
  have h : coefficient π f N k p J i ≫ (m(π ≫ f)).hom.app i = (m(f)).hom.app vi(i) ≫ r(i) := by
    erw [coefficient, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  exact ConcreteCategory.congr_hom h x

private theorem marked_unit (i : L) (x : (R).obj vi(i)) :
    r(i).hom (((m(f)).hom.app vi(i)).hom (FactorialProduct.completionUnit f N k p vi(i) x)) =
      ((m(π ≫ f)).hom.app i).hom (FactorialProduct.completionUnit (π ≫ f) N k p i
        (((u).hom.app i).hom x)) := by
  have hu := ConcreteCategory.congr_hom (underlying_restrict π f N k i) x
  have hj := ConcreteCategory.congr_hom
    (NatTrans.congr_app (jointMap_restrict π f N k p J M(f) M(π ≫ f)) i)
    (ULift.up (((underlying f N k).hom.app vi(i)).hom x))
  have h := markedIso_unit f N k p J M(f) vi(i) x
  have t := markedIso_unit (π ≫ f) N k p J M(π ≫ f) i (((u).hom.app i).hom x)
  exact congrArg ULift.down
    (((congrArg ((markedRestriction π f N k p J M(f) M(π ≫ f)).app i).hom h.symm).trans hj).trans
      ((congrArg ((jointMap (π ≫ f) N k p J M(π ≫ f)).app i).hom
        (congrArg ULift.up hu.symm)).trans t))

private theorem coefficient_unit (i : L) (x : (R).obj vi(i)) :
    (coefficient π f N k p J i).hom (FactorialProduct.completionUnit f N k p vi(i) x) =
      FactorialProduct.completionUnit (π ≫ f) N k p i (((u).hom.app i).hom x) := by
  exact (ConcreteCategory.bijective_of_isIso ((m(π ≫ f)).hom.app i)).injective
    ((coefficient_marked π f N k p J i _).trans (marked_unit π f N k p J i x))

private theorem ring_square (i : L) (x : (completedRings f N k p J).obj vi(i)) :
    jointPullRing v e N p i (firstRing f N k p vi(i) x) =
      firstRing (π ≫ f) N k p i ((coefficient π f N k p J i).hom x) := by
  let t := CategoryTheory.Functor.whiskerLeft v (etaleUnit f N k) ≫ e
  have h := jointPullRing_unique v t N p i
    ((jointPullRing v e N p i).comp (firstRing f N k p vi(i))) (fun y =>
      (congrArg (jointPullRing v e N p i) (firstRing_apply f N k p vi(i) y)).trans
        (jointPullRing_apply v e N p i _))
  have h₁ := jointPullRing_unique v t N p i
    ((firstRing (π ≫ f) N k p i).comp (coefficient π f N k p J i).hom.toRingHom) (fun y =>
      (congrArg (firstRing (π ≫ f) N k p i) (coefficient_unit π f N k p J i y)).trans
        ((firstRing_apply (π ≫ f) N k p i _).trans (congrArg (jointUnit G (etaleRings (π ≫ f) N k) p i)
          (ConcreteCategory.congr_hom (NatTrans.congr_app (etaleUnit_restrict π f N k) i) y).symm)))
  exact RingHom.congr_fun (h.trans h₁.symm) x

private theorem restrict_apply (a : SimplexCategory) (x : (siteAlgebra f N k p J).obj a)
    (s : Fin (a.len + 1) ⥤ L) :
    ((restrictSiteCochains π f N k p J).app a).hom x s =
      (coefficient π f N k p J (s.obj (Fin.last a.len))).hom (x (s ⋙ v)) := by
  let i := s.obj (Fin.last a.len)
  have h : restrictSiteCochains π f N k p J ≫ (mc(π ≫ f)).hom =
      (mc(f)).hom ≫ markedAlgebraRestriction π f N k p J := by
    rw [restrictSiteCochains, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hr := (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose_spec
  apply (ConcreteCategory.bijective_of_isIso ((m(π ≫ f)).hom.app i)).injective
  refine (markedCochains_apply (π ≫ f) N k p J a _ s).symm.trans ?_
  refine (congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app h a) x) s).trans ?_
  exact (hr a (((mc(f)).hom.app a).hom x) s).trans
    ((congrArg r(i).hom (markedCochains_apply f N k p J a x (s ⋙ v))).trans
      (coefficient_marked π f N k p J i _).symm)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The first comparison commutes
with the given restriction maps already on cosimplicial commutative algebras. -/
theorem firstCochains_restrict :
    firstCochains f N k p J ≫ etaleAlgebraRestriction π f N k p J =
      restrictSiteCochains π f N k p J ≫ firstCochains (π ≫ f) N k p J := by
  refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun s => ?_))
  exact (ring_square π f N k p J (s.obj (Fin.last a.len)) (x (s ⋙ v))).trans
    (congrArg (firstRing (π ≫ f) N k p _) (restrict_apply π f N k p J a x s).symm)

end Rings

section Restrictions

private theorem closeCycle {C : Type*} [Category* C] {S T U V : C}
    {a : S ⟶ T} {b : U ⟶ V} {c : T ⟶ S} {d : V ⟶ U} {r s : S ⟶ U} {t : T ⟶ V}
    (ha : a ≫ c = 𝟙 S) (hb : b ≫ d = 𝟙 U) (h : a ≫ t = r ≫ b) (k : c ≫ s = t ≫ d) :
    r = s := by
  rw [← Category.comp_id r, ← hb, ← Category.assoc, ← h, Category.assoc,
    ← k, ← Category.assoc, ha, Category.id_comp]

private theorem paste {C : Type*} [Category* C] {S T U V W Z : C}
    {a : S ⟶ T} {b : T ⟶ U} {c : V ⟶ W} {d : W ⟶ Z} {r : S ⟶ V} {s : T ⟶ W} {t : U ⟶ Z}
    (h : a ≫ s = r ≫ c) (k : b ≫ t = s ≫ d) : (a ≫ b) ≫ t = r ≫ c ≫ d := by
  rw [Category.assoc, k, ← Category.assoc, h, Category.assoc]

private theorem throughChange {R : Type} [CommRing R]
    {S T U V : CosimplicialObject (CommAlgCat.{1} R)}
    {L : Model S} {M : Model T} {P : Model U} {Q : Model V}
    (i : S ≅ U) (j : T ≅ V) {t : S ⟶ T}
    {a : HomotopyCategory.mk (derivedAlgebra L.alg) ⟶ HomotopyCategory.mk (derivedAlgebra P.alg)}
    {b : HomotopyCategory.mk (derivedAlgebra M.alg) ⟶ HomotopyCategory.mk (derivedAlgebra Q.alg)}
    {r : HomotopyCategory.mk (derivedAlgebra L.alg) ⟶ HomotopyCategory.mk (derivedAlgebra M.alg)}
    {s : HomotopyCategory.mk (derivedAlgebra P.alg) ⟶ HomotopyCategory.mk (derivedAlgebra Q.alg)}
    (ha : IsIso a) (h : a ≫ s = r ≫ b) (hi : Model.Represents L P i.hom a)
    (hj : Model.Represents M Q j.hom b) (ht : Model.Represents L M t r)
    (hc : HasSmallCohomology ((total R).obj V)) :
    Model.Represents P Q (i.inv ≫ t ≫ j.hom) s := by
  obtain ⟨z, hz⟩ := Model.represents_exists P Q (i.inv ≫ t ≫ j.hom) hc
  have w := hi.comp hz hc
  rw [Iso.hom_inv_id_assoc] at w
  have e : z = s := (cancel_epi a).mp ((w.unique (ht.comp hj hc) hc).trans h.symm)
  exact e ▸ hz

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) {U : Scheme.{0}} (π : U ⟶ X.scheme) [Etale π]

local notation "f" => SmoothOver.structureMap X
local notation "sf(" g ")" => CategoryTheory.Functor.map (factorialFunctor N k p J) (Quiver.Hom.op g)
local notation "ef(" g ")" => CategoryTheory.Functor.map (etaleFunctor N k p J) (Quiver.Hom.op g)
local notation "sc(" g ")" => CategoryTheory.Functor.map (factorialCartierFunctor N k p J)
  (Quiver.Hom.op g)
local notation "ec(" g ")" => CategoryTheory.Functor.map (etaleCartierFunctor N k p J)
  (Quiver.Hom.op g)
local notation "g" => etaleMap X π

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. On the factorial algebra the
transported pullback is the restriction of marked cochains. -/
theorem factorialFunctor_etale :
    sf(g) = FactorialProduct.siteRestriction π f N k p J := by
  have h := paste (firstArrow_natural N k p J g) (secondArrow_natural N k p J g)
  rw [prismPull_etale] at h
  exact closeCycle ((Category.assoc _ _ _).trans (secondArrow_cycle f N k p J))
    ((Category.assoc _ _ _).trans (secondArrow_cycle (π ≫ f) N k p J)) h
    (alphaOnSite_etale π f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. On the étale algebra the
transported pullback is represented by restriction of the completed étale rings. -/
theorem etaleFunctor_etale :
    Model.Represents (etaleSiteModel f N k p J) (etaleSiteModel (π ≫ f) N k p J)
      (etaleAlgebraRestriction π f N k p J) ef(g) := by
  have hc := etale_small (π ≫ f) N k p J
  obtain ⟨z, hz⟩ := Model.represents_exists (etaleSiteModel f N k p J)
    (etaleSiteModel (π ≫ f) N k p J) (etaleAlgebraRestriction π f N k p J) hc
  have w := (firstArrow_represents f N k p J).comp hz hc
  rw [firstCochains_restrict] at w
  have h := firstArrow_natural N k p J g
  rw [factorialFunctor_etale] at h
  have := firstArrow_isIso f N k p J
  have e : z = ef(g) := (cancel_epi (homMk (firstArrow f N k p J))).mp
    ((w.unique ((siteRestriction_represents π f N k p J).comp
      (firstArrow_represents (π ≫ f) N k p J) hc) hc).trans h.symm)
  exact e ▸ hz

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. At the Cartier ideal, restriction
on the factorial algebra is represented by the canonical change of cochains applied
to restriction of marked cochains. -/
theorem factorialCartierFunctor_etale :
    Model.Represents (siteCartierModel f N k p J) (siteCartierModel (π ≫ f) N k p J)
      ((siteChange f N k p J).inv ≫ restrictSiteCochains π f N k p J ≫
        (siteChange (π ≫ f) N k p J).hom) sc(g) := by
  have h := (algebraChange_natural N k p J g).1
  rw [factorialFunctor_etale] at h
  exact throughChange (siteChange f N k p J) (siteChange (π ≫ f) N k p J)
    (siteAlgebraChange_isIso f N k p J) h (siteAlgebraChange_represents f N k p J)
    (siteAlgebraChange_represents (π ≫ f) N k p J) (siteRestriction_represents π f N k p J)
    (siteCartier_small (π ≫ f) N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. At the Cartier ideal, restriction
on the étale algebra is represented by the canonical change of cochains applied to
restriction of the completed étale rings. -/
theorem etaleCartierFunctor_etale :
    Model.Represents (etaleCartierModel f N k p J) (etaleCartierModel (π ≫ f) N k p J)
      ((etaleChange f N k p J).inv ≫ etaleAlgebraRestriction π f N k p J ≫
        (etaleChange (π ≫ f) N k p J).hom) ec(g) :=
  throughChange (etaleChange f N k p J) (etaleChange (π ≫ f) N k p J)
    (etaleAlgebraChange_isIso f N k p J) (algebraChange_natural N k p J g).2
    (etaleAlgebraChange_represents f N k p J) (etaleAlgebraChange_represents (π ≫ f) N k p J)
    (etaleFunctor_etale N k p J X π) (etaleCartier_small (π ≫ f) N k p J)

end Restrictions

end Masullo.ADIV.CompletedSiteAlgebras.LevelsJoint
