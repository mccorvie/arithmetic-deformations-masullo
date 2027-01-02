module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCover_Uncompleted
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Comparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Products

/-!
# Products of Bocksteins in the cohomology sheaves, and the uncompleted prism

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17384). On induced charts the comparison
sends `t dx₁ ∧ ⋯ ∧ dxₙ` to the product of `t` with the ordered product of the Bocksteins of the
`xᵢ`, now in the cohomology sheaves with the cup product `adamsCup`. The last theorem is the
multiplicativity of the comparison for the joint completion used in `globalHodgeTate`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite Simplicial
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup HodgeTateForms HomologicalComplex
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open SiteSquare CechCochains Masullo.Foundations.PrismaticSite.SectionModels
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)
local notation "Z" => adamsCharts p N f
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C" => PrismCat.carrier Q ⧸ Prism.ideal (PrismCat.prism Q)
local notation "HH" j:arg U:arg =>
  ModuleCat.carrier (Functor.obj (chartCohomology p N f j) (op (Functor.obj (Z) U)))

open HodgeTateBockstein

local notation "A₀" => A ⧸ G.I
local notation "dual" => Module.Dual (CompletedBase G p ⧸ J) (Ideal.Cotangent J)
local notation "C₀" => CompletedBase G p ⧸ J

section Sheaf

variable [Smooth f] (U : X.AffineEtale)

local notation "SS" n:arg => ModuleCat.carrier
  (Functor.obj (ObjectProperty.FullSubcategory.obj (adamsCohomologySheaf p N f n))
    (op (Functor.obj (Z) U)))

/-- The ordered product `v₁ ⋯ vₙ e` for the cup product of the cohomology sheaves. -/
@[expose] def orderedSheafCup (e : SS 0) : (n : ℕ) → (Fin n → SS 1) → SS n :=
  Nat.rec (motive := fun n => (Fin n → SS 1) → SS n) (fun _ => e)
    (fun n c v => pairing (adamsCup p N f (Nat.add_comm 1 n)) ((Z).obj U) (v 0) (c (Fin.tail v)))

/-- The ordered product in the sheaves is the ordered product of classes on the induced chart. -/
theorem orderedSheafCup_classes (e : HH 0 U) (n : ℕ) (v : Fin n → HH 1 U) :
    orderedSheafCup p N f U ((adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)) e) n
        (fun k => (adamsToCohomologySheaf p N f 1).app (op ((Z).obj U)) (v k)) =
      (adamsToCohomologySheaf p N f n).app (op ((Z).obj U)) (orderedCup p N f e n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (congrArg (fun a => pairing (adamsCup p N f (Nat.add_comm 1 n)) ((Z).obj U)
      ((adamsToCohomologySheaf p N f 1).app (op ((Z).obj U)) (v 0)) a) (ih (Fin.tail v))).trans ?_
    exact adamsCup_classes p N f (Nat.add_comm 1 n) U (v 0) (orderedCup p N f e n (Fin.tail v))

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. On an induced chart the comparison of sheaves
sends `t dx₁ ∧ ⋯ ∧ dxₙ ⊗ λ₁ ⊗ ⋯ ⊗ λₙ` to the cup product of `t` and the ordered product of the
Bocksteins of the `xᵢ`, multiplied by the contraction of the `λᵢ` with the class of `d_p`. -/
theorem adamsHodgeTateIso_products (n : ℕ) (t : chartRing f U) (v : Fin n → chartRing f U)
    (l : Fin n → dual) :
    (adamsHodgeTateIso p N f n).hom.hom.app (op ((Z).obj U))
        (adamsTwistedSections p N f n U (symbolForm p N f n t v l)) =
      contraction p N n l • pairing (adamsCup p N f (Nat.zero_add n)) ((Z).obj U)
        ((adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)) (functionClass p N f U t))
        (orderedSheafCup p N f U
          ((adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)) (functionClass p N f U 1)) n
          (fun k => (adamsToCohomologySheaf p N f 1).app (op ((Z).obj U))
            (bocksteinClass p N f U (v k)))) := by
  refine (adamsHodgeTateIso_induced p N f U n _).trans ?_
  refine (congrArg ((adamsToCohomologySheaf p N f n).app (op ((Z).obj U)))
    (chartHodgeTate_products p N f n t v l)).trans ?_
  refine (map_smul ((adamsToCohomologySheaf p N f n).app (op ((Z).obj U))).hom _ _).trans ?_
  refine congrArg (contraction p N n l • ·) ?_
  refine (adamsCup_classes p N f (Nat.zero_add n) U _ _).symm.trans ?_
  exact congrArg (fun a => pairing (adamsCup p N f (Nat.zero_add n)) ((Z).obj U)
    ((adamsToCohomologySheaf p N f 0).app (op ((Z).obj U)) (functionClass p N f U t)) a)
    (orderedSheafCup_classes p N f U _ n _).symm

/-- Every family of isomorphisms with the affine comparison on induced charts is multiplicative. -/
theorem hodgeTate_mul_of_restrict
    (z : (n : ℕ) → (twistedOmega (adamsOver p N f) n 0 ≅ adamsCohomologySheaf p N f n))
    (hz : ∀ n, Functor.whiskerLeft (Z).op (z n).hom.hom = formsToCohomologySheaf p N f n)
    (i j : ℕ) (V : FormalEt (adamsOver p N f))
    (x : (twistedOmega (adamsOver p N f) i 0).obj.obj (op V))
    (y : (twistedOmega (adamsOver p N f) j 0).obj.obj (op V)) :
    (z (i + j)).hom.hom.app (op V) (pairing (adamsWedge p N f i j) V x y) =
      pairing (adamsCup p N f (rfl : i + j = i + j)) V ((z i).hom.hom.app (op V) x)
        ((z j).hom.hom.app (op V) y) := by
  obtain rfl : z = adamsHodgeTateIso p N f := funext fun n =>
    (adamsHodgeTateIso_unique p N f n).unique (hz n) (adamsHodgeTateIso_restrict p N f n)
  exact adamsHodgeTateIso_mul p N f i j V x y

end Sheaf

end Masullo.ADIV.PrimeComparison.HodgeTateChart

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory AlgebraicGeometry TauCeti Opposite
open Masullo.Foundations.PrismaticSite Prismatic
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.PartII.Chapter2 Masullo.ADIV.CompletedSupplements
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)

attribute [local instance] HasDerivedCategory.standard

universe u

section Uncompleted

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (p : Nat.Primes) [Fact p.val.Prime] (N : AllOrders.Normalized G)
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (i j : ℕ)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. Over the uncompleted normalized prism the
isomorphisms characterized in `globalHodgeTate` carry the wedge product of twisted continuous forms
to the cup product of the cohomology sheaves, on the full formal étale site. -/
theorem globalHodgeTate_mul :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    letI : Smooth f' := structureMap_smooth f N L
    ∀ (z : (n : ℕ) → (twistedOmega (adamsOver p N' f') n 0 ≅ adamsCohomologySheaf p N' f' n))
      (_ : ∀ n, Functor.whiskerLeft (adamsCharts p N' f').op (z n).hom.hom =
        formsToCohomologySheaf p N' f' n)
      (V : FormalEt (adamsOver p N' f'))
      (x : (twistedOmega (adamsOver p N' f') i 0).obj.obj (op V))
      (y : (twistedOmega (adamsOver p N' f') j 0).obj.obj (op V)),
      (z (i + j)).hom.hom.app (op V) (pairing (adamsWedge p N' f' i j) V x y) =
        pairing (adamsCup p N' f' (rfl : i + j = i + j)) V ((z i).hom.hom.app (op V) x)
          ((z j).hom.hom.app (op V) y) :=
  have := structureMap_smooth f N (jointOfBridge N)
  fun z hz V x y => hodgeTate_mul_of_restrict p (jointOfBridge N).normalization
    ((jointOfBridge N).structureMap f) z hz i j V x y

end Uncompleted

end Masullo.ADIV.PrimeComparison.HodgeTateChart
