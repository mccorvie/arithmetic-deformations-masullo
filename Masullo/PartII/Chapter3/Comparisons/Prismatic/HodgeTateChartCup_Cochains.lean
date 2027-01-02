module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup

/-!
# The cup product on induced charts, computed by cochains

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17384). The product `chartCup` is induced by
the Alexander–Whitney product on the complex `chartComplex`, which computes the derived sections of
the Hodge–Tate complex on an induced chart. Classes of degree one have square zero.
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

section Complex

variable {S : Type u} [CommRing S] (L : CosimplicialObject (CommAlgCat.{u} S))

/-- The cohomology of the cochains of a cosimplicial algebra, computed in the derived category. -/
@[expose] def realClass (j : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).obj (real (cech L)) ≃ₗ[S]
      ((affineCochains S).obj L).homology j :=
  (liftedHomology ((affineCochains S).obj L) j).toLinearEquiv.trans (unlift _)

/-- The product on the cohomology of the cochains of a cosimplicial algebra, as an object of the
derived category. It is the product `cup` of the cochain complex. -/
@[expose] def realCup {i j n : ℕ} (h : i + j = n) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (i : ℤ)).obj (real (cech L)) →ₗ[S]
      (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).obj (real (cech L)) →ₗ[S]
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (n : ℤ)).obj (real (cech L)) :=
  ((cup L h).compl₁₂ (realClass L i).toLinearMap (realClass L j).toLinearMap).compr₂
    (realClass L n).symm.toLinearMap

theorem realCup_class {i j n : ℕ} (h : i + j = n)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (i : ℤ)).obj (real (cech L)))
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} S) (j : ℤ)).obj (real (cech L))) :
    realClass L n (realCup L h x y) = cup L h (realClass L i x) (realClass L j y) :=
  (realClass L n).apply_symm_apply _

private theorem skew_of_square {M P : Type*} [AddCommGroup M] [AddCommGroup P] [Module S M]
    [Module S P] (b : M →ₗ[S] M →ₗ[S] P) (h : ∀ x, b x x = 0) (x y : M) : b x y + b y x = 0 := by
  have e := h (x + y)
  simpa only [map_add, LinearMap.add_apply, h, zero_add, add_zero, add_comm] using e

end Complex

variable {U : X.AffineEtale} (M : Presentation N p (chartRing f U)) [Smooth f]

local notation "E" => M.D.algebras ⋙ cartierFibre J
local notation "K" => Functor.obj (affineCochains (CompletedBase G p ⧸ J)) (E)

/-- The classes are read on the complex that computes the derived sections. -/
theorem chartClassEquiv_complex (j : ℕ) (x : HH j U) :
    chartClassEquiv p N f M j x = realClass (E) j
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).map
        (chartComplex p N f M).hom x) :=
  congrArg ULift.down (ConcreteCategory.congr_hom (chartClasses_hom p N f M j) x)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The identification `chartComplex` of the
derived sections on `U_p^(1)` with the quotient cochains of the Adams diagonal carries the product
`chartCup` to the product `cup` of cochains, for any presentation of `U`. -/
theorem chartCup_complex {i j n : ℕ} (h : i + j = n) (x : HH i U) (y : HH j U) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (n : ℤ)).map (chartComplex p N f M).hom
        (chartCup p N f U h x y) =
      realCup (E) h
        ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (i : ℤ)).map
          (chartComplex p N f M).hom x)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} C) (j : ℤ)).map
          (chartComplex p N f M).hom y) := by
  refine (realClass (E) n).injective ?_
  refine (chartClassEquiv_complex p N f M n _).symm.trans ?_
  refine (chartCup_classes p N f M h x y).trans ?_
  refine Eq.trans ?_ (realCup_class (E) h _ _).symm
  exact congrArg₂ (fun a b => cup (E) h a b) (chartClassEquiv_complex p N f M i x)
    (chartClassEquiv_complex p N f M j y)

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. If `x` and `y` are represented by the cocycles
`a` and `b` of the Adams diagonal, their product is represented by the Alexander–Whitney product
of `a` and `b`. -/
theorem chartCup_cochains {i j n : ℕ} (h : i + j = n) (x : HH i U) (y : HH j U)
    (a : (E).obj ⦋i⦌) (b : (E).obj ⦋j⦌)
    (ha : (K).homologyι i (chartClassEquiv p N f M i x) = project (E) i a)
    (hb : (K).homologyι j (chartClassEquiv p N f M j y) = project (E) j b) :
    (K).homologyι n (chartClassEquiv p N f M n (chartCup p N f U h x y)) =
      project (E) n (aw (E) h a b) :=
  (congrArg ((K).homologyι n).hom (chartCup_classes p N f M h x y)).trans
    (cup_apply (E) h _ _ a b ha hb)

/-- Classes of degree one have square zero. -/
theorem chartCup_square (x : HH 1 U) : chartCup p N f U (rfl : 1 + 1 = 2) x x = 0 := by
  let M := chartPresentation p N f (op U)
  refine presentedCup_ext p N f (U := U) M ?_
  refine (chartCup_classes p N f M rfl x x).trans ((cup_square M.D M.hD _).trans ?_)
  exact (map_zero (chartClassEquiv p N f M 2)).symm

/-- Classes of degree one anticommute. -/
theorem chartCup_skew (x y : HH 1 U) : chartCup p N f U (rfl : 1 + 1 = 2) x y +
    chartCup p N f U (rfl : 1 + 1 = 2) y x = 0 :=
  skew_of_square _ (fun z => chartCup_square p N f z) x y

end Masullo.ADIV.PrimeComparison.HodgeTateChart
