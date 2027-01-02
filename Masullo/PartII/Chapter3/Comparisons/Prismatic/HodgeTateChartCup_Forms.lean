module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartCup_Cochains

/-!
# Multiplicativity of the Hodge–Tate comparison on induced charts

Complete, Theorem II.3.8.3.1, pp. 209–210 (TeX 17362–17384). On an induced chart `U_p^(1)` the
comparison `chartHodgeTate` carries the wedge product of twisted forms to the product `chartCup`,
which is defined by cochains of the Adams diagonal.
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

variable (U : X.AffineEtale) [Smooth f]

local notation "FF" j:arg =>
  ModuleCat.carrier (Functor.obj (adamsTwistedForms p N f j) (op U))

/-- The class of a twisted form on an induced chart, by the comparison `chartHodgeTate`. -/
@[expose] def formClass (j : ℕ) : FF j →ₗ[C] HH j U :=
  ((chartHodgeTate p N f j).hom.app (op U)).hom.comp (adamsTwistedSections p N f j U).toLinearMap

theorem formClass_apply (j : ℕ) (z : FF j) :
    formClass p N f U j z =
      (chartHodgeTate p N f j).hom.app (op U) (adamsTwistedSections p N f j U z) := by rfl

private theorem comp_apply₃ {R : Type*} [Ring R] {a b c d : ModuleCat R} {x : a ⟶ b} {y : b ⟶ c}
    {w : c ⟶ d} {v : a ⟶ d} (h : x ≫ y ≫ w = v) (t : a) : w (y (x t)) = v t := by
  subst h
  rfl

/-- The class of a form is its affine Hodge–Tate class, for any presentation of the chart. -/
theorem formClass_classes (M : Presentation N p (chartRing f U)) (j : ℕ) (z : FF j) :
    chartClassEquiv p N f M j (formClass p N f U j z) = (M.iso j).hom z := by
  let := (completedResidue G p).toAlgebra
  let M₀ := chartPresentation p N f (op U)
  have h : chartClassEquiv p N f M₀ j (formClass p N f U j z) = (M₀.iso j).hom z := by
    have e := comp_apply₃ (chartFormsIso_app p N f (chartPresentation p N f) j (op U)) (ULift.up z)
    rw [adamsTwistedFormsIso_app] at e
    exact congrArg ULift.down e
  refine (chartClassEquiv_change p N f M₀ M j _).trans ?_
  refine (congrArg (M₀.map M (AlgHom.id _ _) j) h).trans ?_
  refine (ConcreteCategory.congr_hom (M₀.map_change M j) _).trans ?_
  exact congrArg (M.iso j).hom (ConcreteCategory.congr_hom (M₀.iso j).hom_inv_id z)

/-- The wedge product of twisted forms on an induced chart, on the algebraic model
`adamsTwistedForms`. -/
@[expose] def formWedge (i j : ℕ) : FF i →ₗ[C] FF j →ₗ[C] FF (i + j) :=
  letI := (completedResidue G p).toAlgebra
  twistedWedge (chartRing f U) N p i j

/-- Paper: Complete Theorem II.3.8.3.1, pp. 209–210. The comparison on induced charts carries the
wedge product of twisted forms to the cup product of the cohomology of derived sections. -/
theorem formClass_wedge (i j : ℕ) (x : FF i) (y : FF j) :
    formClass p N f U (i + j) (formWedge p N f U i j x y) =
      chartCup p N f U (rfl : i + j = i + j) (formClass p N f U i x) (formClass p N f U j y) := by
  let M := chartPresentation p N f (op U)
  refine presentedCup_ext p N f (U := U) M ?_
  refine (formClass_classes p N f U M (i + j) _).trans ?_
  refine Eq.trans ?_ (chartCup_classes p N f M rfl _ _).symm
  refine (M.iso_mul i j x y).trans ?_
  exact congrArg₂ (fun a b => classCup M rfl a b) (formClass_classes p N f U M i x).symm
    (formClass_classes p N f U M j y).symm

variable {U} in
/-- The class of a form respects restriction between induced charts. -/
theorem formClass_restrict {V : X.AffineEtale} (s : U ⟶ V) (j : ℕ)
    (z : (adamsTwistedForms p N f j).obj (op V)) :
    (chartCohomology p N f j).map ((Z).map s).op (formClass p N f V j z) =
      formClass p N f U j ((adamsTwistedForms p N f j).map s.op z) := by
  have h := ConcreteCategory.congr_hom ((chartHodgeTate p N f j).hom.naturality s.op)
    (adamsTwistedSections p N f j V z)
  refine h.symm.trans ?_
  exact congrArg ((chartHodgeTate p N f j).hom.app (op U)) (adamsTwistedSections_map p N f j s z)

end Masullo.ADIV.PrimeComparison.HodgeTateChart
