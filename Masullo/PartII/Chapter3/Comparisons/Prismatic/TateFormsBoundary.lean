module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTensorCharts
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateFormsEdge
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateSingleAugmentation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateCoefficientComparison

/-!
# The positive classical boundary of a twisted form

Complete II.3.8.1.2, p. 207. The cohomology isomorphism with coefficients
in the inverse line identifies the edge of the integral boundary after
reduction with the classical class tensored with the same coefficient.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite HodgeTateChart TateTwist HodgeTate ContinuousForms
open scoped TensorProduct

universe u
attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
  {V₀ V₁ Z : FormalEt Y} {f₀ : V₀ ⟶ FormalEt.whole Y} {f₁ : V₁ ⟶ FormalEt.whole Y}
  {a : Z ⟶ V₀} {b : Z ⟶ V₁}

local notation "C₀" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "W" => FormalEt.whole Y
local notation "Ω" => twistedOmega Y 1 0

/-- Tensoring a classical boundary agrees with the comparison used
to define the basis of the projective-line cohomology. -/
theorem tensor_global (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C₀))
    (M : ModuleCat.{u} C₀) [Module.Invertible C₀ M] (s : F.obj.obj (op Z)) (l : M)
    (x : globalCohomology Y (tensorLine F M) 1) (y : globalCohomology Y F 1)
    (hx : (chartCohomologyIso C₀ W (tensorLine F M) 1).hom x =
      twoChartClass (tensorLine F M) h (s ⊗ₜ[C₀] l))
    (hy : (globalCohomologyIso Y F 1).hom y = twoChartClass F h s) :
    (globalCohomologyTwist Y F M 1).hom x = y ⊗ₜ[C₀] l := by
  have he : (globalCohomologyIso Y F 1).inv (twoChartClass F h s) = y :=
    (congrArg (globalCohomologyIso Y F 1).inv hy.symm).trans
      (ConcreteCategory.congr_hom (globalCohomologyIso Y F 1).hom_inv_id y)
  rw [globalCohomologyTwist_def, globalCohomologyIso_def Y (tensorLine F M)]
  exact (congrArg ((tensorFunctor M).map (globalCohomologyIso Y F 1).inv)
    ((congrArg (tensorCohomology F M W 1).hom hx).trans (h.twoChart_tensor M F s l))).trans
      (congrArg (fun v => v ⊗ₜ[C₀] l) he)

/-- Positive sign for the forms edge on the two-chart class, after
identifying the resolution comparison with the localization unit. -/
theorem formsEdge_class (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} C₀))) (hk : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (homologyFunctor _ j).obj K)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → IsZero (formsCohomology Y j 0 i))
    (z : (homologyFunctor (ModuleCat.{u + 1} C₀) 1).obj ((chartSections Y C₀ Z).obj K))
    (s : (Ω).obj.obj (op Z))
    (hs : (toCohomologySheaf Y C₀ K 1).app (op Z) z = (w 1).hom.hom.app (op Z) s)
    (hu : unitResolution Ω = resolutionIso Ω) :
    (chartCohomologyIso C₀ W Ω 1).hom ((formsEdge Y K hk w hv).hom (h.chartBoundary K z)) =
      twoChartClass Ω h s := by
  obtain ⟨t, rfl, he⟩ := h.formsEdge_boundary K hk w hv z s hs
  exact he.trans (h.singleEdge_eq Ω t _ (augmentation_of_unitResolution Ω Z hu t)
    (coefficientComparison Ω W))

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
