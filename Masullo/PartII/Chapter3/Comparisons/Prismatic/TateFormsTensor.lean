module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateUnitBoundary

/-!
# Twisted boundary in the two-chart calculation

Complete II.3.8.1.2, p. 207. Relate a section of one-forms on the overlap
directly to a prescribed class with inverse conormal coefficients.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite HodgeTateChart TateTwist HodgeTate ContinuousForms

universe u
attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
  {V₀ V₁ Z : FormalEt Y} {f₀ : V₀ ⟶ FormalEt.whole Y} {f₁ : V₁ ⟶ FormalEt.whole Y}
  {a : Z ⟶ V₀} {b : Z ⟶ V₁}

local notation "C₀" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "W" => FormalEt.whole Y
local notation "Ω" => twistedOmega Y 1 0
local notation "Γ" => chartSections Y C₀ W


/-- The logarithmic boundary is the class whose tensor comparison
is the untwisted two-chart class times the given coefficient. -/
theorem formsEdge_tensor (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} C₀))) (hk : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (homologyFunctor _ j).obj K)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → IsZero (formsCohomology Y j 0 i))
    (z : (homologyFunctor (ModuleCat.{u + 1} C₀) 1).obj ((chartSections Y C₀ Z).obj K))
    (s : (omegaHat Y 1).obj.obj (op Z)) (l : linePower (conormal P) (0 - (1 : ℕ)))
    (hs : (toCohomologySheaf Y C₀ K 1).app (op Z) z = (w 1).hom.hom.app (op Z) (s ⊗ₜ[C₀] l))
    (x : globalCohomology Y Ω 1) (y : globalCohomology Y (omegaHat Y 1) 1)
    (hx : (globalCohomologyTwist Y (omegaHat Y 1) (linePower (conormal P) (0 - (1 : ℕ))) 1).hom x =
      y ⊗ₜ[C₀] l)
    (hy : (globalCohomologyIso Y (omegaHat Y 1) 1).hom y = twoChartClass (omegaHat Y 1) h s) :
    (modelChange Ω).hom ((formsEdge Y K hk w hv).hom (h.chartBoundary K z)) = x := by
  have he := h.formsEdge_unit K hk w hv z _ hs
  have ht := h.tensor_global (omegaHat Y 1) (linePower (conormal P) (0 - (1 : ℕ))) s l _ y he hy
  exact (ModuleCat.mono_iff_injective
    (globalCohomologyTwist Y (omegaHat Y 1) (linePower (conormal P) (0 - (1 : ℕ))) 1).hom).mp
      inferInstance (ht.trans hx.symm)

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
