module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Adjoint
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Pages
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Sheaf

/-!
# Derived sections of the cohomology sheaves

Paper: Complete Proposition II.3.8.3.2, p. 210. Apply the truncation filtration to the actual functor for sections over a formal étale chart.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.PrismaticSite
attribute [local instance] HasDerivedCategory.standard
open Opposite TauCeti Masullo.Foundations.PrismaticSite.HodgeTate

universe u

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  (S : Type u) [CommRing S]

theorem chartSections_ge (V : FormalEt X)
    (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S))) (n : ℤ) (hK : K.IsGE n) :
    ((chartSections X S V).obj K).IsGE n :=
  exact_map_ge ((evaluation (FormalEt X)ᵒᵖ (ModuleCat.{u+1} S)).obj (op V)) _ n
    (reflection_ge (sheafificationAdjunction (JEt X) (ModuleCat.{u+1} S)) K n hK)

/-- Page and convergence for any connective complex of étale sheaves. -/
theorem chartSequence (V : FormalEt X)
    (K : DerivedCategory (Sheaf (JEt X) (ModuleCat.{u + 1} S))) [K.IsGE 0]
    (W : ℕ → Sheaf (JEt X) (ModuleCat.{u + 1} S)) (T : DerivedCategory (ModuleCat.{u+1} S))
    (w : ∀ j : ℕ, W j ≅ (homologyFunctor _ j).obj K) (e : T ≅ (chartSections X S V).obj K) :
    HasHodgeTateSequence (chartSections X S V) W T := by
  unfold chartSections at *
  exact htSequence _ K (chartSections_ge X S V) W T w e

end Masullo.ADIV.PrimeComparison.HodgeTateChart
