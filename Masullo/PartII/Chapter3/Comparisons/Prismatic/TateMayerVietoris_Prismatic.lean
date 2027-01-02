module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Normalization
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Reduction

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.TateTwist HodgeTateChart HodgeTate DiagramExtension

universe u
attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (Y : PadicFormalTarget P)
  {S : Type u} [CommRing S] (ρ : P.obj.carrier →+* S)

/-- Reduction followed by the sheafification unit, before evaluation. -/
@[expose] def reductionToSheaf : chartDiagram Y ⟶
    (resDiagFunctor (D₀ := (FormalEt Y)ᵒᵖ) ρ).mapDerivedCategory.obj
      ((sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj (reducedSheaf Y ρ)) :=
  reducedUnit Y ρ ≫
    (resDiagFunctor (D₀ := (FormalEt Y)ᵒᵖ) ρ).mapDerivedCategory.map (reducedSheafUnit Y ρ)

open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

private theorem paste_unit {C D : Type*} [Category* C] [Category* D] (T : C ⥤ D)
    {A B E : C} {X X₁ X₂ : D} (m : X ⟶ X₁) (n : X₁ ⟶ T.obj A)
    (i : A ≅ B) (f : A ⟶ E) (g : X ⟶ X₂) (k : X₂ ⟶ T.obj B)
    (eq : m ≫ n ≫ T.map i.hom = g ≫ k) :
    m ≫ n ≫ T.map f = g ≫ k ≫ T.map (i.inv ≫ f) := by
  rw [← Category.assoc g, ← eq, Category.assoc, Category.assoc,
    ← T.map_comp, Iso.hom_inv_id_assoc]

/-- At each chart this is the usual extension-of-scalars unit followed by
the canonical map to sections of the sheafified reduction. -/
theorem reductionToSheaf_app (Z : FormalEt Y) :
    (evalDerived (op Z)).map (reductionToSheaf Y ρ) ≫
        (evalSquare (FormalEt Y)ᵒᵖ ρ (op Z)).app _ =
      (sectionDiagramAt P (forgetEt Y).op (op Z)).hom ≫
        (totalDerivedExtensionScalars.{u,u,u+1} ρ).adjunction.unit.app (RGammaDelta P Z.obj) ≫
        (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory.map (reducedComparison Y ρ Z) := by
  have e := (evalSquare (FormalEt Y)ᵒᵖ ρ (op Z)).naturality (reducedSheafUnit Y ρ)
  dsimp only [Functor.comp_map] at e
  rw [reductionToSheaf, Functor.map_comp, Category.assoc, e]
  exact paste_unit (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory
    _ _ (reducedAt Y ρ Z) ((evalDerived (op Z)).map (reducedSheafUnit Y ρ)) _ _
    (reducedAt_unit Y ρ Z)

local notation "res" => ModuleCat.restrictScalars ρ
local notation "Γ" V:arg => chartSections Y S V
local notation "K" => reducedSheaf Y ρ
local notation "red" => reduceAt ρ (reductionToSheaf Y ρ)

variable {W V₀ V₁ V₀₁ : FormalEt Y}
  {f₀ : V₀ ⟶ W} {f₁ : V₁ ⟶ W} {a : V₀₁ ⟶ V₀} {b : V₀₁ ⟶ V₁}

/-- Reduction commutes with the boundary into the sheafified complex even
without a descent hypothesis for the reduced presheaf. -/
theorem boundaryOne_reducedSheaf (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (hy : h.Resolved (chartDiagram Y)) :
    h.boundaryOne hy ≫ red W 2 =
      red V₀₁ 1 ≫ (res).map (h.chartBoundary K) :=
  h.boundaryOne_reduction ρ hy (h.resolved_sections K) (reductionToSheaf Y ρ)

/-- Paper: Complete, II.3.8.1.2, p. 207. On a prismatic overlap class the
reduced boundary has the positive signed edge under the two coefficient
comparisons, with reduction performed by the derived units. -/
theorem reduced_edge_eq_twoChartClass (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (hy : h.Resolved (chartDiagram Y)) (hk : (K).IsGE 0)
    (h₀₂ : IsZero ((homologyFunctor (ModuleCat.{u + 1} S) 0).obj ((Γ W).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ 2).obj K)))))
    (h₂₀ : IsZero ((homologyFunctor (ModuleCat.{u + 1} S) 2).obj ((Γ W).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ 0).obj K)))))
    (h₃₀ : IsZero ((homologyFunctor (ModuleCat.{u + 1} S) 3).obj ((Γ W).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ 0).obj K)))))
    (haug : ∀ w, AugmentationClass ((homologyFunctor _ 1).obj K) V₀₁ w
      (overlapSection _ V₀₁ w))
    (hc : CoefficientComparison ((homologyFunctor _ 1).obj K) W)
    (z : (homologyFunctor (ModuleCat.{u + 1} P.obj.carrier) 1).obj
      ((evalDerived (op V₀₁)).obj (chartDiagram Y))) :
    (chartCohomologyIso S W _ 1).hom
      ((edgeIso (Γ W) (chartSections_ge Y S W) hk h₀₂ h₂₀ h₃₀).hom
        (red W 2 (h.boundaryOne hy z))) =
        twoChartClass ((homologyFunctor _ 1).obj K) h
          ((toCohomologySheaf Y S K 1).app (op V₀₁) (red V₀₁ 1 z)) := by
  have e : red W 2 (h.boundaryOne hy z) = h.chartBoundary K (red V₀₁ 1 z) :=
    ConcreteCategory.congr_hom (h.boundaryOne_reducedSheaf Y ρ hy) z
  rw [e]
  exact h.edge_eq_twoChartClass K hk h₀₂ h₂₀ h₃₀ haug hc _

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
