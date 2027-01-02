module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateFormsBoundary
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateCoefficientComparison

/-!
# The edge comparison using the localization unit

Complete II.3.8.1.2, p. 207. Keeping both resolution isomorphisms in
the formula proves the integral map invertible before identifying the
two descriptions of the comparison on an injective resolution.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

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

variable (F : Sheaf (JEt Y) (ModuleCat.{u + 1} (P.obj.carrier ⧸ P.obj.prism.ideal)))

/-- Passage between the two comparisons on the chosen injective resolution. -/
@[expose] def modelChange : globalCohomology Y F 1 ≅ globalCohomology Y F 1 :=
  let H := homologyFunctor (ModuleCat.{u + 1} C₀) 1
  H.mapIso (atModel (unitResolution F) W) ≪≫ (H.mapIso (atModel (resolutionIso F) W)).symm

theorem modelChange_apply (hu : unitResolution F = resolutionIso F)
    (x : globalCohomology Y F 1) : (modelChange F).hom x = x := by
  let i := (homologyFunctor (ModuleCat.{u + 1} C₀) 1).mapIso (atModel (resolutionIso F) W)
  rw [modelChange, hu]
  exact ConcreteCategory.congr_hom i.hom_inv_id x

private theorem unit_boundary (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (z : (homologyFunctor (ModuleCat.{u + 1} C₀) 1).obj
      ((chartSections Y C₀ Z).obj ((singleFunctor _ 1).obj F))) :
    (chartCohomologyIso C₀ W F 1).hom ((modelChange F).hom
      ((unshift Γ F 2 1 rfl).hom (h.chartBoundary _ z))) =
        twoChartClass F h (overlapSection F Z z) := by
  let H := homologyFunctor (ModuleCat.{u + 1} C₀) 1
  let I := injectiveResolution F
  let j := (I.cochainComplexXIso 0 0 rfl).inv.hom
  let k := (quotientCycle F).hom
  let T := coefficients F
  let K := resolutionDiagram F
  obtain ⟨q, hq⟩ := h.quotient_section F (overlapSection F Z z)
  refine Eq.trans ?_ (twoChartClass_eq h (coefficients_exact F) hq).symm
  have hd : (I.cochainComplexXIso 0 0 rfl).inv ≫ I.cochainComplex.d 0 1 =
      T.g ≫ quotientCycle F := by
    erw [I.cochainComplex_d 0 1 0 1 rfl rfl, Iso.inv_hom_id_assoc]
    exact quotientCycle_factor F
  obtain ⟨x, y, hx, hy, he⟩ := hq
  have dh {V : FormalEt Y} (v : V ⟶ W) (u : T.X₂.obj.obj (op V))
      (hu : T.g.hom.app (op V) u = T.X₃.obj.map v.op q) :
      (K.X 1).map v.op (k.app (op W) q) = (K.d 0 1).app (op V) (j.app (op V) u) :=
    (ConcreteCategory.congr_hom (k.naturality v.op) q).symm.trans
      ((congrArg (k.app (op V)) hu.symm).trans
        (congrArg (fun m => (sectionsAt (JEt Y) C₀ V).map m u) hd).symm)
  have hz := overlapSection_rep F Z z
  have hh : j.app (op Z) (T.f.hom.app (op Z) (overlapSection F Z z)) =
      (K.X 0).map b.op (j.app (op V₁) y) - (K.X 0).map a.op (j.app (op V₀) x) := by
    erw [he, map_sub]
    exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom (j.naturality b.op) y)
      (ConcreteCategory.congr_hom (j.naturality a.op) x)
  erw [hh] at hz
  have hv := h.boundaryOne_unshift
    (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} C₀)).rightDerivedFunctor (unitResolution F)
    (h.resolved_sections ((singleFunctor _ 1).obj F)) (h.resolution_exact F) z _ _ _
    (dh f₀ x hx) (dh f₁ y hy) hz
  let D := (((evaluation (FormalEt Y)ᵒᵖ (ModuleCat.{u + 1} C₀)).obj (op W)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  have hd₁ : D.d 1 2 (k.app (op W) q) = 0 :=
    congrArg (fun m => (sectionsAt (JEt Y) C₀ W).map m q) (quotientCycle_d F)
  obtain ⟨t, qt, ht, hqt⟩ := tail_lift D _ hd₁
  have hc := coefficientComparison F W q t qt ht hqt
  have hu := coefficient_cocycle (tailInclusion D) t qt hqt
  erw [ht, ← hc] at hu
  let i := H.mapIso (atModel (resolutionIso F) W)
  let r := chartCohomologyIso C₀ W F 1
  exact (congrArg r.hom ((congrArg i.inv (HodgeTateBockstein.Represents.unique hv hu)).trans
    (ConcreteCategory.congr_hom i.hom_inv_id _))).trans (ConcreteCategory.congr_hom r.inv_hom_id _)

/-- Positive signed boundary with both model isomorphisms recorded. -/
theorem formsEdge_unit (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} C₀))) (hk : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (homologyFunctor _ j).obj K)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → IsZero (formsCohomology Y j 0 i))
    (z : (homologyFunctor (ModuleCat.{u + 1} C₀) 1).obj ((chartSections Y C₀ Z).obj K))
    (s : (Ω).obj.obj (op Z))
    (hs : (toCohomologySheaf Y C₀ K 1).app (op Z) z = (w 1).hom.hom.app (op Z) s) :
    (chartCohomologyIso C₀ W Ω 1).hom ((modelChange Ω).hom
      ((formsEdge Y K hk w hv).hom (h.chartBoundary K z))) = twoChartClass Ω h s := by
  obtain ⟨t, rfl, he⟩ := h.formsEdge_boundary K hk w hv z s hs
  let i := chartCohomologyIso C₀ W Ω 1
  have e := (ModuleCat.mono_iff_injective i.hom).mp inferInstance
    (show i.hom _ = i.hom ((unshift Γ Ω 2 1 rfl).hom (h.chartBoundary _ t)) from he)
  exact (congrArg (fun x => i.hom ((modelChange Ω).hom x)) e).trans (h.unit_boundary Ω t)

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
