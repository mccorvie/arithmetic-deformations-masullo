module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateAdamsOverlap
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Cohomology

/-!
# The logarithm on the Laurent overlap

Complete II.3.8.1.2, p. 207. Compare the algebra induced from the
structure map with the usual Laurent polynomial algebra, then identify
the section with the chosen representative of the two-chart class.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateAdamsLog

open CategoryTheory AlgebraicGeometry Opposite LaurentPolynomial
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.ContinuousForms
open HodgeTateCup Prismatic TateDiagonalUnits TateTwist
open LineCohomology
open scoped LaurentPolynomial TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard

universe u

/-- The algebraic étale chart inducing the overlap. -/
@[expose] def laurentChart (k : Type u) [CommRing k] :
    (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)).AffineEtale :=
  have := lineOverlap_etale k
  Scheme.AffineEtale.mk (lineOverlap k)

/-- The transition function in the chart order zero, one. -/
@[expose] def transition (k : Type u) [CommRing k] :
    (chartRing (projectiveLineMap k) (laurentChart k))ˣ :=
  (⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero],
    by rw [← T_add, neg_add_cancel, T_zero]⟩ : k[T;T⁻¹]ˣ)

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G)

local notation "k₀" => A ⧸ G.I
local notation "Pₚ" => completedBP p N
local notation "Q" => ObjectProperty.FullSubcategory.obj (completedBP p N)
local notation "C₀" => TauCeti.PrismCat.carrier Q ⧸ TauCeti.Prism.ideal (TauCeti.PrismCat.prism Q)
local notation "Iₚ" => Ideal.span {(p.val : C₀)}
local notation "f" => projectiveLineMap k₀
local notation "U" => laurentChart k₀
local notation "R₀" => LaurentPolynomial k₀

private theorem chart_value {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of k₀)) (V : X.AffineEtale)
    (z : letI := adamsAlgebra p N
      C₀ ⊗[k₀] (⋀[chartRing g V]^1 (KaehlerDifferential k₀ (chartRing g V)))) :
    letI := adamsAlgebra p N
    have := chartHom_etale V
    have := ContinuousForms.chartPoint_isIso g V
    adamsSections p N g 1 V (AdicCompletion.of Iₚ _ z) =
      omegaHatInduced Pₚ 1 g (chartHom V) (ContinuousForms.chartPoint g V)
        (AdicCompletion.of Iₚ _ z) := by
  let := adamsAlgebra p N
  have := chartHom_etale V
  have := ContinuousForms.chartPoint_isIso g V
  let a := inducedPresentation Pₚ (ContinuousForms.chartPoint g V)
  apply (omegaHatEval 1 ((adamsCharts p N g).obj V) a).injective
  refine Subtype.ext (funext fun n => ?_)
  exact (adamsSections_of p N g 1 V z n).trans
    (omegaHatInduced_of Pₚ 1 g (chartHom V) (ContinuousForms.chartPoint g V) z n).symm

private theorem algebra_value (b : PLift (Algebra k₀ R₀))
    (w : letI := b.down
      𝟙 _ ≫ (lineOverlap k₀ ≫ f) = specBase (CommAlgCat.of k₀ R₀)) :
    letI := adamsAlgebra p N
    have := lineOverlap_etale k₀
    (letI := b.down
     let x : AffinePoint (lineOverlap k₀ ≫ f) := ⟨CommAlgCat.of k₀ R₀, 𝟙 _, w⟩
     have : IsIso x.map := inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of R₀))))
     omegaHatInduced Pₚ 1 f (lineOverlap k₀) x (AdicCompletion.of Iₚ _
       ((1 : C₀) ⊗ₜ[k₀] oneForm k₀ R₀ (T 1) (T (-1))))) =
      overlapForms Pₚ k₀ 1 (AdicCompletion.of Iₚ _ ((1 : C₀) ⊗ₜ[k₀] LineCohomology.logForm k₀)) := by
  have h : b.down = (inferInstance : Algebra k₀ R₀) := by
    apply Algebra.algebra_ext
    have e := w.symm.trans (overlapPoint k₀).w
    intro r
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective e)) r
  obtain ⟨a⟩ := b
  dsimp only at h
  subst a
  rfl

theorem laurent_section :
    letI := adamsAlgebra p N
    adamsSections p N f 1 U (TateDiagonalUnits.logForm p (chartRing f U) (transition k₀)) =
      overlapForms Pₚ k₀ 1 (AdicCompletion.of Iₚ _ ((1 : C₀) ⊗ₜ[k₀] LineCohomology.logForm k₀)) := by
  let := adamsAlgebra p N
  let t := transition k₀
  refine (chart_value p N f U ((1 : C₀) ⊗ₜ[k₀] oneForm k₀ (chartRing f U) (↑t) (↑t⁻¹))).trans ?_
  exact algebra_value p N ⟨(inferInstance : Algebra k₀ (chartRing f U))⟩
    (ContinuousForms.chartPoint f U).w
