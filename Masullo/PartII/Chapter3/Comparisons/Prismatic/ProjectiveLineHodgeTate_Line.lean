module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Assemble
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Cover
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Differentials
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Forms

/-!
# The formal projective line and forms on its charts

Complete, §II.3.8.1, p. 206, and Theorem II.3.8.3.1, pp. 209–210.

Let `P` be a bounded prism with residue ring `C` and let `k → C` be a ring map. Let `Y` be the
`p`-completion of the base change to `C` of the projective line over `k`. Its two standard charts
cover `Y`. On the charts and on their overlap the continuous `j`-forms are the completed base
changes of the `j`-forms of `k[T]` and `k[T, T⁻¹]`, and restriction is the completed base change of
restriction.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped TensorProduct LaurentPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

section Overlap

variable (k : Type u) [CommRing k]

/-- The inclusion of the overlap of the two standard charts. -/
@[expose] def lineOverlap : Spec (CommRingCat.of k[T;T⁻¹]) ⟶
    Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
  specMap (restrictZero k) ≫ lineChart k 0 1 (by decide)

theorem lineOverlap_eq :
    specMap (restrictOne k) ≫ lineChart k 1 0 (by decide) = lineOverlap k :=
  (lineChart_isPullback k).w.symm

theorem lineOverlap_isOpenImmersion : IsOpenImmersion (lineOverlap k) := by
  have h₀ := lineChart_isOpenImmersion k 0 1 (by decide)
  have h₁ := lineChart_isOpenImmersion k 1 0 (by decide)
  have : IsOpenImmersion (specMap (restrictZero k)) :=
    MorphismProperty.of_isPullback (lineChart_isPullback k).flip h₁
  exact inferInstanceAs (IsOpenImmersion (_ ≫ _))

theorem lineChart_etale (i j : Fin 2) (h : j ≠ i) : Etale (lineChart k i j h) :=
  have := lineChart_isOpenImmersion k i j h
  inferInstance

theorem lineOverlap_etale : Etale (lineOverlap k) :=
  have := lineOverlap_isOpenImmersion k
  inferInstance

/-- The coordinate ring of a standard chart. -/
@[expose] def chartPoint (i j : Fin 2) (h : j ≠ i) :
    AffinePoint (lineChart k i j h ≫ projectiveLineMap k) :=
  ⟨CommAlgCat.of k (Polynomial k), 𝟙 _, (Category.id_comp _).trans (lineChart_base k i j h)⟩

/-- The coordinate ring of the overlap. -/
@[expose] def overlapPoint : AffinePoint (lineOverlap k ≫ projectiveLineMap k) :=
  ⟨CommAlgCat.of k k[T;T⁻¹], 𝟙 _, (Category.id_comp _).trans ((Category.assoc _ _ _).trans
    ((congrArg (specMap (restrictZero k) ≫ ·) (lineChart_base k 0 1 (by decide))).trans
      ((Spec.map_comp _ _).symm.trans (congrArg Spec.map
        (CommRingCat.hom_ext (RingHom.ext (restrictZero k).commutes))))))⟩

theorem chartPoint_isIso (i j : Fin 2) (h : j ≠ i) : IsIso (chartPoint k i j h).map :=
  inferInstanceAs (IsIso (𝟙 _))

theorem overlapPoint_isIso : IsIso (overlapPoint k).map := inferInstanceAs (IsIso (𝟙 _))

end Overlap

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p)

local notation "C" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "I" => Ideal.span {(p : C)}

variable (k : Type u) [CommRing k] [Algebra k (P.obj.carrier ⧸ P.obj.prism.ideal)]

local notation "Y" => completionOver P (projectiveLineMap k)

/-- The formal étale chart of a standard chart. -/
@[expose] def formalChart (i j : Fin 2) (h : j ≠ i) : FormalEt Y :=
  have := lineChart_etale k i j h
  inducedChart P (projectiveLineMap k) (lineChart k i j h)

/-- The formal étale chart of the overlap. -/
@[expose] def formalOverlap : FormalEt Y :=
  have := lineOverlap_etale k
  inducedChart P (projectiveLineMap k) (lineOverlap k)

/-- The inclusion of a standard chart into the formal projective line. -/
@[expose] def formalChartWhole (i j : Fin 2) (h : j ≠ i) :
    formalChart P k i j h ⟶ FormalEt.whole Y :=
  have := lineChart_etale k i j h
  inducedWhole P (projectiveLineMap k) (lineChart k i j h)

/-- The inclusion of the overlap into the chart `X₀ ≠ 0`. -/
@[expose] def overlapZero : formalOverlap P k ⟶ formalChart P k 0 1 (by decide) :=
  have := lineChart_etale k 0 1 (by decide)
  have := lineOverlap_etale k
  inducedChartMap P (projectiveLineMap k) (lineChart k 0 1 (by decide)) (lineOverlap k)
    (specMap (restrictZero k)) rfl

/-- The inclusion of the overlap into the chart `X₁ ≠ 0`. -/
@[expose] def overlapOne : formalOverlap P k ⟶ formalChart P k 1 0 (by decide) :=
  have := lineChart_etale k 1 0 (by decide)
  have := lineOverlap_etale k
  inducedChartMap P (projectiveLineMap k) (lineChart k 1 0 (by decide)) (lineOverlap k)
    (specMap (restrictOne k)) (lineOverlap_eq k)

/-- Paper: Complete §II.3.8.1, p. 206. The formal projective line is covered by the completions of
its two standard charts, which meet in the completion of the overlap. -/
theorem lineCharts : TwoCharts (JEt Y) (formalChartWhole P k 0 1 (by decide))
    (formalChartWhole P k 1 0 (by decide)) (overlapZero P k) (overlapOne P k) :=
  have := lineChart_isOpenImmersion k 0 1 (by decide)
  have := lineChart_isOpenImmersion k 1 0 (by decide)
  have := lineChart_etale k 0 1 _
  have := lineChart_etale k 1 0 _
  have := lineOverlap_etale k
  twoCharts_of_isPullback P (projectiveLineMap k) (lineChart k 0 1 _) (lineChart k 1 0 _)
    (lineOverlap k) _ _ rfl (lineOverlap_eq k) (lineChart_isPullback k) (lineChart_cover k)

theorem formalChart_affine (i j : Fin 2) (h : j ≠ i) : formalChart P k i j h ∈ affineCharts Y :=
  have := lineChart_etale k i j h
  inducedChart_mem_affineCharts P (projectiveLineMap k) (lineChart k i j h)

theorem formalOverlap_affine : formalOverlap P k ∈ affineCharts Y :=
  have := lineOverlap_etale k
  inducedChart_mem_affineCharts P (projectiveLineMap k) (lineOverlap k)

section Sections

/-- Restriction of completed forms is the completed base change of restriction. -/
private theorem restrict_eq {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
    (ρ : R →ₐ[k] R') (j : ℕ)
    (z : AdicCompletion I (C ⊗[k] ⋀[R]^j (KaehlerDifferential k R))) :
    restrict ρ j I z = hatMap I (pullForms ρ j) z := by
  apply AdicCompletion.ext
  intro n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I _ n z)
  refine (restrict_val I j ρ ⟨{(p : C)}, by rw [Finset.coe_singleton]⟩ z n y hy.symm).trans ?_
  exact congrArg (((pullForms ρ j).baseChange C).reduceModIdeal (I ^ n)) hy

/-- Continuous forms on a standard chart. -/
@[expose] def chartForms (i l : Fin 2) (h : l ≠ i) (j : ℕ) :
    AdicCompletion I (C ⊗[k] ⋀[Polynomial k]^j (KaehlerDifferential k (Polynomial k))) ≃ₗ[C]
      (omegaHat Y j).obj.obj (op (formalChart P k i l h)) :=
  have := lineChart_etale k i l h
  have := chartPoint_isIso k i l h
  omegaHatInduced P j (projectiveLineMap k) (lineChart k i l h) (chartPoint k i l h)

/-- Continuous forms on the overlap. -/
@[expose] def overlapForms (j : ℕ) :
    AdicCompletion I (C ⊗[k] ⋀[k[T;T⁻¹]]^j (KaehlerDifferential k k[T;T⁻¹])) ≃ₗ[C]
      (omegaHat Y j).obj.obj (op (formalOverlap P k)) :=
  have := lineOverlap_etale k
  have := overlapPoint_isIso k
  omegaHatInduced P j (projectiveLineMap k) (lineOverlap k) (overlapPoint k)

theorem overlapForms_zero (j : ℕ)
    (z : AdicCompletion I (C ⊗[k] ⋀[Polynomial k]^j (KaehlerDifferential k (Polynomial k)))) :
    (omegaHat Y j).obj.map (overlapZero P k).op (chartForms P k 0 1 (by decide) j z) =
      overlapForms P k j (hatMap I (pullForms (restrictZero k) j) z) := by
  have := lineChart_etale k 0 1 (by decide)
  have := lineOverlap_etale k
  have := chartPoint_isIso k 0 1 (by decide)
  have := overlapPoint_isIso k
  rw [← restrict_eq]
  exact omegaHatInduced_map P j (projectiveLineMap k) (lineChart k 0 1 _)
    (lineOverlap k) (specMap (restrictZero k)) rfl (chartPoint k 0 1 _) (overlapPoint k)
    (restrictZero k) ((Category.comp_id _).trans (Category.id_comp _).symm) z

theorem overlapForms_one (j : ℕ)
    (z : AdicCompletion I (C ⊗[k] ⋀[Polynomial k]^j (KaehlerDifferential k (Polynomial k)))) :
    (omegaHat Y j).obj.map (overlapOne P k).op (chartForms P k 1 0 (by decide) j z) =
      overlapForms P k j (hatMap I (pullForms (restrictOne k) j) z) := by
  have := lineChart_etale k 1 0 (by decide)
  have := lineOverlap_etale k
  have := chartPoint_isIso k 1 0 (by decide)
  have := overlapPoint_isIso k
  rw [← restrict_eq]
  exact omegaHatInduced_map P j (projectiveLineMap k) (lineChart k 1 0 _)
    (lineOverlap k) (specMap (restrictOne k)) (lineOverlap_eq k) (chartPoint k 1 0 _)
    (overlapPoint k) (restrictOne k) ((Category.comp_id _).trans (Category.id_comp _).symm) z

end Sections

end Masullo.ADIV.PrimeComparison.LineCohomology
