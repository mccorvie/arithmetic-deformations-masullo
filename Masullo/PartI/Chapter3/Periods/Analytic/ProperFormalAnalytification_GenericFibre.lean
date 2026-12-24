module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_ModelCover

/-!
# The affine cover of the scheme-theoretic generic fibre

Construct the model data directly from a finite type affine cover, and
identify the localized opens with an open cover of the actual pullback.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits TopologicalSpace
open PreAdicSpace

open Huber ValuationSpectrum
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[K])} {s : W ⟶ Spec (CommRingCat.of 𝒪[K])}

theorem field_localization (π : 𝒪[K]) (hπ : IsPseudoUniformizer (π : K)) :
    IsLocalization.Away π K := by
  apply Subring.isLocalizationAway_of_isOpen _ _ π hπ.isTopologicallyNilpotent hπ.isUnit
  rw [← base_plus]
  exact (base K).isRingOfIntegralElements.isOpen

namespace ModelOpen

/-- Obtain all algebraic and analytic presentations from a single affine
open of finite type. This construction does not require flatness. -/
@[expose] def ofFiniteType (p : Y ⟶ Spec (CommRingCat.of 𝒪[K]))
    (π : 𝒪[K]) (hπ : IsPseudoUniformizer (π : K))
    (R : Type) [CommRing R] [Algebra 𝒪[K] R] [Algebra.FiniteType 𝒪[K] R]
    (j : Spec (CommRingCat.of R) ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j]
    (hj : j ≫ p = sp (algebraMap 𝒪[K] R)) : ModelOpen p := by
  let r := algebraMap 𝒪[K] R π
  let A := Localization.Away r
  have := field_localization π hπ
  let u := IsLocalization.Away.map K A (algebraMap 𝒪[K] R) π
  letI := u.toAlgebra
  have hs (t : 𝒪[K]) : algebraMap R A (algebraMap 𝒪[K] R t) = algebraMap K A t.val :=
    (IsLocalization.Away.map_eq (algebraMap 𝒪[K] R) π K A t).symm
  have h := Model.exists_presentation (r := r) hπ hs (hs π)
  exact { R := R, j := j, base_eq := hj, π := π, hπ := hπ, A := A,
          P := h.choose, M := h.choose_spec.2.some }

theorem ofFiniteType_j (p : Y ⟶ Spec (CommRingCat.of 𝒪[K]))
    (π : 𝒪[K]) (hπ : IsPseudoUniformizer (π : K))
    (R : Type) [CommRing R] [Algebra 𝒪[K] R] [Algebra.FiniteType 𝒪[K] R]
    (j : Spec (CommRingCat.of R) ⟶ Y) [AlgebraicGeometry.IsOpenImmersion j]
    (hj : j ≫ p = sp (algebraMap 𝒪[K] R)) :
    (ofFiniteType p π hπ R j hj).j = j := by rfl

end ModelOpen

/-- The input to the comparison can be an ordinary finite type affine open cover. -/
def ModelCover.ofAffineCover (p : Y ⟶ Spec (CommRingCat.of 𝒪[K]))
    (π : 𝒪[K]) (hπ : IsPseudoUniformizer (π : K))
    {ι : Type} (R : ι → CommRingCat.{0}) [∀ i, Algebra 𝒪[K] (R i)]
    [∀ i, Algebra.FiniteType 𝒪[K] (R i)] (j : ∀ i, Spec (R i) ⟶ Y)
    [∀ i, AlgebraicGeometry.IsOpenImmersion (j i)]
    (hj : ∀ i, j i ≫ p = sp (algebraMap 𝒪[K] (R i)))
    (cover : ∀ y : Y, ∃ i, y ∈ Set.range (j i)) : ModelCover p where
  I := ι
  U i := ModelOpen.ofFiniteType p π hπ (R i) (j i) (hj i)
  cover := cover

local notation "η" => sp (Subring.subtype 𝒪[K])

namespace ModelOpen

variable (U : ModelOpen p)

/-- The algebraic chart in the actual generic fibre. -/
def fibreOpen : Spec (CommRingCat.of U.A) ⟶ pullback p η :=
  pullback.lift U.generic (sp (algebraMap K U.A))
    (by rw [← sp_comp]; exact (U.window .algebraic).base_eq)

theorem fibreOpen_fst : U.fibreOpen ≫ pullback.fst p η = U.generic :=
  pullback.lift_fst _ _ _

theorem fibreOpen_snd : U.fibreOpen ≫ pullback.snd p η = sp (algebraMap K U.A) :=
  pullback.lift_snd _ _ _

instance fibreOpen_open : AlgebraicGeometry.IsOpenImmersion U.fibreOpen := by
  have := field_localization U.π U.hπ
  have : AlgebraicGeometry.IsOpenImmersion η :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization U.π
  have he : AlgebraicGeometry.IsOpenImmersion (U.fibreOpen ≫ pullback.fst p η) :=
    U.fibreOpen_fst.symm ▸ U.genericOpen
  exact AlgebraicGeometry.IsOpenImmersion.of_comp _ (pullback.fst p η)

/-- The localized chart is precisely the inverse image of the model open. -/
theorem mem_fibreOpen (x : ↥(pullback p η)) :
    x ∈ Set.range U.fibreOpen ↔ pullback.fst p η x ∈ Set.range U.j := by
  have := field_localization U.π U.hπ
  have : AlgebraicGeometry.IsOpenImmersion η :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization U.π
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Scheme.Hom.comp_apply, fibreOpen_fst]
    exact ⟨sp (algebraMap U.R U.A) y, rfl⟩
  rintro ⟨y, hy⟩
  have h : sp (algebraMap 𝒪[K] U.R) y ∈ Set.range η := by
    rw [← U.base_eq, Scheme.Hom.comp_apply, hy, ← Scheme.Hom.comp_apply, pullback.condition]
    exact ⟨pullback.snd p η x, rfl⟩
  change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap 𝒪[K] K)) at h
  rw [PrimeSpectrum.localization_away_comap_range K U.π] at h
  have hy' : y ∈ Set.range (sp (algebraMap U.R U.A)) := by
    change _ ∈ Set.range (PrimeSpectrum.comap (algebraMap U.R U.A))
    rw [PrimeSpectrum.localization_away_comap_range U.A (algebraMap 𝒪[K] U.R U.π)]
    exact h
  obtain ⟨z, hz⟩ := hy'
  refine ⟨z, (pullback.fst p η).isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, fibreOpen_fst, generic, Scheme.Hom.comp_apply, hz, hy]

end ModelOpen

/-- The algebraic charts analytified in `ModelCover.analytification` cover the
scheme-theoretic base change to K. -/
theorem ModelCover.generic_cover (D : ModelCover p) (x : ↥(pullback p η)) :
    ∃ i, x ∈ Set.range (D.U i).fibreOpen := by
  obtain ⟨i, hi⟩ := D.cover (pullback.fst p η x)
  exact ⟨i, ((D.U i).mem_fibreOpen x).mpr hi⟩

end Masullo.Foundations.PrismaticSite.Analytification
