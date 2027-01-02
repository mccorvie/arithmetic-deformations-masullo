module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ContinuousDifferentialForms_Induced
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Away
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

/-!
# The two standard charts of the projective line

Complete, §II.3.8.1, p. 206.

Let `k` be a ring. The open subsets `X₀ ≠ 0` and `X₁ ≠ 0` of the projective line over `k` are
spectra of polynomial rings with coordinates `T = X₁ / X₀` and `S = X₀ / X₁`. Their intersection is
the spectrum of `k[T, T⁻¹]`, with `S = T⁻¹`. The first chart is always `X₀ ≠ 0`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open Masullo.ADIV.PrimeComparison.HodgeTateCup
open Masullo.Foundations.PrismaticSite.ContinuousForms
open Stacks.AlgebraicGeometry.ProjPolyChart
open scoped LaurentPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable (k : Type u) [CommRing k]

/-- The restriction `T ↦ T` from the chart `X₀ ≠ 0` to the overlap. -/
@[expose] def restrictZero : Polynomial k →ₐ[k] k[T;T⁻¹] := Polynomial.toLaurentAlg

/-- The restriction `S ↦ T⁻¹` from the chart `X₁ ≠ 0` to the overlap. -/
@[expose] def restrictOne : Polynomial k →ₐ[k] k[T;T⁻¹] :=
  Polynomial.aeval (LaurentPolynomial.T (-1))

theorem restrictZero_X : restrictZero k Polynomial.X = LaurentPolynomial.T 1 :=
  Polynomial.toLaurent_X

theorem restrictOne_X : restrictOne k Polynomial.X = LaurentPolynomial.T (-1) :=
  Polynomial.aeval_X _

section Coordinates

local notation "G" => polyGrading k 1
local notation "X₀" => (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k)
local notation "X₁" => (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k)
local notation "A₀" => Away G X₀
local notation "A₁" => Away G X₁
local notation "A₀₁" => Away G (X₀ * X₁)
local notation "x₀" => X_mem_one k 1 0
local notation "x₁" => X_mem_one k 1 1

private theorem ring_chart (i j : Fin 2) (h : j ≠ i) :
    ∃ e : Polynomial k ≃+* Away G (MvPolynomial.X i),
      e Polynomial.X = Away.isLocalizationElem (X_mem_one k 1 i) (X_mem_one k 1 j) ∧
        ∀ c, e (Polynomial.C c) = coeffToAway k 1 i c := by
  let σ := {a : Fin 2 // a ≠ i}
  let : Unique σ := ⟨⟨⟨j, h⟩⟩, fun a => Subtype.ext (by
    change a.val = j
    have := a.property
    omega)⟩
  let e := MvPolynomial.uniqueAlgEquiv k σ
  refine ⟨e.symm.toRingEquiv.trans (chartEquiv k 1 i), ?_, fun c ↦ ?_⟩
  swap
  · have hc : e.symm (Polynomial.C c) = MvPolynomial.C c := by
      change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (⟨j, h⟩ : σ)) (Polynomial.C c) = _
      rw [Polynomial.eval₂_C]
    change chartEquiv k 1 i (e.symm (Polynomial.C c)) = _
    rw [hc, chartEquiv_apply, chartHom_C]
  have he : e.symm Polynomial.X = MvPolynomial.X (⟨j, h⟩ : σ) := by
    change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (⟨j, h⟩ : σ)) Polynomial.X = _
    rw [Polynomial.eval₂_X]
  change chartEquiv k 1 i (e.symm Polynomial.X) = _
  rw [he, chartEquiv_apply, chartHom_X]
  ext
  simp only [chartCoord, Away.isLocalizationElem, Away.val_mk, pow_one]

private def left : A₀ →+* A₀₁ := awayMap G x₁ rfl
private def right : A₁ →+* A₀₁ := awayMap G x₀ (mul_comm X₀ X₁)

private theorem same_constants (c : k) :
    left k (coeffToAway k 1 0 c) = right k (coeffToAway k 1 1 c) := by
  rw [coeffToAway_eq_mk, coeffToAway_eq_mk]
  ext
  simp only [left, right, awayMap_mk, Away.val_mk, pow_zero, mul_one]

private theorem inverse_coordinates :
    left k (Away.isLocalizationElem x₀ x₁) * right k (Away.isLocalizationElem x₁ x₀) = 1 := by
  ext
  simp only [left, right, val_mul, val_one, Away.isLocalizationElem, awayMap_mk, Away.val_mk,
    Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
  ring

open LaurentPolynomial in
private theorem ring_overlap (e : Polynomial k ≃+* A₀)
    (h : e Polynomial.X = Away.isLocalizationElem x₀ x₁)
    (hc : ∀ c, e (Polynomial.C c) = coeffToAway k 1 0 c) :
    ∃ b : k[T;T⁻¹] ≃+* A₀₁, b (T 1) = left k (Away.isLocalizationElem x₀ x₁) ∧
        b (T (-1)) = right k (Away.isLocalizationElem x₁ x₀) ∧
          ∀ c, b (C c) = left k (coeffToAway k 1 0 c) := by
  let := (left k).toAlgebra
  have ht : IsLocalization.Away (Away.isLocalizationElem x₀ x₁) A₀₁ :=
    Away.isLocalization_mul x₀ x₁ rfl (by decide)
  have hm : Submonoid.map e.toMonoidHom (Submonoid.powers Polynomial.X) =
      Submonoid.powers (Away.isLocalizationElem x₀ x₁) := by
    rw [Submonoid.map_powers, ← h]
    rfl
  let b := IsLocalization.ringEquivOfRingEquiv k[T;T⁻¹] A₀₁ e hm
  have hb : b (T 1) = left k (Away.isLocalizationElem x₀ x₁) := by
    rw [← Polynomial.toLaurent_X, ← algebraMap_eq_toLaurent, ← h]
    exact IsLocalization.ringEquivOfRingEquiv_eq hm _
  refine ⟨b, hb, ?_, fun c ↦ ?_⟩
  swap
  · rw [← Polynomial.toLaurent_C, ← algebraMap_eq_toLaurent, ← hc]
    exact IsLocalization.ringEquivOfRingEquiv_eq hm _
  have hi : b (T (-1)) * left k (Away.isLocalizationElem x₀ x₁) = 1 := by
    rw [← hb, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  exact left_inv_eq_right_inv hi (inverse_coordinates k)

private theorem away_base (i : Fin 2) :
    Proj.awayι G (MvPolynomial.X i) (X_mem_one k 1 i) Nat.one_pos ≫ projectiveLineMap k =
      Spec.map (CommRingCat.ofHom (coeffToAway k 1 i)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Proj.awayι_toSpecZero G (MvPolynomial.X i) (X_mem_one k 1 i) Nat.one_pos)).trans ?_)
  exact (Spec.map_comp _ _).symm

/-- The identification of `k[T]` with the coordinate ring of the open set `Xᵢ ≠ 0`. -/
def coordinateEquiv (i j : Fin 2) (h : j ≠ i) : Polynomial k ≃+* Away G (MvPolynomial.X i) :=
  (ring_chart k i j h).choose

/-- The coordinate of the chart `Xᵢ ≠ 0` is `Xⱼ / Xᵢ`. -/
theorem coordinateEquiv_X (i j : Fin 2) (h : j ≠ i) : coordinateEquiv k i j h Polynomial.X =
    Away.isLocalizationElem (X_mem_one k 1 i) (X_mem_one k 1 j) :=
  (ring_chart k i j h).choose_spec.1

theorem coordinateEquiv_C (i j : Fin 2) (h : j ≠ i) (c : k) :
    coordinateEquiv k i j h (Polynomial.C c) = coeffToAway k 1 i c :=
  (ring_chart k i j h).choose_spec.2 c

/-- The standard chart `Spec k[Xⱼ / Xᵢ]` of the projective line over `k`. -/
@[expose] def lineChart (i j : Fin 2) (h : j ≠ i) : Spec (CommRingCat.of (Polynomial k)) ⟶
    Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k) :=
  Spec.map (CommRingCat.ofHom (coordinateEquiv k i j h).symm.toRingHom) ≫
    Proj.awayι (polyGrading k 1) (MvPolynomial.X i) (X_mem_one k 1 i) Nat.one_pos

private theorem equiv_isIso {E E' : Type u} [CommRing E] [CommRing E'] (e : E ≃+* E') :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  inferInstanceAs (IsIso (Scheme.Spec.map e.toCommRingCatIso.hom.op))

private theorem equiv_symm {E E' : Type u} [CommRing E] [CommRing E'] (e : E ≃+* E') :
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) =
      𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact e.apply_symm_apply x

/-- The standard chart is the inclusion of the open set `Xᵢ ≠ 0`, read in its coordinate. -/
theorem lineChart_coordinate (i j : Fin 2) (h : j ≠ i) :
    Spec.map (CommRingCat.ofHom (coordinateEquiv k i j h).toRingHom) ≫ lineChart k i j h =
      Proj.awayι (polyGrading k 1) (MvPolynomial.X i) (X_mem_one k 1 i) Nat.one_pos := by
  rw [lineChart, ← Category.assoc, equiv_symm, Category.id_comp]

theorem lineChart_isOpenImmersion (i j : Fin 2) (h : j ≠ i) :
    IsOpenImmersion (lineChart k i j h) := by
  have := equiv_isIso (coordinateEquiv k i j h).symm
  exact inferInstanceAs (IsOpenImmersion (_ ≫ _))

/-- The standard charts are maps over `k`. -/
theorem lineChart_base (i j : Fin 2) (h : j ≠ i) :
    lineChart k i j h ≫ projectiveLineMap k = specBase (CommAlgCat.of k (Polynomial k)) := by
  rw [lineChart]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (away_base k i)).trans ?_)
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  exact (RingEquiv.symm_apply_eq _).mpr (coordinateEquiv_C k i j h c).symm

/-- Paper: Complete §II.3.8.1, p. 206. The two standard charts cover the projective line. -/
theorem lineChart_cover (x : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)) :
    (∃ y, lineChart k 0 1 (by decide) y = x) ∨ ∃ y, lineChart k 1 0 (by decide) y = x := by
  have h : x ∈ (⨆ i : Fin 2, Proj.basicOpen G (MvPolynomial.X i)) := by
    rw [iSup_basicOpen_X_eq_top k 1]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  have key (i j : Fin 2) (h : j ≠ i) (hi : x ∈ Proj.basicOpen G (MvPolynomial.X i)) :
      ∃ y, lineChart k i j h y = x := by
    rw [← Proj.opensRange_awayι G (MvPolynomial.X i) (X_mem_one k 1 i) Nat.one_pos] at hi
    obtain ⟨z, hz⟩ := hi
    rw [← lineChart_coordinate k i j h] at hz
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm.trans hz⟩
  match i with
  | 0 => exact .inl (key 0 1 _ hi)
  | 1 => exact .inr (key 1 0 _ hi)

private theorem away_pullback : IsPullback (Spec.map (CommRingCat.ofHom (left k)))
    (Spec.map (CommRingCat.ofHom (right k)))
    (Proj.awayι G X₀ x₀ Nat.one_pos) (Proj.awayι G X₁ x₁ Nat.one_pos) := by
  refine IsPullback.of_iso_pullback ⟨?_⟩
    (Proj.pullbackAwayιIso G x₀ Nat.one_pos x₁ Nat.one_pos rfl).symm ?_ ?_
  · rw [left, right, Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  · exact Proj.pullbackAwayιIso_inv_fst G x₀ Nat.one_pos x₁ Nat.one_pos rfl
  · exact Proj.pullbackAwayιIso_inv_snd G x₀ Nat.one_pos x₁ Nat.one_pos rfl

/-- Paper: Complete §II.3.8.1, p. 206. The charts `Spec k[T]` and `Spec k[S]` of the projective
line, with `T = X₁ / X₀` and `S = X₀ / X₁`, meet in `Spec k[T, T⁻¹]` along `T ↦ T` and
`S ↦ T⁻¹`. -/
theorem lineChart_isPullback : IsPullback (specMap (restrictZero k)) (specMap (restrictOne k))
    (lineChart k 0 1 (by decide)) (lineChart k 1 0 (by decide)) := by
  obtain ⟨b, h₀, h₁, hc⟩ := ring_overlap k (coordinateEquiv k 0 1 (by decide))
    (coordinateEquiv_X k 0 1 _) (coordinateEquiv_C k 0 1 _)
  have := equiv_isIso b
  have := equiv_isIso (coordinateEquiv k 0 1 (by decide))
  have := equiv_isIso (coordinateEquiv k 1 0 (by decide))
  refine (away_pullback k).of_iso (asIso (Spec.map (CommRingCat.ofHom b.toRingHom)))
    (asIso (Spec.map (CommRingCat.ofHom (coordinateEquiv k 0 1 _).toRingHom)))
    (asIso (Spec.map (CommRingCat.ofHom (coordinateEquiv k 1 0 _).toRingHom)))
    (Iso.refl _) ?_ ?_ ?_ ?_
  · refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
    refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_)
    · exact (congrArg (left k) (coordinateEquiv_C k 0 1 _ c)).trans
        ((hc c).symm.trans (congrArg b (Polynomial.toLaurent_C c).symm))
    · exact (congrArg (left k) (coordinateEquiv_X k 0 1 _)).trans
        (h₀.symm.trans (congrArg b (restrictZero_X k).symm))
  · refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
    refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_)
    · exact (congrArg (right k) (coordinateEquiv_C k 1 0 _ c)).trans
        ((same_constants k c).symm.trans ((hc c).symm.trans (congrArg b
          ((restrictOne k).commutes c).symm)))
    · exact (congrArg (right k) (coordinateEquiv_X k 1 0 _)).trans
        (h₁.symm.trans (congrArg b (restrictOne_X k).symm))
  · exact (Category.comp_id _).trans (lineChart_coordinate k 0 1 _).symm
  · exact (Category.comp_id _).trans (lineChart_coordinate k 1 0 _).symm

end Coordinates

end Masullo.ADIV.PrimeComparison.LineCohomology
