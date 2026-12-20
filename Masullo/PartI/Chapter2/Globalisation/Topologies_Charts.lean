module

public import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Away
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! # The two coordinate rings and their common Laurent localization

We identify the actual restriction maps of Γ on the projective line, using the
homogeneous localization descriptions of the standard opens. -/

noncomputable section
namespace Masullo.Complete.Globalisation.LineDescent

open AlgebraicGeometry CategoryTheory Opposite HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "G" => polyGrading ℤ 1
local notation "X₀" => (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ)
local notation "X₁" => (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ)
local notation "PZ" => (AlgebraicGeometry.Proj (polyGrading ℤ 1))
local notation "P" => Polynomial ℤ
local notation "B" => LaurentPolynomial ℤ

local notation "A₀" => Away G X₀
local notation "A₁" => Away G X₁
local notation "A₀₁" => Away G (X₀ * X₁)
local notation "x₀" => X_mem_one ℤ 1 0
local notation "x₁" => X_mem_one ℤ 1 1

private theorem ring_chart (i j : Fin 2) (h : j ≠ i) :
    ∃ e : P ≃+* Away G (MvPolynomial.X i),
      e Polynomial.X = Away.isLocalizationElem (X_mem_one ℤ 1 i) (X_mem_one ℤ 1 j) := by
  let σ := {a : Fin 2 // a ≠ i}
  let : Unique σ := ⟨⟨⟨j, h⟩⟩, fun a => Subtype.ext (by
    change a.val = j
    have := a.property
    omega)⟩
  let e := MvPolynomial.uniqueAlgEquiv ℤ σ
  refine ⟨e.symm.toRingEquiv.trans (chartEquiv ℤ 1 i), ?_⟩
  have he : e.symm Polynomial.X = MvPolynomial.X (⟨j, h⟩ : σ) := by
    change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (⟨j, h⟩ : σ)) Polynomial.X = _
    rw [Polynomial.eval₂_X]
  change chartEquiv ℤ 1 i (e.symm Polynomial.X) = _
  rw [he, chartEquiv_apply, chartHom_X]
  ext
  simp only [chartCoord, Away.isLocalizationElem, Away.val_mk, pow_one]

private def i₀ : A₀ →+* A₀₁ := awayMap G x₁ rfl
private def i₁ : A₁ →+* A₀₁ := awayMap G x₀ (mul_comm X₀ X₁)

private theorem inverse_coordinates :
    i₀ (Away.isLocalizationElem x₀ x₁) * i₁ (Away.isLocalizationElem x₁ x₀) = 1 := by
  ext
  simp only [i₀, i₁, val_mul, val_one, Away.isLocalizationElem, awayMap_mk, Away.val_mk,
    Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
  ring

open LaurentPolynomial in
private theorem ring_overlap (e : P ≃+* A₀) (h : e Polynomial.X = Away.isLocalizationElem x₀ x₁) :
    ∃ b : B ≃+* A₀₁, b (T 1) = i₀ (Away.isLocalizationElem x₀ x₁) ∧
        b (T (-1)) = i₁ (Away.isLocalizationElem x₁ x₀) := by
  let := i₀.toAlgebra
  have ht : IsLocalization.Away (Away.isLocalizationElem x₀ x₁) A₀₁ :=
    Away.isLocalization_mul x₀ x₁ rfl (by decide)
  have hm : Submonoid.map e.toMonoidHom (Submonoid.powers Polynomial.X) =
      Submonoid.powers (Away.isLocalizationElem x₀ x₁) := by
    rw [Submonoid.map_powers, ← h]
    rfl
  let b := IsLocalization.ringEquivOfRingEquiv B A₀₁ e hm
  have hb : b (T 1) = i₀ (Away.isLocalizationElem x₀ x₁) := by
    rw [← Polynomial.toLaurent_X, ← algebraMap_eq_toLaurent, ← h]
    exact IsLocalization.ringEquivOfRingEquiv_eq hm _
  refine ⟨b, hb, ?_⟩
  have hi : b (T (-1)) * i₀ (Away.isLocalizationElem x₀ x₁) = 1 := by
    rw [← hb, ← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]
  exact left_inv_eq_right_inv hi inverse_coordinates

local notation "U₀" => Proj.basicOpen G X₀
local notation "U₁" => Proj.basicOpen G X₁

private theorem restrict_away (f g : MvPolynomial (Fin 2) ℤ)
    (hf : f ∈ G 1) (hg : g ∈ G 1) (he : X₀ * X₁ = f * g)
    (j : Proj.basicOpen G (X₀ * X₁) ≤ Proj.basicOpen G f) (x : Away G f) :
    let e := (Proj.basicOpenIsoAway G f hf (by decide)).commRingCatIsoToRingEquiv
    let a := (Proj.basicOpenIsoAway G (X₀ * X₁)
      (SetLike.mul_mem_graded x₀ x₁) (by decide)).commRingCatIsoToRingEquiv
    (PZ).presheaf.map (homOfLE j).op (e x) = a (awayMap G hg he x) := by
  change (Proj.awayToSection G f ≫ (PZ).presheaf.map (homOfLE j).op) x =
    (CommRingCat.ofHom (awayMap G hg he) ≫ Proj.awayToSection G (X₀ * X₁)) x
  rw [Proj.awayMap_awayToSection G hg he]

open LaurentPolynomial in
/-- Paper: Complete Proposition I.2.3.3.2, p. 67. The rings of the two standard
affine opens are polynomial rings, and on their intersection the variables
restrict to T and T⁻¹ in a single Laurent polynomial ring. -/
public theorem coordinates (W : (PZ).Opens) (hW : W = U₀ ⊓ U₁)
    (hl : W ≤ U₀) (hr : W ≤ U₁) :
    ∃ (l : P ≃+* Γ(PZ, U₀)) (r : P ≃+* Γ(PZ, U₁)) (b : B ≃+* Γ(PZ, W)),
      ((PZ).presheaf.map (homOfLE hl).op).hom.comp l.toRingHom =
        b.toRingHom.comp (Polynomial.aeval (T 1 : B)).toRingHom ∧
      ((PZ).presheaf.map (homOfLE hr).op).hom.comp r.toRingHom =
        b.toRingHom.comp (Polynomial.aeval (T (-1) : B)).toRingHom := by
  rw [← Proj.basicOpen_mul] at hW
  subst W
  obtain ⟨l, hl'⟩ := ring_chart 0 1 (by decide)
  obtain ⟨r, hr'⟩ := ring_chart 1 0 (by decide)
  obtain ⟨b, hb, hb'⟩ := ring_overlap l hl'
  let e₀ := (Proj.basicOpenIsoAway G X₀ x₀ (by decide)).commRingCatIsoToRingEquiv
  let e₁ := (Proj.basicOpenIsoAway G X₁ x₁ (by decide)).commRingCatIsoToRingEquiv
  let a := (Proj.basicOpenIsoAway G (X₀ * X₁)
    (SetLike.mul_mem_graded x₀ x₁) (by decide)).commRingCatIsoToRingEquiv
  refine ⟨l.trans e₀, r.trans e₁, b.trans a, ?_, ?_⟩
  · apply Polynomial.ringHom_ext
    · intro i
      have hi : Polynomial.C i = (i : P) := by simpa only [Int.cast_id] using (map_intCast (Polynomial.C : ℤ →+* P) i)
      rw [hi, map_intCast, map_intCast]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.trans_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X, hl', hb]
      exact restrict_away X₀ X₁ x₀ x₁ rfl hl _
  · apply Polynomial.ringHom_ext
    · intro i
      have hi : Polynomial.C i = (i : P) := by simpa only [Int.cast_id] using (map_intCast (Polynomial.C : ℤ →+* P) i)
      rw [hi, map_intCast, map_intCast]
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.trans_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.aeval_X, hr', hb']
      exact restrict_away X₁ X₀ x₁ x₀ (mul_comm X₀ X₁) hr _

end Masullo.Complete.Globalisation.LineDescent
