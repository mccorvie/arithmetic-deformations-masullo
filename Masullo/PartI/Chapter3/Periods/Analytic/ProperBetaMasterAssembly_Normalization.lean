module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Tests
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaMasterAssembly_Gaussian

/-!
# Why a normalization is needed in degree zero

The following sign test concerns the input interface for pasting. It makes
no assertion about the canonical map of BMS. Changing the sign of the
linear map into completed constants preserves the two squares and both
invertibility conditions. The two signs cannot both preserve products.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaMaster

open CategoryTheory AlgebraicGeometry EtaleComparison
open scoped TensorProduct

local notation "B₂" => Localization.Away (((2 : ℕ+) : ℕ) : ℤ)
local notation "L₂" => LaurentSeries B₂
local notation "Q₀" => QY gaussian.hom gs 0
local notation "V₀" => VY gaussian.hom 0

variable {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData 2 p}
  {a : AnalyticData 2 p}

local notation "T" => Localization.Away (PeriodData.μ d)
local instance signLaurent : Algebra L₂ T := d.toTp.toAlgebra
local instance signPadic : Algebra ℤ_[p.val] T := (ProperBeta.padicScalars d).toAlgebra

section

variable {Z : Scheme.{0}} {g : Z ⟶ Spec (CommRingCat.of B₂)}

private def reverseScalar {s : Smooth g} {h : IsProper g} (u : Maps d g a s h) :
    Maps d g a s h where
  q := u.q
  scalar n := -u.scalar n

private theorem reverseQ {s : Smooth g} {h : IsProper g} (u : Maps d g a s h)
    (n : ℕ) (x : _) : (reverseScalar u).qMap n x = u.qMap n x := by
  rw [Maps.qMap_apply, Maps.qMap_apply]
  rfl

private theorem reverseBMS {s : Smooth g} {h : IsProper g} (u : Maps d g a s h)
    (n : ℕ) (x : _) : (reverseScalar u).bmsMap n x = -u.bmsMap n x := by
  rw [Maps.bmsMap_apply, Maps.bmsMap_apply]
  exact map_neg _ (u.scalar n x)

end

section

variable (m : NaturalMaps d a)

private def reverseMaps : NaturalMaps d a where
  app g s h := reverseScalar (m.app g s h)
  pull := m.pull
  q_natural s t hX hY n f x := by
    rw [reverseQ, reverseQ]
    exact m.q_natural s t hX hY n f x
  bms_natural s t hX hY n f x := by
    rw [reverseBMS, reverseBMS, map_neg, m.bms_natural s t hX hY n f x]

private theorem reverseQIso (hq : m.QIso) : (reverseMaps m).QIso :=
  fun g s h => hq g s h

private theorem reverseBMSIso (hb : m.BMSIso) : (reverseMaps m).BMSIso := by
  intro Z g s h n
  change Function.Bijective ((reverseScalar (m.app g s h)).bmsMap n)
  have he := funext (reverseBMS (m.app g s h) n)
  exact he.symm ▸ (Equiv.neg _).bijective.comp (hb g s h n)

private theorem reverseBeta (hq : m.QIso) (hb : m.BMSIso)
    (e : Embeddings p) (A : ArtinFiniteComparison p) (x : T ⊗[L₂] Q₀) :
    beta d gaussian.hom ((reverseMaps m).assemble (reverseQIso m hq) (reverseBMSIso m hb))
      e A gs gp (0 : ℕ) x =
    -beta d gaussian.hom (m.assemble hq hb) e A gs gp (0 : ℕ) x := by
  rw [beta_nat, beta_nat, NaturalMaps.assemble_beta, NaturalMaps.assemble_beta,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← map_neg]
  apply congrArg (bettiLeg d gaussian.hom e A gs gp 0)
  apply ((analyticEquiv p gaussian.hom (a.cover gaussian.hom gp) 0 (a.finite gaussian.hom gp 0)
    ).baseChange ℤ_[p.val] T _ _).injective
  apply (reverseBMSIso m hb gaussian.hom gs gp 0).1
  rw [Maps.comparison_spec, map_neg, map_neg]
  simp only [reverseMaps, reverseBMS, neg_neg, Maps.comparison_spec]
  exact reverseQ _ _ _

end

private theorem one_not_neg : (1 : L₂) ≠ -1 := by
  intro h
  have h' : (1 : B₂) = -1 := by
    apply HahnSeries.C_injective (Γ := ℤ)
    rw [map_one, map_neg, map_one]
    exact h
  have he := congrArg (Masullo.ADI.Scholze.bettiToComplex 2) h'
  rw [map_one, map_neg, map_one] at he
  norm_num at he

section

private theorem not_all_fixed (b : (T ⊗[L₂] Q₀) ≃ₗ[T] (T ⊗[L₂] V₀))
    (hf : ∀ x, b (1 ⊗ₜ[L₂] x) = -b (1 ⊗ₜ[L₂] x)) : False := by
  have hall (x : T ⊗[L₂] Q₀) : b x = -b x := by
    induction x using TensorProduct.inductionOn with
    | tmul t x =>
      have he := congrArg (t • ·) (hf x)
      rw [smul_neg, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at he
      exact he
    | add x y hx hy =>
      rw [map_add, neg_add]
      exact congrArg₂ (· + ·) hx hy
  have hv := hall (b.symm (1 ⊗ₜ[L₂] gaussianVOne))
  rw [LinearEquiv.apply_symm_apply] at hv
  have hi : gaussianVOne = -gaussianVOne :=
    gaussianV_injective d (hv.trans (map_neg (TensorProduct.mk L₂ T V₀ 1) gaussianVOne).symm)
  have he := congrArg gaussianV hi
  rw [map_neg, gaussianV_one] at he
  exact one_not_neg (congrArg Prod.fst he)

end

/-- Even for fixed embeddings, finite Artin comparison, and q map, the
two invertibility assumptions and naturality alone do not force the
product equation. The witness changes at most the sign of the scalar map. -/
theorem sign_test (m : NaturalMaps d a) (hq : m.QIso) (hb : m.BMSIso)
    (e : Embeddings p) (A : ArtinFiniteComparison p) :
    ∃ (u : NaturalMaps d a) (hu : u.QIso) (hv : u.BMSIso),
      (u.app gaussian.hom gs gp).q = (m.app gaussian.hom gs gp).q ∧
      let b := beta d gaussian.hom (u.assemble hu hv) e A gs gp (0 : ℕ)
      ¬ ∀ x y, values d (b (1 ⊗ₜ[L₂] gaussianQMul x y)) =
        values d (b (1 ⊗ₜ[L₂] x)) * values d (b (1 ⊗ₜ[L₂] y)) := by
  let b := beta d gaussian.hom (m.assemble hq hb) e A gs gp (0 : ℕ)
  by_cases h : ∀ x y, values d (b (1 ⊗ₜ[L₂] gaussianQMul x y)) =
      values d (b (1 ⊗ₜ[L₂] x)) * values d (b (1 ⊗ₜ[L₂] y))
  · refine ⟨reverseMaps m, reverseQIso m hq, reverseBMSIso m hb, rfl, ?_⟩
    dsimp only
    intro h'
    apply not_all_fixed b
    intro x
    apply (values d).injective
    have hu : gaussianQMul x gaussianQOne = x :=
      gaussianQ.injective (by rw [gaussianQ_mul, gaussianQ_one, mul_one])
    have he := h' x gaussianQOne
    have he' := h x gaussianQOne
    rw [hu] at he he'
    let r := beta d gaussian.hom ((reverseMaps m).assemble (reverseQIso m hq) (reverseBMSIso m hb))
      e A gs gp (0 : ℕ)
    have hr (z : Q₀) : values d (r (1 ⊗ₜ[L₂] z)) = -values d (b (1 ⊗ₜ[L₂] z)) :=
      (congrArg (values d) (reverseBeta m hq hb e A _)).trans (map_neg _ _)
    rw [map_neg]
    exact he'.trans ((neg_mul_neg _ _).symm.trans
      ((congrArg₂ (· * ·) (hr x).symm (hr gaussianQOne).symm).trans (he.symm.trans (hr x))))
  · exact ⟨m, hq, hb, rfl, h⟩

end Masullo.Complete.BettiLattices.ProperBetaMaster
