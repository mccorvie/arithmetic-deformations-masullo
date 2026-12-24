module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Intersection
import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Weights_Imports

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

open Filter

section Weights

private theorem geom_unit {R : Type} [CommRing R] [CharP R p.val] (x : R)
    (m a : ℕ) (hx : x ^ (q^m) = 1) (ha : ¬q ∣ a) :
    IsUnit (∑ j ∈ Finset.range a, x^j) := by
  rw [← isUnit_pow_iff (pow_ne_zero m hp.out.ne_zero), ← iterateFrobenius_def, map_sum]
  have e : iterateFrobenius R q m x = 1 := hx
  simp only [map_pow, e, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact (CharP.isUnit_natCast_iff hp.out).mpr ha

private theorem geom_character (m a : ℕ) (ha : ¬q ∣ a) :
    IsUnit (∑ j ∈ Finset.range a, fractionalCharacter c m ^ j) := by
  rw [WittVector.isUnit_iff_isUnit_coeff_zero, ← WittVector.constantCoeff_apply]
  apply isUnit_of_map_unit (PreTilt.coeff 0)
  simp only [map_sum, map_pow]
  apply geom_unit (p := p) _ m a _ ha
  rw [← map_pow, ← map_pow, fractionalCharacter_pow, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, ← PreTilt.mk_untilt_eq_coeff_zero, c.roots.1, map_one]

variable {M : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]

private theorem divide_twist (I : Ideal W) [IsAdicComplete I M]
    (hI : cyclotomicQuotient c ∈ I) (m a b : ℕ) (ha : ¬q ∣ a)
    (δ δ' : Module.End W M) :
    ∃ U : Module.End W M, ∀ x,
      fractionalCharacter c (m+1)^a • (U x + μ • δ (U x)) - U x =
        fractionalCharacter c (m+1)^b • (x + μ • δ' x) - x := by
  let χ := fractionalCharacter c (m+1) ^ a
  let ψ := fractionalCharacter c (m+1) ^ b
  let ξ := cyclotomicQuotient c
  obtain ⟨u,hu⟩ := fractionalCharacter_dvd_first c m a ha
  change fractionalCharacter c 1 - 1 = (χ - 1) * u at hu
  have hμ : μ = ξ * ((χ - 1) * u) := by rw [← hu, cyclotomicQuotient_mul]
  have hdiv : χ - 1 ∣ ψ - 1 := by
    dsimp only [χ, ψ]
    rw [← geom_sum_mul, (geom_character c _ a ha).mul_left_dvd]
    exact sub_one_dvd_pow_sub_one _ _
  obtain ⟨w,hw⟩ := hdiv
  let T : Module.End W M := LinearMap.id + ξ • ((u * χ) • δ)
  have hcomp : TauCeti.IsDerivedComplete I M := TauCeti.IsDerivedComplete.of_isAdicComplete
  have hT : Function.Bijective T :=
    hcomp.bijective_add_smul hI (u := LinearMap.id) Function.bijective_id _
  have e (x : M) : χ • (x + μ • δ x) - x = (χ - 1) • T x := by
    change χ • (x + μ • δ x) - x = (χ - 1) • (x + ξ • ((u * χ) • δ x))
    rw [smul_add, smul_add, sub_smul χ 1 x, one_smul, smul_smul, smul_smul, smul_smul]
    rw [show χ * μ = (χ - 1) * ξ * (u * χ) by rw [hμ]; ring]
    abel
  let V : Module.End W M := w • LinearMap.id + (ξ * u * ψ) • δ'
  let L := LinearEquiv.ofBijective T hT
  refine ⟨L.symm.toLinearMap.comp V, fun x => ?_⟩
  change χ • (L.symm (V x) + μ • δ (L.symm (V x))) - L.symm (V x) =
    ψ • (x + μ • δ' x) - x
  rw [e, show T (L.symm (V x)) = V x from L.apply_symm_apply _]
  change (χ - 1) • (w • x + (ξ * u * ψ) • δ' x) = _
  rw [smul_add, smul_add, smul_smul, ← hw, sub_smul, one_smul, smul_smul, smul_smul,
    show (χ - 1) * (ξ * u * ψ) = ψ * μ by rw [hμ]; ring]
  abel

/-- Paper: BMS §9, lem:niceintersection. With a common denominator per
monomial and numerator prime to p in slot t, every other difference
factors through the t-th one, uniformly on restricted series. -/
public theorem restrictedTwist_range (I : Ideal W) [IsAdicComplete I M]
    (hI : cyclotomicQuotient c ∈ I) {ι : Type} {r : ℕ}
    (t : Fin r) (m : ι → ℕ) (a : Fin r → ι → ℕ) (ha : ∀ i, ¬q ∣ a t i)
    (δ : Fin r → Module.End W M)
    (F : Fin r → Module.End W (adicRestrictedSum I ι M))
    (hF : ∀ j x i, (F j x).val i =
      fractionalCharacter c (m i+1) ^ a j i • (x.val i + μ • δ j (x.val i)) - x.val i)
    (j : Fin r) (x : adicRestrictedSum I ι M) : F j x ∈ LinearMap.range (F t) := by
  choose U hU using fun i =>
    divide_twist c I hI (m i) (a t i) (a j i) (ha i) (δ t) (δ j)
  have hs : (fun i => U i (x.val i)) ∈ adicRestrictedSum I ι M := by
    intro n
    filter_upwards [x.property n] with i hi
    change U i (x.val i) ∈ I^n • (⊤ : Submodule W M)
    refine Submodule.smul_induction_on hi ?_ ?_
    · intro a ha z _
      rw [map_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  refine ⟨⟨_,hs⟩,Subtype.ext (funext fun i => ?_)⟩
  rw [hF,hF]
  exact hU i (x.val i)

end Weights

end Masullo.Foundations.PrismaticSite.AOmega
