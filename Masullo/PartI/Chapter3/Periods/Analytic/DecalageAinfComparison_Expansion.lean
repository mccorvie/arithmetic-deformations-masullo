module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Split
public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Weights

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

open PeriodChart

/-- The ideals (p,ξ) and (p,μ) define the same topology. -/
public theorem cyclotomic_ideal_pow_le :
    (Ideal.span {(q : W)} ⊔ Ideal.span {cyclotomicQuotient c}) ^ (1+2 : ℕ) ≤
      Ideal.span {(q : W)} ⊔ Ideal.span {μ} := by
  have hd : fractionalCharacter c 1 - 1 ∣ cyclotomicQuotient c - (q : W) := by
    have h : fractionalCharacter c 1 - 1 ∣ ∑ j ∈ Finset.range q,
        (fractionalCharacter c 1 ^ j - 1) :=
      Finset.dvd_sum fun j _ => sub_one_dvd_pow_sub_one _ _
    rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  apply Ideal.sup_pow_add_le_pow_sup_pow.trans
  rw [pow_one, Ideal.span_singleton_pow]
  refine sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  obtain ⟨v,hv⟩ := hd
  apply Submodule.mem_sup.mpr
  refine ⟨(q : W) * cyclotomicQuotient c, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
    μ * v, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), ?_⟩
  rw [← cyclotomicQuotient_mul, mul_assoc (cyclotomicQuotient c), ← hv]
  ring

section Expansion

variable {M N : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]
  [AddCommGroup N] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) N] {r : ℕ}

/-- Paper: BMS §9, lem:niceintersection. Coefficient data for the split
restricted expansion. The integral differences are μδ. Within each
fractional weight, write every exponent with the same denominator
p^(m+1) and group the weights by a slot t of maximal denominator.
The maps f, P, u, v have the types of the integral comparison. -/
public structure RestrictedKoszulExpansion (I : Ideal W) (M : Type) [AddCommGroup M]
    [Module W M] (D : Fin r → Module.End W N) where
  index : Type
  basis : M ≃ₗ[W] adicRestrictedSum I index W
  E : Fin r → Module.End W M
  he : ∀ i j, Function.Commute (E i) (E j)
  δ : Fin r → Module.End W M
  hδ : ∀ i x, E i x = μ • δ i x
  ι : Fin r → Type
  m : ∀ t, ι t → ℕ
  a : ∀ t, Fin r → ι t → ℕ
  ha : ∀ t i, ¬q ∣ a t t i
  F : ∀ t, Fin r → Module.End W (adicRestrictedSum I (ι t) M)
  hcF : ∀ t i j, Function.Commute (F t i) (F t j)
  hF : ∀ t j x i, (F t j x).val i =
    fractionalCharacter c (m t i+1) ^ a t j i • (x.val i + E j (x.val i)) - x.val i
  f : M →ₗ[W] N
  P : N →ₗ[W] M
  u : ∀ t, N →ₗ[W] adicRestrictedSum I (ι t) M
  v : ∀ t, adicRestrictedSum I (ι t) M →ₗ[W] N
  hf : ∀ i x, f (E i x) = D i (f x)
  hP : ∀ i x, P (D i x) = E i (P x)
  hu : ∀ t i x, u t (D i x) = F t i (u t x)
  hv : ∀ t i x, v t (F t i x) = D i (v t x)
  hs : ∀ x, f (P x) + ∑ t, v t (u t x) = x

/-- Paper: BMS §9, lem:niceintersection. A restricted expansion
suffices in every exterior degree. -/
public theorem dividedIntersection_expansion (I : Ideal W) [IsAdicComplete I M]
    (hpI : (q : W) ∈ I) (hI : cyclotomicQuotient c ∈ I)
    (hd : ∃ d : ℕ, I^d ≤ Ideal.span {(q : W)} ⊔ Ideal.span {μ})
    {D : Fin r → Module.End W N} (hc : ∀ i j, Function.Commute (D i) (D j))
    (X : RestrictedKoszulExpansion c I M D) (i : ℕ) :
    DividedIntersection c ((koszul D hc).homology i) := by
  have huI : μ ∈ I := by
    rw [← cyclotomicQuotient_mul]
    exact Ideal.mul_mem_right _ _ hI
  have hm := DividedCoefficients.of_equiv c
    ((dividedCoefficients_ainf c).restricted c I hpI huI hd X.index) X.basis
  have h t := restrictedTwist_division c (X.ι t) M I hI hm.regular (X.m t) (X.a t t)
    (X.ha t) (fun _ => X.δ t) (X.F t t) (fun x j => by rw [X.hF,X.hδ])
  exact dividedIntersection_split c hc X.he X.f X.hf X.P X.hP
    (fun t => adicRestrictedSum I (X.ι t) M) X.F X.hcF X.u X.v X.hu X.hv X.hs hm
    (fun t => hm.restricted c I hpI huI hd (X.ι t)) (fun j x => ⟨X.δ j x,(X.hδ _ _).symm⟩)
    (fun t => (h t).1) (fun t => (h t).2)
    (fun t => restrictedTwist_range c I hI t (X.m t) (X.a t) (X.ha t) X.δ (X.F t)
      (fun j x l => by rw [X.hF,X.hδ])) i

/-- Paper: BMS §9, lem:niceintersection. The derived intersection
for a complex equipped with a restricted Koszul model. -/
public theorem niceIntersection (C : DerivedCategory (ModuleCat.{0} W))
    (I : Ideal W) [IsAdicComplete I M] (hpI : (q : W) ∈ I) (hI : cyclotomicQuotient c ∈ I)
    (hd : ∃ d : ℕ, I^d ≤ Ideal.span {(q : W)} ⊔ Ideal.span {μ})
    {D : Fin r → Module.End W N} (hc : ∀ i j, Function.Commute (D i) (D j))
    (X : RestrictedKoszulExpansion c I M D)
    (e : C ≅ Q.obj ((koszul D hc).extend ComplexShape.embeddingUpNat)) (i : ℤ) :
    DividedIntersection c ((DerivedCategory.homologyFunctor (ModuleCat.{0} W) i).obj C) :=
  dividedIntersection_of_model c C _ e (dividedIntersection_expansion c I hpI hI hd hc X) i

end Expansion

end Masullo.Foundations.PrismaticSite.AOmega
