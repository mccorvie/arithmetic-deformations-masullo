module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Almost
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Level
import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Intersection_Imports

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

open TauCeti.Perfectoid Filter

private theorem roots : c.ε.IsPrimitiveRootSystem := ⟨c.roots.1,c.roots.2⟩

/-- The factors used in BMS §9 are the inverse Frobenius products ξᵣ. -/
public theorem dividedXi_eq_xiLevel (r : ℕ) : dividedXi c r = xiLevel q c.ε r := by
  have hn : fractionalCharacter c r - 1 ≠ 0 := by
    intro h
    exact cyclotomicMu_ne c (by rw [← dividedXi_mul c r, h, mul_zero])
  have h : ((WittVector.frobeniusEquiv q (PreTilt O q)).symm^[r]) (mu q c.ε) =
      fractionalCharacter c r - 1 := by
    clear hn
    induction r with
    | zero => rw [mu_eq]; rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, map_sub, map_one, fractionalCharacter,
        WittVector.frobeniusEquiv_symm_teichmuller, fractionalCharacter,
        Function.iterate_succ_apply']
  apply mul_right_cancel₀ hn
  rw [dividedXi_mul, ← h, ← mu_eq_xiLevel_mul, mu_eq]

/-- The forward Frobenius product cannot be used in the divided-ideal
intersection. Already at level one its ideal does not contain μ. -/
public theorem xiTildeLevel_one_not_dvd_mu : ¬xiTildeLevel q c.ε 1 ∣ μ := by
  rw [xiTildeLevel_one, ← mu_eq]
  intro h
  have e := map_dvd (TauCeti.WittVector.fontaineThetaShifted O q 1) h
  rw [PreTilt.fontaineThetaShifted_one_xiTilde_eq_zero c.ε
    (roots c).isPrimitiveRoot_untilt_frobeniusEquiv_symm,
    PreTilt.fontaineThetaShifted_one_mu, zero_dvd_iff, sub_eq_zero] at e
  exact c.roots.2 e

/-- In particular the forward Frobenius ideals cannot satisfy the
proposed equality even for the free module of rank one. -/
public theorem xiTildeLevel_iInf_ne :
    (⨅ r : ℕ, Ideal.span {xiTildeLevel q c.ε r}) ≠ Ideal.span {μ} := by
  intro h
  apply xiTildeLevel_one_not_dvd_mu c
  apply Ideal.mem_span_singleton.mp
  have he : μ ∈ ⨅ r : ℕ, Ideal.span {xiTildeLevel q c.ε r} := by
    rw [h]
    exact Ideal.mem_span_singleton_self _
  rw [Submodule.mem_iInf] at he
  exact he 1

/-- Paper: BMS Lemma 3.23. Specialization to the cyclotomic base ring. -/
public theorem dividedIntersection_ainf : DividedIntersection c W := by
  have : IsPerfectoidTateRing q c.C := by
    apply isPerfectoidTateRing_of_isAlgClosed
    rw [← map_natCast (algebraMap ℚ_[q] c.C), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  intro x hx
  have hm : x ∈ Ideal.span {mu q c.ε} := by
    rw [← PreTilt.iInf_span_xiLevel_eq_span_mu c.ε
      (roots c).isPrimitiveRoot_untilt_frobeniusEquiv_symm]
    simp only [Submodule.mem_iInf, Ideal.mem_span_singleton, ← dividedXi_eq_xiLevel]
    intro r _
    obtain ⟨y,hy⟩ := hx r
    exact ⟨y,hy.symm⟩
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hm
  rw [mu_eq] at hy
  exact ⟨y,hy.symm⟩

section Families

variable {M : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]

/-- The equality of divided submodules, including the reverse inclusion. -/
public theorem dividedIntersection_iff : DividedIntersection c M ↔
    (⨅ r, Ideal.span {dividedXi c r} • (⊤ : Submodule W M)) =
      Ideal.span {μ} • (⊤ : Submodule W M) := by
  have mem (v : W) (x : M) : x ∈ Ideal.span {v} • (⊤ : Submodule W M) ↔
      ∃ y, v • y = x := by
    simp only [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and]
  constructor
  · intro h
    ext x
    simp only [Submodule.mem_iInf, mem]
    refine ⟨h x, ?_⟩
    rintro ⟨y,rfl⟩ r
    exact ⟨(fractionalCharacter c r - 1) • y, by rw [smul_smul, dividedXi_mul]⟩
  · intro h x hx
    rw [← mem, ← h]
    simpa only [Submodule.mem_iInf, mem] using hx

/-- Division by μ preserves restricted families when it is continuous
on its image for the adic topology. -/
public theorem dividedIntersection_restricted (I : Ideal W) (ι : Type)
    (hm : DividedIntersection c M)
    (h : ∀ n : ℕ, ∃ k : ℕ, ∀ x : M, μ • x ∈ I^k • (⊤ : Submodule W M) →
      x ∈ I^n • (⊤ : Submodule W M)) :
    DividedIntersection c (adicRestrictedSum I ι M) := by
  intro x hx
  have hi (i : ι) : ∃ y : M, μ • y = x.val i := by
    apply hm
    intro r
    obtain ⟨y,rfl⟩ := hx r
    exact ⟨y.val i,rfl⟩
  choose y hy using hi
  refine ⟨⟨y, ?_⟩, Subtype.ext (funext hy)⟩
  intro n
  obtain ⟨k,hk⟩ := h n
  filter_upwards [x.property k] with i hi
  exact hk _ (by rw [hy]; exact hi)

end Families

/-- Conditions on a coefficient module used to carry division through
successive completed sums. The last condition is p-saturation of μM. -/
public structure DividedCoefficients (M : Type) [AddCommGroup M] [Module W M] : Prop where
  regular : IsSMulRegular M μ
  intersection : DividedIntersection c M
  saturated : ∀ (n : ℕ) (x y : M), μ • x = (q : W)^n • y →
    ∃ z : M, x = (q : W)^n • z ∧ y = μ • z

/-- The coefficient conditions hold on the base ring. -/
public theorem dividedCoefficients_ainf : DividedCoefficients c W := by
  have hn : (q : W) ≠ 0 := nonZeroDivisors.ne_zero WittVector.p_mem_nonZeroDivisors
  have hq : Prime (q : W) := by
    rw [← Ideal.span_singleton_prime hn, ← WittVector.ker_constantCoeff]
    exact RingHom.ker_isPrime _
  refine ⟨fun _ _ h => mul_left_cancel₀ (cyclotomicMu_ne c) h, dividedIntersection_ainf c, ?_⟩
  intro n x y h
  have hu := not_natCast_dvd_mu q (roots c).ne_one
  rw [mu_eq] at hu
  obtain ⟨z,rfl⟩ := hq.pow_dvd_of_dvd_mul_left n hu (show (q : W)^n ∣ μ * x from ⟨y,h⟩)
  refine ⟨z,rfl, mul_left_cancel₀ (pow_ne_zero n hn) ?_⟩
  change (q : W)^n • y = (q : W)^n • μ • z
  rw [← h, smul_comm]
  rfl

section Adic

variable {M : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]

/-- Division by μ is continuous on its image, for any ideal defining the
(p,μ)-adic topology and containing both generators. -/
public theorem DividedCoefficients.strict (h : DividedCoefficients c M) (I : Ideal W)
    (hpI : (q : W) ∈ I) (huI : μ ∈ I)
    (hd : ∃ d : ℕ, I^d ≤ Ideal.span {(q : W)} ⊔ Ideal.span {μ}) (n : ℕ) :
    ∃ k : ℕ, ∀ x : M, μ • x ∈ I^k • (⊤ : Submodule W M) →
      x ∈ I^n • (⊤ : Submodule W M) := by
  obtain ⟨d,hd⟩ := hd
  refine ⟨d*(n+(n+1)),fun x hx => ?_⟩
  have hle : I^(d*(n+(n+1))) ≤ Ideal.span {(q : W)^n} ⊔ Ideal.span {μ^(n+1)} := by
    rw [pow_mul, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact (Ideal.pow_right_mono hd _).trans Ideal.sup_pow_add_le_pow_sup_pow
  have he := (Submodule.smul_mono_left hle) hx
  simp only [Submodule.sup_smul, Submodule.ideal_span_singleton_smul, Submodule.mem_sup,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] at he
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := he
  obtain ⟨z,hz,_⟩ := h.saturated n (x - μ^n • b) a (by
    rw [smul_sub, smul_smul, ← pow_succ', ← he, add_sub_cancel_right])
  rw [sub_eq_iff_eq_add.mp hz]
  exact Submodule.add_mem _
    (Submodule.smul_mem_smul (Ideal.pow_mem_pow hpI _) Submodule.mem_top)
    (Submodule.smul_mem_smul (Ideal.pow_mem_pow huI _) Submodule.mem_top)

/-- Paper: BMS §9, lem:niceintersection. The coefficient conditions
are stable under arbitrary restricted series, including iterated families. -/
public theorem DividedCoefficients.restricted (h : DividedCoefficients c M) (I : Ideal W)
    (hpI : (q : W) ∈ I) (huI : μ ∈ I)
    (hd : ∃ d : ℕ, I^d ≤ Ideal.span {(q : W)} ⊔ Ideal.span {μ}) (ι : Type) :
    DividedCoefficients c (adicRestrictedSum I ι M) := by
  have hs := h.strict c I hpI huI hd
  refine ⟨?_, dividedIntersection_restricted c I ι h.intersection hs, ?_⟩
  · intro x y hxy
    exact Subtype.ext (funext fun i => h.regular (congrFun (congrArg Subtype.val hxy) i))
  · intro n x y he
    choose z hz hz' using fun i => h.saturated n (x.val i) (y.val i)
      (congrFun (congrArg Subtype.val he) i)
    refine ⟨⟨z,?_⟩,Subtype.ext (funext hz),Subtype.ext (funext hz')⟩
    intro j
    obtain ⟨k,hk⟩ := hs j
    filter_upwards [y.property k] with i hi
    exact hk _ (by rw [← hz']; exact hi)

/-- The conditions depend only on the coefficient module up to linear equivalence. -/
public theorem DividedCoefficients.of_equiv {N : Type} [AddCommGroup N] [Module W N]
    (h : DividedCoefficients c M) (e : N ≃ₗ[W] M) : DividedCoefficients c N := by
  constructor
  · intro x y hxy
    apply e.injective
    apply h.regular
    exact (map_smul e μ x).symm.trans ((congrArg e hxy).trans (map_smul e μ y))
  · intro x hx
    obtain ⟨y,hy⟩ := h.intersection (e x) (fun r => by
      obtain ⟨z,rfl⟩ := hx r
      exact ⟨e z,(map_smul e _ _).symm⟩)
    exact ⟨e.symm y,e.injective (by rw [map_smul, e.apply_symm_apply, hy])⟩
  · intro n x y he
    obtain ⟨z,hx,hy⟩ := h.saturated n (e x) (e y) (by rw [← map_smul, he, map_smul])
    exact ⟨e.symm z,e.injective (by rw [map_smul,e.apply_symm_apply,hx]),
      e.injective (by rw [map_smul,e.apply_symm_apply,hy])⟩

end Adic

end Masullo.Foundations.PrismaticSite.AOmega
