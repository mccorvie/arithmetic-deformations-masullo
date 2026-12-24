module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Criterion
public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Intersection
import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Coefficients_Imports

/-!
# Scalar factors of μ on restricted coefficients

Instead of comparing valuations again, use the divided intersection of BMS
Lemma 3.23. Modulo aₙ the complementary factor ξₙ acts as pⁿ. Thus aₙ
is regular modulo ξₙ by p-saturation, even for n = 0.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
open CategoryTheory Limits DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "α" n:max => (fractionalCharacter c n - 1)

open TauCeti
open scoped Pointwise

section Factors
variable {M : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]

private theorem cancelFactor (h : DividedCoefficients c M) {f g : W} (e : f * g = μ) :
    IsSMulRegular M g := by
  intro x y hxy
  apply h.regular
  dsimp only
  rw [← e,mul_smul,mul_smul]
  exact congrArg (f • ·) hxy

private theorem cancelPrime (h : DividedCoefficients c M) {f g : W} (e : f * g = μ)
    (n : ℕ) (x y : M) (he : f • y = (q : W)^n • x) : ∃ z, f • z = x := by
  obtain ⟨z,_,hz⟩ := h.saturated n y (g • x) (by
    rw [← e,mul_comm,mul_smul,he,smul_comm])
  exact ⟨z,cancelFactor c h e (by dsimp only; rw [hz,← e,mul_smul,smul_comm])⟩

private theorem geom (n : ℕ) : ∃ b, dividedXi c n = (q : W)^n + b * α n := by
  have hd : α n ∣ ∑ i ∈ Finset.range (q^n), (fractionalCharacter c n ^ i - 1) :=
    Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one _ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_pow] at hd
  obtain ⟨b,hb⟩ := hd
  exact ⟨b,by rw [mul_comm b,← hb,add_sub_cancel]; rfl⟩

/-- Paper: BhattBMS Example 5.15, p. 25, adapted to μ. A simultaneous
annihilator relation on representatives forces divisibility by μ. -/
public theorem muDivision (h : DividedCoefficients c M) (x : M)
    (hx : ∀ n, ∃ y, μ • y = (α n)^2 • x) : ∃ z, μ • z = x := by
  apply h.intersection x
  intro n
  obtain ⟨y,hy⟩ := hx n
  have he := dividedXi_mul c n
  have hz : dividedXi c n • y = α n • x := by
    apply cancelFactor c h he
    dsimp only
    rw [smul_comm,← mul_smul,he,hy,sq,mul_smul]
  obtain ⟨b,hb⟩ := geom c n
  refine cancelPrime c h he n x (x - b • y) ?_
  rw [smul_sub,smul_comm _ b,hz,hb,add_smul,mul_smul,add_sub_cancel_right]

/-- Uniform p-power lifting for every scalar factor, including μ itself.
If the represented class is divisible by pᵏ and is in the image of f,
there is a preimage divisible by pᵏ modulo μ. -/
public theorem liftPrimePower (h : DividedCoefficients c M) {f g : W} (e : f * g = μ)
    (k : ℕ) (x y b : M) (he : f • y = (q : W)^k • x + μ • b) :
    ∃ z, f • ((q : W)^k • z) = (q : W)^k • x := by
  obtain ⟨z,hz⟩ := cancelPrime c h e k x (y - g • b)
    (by rw [smul_sub,← mul_smul,e,he,add_sub_cancel_right])
  exact ⟨z,by rw [smul_comm,hz]⟩

/-- Paper: BMS Lemma 9.13, p. 77. The quotient by any factor of μ is
p-regular, p-adically complete (in particular separated), and has no
simultaneous torsion. Take f = μ or f = φ⁻ʳμ. -/
public theorem factorQuotient (h : DividedCoefficients c M)
    (hd : IsDerivedComplete (Ideal.span {(q : W)}) M) (f : W) (hf : f ∣ μ) :
    IsSMulRegular (QuotSMulTop f M) (q : W) ∧
    IsAdicComplete (Ideal.span {(q : W)}) (QuotSMulTop f M) ∧
    NoSimultaneousTorsion c (QuotSMulTop f M) := by
  obtain ⟨g,hg⟩ := hf
  let L := f • (⊤ : Submodule W M)
  have mem (x : M) : x ∈ L ↔ ∃ y, f • y = x := by
    simp only [L,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and]
  have hp' : IsSMulRegular (M ⧸ L) (q : W) := by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem L _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := (mem _).mp hx
    exact (mem _).mpr (cancelPrime c h hg.symm 1 x y (by rw [pow_one]; exact hy))
  refine ⟨hp',hd.isAdicComplete_quotSMulTop_of_isSMulRegular hp',?_⟩
  intro x hx
  obtain ⟨v,rfl⟩ := L.mkQ_surjective x
  have hv (n : ℕ) : ∃ y, f • y = (α n)^2 • v :=
    (mem _).mp ((Submodule.Quotient.mk_eq_zero L).mp ((map_smul L.mkQ _ v).trans (hx n)))
  obtain ⟨z,hz⟩ := muDivision c h (g • v) (fun n => by
    obtain ⟨y,hy⟩ := hv n
    exact ⟨y,by rw [hg,mul_comm,mul_smul,hy,smul_comm]⟩)
  apply (Submodule.Quotient.mk_eq_zero L).mpr
  exact (mem _).mpr ⟨z,cancelFactor c h hg.symm (by dsimp only; rw [← hz,hg,mul_smul,smul_comm])⟩

/-- The scalar differential modulo μ has kernel ξᵣ M / μ M,
with the second equivalence giving its presentation as M / aᵣ M.
Its cokernel is M / aᵣ M since μ is a multiple of aᵣ. -/
public theorem scalarKernel (h : DividedCoefficients c M) (r : ℕ) (x : M) :
    ((∃ z, μ • z = α r • x) ↔ ∃ z, dividedXi c r • z = x) ∧
    ((∃ z, μ • z = dividedXi c r • x) ↔ ∃ z, α r • z = x) := by
  have he := dividedXi_mul c r
  constructor
  · simp only [← he,mul_comm (dividedXi c r),mul_smul,(cancelFactor c h he).eq_iff]
  · simp only [← he,mul_smul,(cancelFactor c h ((mul_comm _ _).trans he)).eq_iff]

/-- Regularity modulo p of every factor of μ, hence in particular
of both aᵣ and ξᵣ. Multiplication by the complementary factor reduces
the assertion to the p-saturation of μ. -/
public theorem factorModPrime (h : DividedCoefficients c M) (f : W) (hf : f ∣ μ) :
    IsSMulRegular (QuotSMulTop (q : W) M) f := by
  obtain ⟨g,hg⟩ := hf
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ f).mpr
  intro x hx
  obtain ⟨y,_,hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨z,hz,_⟩ := h.saturated 1 x (g • y) (by
    rw [hg,mul_comm,mul_smul,← hy,pow_one,smul_comm])
  rw [pow_one] at hz
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z,Submodule.mem_top,hz.symm⟩

/-- Paper: BMS Lemma 9.13, pp. 76–77, after reduction modulo μ.
Both cohomology groups of the two-term scalar complex identify with M / aᵣ M.
The kernel is parametrized by multiplication by ξᵣ. -/
public theorem scalarCohomology (h : DividedCoefficients c M) (r : ℕ) :
    Nonempty (QuotSMulTop (α r) M ≃ₗ[W]
      LinearMap.ker (α r • (LinearMap.id : Module.End W (QuotSMulTop μ M)))) ∧
    Nonempty (QuotSMulTop (α r) (QuotSMulTop μ M) ≃ₗ[W] QuotSMulTop (α r) M) := by
  let S := μ • (⊤ : Submodule W M)
  let T := α r • (⊤ : Submodule W M)
  have mem (u : W) (x : M) : x ∈ u • (⊤ : Submodule W M) ↔ ∃ y, u • y = x := by
    simp only [Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and]
  let f := dividedXi c r • S.mkQ
  have hf (x : M) : f x = S.mkQ (dividedXi c r • x) := (map_smul S.mkQ (dividedXi c r) x).symm
  have hm (x : M) : S.mkQ x = 0 ↔ ∃ y, μ • y = x :=
    (Submodule.Quotient.mk_eq_zero S).trans (mem μ x)
  have hk : T = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker,hf,hm,(scalarKernel c h r x).2]
    exact mem _ _
  have hr : LinearMap.range f = LinearMap.ker
      (α r • (LinearMap.id : Module.End W (M ⧸ S))) := by
    ext v
    obtain ⟨x,rfl⟩ := S.mkQ_surjective v
    rw [LinearMap.mem_ker,LinearMap.smul_apply,LinearMap.id_apply,← map_smul,hm,
      (scalarKernel c h r x).1]
    constructor
    · rintro ⟨z,hz⟩
      rw [hf] at hz
      have hh := (hm _).mp ((map_sub S.mkQ _ _).trans (sub_eq_zero.mpr hz))
      obtain ⟨w,hw⟩ := hh
      exact ⟨z - α r • w,by rw [smul_sub,← mul_smul,dividedXi_mul,hw,sub_sub_cancel]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z,hf z⟩
  have hst : S ≤ T := by
    intro x hx
    obtain ⟨y,rfl⟩ := (mem μ x).mp hx
    exact (mem _ _).mpr ⟨dividedXi c r • y,by rw [smul_comm,← mul_smul,dividedXi_mul]⟩
  refine ⟨⟨(Submodule.quotEquivOfEq _ _ hk).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))⟩,
    ⟨(Submodule.quotEquivOfEq _ _ ?_).trans (Submodule.quotientQuotientEquivQuotient S T hst)⟩⟩
  dsimp only [T]
  rw [Submodule.map_pointwise_smul,Submodule.map_top,Submodule.range_mkQ]

end Factors

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
