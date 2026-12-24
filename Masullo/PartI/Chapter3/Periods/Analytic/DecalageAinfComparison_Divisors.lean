module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Almost
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing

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

open scoped Pointwise
open IsLocalRing

local notation "V" => PreTilt O q
local notation "ρ" => (WittVector.map (p := q) (residue V))

/-- Paper: BMS §9, lem:LEtaQuasiIsomAinf (iii). Here m runs over
W(𝔪♭), the kernel of the map of Witt rings induced by the residue field.
Writing μ = d m avoids the use of fractions. -/
@[expose] public def WittDividedIntersection (M : Type) [AddCommGroup M] [Module W M] : Prop :=
  ∀ x : M, (∀ d m : W, ρ m = 0 → d * m = μ → ∃ y, d • y = x) → ∃ y, μ • y = x

/-- The submodule equality for the full family of Witt-vector divisors. -/
public theorem wittDividedIntersection_iff {M : Type} [AddCommGroup M] [Module W M] :
    WittDividedIntersection c M ↔
      (⨅ (d : W) (m : W) (_ : ρ m = 0) (_ : d * m = μ),
        Ideal.span {d} • (⊤ : Submodule W M)) = Ideal.span {μ} • (⊤ : Submodule W M) := by
  have mem (v : W) (x : M) : x ∈ Ideal.span {v} • (⊤ : Submodule W M) ↔
      ∃ y, v • y = x := by
    simp only [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and]
  constructor
  · intro h
    ext x
    simp only [Submodule.mem_iInf, mem]
    refine ⟨h x, ?_⟩
    rintro ⟨y,rfl⟩ d m _ he
    exact ⟨m • y, by rw [smul_smul, he]⟩
  · intro h x hx
    rw [← mem, ← h]
    simpa only [Submodule.mem_iInf, mem] using hx

private theorem residue_fraction (n : ℕ) : ρ (fractionalCharacter c n - 1) = 0 := by
  have h : residue V ((fractionalCharacter c n - 1).coeff 0) = 0 :=
    (residue_eq_zero_iff _).mpr (fraction_nonunit c n)
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, fractionalCharacter,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
    map_sub, map_one, sub_eq_zero] at h
  rw [fractionalCharacter, map_sub, map_one, WittVector.map_teichmuller, h,
    map_one, sub_self]

/-- The countable intersection suffices for the full BMS condition. -/
public theorem DividedIntersection.witt {M : Type} [AddCommGroup M] [Module W M]
    (h : DividedIntersection c M) : WittDividedIntersection c M :=
  fun x hx => h x fun n => hx _ _ (residue_fraction c n) (dividedXi_mul c n)

private theorem coeff_ne (n : ℕ) : (fractionalCharacter c n - 1).coeff 0 ≠ 0 := by
  intro h
  have e := congrArg (fun z : W => z.coeff 0) (dividedXi_mul c n)
  simp only [WittVector.mul_coeff_zero, h, mul_zero] at e
  have hε : c.ε = 1 := by
    rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, eq_comm, sub_eq_zero] at e
    exact e
  exact c.roots.2 (by rw [hε, map_one, map_one])

private theorem eventually_dvd (x : V) (hx : ¬IsUnit x) (r : ℕ) :
    ∃ n : ℕ, r ≤ n ∧ (fractionalCharacter c n - 1).coeff 0 ∣ x := by
  by_contra! h
  apply coeff_ne c 0
  apply PreTilt.eq_zero_of_forall_pow_dvd x hx
  intro k
  let n := k+r
  have hd := (ValuationRing.dvd_total _ _).resolve_left (h n (by omega))
  have he : (fractionalCharacter c n - 1).coeff 0 ^ (q^n) =
      (fractionalCharacter c 0 - 1).coeff 0 := by
    rw [← WittVector.constantCoeff_apply, map_sub, map_one, sub_pow_char_pow, one_pow,
      ← map_pow, fractionalCharacter_pow, ← WittVector.constantCoeff_apply, map_sub, map_one]
    rfl
  rw [← he]
  exact (pow_dvd_pow x (show k ≤ q^n by
    exact (show k ≤ n by omega).trans (Nat.lt_pow_self hp.out.one_lt).le)).trans
      (pow_dvd_pow_of_dvd hd _)

private theorem residue_tail (x : W) (hx : ρ (x * (q : W)) = 0) : ρ x = 0 := by
  ext i
  have h := congrArg (fun z => WittVector.coeff z (i+1)) hx
  simp only [WittVector.map_coeff, WittVector.mul_charP_coeff_succ, map_pow,
    WittVector.zero_coeff] at h
  rw [WittVector.map_coeff, WittVector.zero_coeff]
  exact eq_zero_of_pow_eq_zero h

private theorem approximate (m : W) (hm : ρ m = 0) (r : ℕ) :
    ∃ (n : ℕ) (b w : W), r ≤ n ∧ ρ w = 0 ∧
      m = b * (fractionalCharacter c n - 1) + (q : W) * w := by
  have h : residue V (m.coeff 0) = 0 := by
    simpa only [WittVector.map_coeff, WittVector.zero_coeff] using
      congrArg (fun z => WittVector.coeff z 0) hm
  obtain ⟨n,hn,t,ht⟩ := eventually_dvd c _ ((residue_eq_zero_iff _).mp h) r
  let b := WittVector.teichmuller q t
  have hd : (q : W) ∣ m - b * (fractionalCharacter c n - 1) := by
    rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
      ← WittVector.constantCoeff_apply, map_sub, map_mul, sub_eq_zero]
    change m.coeff 0 = b.coeff 0 * (fractionalCharacter c n - 1).coeff 0
    rw [ht, mul_comm, WittVector.teichmuller_coeff_zero]
  obtain ⟨w,hw⟩ := hd
  refine ⟨n,b,w,hn,residue_tail c w ?_,by rw [← hw,add_sub_cancel]⟩
  rw [mul_comm, ← hw, map_sub, hm, map_mul, residue_fraction, mul_zero, sub_zero]

private theorem cancel_step (n : ℕ) (d b w v : W)
    (h : v * (fractionalCharacter c n - 1) =
      d * (b * (fractionalCharacter c n - 1) + (q : W) * w)) :
    ∃ t, v = d * b + (q : W) * t ∧ t * (fractionalCharacter c n - 1) = d * w := by
  have e : (v - d*b) * (fractionalCharacter c n - 1) = (q : W) * (d * w) := by
    rw [sub_mul, h]
    ring
  have hd : (q : W) ∣ v - d*b := by
    rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    have he := congrArg (fun z : W => z.coeff 0) e
    rw [mul_comm (q : W), WittVector.mul_charP_coeff_zero, WittVector.mul_coeff_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (coeff_ne c n)
  obtain ⟨t,ht⟩ := hd
  rw [ht, mul_assoc] at e
  exact ⟨t, by rw [← ht,add_sub_cancel], mul_left_cancel₀
    (nonZeroDivisors.ne_zero WittVector.p_mem_nonZeroDivisors) e⟩

/-- Compatible lifts of φ⁻ʳ(μ) give division of the initial lift by μ/m
for every divisor m in W(𝔪♭). Each approximation removes one p-adic digit.
Successive approximation in the sense of derived completeness suffices. -/
public theorem WittDividedIntersection.compatible {M : Type} [AddCommGroup M] [Module W M]
    (h : WittDividedIntersection c M)
    (hc : TauCeti.IsDerivedComplete (Ideal.span {(q : W)}) M) :
    CompatibleIntersection c M := by
  intro y _ hy
  apply h
  intro d m hm hdm
  let S : Set M := {z | ∃ (r : ℕ) (u w : W), z = u • y r ∧ ρ w = 0 ∧
    u * (fractionalCharacter c r - 1) = d * w}
  have hs : S ⊆ (LinearMap.range (LinearMap.lsmul W M d) : Set M) + (q : W) • S := by
    rintro _ ⟨r,u,w,rfl,hw,hu⟩
    obtain ⟨n,b,w',hn,hw',e⟩ := approximate c w hw r
    obtain ⟨a,ha,hy'⟩ := hy r n hn
    obtain ⟨t,ht,ht'⟩ := cancel_step c n d b w' (u*a) (by rw [mul_assoc, ← ha,hu,e])
    refine ⟨d • (b • y n),⟨b • y n,rfl⟩,_,Set.smul_mem_smul_set
      (show t • y n ∈ S from ⟨n,t,w',rfl,hw',ht'⟩),?_⟩
    rw [hy',smul_smul u,ht,add_smul,mul_smul,mul_smul]
  exact hc.subset_range_of_subset_range_add_smul hc (Ideal.mem_span_singleton_self _)
    (LinearMap.lsmul W M d) hs (show y 0 ∈ S from
      ⟨0,1,m,(one_smul _ _).symm,hm,by rw [one_mul,hdm]; rfl⟩)

/-- Paper: BMS §9, lem:LEtaQuasiIsomAinf, with the intersection over
all divisors in W(𝔪♭) as in the printed hypothesis (iii). -/
public theorem isIso_moduleLEta_of_wittIntersection {C E : DerivedCategory (ModuleCat.{0} W)}
    (g : C ⟶ E) (hC : completeCohomology (q : W) C) (hE : completeCohomology (q : W) E)
    (ha : AlmostModPrime c g)
    (hi : ∀ i, Function.Injective ((homologyFunctor (ModuleCat.{0} W) i).map ((moduleLEta μ).map g)))
    (hs : ∀ i, WittDividedIntersection c ((homologyFunctor (ModuleCat.{0} W) i).obj C)) :
    IsIso ((moduleLEta μ).map g) :=
  isIso_moduleLEta_of_compatible c g hC hE ha hi (fun i => (hs i).compatible c (hC i))

end Masullo.Foundations.PrismaticSite.AOmega
