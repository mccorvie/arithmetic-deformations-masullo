module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Weights
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Almost comparison by compatible division

Paper: BMS §9, lem:LEtaQuasiIsomAinf. Write aᵣ = φ⁻ʳ(μ). The successive quotients
aᵣ/aᵣ₊₁ act as p on the kernel. Thus the telescope on the kernel corrects
arbitrary lifts of aᵣ x to a compatible sequence. This works even when
cohomology is only derived complete.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Limits Pretriangulated DerivedCategory CochainComplex Masullo.ADI.Scholze
attribute [local instance] HasDerivedCategory.standard

open TauCeti
open scoped Pointwise

section Algebra

variable {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {p : A}

private theorem almost_killed (hM : IsDerivedComplete (Ideal.span {p}) M)
    (a b : ℕ → A) (h : ∀ n, a n = (p + b n * a (n+1)) * a (n+1))
    (hd : ∀ n (x : M), ∃ y, a n • x = p • y) (n : ℕ) (x : M) : a n • x = 0 := by
  let S : Set M := {v | ∃ (i : ℕ) (z : M), v = a i • z}
  have hs : S ⊆ (LinearMap.range (0 : M →ₗ[A] M) : Set M) + p • S := by
    rintro _ ⟨i, z, rfl⟩
    obtain ⟨w, hw⟩ := hd (i+1) z
    refine ⟨0, Submodule.zero_mem _, _, Set.smul_mem_smul_set
      (show a (i+1) • (z + b i • w) ∈ S from ⟨_, _, rfl⟩), ?_⟩
    dsimp only
    rw [zero_add, h i, mul_smul, add_smul, smul_add, smul_add, mul_smul,
      smul_comm p (a (i+1)) (b i • w), smul_comm p (b i), ← hw, smul_comm (a (i+1)) (b i)]
  have hx := hM.subset_range_of_subset_range_add_smul hM (Ideal.mem_span_singleton_self p)
    0 hs (show a n • x ∈ S from ⟨_, _, rfl⟩)
  obtain ⟨y,hy⟩ := hx
  exact hy.symm

private theorem compatible_lifts (g : M →ₗ[A] N)
    (hk : IsDerivedComplete (Ideal.span {p}) (LinearMap.ker g))
    (a b : ℕ → A) (h : ∀ n, a n = (p + b n * a (n+1)) * a (n+1))
    (hz : ∀ n (x : M), g x = 0 → a n • x = 0)
    (x : N) (hl : ∀ n, ∃ y, g y = a n • x) :
    ∃ y : ℕ → M, (∀ n, g (y n) = a n • x) ∧
      ∀ n, y n = (p + b n * a (n+1)) • y (n+1) := by
  choose z he using hl
  let d (n : ℕ) := p + b n * a (n+1)
  let e (n : ℕ) : LinearMap.ker g := ⟨z n - d n • z (n+1), by
    rw [LinearMap.mem_ker, map_sub, map_smul, he, he, smul_smul, h n, sub_self]⟩
  obtain ⟨w, hw⟩ := (isDerivedComplete_span_singleton_iff.mp hk).2 e
  refine ⟨fun n => z n - (w n).val, fun n => ?_, fun n => ?_⟩
  · rw [map_sub, he, show g (w n).val = 0 from (w n).property, sub_zero]
  · have heq : (w n).val - p • (w (n+1)).val = z n - d n • z (n+1) :=
      congrArg Subtype.val (show w n - p • w (n+1) = e n by
        simpa only [telescope_apply] using congrFun hw n)
    change z n - (w n).val = d n • (z (n+1) - (w (n+1)).val)
    have hmul : d n • (w (n+1)).val = p • (w (n+1)).val := by
      dsimp only [d]
      rw [add_smul, mul_smul, hz _ _ (w (n+1)).property, smul_zero, add_zero]
    rw [smul_sub, hmul, ← sub_add_cancel (w n).val (p • (w (n+1)).val), heq]
    abel

private theorem complete_middle {U V Z : Type*} [AddCommGroup U] [Module A U]
    [AddCommGroup V] [Module A V] [AddCommGroup Z] [Module A Z]
    (s : M →ₗ[A] N) (t : N →ₗ[A] U) (u : U →ₗ[A] V) (v : V →ₗ[A] Z)
    (e₁ : Function.Exact s t) (e₂ : Function.Exact t u) (e₃ : Function.Exact u v)
    (hm : IsDerivedComplete (Ideal.span {p}) M) (hn : IsDerivedComplete (Ideal.span {p}) N)
    (hv : IsDerivedComplete (Ideal.span {p}) V) (hz : IsDerivedComplete (Ideal.span {p}) Z) :
    IsDerivedComplete (Ideal.span {p}) U := by
  have ht : IsDerivedComplete (Ideal.span {p}) (LinearMap.range t) := by
    apply IsDerivedComplete.of_linearEquiv _ t.quotKerEquivRange
    rw [e₁.linearMap_ker_eq]
    exact hm.quotient_range hn s
  have hu : IsDerivedComplete (Ideal.span {p}) (LinearMap.range u) := by
    rw [← e₃.linearMap_ker_eq]
    exact hv.ker hz v
  refine IsDerivedComplete.of_exact (LinearMap.range t).subtype_injective ?_
    u.surjective_rangeRestrict ht hu
  intro x
  rw [Subtype.ext_iff]
  change u x = 0 ↔ _
  rw [e₂ x]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩

end Algebra

section Completeness

universe u
variable {A : Type u} [CommRing A]

/-- Derived completeness expressed by bijectivity of the telescope on
each cohomology module (Stacks, Tag 091T). -/
@[expose] public def completeCohomology (a : A) (X : DerivedCategory (ModuleCat.{u} A)) : Prop :=
  ∀ i, TauCeti.IsDerivedComplete (Ideal.span {a}) ((homologyFunctor (ModuleCat.{u} A) i).obj X)

private theorem complete_cone {a : A} (T : Triangle (DerivedCategory (ModuleCat.{u} A)))
    (hT : T ∈ distTriang _) (h₁ : completeCohomology a T.obj₁)
    (h₂ : completeCohomology a T.obj₂) : completeCohomology a T.obj₃ := by
  intro i
  refine complete_middle ((homologyFunctor _ i).map T.mor₁).hom
    ((homologyFunctor _ i).map T.mor₂).hom (HomologySequence.δ T i (i+1)).hom
    ((homologyFunctor _ (i+1)).map T.mor₁).hom ?_ ?_ ?_
    (h₁ i) (h₂ i) (h₁ (i+1)) (h₂ (i+1))
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (HomologySequence.exact₂ T hT i)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₃ T hT i (i+1))
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₁ T hT i (i+1))

end Completeness

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped NormedField Valued
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)

/-- Paper: BMS §3, lem:mapAinfWitt. The divided ideal generator
ξᵣ = μ / φ⁻ʳ(μ), expressed as a geometric sum. -/
@[expose] public def dividedXi (r : ℕ) : W :=
  ∑ j ∈ Finset.range (q^r), fractionalCharacter c r ^ j

public theorem dividedXi_mul (r : ℕ) :
    dividedXi c r * (fractionalCharacter c r - 1) = μ := by
  rw [dividedXi, geom_sum_mul, fractionalCharacter_pow]

public theorem fractionalCharacter_step (n : ℕ) :
    fractionalCharacter c (n+1) ^ q = fractionalCharacter c n := by
  rw [fractionalCharacter, ← map_pow, Function.iterate_succ_apply',
    frobeniusEquiv_symm_pow_p, fractionalCharacter]

private theorem geom_congr (x : W) :
    ∃ b, ∑ j ∈ Finset.range q, x^j = (q : W) + b * (x - 1) := by
  have hd : x - 1 ∣ ∑ j ∈ Finset.range q, (x^j - 1) :=
    Finset.dvd_sum fun i _ => sub_one_dvd_pow_sub_one x i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hd
  obtain ⟨b,hb⟩ := hd
  exact ⟨b, by rw [mul_comm b, ← hb, add_sub_cancel]⟩

private theorem fraction_rec (n : ℕ) :
    ∃ b, fractionalCharacter c n - 1 =
      ((q : W) + b * (fractionalCharacter c (n+1) - 1)) * (fractionalCharacter c (n+1) - 1) := by
  obtain ⟨b,hb⟩ := geom_congr c (fractionalCharacter c (n+1))
  exact ⟨b, by rw [← hb, geom_sum_mul, fractionalCharacter_step]⟩

/-- The inverse Frobenius translates of μ have nonunit constant coefficient. -/
public theorem fraction_nonunit (n : ℕ) :
    ¬ IsUnit ((fractionalCharacter c n - 1).coeff 0) := by
  intro h
  have h' := (h.map (PreTilt.coeff 0)).pow (q^n)
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, map_sub, map_one,
    sub_pow_char_pow, one_pow, ← map_pow, ← map_pow, fractionalCharacter_pow,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
    ← PreTilt.mk_untilt_eq_coeff_zero, c.roots.1, map_one, sub_self] at h'
  exact not_isUnit_zero h'

/-- The regularity needed to cancel the factors of μ. -/
public theorem cyclotomicMu_ne : μ ≠ 0 := by
  intro h
  have hε : c.ε = 1 := by
    simpa only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] using
      congrArg (fun z : W => z.coeff 0) (sub_eq_zero.mp h)
  exact c.roots.2 (by rw [hε, map_one, map_one])

private theorem stepXi (n : ℕ) (b : W)
    (hb : fractionalCharacter c n - 1 =
      ((q : W) + b * (fractionalCharacter c (n+1) - 1)) * (fractionalCharacter c (n+1) - 1)) :
    dividedXi c n * ((q : W) + b * (fractionalCharacter c (n+1) - 1)) = dividedXi c (n+1) := by
  have hn : fractionalCharacter c (n+1) - 1 ≠ 0 := by
    intro h
    exact cyclotomicMu_ne c (by rw [← dividedXi_mul c (n+1), h, mul_zero])
  apply mul_right_cancel₀ hn
  rw [mul_assoc, ← hb, dividedXi_mul, dividedXi_mul]

/-- Paper: BMS §9, lem:LEtaQuasiIsomAinf (i). The cone of the comparison
after derived reduction modulo p is almost zero. Compute this cone by
reducing the cone of g with the two-term resolution of the prime field.
The inverse image of the maximal ideal under W → W/p consists of vectors
whose zeroth coefficient is a nonunit. -/
@[expose] public def AlmostModPrime {C E : DerivedCategory (ModuleCat.{0} W)} (g : C ⟶ E) : Prop :=
  ∃ (Z : DerivedCategory (ModuleCat.{0} W)) (v : E ⟶ Z) (w : Z ⟶ C⟦(1 : ℤ)⟧),
    Triangle.mk g v w ∈ distTriang _ ∧
    ∃ (B : DerivedCategory (ModuleCat.{0} W)) (s : Z ⟶ B) (t : B ⟶ Z⟦(1 : ℤ)⟧),
      Triangle.mk (q • 𝟙 Z) s t ∈ distTriang _ ∧
      ∀ i (a : W), ¬ IsUnit (a.coeff 0) → ∀ x : (homologyFunctor (ModuleCat.{0} W) i).obj B, a • x = 0

private theorem cone_annihilated {Z B : DerivedCategory (ModuleCat.{0} W)} (s : Z ⟶ B) (t : B ⟶ Z⟦(1 : ℤ)⟧)
    (hZ : completeCohomology (q : W) Z)
    (hT : Triangle.mk (q • 𝟙 Z) s t ∈ distTriang _)
    (hB : ∀ i (a : W), ¬ IsUnit (a.coeff 0) → ∀ x : (homologyFunctor (ModuleCat.{0} W) i).obj B, a • x = 0)
    (i : ℤ) (n : ℕ) (x : (homologyFunctor (ModuleCat.{0} W) i).obj Z) :
    (fractionalCharacter c n - 1) • x = 0 := by
  choose b hb using fraction_rec c
  refine almost_killed (hZ i)
    (fun j => fractionalCharacter c j - 1) b hb ?_ n x
  intro j y
  have he := (ShortComplex.moduleCat_exact_iff _).mp (HomologySequence.exact₂ _ hT i)
  obtain ⟨w,hw⟩ := he ((fractionalCharacter c j - 1) • y)
    ((map_smul ((homologyFunctor (ModuleCat.{0} W) i).map s).hom _ y).trans (hB i _ (fraction_nonunit c j) _))
  refine ⟨w, ?_⟩
  change (homologyFunctor (ModuleCat.{0} W) i).map (q • 𝟙 Z) w = _ at hw
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hw
  rw [← Nat.cast_smul_eq_nsmul W] at hw
  exact hw.symm

/-- Paper: BMS §9, lem:niceintersection. A class divisible by every
ξᵣ is divisible by μ. The converse follows from `dividedXi_mul`. -/
@[expose] public def DividedIntersection (M : Type) [AddCommGroup M] [Module W M] : Prop :=
  ∀ x : M, (∀ r, ∃ y : M, dividedXi c r • y = x) → ∃ y : M, μ • y = x

/-- The compatible division condition used in the proof of the almost comparison.
It suffices to test sequences with compatible transition factors. -/
@[expose] public def CompatibleIntersection (M : Type) [AddCommGroup M] [Module W M] : Prop :=
  ∀ y : ℕ → M, (∀ r, dividedXi c r • y r = y 0) →
    (∀ r s : ℕ, r ≤ s → ∃ u : W,
      fractionalCharacter c r - 1 = u * (fractionalCharacter c s - 1) ∧ y r = u • y s) →
    ∃ z, μ • z = y 0

private theorem lift_mu {M N : Type} [AddCommGroup M] [Module W M]
    [AddCommGroup N] [Module W N] (g : M →ₗ[W] N)
    (hk : IsDerivedComplete (Ideal.span {(q : W)}) (LinearMap.ker g))
    (hz : ∀ n (x : M), g x = 0 → (fractionalCharacter c n - 1) • x = 0)
    (hs : CompatibleIntersection c M)
    (x : N) (hl : ∀ n, ∃ y, g y = (fractionalCharacter c n - 1) • x) :
    ∃ y, μ • g y = μ • x := by
  choose b hb using fraction_rec c
  obtain ⟨y,hy,he⟩ := compatible_lifts g hk (fun n => fractionalCharacter c n - 1) b hb hz x hl
  have h (r : ℕ) : dividedXi c r • y r = y 0 := by
    induction r with
    | zero => simp [dividedXi]
    | succ r ih =>
      rw [← stepXi c r (b r) (hb r), mul_smul, ← he, ih]
  have e (r s : ℕ) (hrs : r ≤ s) : ∃ u : W,
      fractionalCharacter c r - 1 = u * (fractionalCharacter c s - 1) ∧ y r = u • y s := by
    induction s, hrs using Nat.le_induction with
    | base => exact ⟨1,(one_mul _).symm,(one_smul _ _).symm⟩
    | succ n _ ih =>
      obtain ⟨u,hu,hu'⟩ := ih
      refine ⟨u * ((q : W) + b n * (fractionalCharacter c (n+1) - 1)), ?_, ?_⟩
      · rw [mul_assoc, ← hb, ← hu]
      · rw [mul_smul, ← he, ← hu']
  obtain ⟨z,hz'⟩ := hs y h e
  exact ⟨z, by rw [← map_smul, hz', hy]; rfl⟩

private theorem almost_surj {C E : DerivedCategory (ModuleCat.{0} W)} (g : C ⟶ E)
    (hC : completeCohomology (q : W) C)
    (hE : completeCohomology (q : W) E)
    (ha : AlmostModPrime c g) (i : ℤ)
    (hs : CompatibleIntersection c ((homologyFunctor (ModuleCat.{0} W) i).obj C))
    (x : (homologyFunctor (ModuleCat.{0} W) i).obj E) :
    ∃ y, μ • (homologyFunctor (ModuleCat.{0} W) i).map g y = μ • x := by
  obtain ⟨Z,v,w,hT,B,s,t,hU,hB⟩ := ha
  have hZ := complete_cone _ hT hC hE
  have h := cone_annihilated c s t hZ hU hB
  refine lift_mu c ((homologyFunctor (ModuleCat.{0} W) i).map g).hom
    ((hC i).ker
      (hE i) _) ?_ hs x ?_
  · intro n z hz
    obtain ⟨a,rfl⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (HomologySequence.exact₁ _ hT (i-1) i (by omega)) z hz
    rw [← map_smul, h, map_zero]
  · intro n
    exact (ShortComplex.moduleCat_exact_iff _).mp (HomologySequence.exact₂ _ hT i) _
      ((map_smul ((homologyFunctor (ModuleCat.{0} W) i).map v).hom _ x).trans (h i n _))

/-- Paper: BMS §9, lem:LEtaQuasiIsomAinf. Derived p-completeness, almost
comparison modulo p, injectivity after décalage and the compatible
intersection on the source imply that Lη_μ g is invertible. -/
public theorem isIso_moduleLEta_of_compatible {C E : DerivedCategory (ModuleCat.{0} W)} (g : C ⟶ E)
    (hC : completeCohomology (q : W) C)
    (hE : completeCohomology (q : W) E)
    (ha : AlmostModPrime c g)
    (hi : ∀ i, Function.Injective ((homologyFunctor (ModuleCat.{0} W) i).map ((moduleLEta μ).map g)))
    (hs : ∀ i, CompatibleIntersection c ((homologyFunctor (ModuleCat.{0} W) i).obj C)) :
    IsIso ((moduleLEta μ).map g) := by
  rw [DerivedCategory.isIso_iff]
  intro i
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hi i, fun z => ?_⟩
  obtain ⟨x,rfl⟩ := (moduleLEtaπ_spec μ i E).1 z
  obtain ⟨y,hy⟩ := almost_surj c g hC hE ha i (hs i) x
  refine ⟨(moduleLEtaπ μ i).app C y, ?_⟩
  refine (ConcreteCategory.congr_hom ((moduleLEtaπ μ i).naturality g) y).symm.trans ?_
  apply sub_eq_zero.mp
  rw [ModuleCat.comp_apply, ← map_sub]
  exact (moduleLEtaπ_spec μ i E).2 _ |>.mpr (by rw [smul_sub, hy, sub_self])

/-- Paper: BMS §9, lem:LEtaQuasiIsomAinf. Derived p-completeness, almost
comparison modulo p, injectivity after décalage and the divided-ideal
intersection on the source imply that Lη_μ g is invertible. -/
public theorem isIso_moduleLEta_of_almost {C E : DerivedCategory (ModuleCat.{0} W)} (g : C ⟶ E)
    (hC : completeCohomology (q : W) C)
    (hE : completeCohomology (q : W) E)
    (ha : AlmostModPrime c g)
    (hi : ∀ i, Function.Injective ((homologyFunctor (ModuleCat.{0} W) i).map ((moduleLEta μ).map g)))
    (hs : ∀ i, DividedIntersection c ((homologyFunctor (ModuleCat.{0} W) i).obj C)) :
    IsIso ((moduleLEta μ).map g) := by
  exact isIso_moduleLEta_of_compatible c g hC hE ha hi
    (fun i y hy _ => hs i (y 0) (fun r => ⟨_,hy r⟩))

end Masullo.Foundations.PrismaticSite.AOmega
