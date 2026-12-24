module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Coefficients

/-!
# Boundaries on a single weight modulo μ

The test below works on the whole cokernel of the incoming differential.
For a nonintegral weight write the differential as f times a contractible
differential d. Membership in the image modulo μ is equivalent to the
two scalar tests x ∈ fM and dx ∈ μM, taken in the appropriate degrees.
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

open PeriodChart

section Scalar
variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M] {r : ℕ}

local notation "E" n:max => ((Fin n ↪o Fin r) → M)

/-- Representatives of boundaries after reduction by u. -/
@[expose] public def Boundary (u : k) {X Y : Type} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (d : X →ₗ[k] Y) (x : Y) : Prop :=
  ∃ b y, x = d b + u • y

private theorem primitive (G : Fin r → Module.End k M)
    (hc : ∀ i j, Function.Commute (G i) (G j)) (t : Fin r)
    (ht : Function.Bijective (G t)) (n : ℕ) (x : E (n+1))
    (hx : differential G (n+1) x = 0) : ∃ y, differential G n y = x := by
  let K := koszul G hc
  have hx' : K.d (n+1) (n+1+1) x = 0 := by
    simp only [K,koszul,CochainComplex.of_d]
    exact hx
  let v := K.moduleCatCyclesMk x (n+1+1) (next ℕ (n+1)) hx'
  have hv := koszul_cohomology_killed G hc t ht.1 (1 : k)
    (fun y => ht.2 (1 • y)) _ (K.homologyπ (n+1) v)
  rw [one_smul] at hv
  have h := (K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel n (n+1) from rfl)) v).mp hv
  rw [show K.iCycles (n+1) v = x from K.iCycles_moduleCatCyclesMk _ x _ _ hx'] at h
  simp only [K,koszul,CochainComplex.of_d] at h
  exact h

private theorem squareZero (G : Fin r → Module.End k M)
    (hc : ∀ i j, Function.Commute (G i) (G j)) (n : ℕ) (x : E n) :
    differential G (n+1) (differential G n x) = 0 :=
  LinearMap.congr_fun (differential_sq G hc n) x

private theorem tests {f g u : k} (he : f * g = u) (hr : IsSMulRegular M u)
    (F G : Fin r → Module.End k M) (hc : ∀ i j, Function.Commute (G i) (G j))
    (t : Fin r) (ht : Function.Bijective (G t)) (n : ℕ)
    (hF : ∀ b, differential F n b = f • differential G n b) (x : E (n+1)) :
    Boundary u (differential F n) x ↔
      (∃ y, f • y = x) ∧ (∃ z, u • z = differential G (n+1) x) := by
  constructor
  · rintro ⟨b,y,rfl⟩
    rw [hF]
    exact ⟨⟨differential G n b + g • y,by rw [smul_add,← mul_smul,he]⟩,
      ⟨differential G (n+1) y,by rw [map_add,map_smul,squareZero G hc,smul_zero,zero_add,
        map_smul]⟩⟩
  rintro ⟨⟨y,rfl⟩,z,hz⟩
  have hu {ι : Type} : Function.Injective (fun x : ι → M => u • x) :=
    fun _ _ h => funext fun j => hr (congrFun h j)
  have hz' : differential G (n+2) z = 0 := by
    apply hu
    dsimp only
    rw [← map_smul,hz,squareZero G hc,smul_zero]
  obtain ⟨w,rfl⟩ := primitive G hc t ht (n+1) z hz'
  have hy : differential G (n+1) (y - g • w) = 0 := by
    rw [map_sub,map_smul,sub_eq_zero]
    apply hu
    dsimp only
    rw [← he,mul_smul,mul_smul,smul_comm f g,← map_smul,← hz,smul_comm g u,← he,mul_smul]
  obtain ⟨b,hb⟩ := primitive G hc t ht n _ hy
  exact ⟨b,w,by rw [hF,hb,smul_sub,← mul_smul,he,sub_add_cancel]⟩

end Scalar

section Saturation
open scoped Pointwise
variable {M : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]
    {r : ℕ}
local notation "E" n:max => ((Fin n ↪o Fin r) → M)

/-- The integral weight has zero differential. On any other weight f is
a factor of μ and at least one divided entry is invertible. -/
@[expose] public def Weight (u : W) (F : Fin r → Module.End W M) : Prop :=
  (∀ i, F i = 0) ∨ ∃ (f g : W) (G : Fin r → Module.End W M) (t : Fin r),
    f * g = u ∧ (∀ i j, Function.Commute (G i) (G j)) ∧
    Function.Bijective (G t) ∧ ∀ i x, F i x = f • G i x

private theorem saturate {ι : Type} (s : ι → W)
    (hs : ∀ f : W, f ∣ μ → ∀ x : M, (∀ i, ∃ y, f • y = s i • x) → ∃ y, f • y = x)
    (hm : DividedCoefficients c M) (F : Fin r → Module.End W M)
    (hF : Weight c μ F) (n : ℕ) (x : E (n+1))
    (hx : ∀ i, Boundary μ (differential F n) (s i • x)) :
    Boundary μ (differential F n) x := by
  have sat {J : Type} (f : W) (hf : f ∣ μ) (v : J → M)
      (hv : ∀ i, ∃ y, f • y = s i • v) : ∃ y, f • y = v := by
    choose y hy using hv
    choose w hw using fun j => hs f hf (v j) (fun i => ⟨y i j,congrFun (hy i) j⟩)
    exact ⟨w,funext hw⟩
  rcases hF with h|⟨f,g,G,t,he,hc,ht,hG⟩
  · have h0 (b : E n) : differential F n b = 0 := by
      funext J
      simp only [differential,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
        LinearMap.comp_apply,h,LinearMap.zero_apply,smul_zero,Finset.sum_const_zero,Pi.zero_apply]
    obtain ⟨y,hy⟩ := sat μ dvd_rfl x (fun i => by
      obtain ⟨b,z,hz⟩ := hx i
      exact ⟨z,by rw [hz,h0,zero_add]⟩)
    exact ⟨0,y,by rw [map_zero,zero_add,hy]⟩
  have hD (b : E n) : differential F n b = f • differential G n b := by
    funext J
    simp only [differential,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,hG,Pi.smul_apply,Finset.smul_sum,smul_comm f (_ : ℤ)]
  have e := tests he hm.regular F G hc t ht n hD
  refine (e x).mpr ⟨sat f ⟨g,he.symm⟩ x (fun i => ((e _).mp (hx i)).1),
    sat μ dvd_rfl _ (fun i => ?_)⟩
  rw [← map_smul]
  exact ((e _).mp (hx i)).2

/-- Paper: BMS Lemma 9.13, p. 77. Two saturation properties of the
incoming differential modulo μ. The second preserves the full power of p. -/
public theorem weightSaturation (hm : DividedCoefficients c M)
    (hd : TauCeti.IsDerivedComplete (Ideal.span {(q : W)}) M) (F : Fin r → Module.End W M)
    (hF : Weight c μ F) (n : ℕ) (x : E (n+1)) :
    ((∀ i, Boundary μ (differential F n) ((α i)^2 • x)) → Boundary μ (differential F n) x) ∧
    (∀ k : ℕ, Boundary μ (differential F n) ((q : W)^k • x) → Boundary μ (differential F n) x) := by
  constructor
  · apply saturate c (fun n => (α n)^2) _ hm F hF n x
    intro f hf y hy
    let L := f • (⊤ : Submodule W M)
    have hz := (factorQuotient c hm hd f hf).2.2 (L.mkQ y) (fun i => by
      obtain ⟨z,hz⟩ := hy i
      rw [← map_smul,← hz]
      exact (Submodule.Quotient.mk_eq_zero L).mpr
        ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_,Submodule.mem_top,rfl⟩))
    obtain ⟨z,_,hz'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
      ((Submodule.Quotient.mk_eq_zero L).mp hz)
    exact ⟨z,hz'⟩
  · intro k hk
    refine saturate c (fun _ : Unit => (q : W)^k) ?_ hm F hF n x (fun _ => hk)
    intro f hf y hy
    let L := f • (⊤ : Submodule W M)
    have hr := (factorQuotient c hm hd f hf).1.pow k
    obtain ⟨z,hz⟩ := hy ()
    have hmem : y ∈ L := by
      apply (isSMulRegular_quotient_iff_mem_of_smul_mem L _).mp hr
      rw [← hz]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_,Submodule.mem_top,rfl⟩
    obtain ⟨w,_,hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
    exact ⟨w,hw⟩

end Saturation

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
