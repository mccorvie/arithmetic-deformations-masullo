module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Weight

/-!
# Injectivity into the product over weights

Use the same bound 3(k+1) at every weight. First lift the incoming
cochain with decay. Then divide its error by μ using strictness.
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

open PeriodChart Filter
open scoped Pointwise

section Lifting

variable {M : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]
  (I : Ideal (WittVector p.val (PreTilt 𝒪[c.C] p.val)))

/-- Reduction modulo μ identifies the two topologies. In the reverse
direction pᵏM is contained in IᵏM as soon as p belongs to I. -/
public theorem cofinal (hi : I^3 ≤ Ideal.span {(q : W)} ⊔ Ideal.span {μ})
    (k : ℕ) (x : M) (hx : x ∈ I^(3*(k+1)) • (⊤ : Submodule W M)) :
    ∃ y z, x = (q : W)^k • y + μ • z := by
  have hle : I^(3*(k+1)) ≤ Ideal.span {(q : W)^k} ⊔ Ideal.span {μ^1} := by
    rw [pow_mul, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
    exact (Ideal.pow_right_mono hi _).trans Ideal.sup_pow_add_le_pow_sup_pow
  have he := (Submodule.smul_mono_left hle) hx
  simp only [pow_one,Submodule.sup_smul,Submodule.ideal_span_singleton_smul,
    Submodule.mem_sup,Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and] at he
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := he
  exact ⟨a,b,he.symm⟩

private theorem decayingLift [IsAdicComplete I M] {A B : Type}
    (hpI : (q : W) ∈ I) (hi : I^3 ≤ Ideal.span {(q : W)} ⊔ Ideal.span {μ})
    (d : (A → M) →ₗ[W] (B → M))
    (hs : ∀ x k, Boundary μ d ((q : W)^(k : ℕ) • x) → Boundary μ d x)
    (x : B → M) (hx : Boundary μ d x) :
    ∃ b y, x = d b + μ • y ∧ ∀ k : ℕ,
      (∀ j, x j ∈ I^(3*(k+1)) • (⊤ : Submodule W M)) →
      ∀ j, b j ∈ I^k • (⊤ : Submodule W M) := by
  classical
  let P (k : ℕ) := ∀ j, x j ∈ I^(3*(k+1)) • (⊤ : Submodule W M)
  by_cases h : ∃ k, ¬ P k
  · let m := Nat.find h
    have hm : ¬ P m := Nat.find_spec h
    have aux (k : ℕ) (hk : P k) : k < m := by
      by_contra! hkm
      exact hm (fun j => Submodule.smul_mono_left
        (Ideal.pow_le_pow_right (Nat.mul_le_mul_left 3 (Nat.succ_le_succ hkm))) (hk j))
    cases e : m with
    | zero =>
      obtain ⟨b,y,hy⟩ := hx
      exact ⟨b,y,hy,fun k hk => (Nat.not_lt_zero k (e ▸ aux k hk)).elim⟩
    | succ l =>
      have hl : P l := not_not.mp (Nat.find_min h (show l < m by omega))
      choose u v huv using fun j => cofinal c I hi l _ (hl j)
      have he : x = (q : W)^l • u + μ • v := funext huv
      obtain ⟨b,y,hy⟩ := hx
      obtain ⟨b',y',hy'⟩ := hs u l ⟨b,y-v,by
        rw [smul_sub,← add_sub_assoc,← hy,he,add_sub_cancel_right]⟩
      refine ⟨(q : W)^l • b', (q : W)^l • y' + v,?_,fun k hk j => ?_⟩
      · rw [he,hy',smul_add,map_smul,smul_add,smul_comm μ,add_assoc]
      · have hkl := aux k hk
        exact Submodule.smul_mem_smul
          (Ideal.pow_le_pow_right (show k ≤ l by omega) (Ideal.pow_mem_pow hpI l)) Submodule.mem_top
  have hx0 : x = 0 := by
    funext j
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    rw [SModEq.sub_mem,Pi.zero_apply,sub_zero]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (show n ≤ 3*(n+1) by omega))
      ((not_exists.mp h n |> not_not.mp) j)
  exact ⟨0,0,by rw [hx0,map_zero,smul_zero,add_zero],fun _ _ _ => Submodule.zero_mem _⟩

end Lifting

section Projection
variable {M N : Type} [AddCommGroup M] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M]
  [AddCommGroup N] [Module (WittVector p.val (PreTilt 𝒪[c.C] p.val)) N]
  {I : Ideal (WittVector p.val (PreTilt 𝒪[c.C] p.val))} {ι : Type} {r : ℕ}
  (e : N ≃ₗ[WittVector p.val (PreTilt 𝒪[c.C] p.val)] adicRestrictedSum I ι M)
  (D : Fin r → Module.End (WittVector p.val (PreTilt 𝒪[c.C] p.val)) N)
  (F : ι → Fin r → Module.End (WittVector p.val (PreTilt 𝒪[c.C] p.val)) M)

private def coord (z : ι) : N →ₗ[W] M := (LinearMap.proj z).comp
  ((adicRestrictedSum I ι M).subtype.comp e.toLinearMap)

local notation "E" n:max => (Fin n ↪o Fin r)

private theorem project
    (he : ∀ i x z, ∃ y, (e (D i x)).val z = F z i ((e x).val z) + μ • y)
    (n : ℕ) (x : E n → N) (z : ι) :
    ∃ y, (fun J => (e (differential D n x J)).val z) =
      differential (F z) n (fun J => (e (x J)).val z) + μ • y := by
  choose u hu using fun i x => he i x z
  refine ⟨fun J => ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
    u (J j) (x (j.succAboveOrderEmb.trans J)),?_⟩
  funext J
  change (coord c e z) (differential D n x J) = _
  have hv (i x) : (coord c e z) (D i x) = F z i ((e x).val z) + μ • u i x := hu i x
  simp only [differential,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,LinearMap.proj_apply,Pi.add_apply,Pi.smul_apply,map_sum,map_zsmul,
    hv,smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_comm μ (_ : ℤ)]

/-- Paper: BMS Lemma 9.13, pp. 76–77. Boundary detection on the restricted
sum by projection to the product of the weightwise cokernels. Applied to
cycles this gives injectivity into the product of weightwise cohomologies. -/
public theorem boundary_iff_weights [IsAdicComplete I M]
    (hpI : (q : W) ∈ I) (huI : μ ∈ I) (hi : I^3 ≤ Ideal.span {(q : W)} ⊔ Ideal.span {μ})
    (hm : DividedCoefficients c M) (hf : ∀ z, Weight c μ (F z))
    (he : ∀ i x z, ∃ y, (e (D i x)).val z = F z i ((e x).val z) + μ • y)
    (n : ℕ) (x : E (n+1) → N) :
    Boundary μ (differential D n) x ↔
    ∀ z, Boundary μ (differential (F z) n) (fun J => (e (x J)).val z) := by
  constructor
  · rintro ⟨b,y,rfl⟩ z
    obtain ⟨u,hu⟩ := project c e D F he n b z
    refine ⟨fun J => (e (b J)).val z,u + fun J => (e (y J)).val z,?_⟩
    funext J
    change (coord c e z) (_ + μ • y J) = _
    rw [map_add,map_smul,smul_add,← add_assoc]
    exact congrArg (· + μ • (coord c e z) (y J)) (congrFun hu J)
  intro hx
  have hd : TauCeti.IsDerivedComplete (Ideal.span {(q : W)}) M :=
    (TauCeti.IsDerivedComplete.of_isAdicComplete (I := I) (M := M)).of_le
      ((Ideal.span_singleton_le_iff_mem _).mpr hpI)
  choose b y hb hs using fun z => decayingLift c I hpI hi (differential (F z) n)
    (fun v => (weightSaturation c hm hd _ (hf z) n v).2) _ (hx z)
  have hb' (J : E n) : (fun z => b z J) ∈ adicRestrictedSum I ι M := by
    intro k
    filter_upwards [eventually_all.mpr (fun j => (e (x j)).property (3*(k+1)))] with z hz
    exact hs z k hz J
  let w (J : E n) := e.symm ⟨_,hb' J⟩
  have hw (z : ι) : (fun J => (e (w J)).val z) = b z := by
    funext J
    simp only [w,e.apply_symm_apply]
  have hr (J : E (n+1)) (z : ι) :
      ∃ v, μ • v = (e (x J - differential D n w J)).val z := by
    obtain ⟨u,hu⟩ := project c e D F he n w z
    rw [hw] at hu
    refine ⟨y z J - u J,?_⟩
    change _ = (coord c e z) (x J - differential D n w J)
    rw [map_sub,smul_sub]
    have h1 : (coord c e z) (x J) = differential (F z) n (b z) J + μ • y z J := congrFun (hb z) J
    have h2 : (coord c e z) (differential D n w J) = differential (F z) n (b z) J + μ • u J :=
      congrFun hu J
    rw [h1,h2,add_sub_add_left_eq_sub]
  choose v hv using hr
  have hv' (J : E (n+1)) : v J ∈ adicRestrictedSum I ι M := by
    intro k
    obtain ⟨l,hl⟩ := hm.strict c I hpI huI ⟨3,hi⟩ k
    filter_upwards [(e (x J - differential D n w J)).property l] with z hz
    exact hl _ (by rw [hv]; exact hz)
  refine ⟨w,fun J => e.symm ⟨_,hv' J⟩,?_⟩
  funext J
  rw [Pi.add_apply,Pi.smul_apply,add_comm,← sub_eq_iff_eq_add]
  apply e.injective
  rw [map_smul,e.apply_symm_apply]
  exact Subtype.ext (funext fun z => (hv J z).symm)

end Projection

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass
