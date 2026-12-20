module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Diagonal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.TangentModule
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Specialization_Imports

/-! # Jackson operators on the rational truncation

Complete, I.3.5.7.3. Descend the scalar operator through the truncation,
clear denominators and extend the module operator by the twisted Leibniz rule.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete
open CategoryTheory ModuleCat MixedTest MixedFrameJets TaylorCrystal
open scoped TensorProduct

section Localization

variable {p m : ℕ} {R : Type} [CommRing R]
local notation "Rp" => AdicCompletion (Ideal.span {(p : R)}) R
local notation "rat" => Localization.Away (p : Rp)
local notation "L" => AdjoinRoot ((Polynomial.X : Polynomial Rp) ^ m)
local notation "K" => AdjoinRoot ((Polynomial.X : Polynomial rat) ^ m)
local notation "ι" => diagonalInclusion p R m

private theorem root_denominator (z : K) : ∃ n : ℕ, ∃ y, z * (p : K)^n = ι y := by
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective z
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨a,x,hx⟩ := hf
    obtain ⟨b,y,hy⟩ := hg
    refine ⟨a+b, x * (p : L)^b + y * (p : L)^a,?_⟩
    rw [map_add,add_mul,pow_add,← mul_assoc,hx,mul_comm ((p : K)^a),← mul_assoc _ ((p : K)^b),
      hy,map_add,map_mul,map_mul,map_pow,map_pow,map_natCast]
  | monomial i a =>
    obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (p : Rp) a
    rw [map_natCast] at hb
    refine ⟨n,AdjoinRoot.mk _ (Polynomial.monomial i b),?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_C,map_pow,map_pow,AdjoinRoot.mk_X,
      AdjoinRoot.mk_X,map_mul,map_pow,diagonalInclusion,parameterMap,
      AdjoinRoot.map_of,AdjoinRoot.map_root,mul_right_comm,← hb,map_mul,map_pow,map_natCast]

/-- The ordinary diagonal is obtained by inverting p on the integral truncation. -/
public theorem root_localization (hi : Function.Injective ι) :
    letI := (ι).toAlgebra
    IsLocalization.Away (p : L) K := by
  let := (ι).toAlgebra
  apply IsLocalization.Away.mk
  · rw [map_natCast]
    have hp : IsUnit (p : rat) := by
      rw [← map_natCast (algebraMap Rp rat)]
      exact IsLocalization.Away.algebraMap_isUnit _
    rw [← map_natCast (AdjoinRoot.of ((Polynomial.X : Polynomial rat)^m))]
    exact hp.map _
  · intro z
    rw [map_natCast]
    exact root_denominator z
  · exact fun a b he => ⟨0,by rw [hi he]⟩

/-- Any positive integer becomes a unit on the rational diagonal. -/
public theorem unit_nat [Fact p.Prime] {n : ℕ} (hn : 0 < n) : IsUnit (n : K) := by
  have hp := (Fact.out : p.Prime)
  have hu : IsUnit (p : rat) := by
    rw [← map_natCast (algebraMap Rp rat)]
    exact IsLocalization.Away.algebraMap_isUnit _
  suffices h : IsUnit (n : rat) by
    rw [← map_natCast (AdjoinRoot.of ((Polynomial.X : Polynomial rat)^m))]
    exact h.map _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨b,rfl⟩ := h
      have hb := Nat.pos_of_mul_pos_left hn
      rw [Nat.cast_mul]
      exact hu.mul (ih b (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hb) hb)
    have h' := (Nat.isCoprime_iff_coprime.mpr
      (hp.coprime_iff_not_dvd.mpr h).symm).map (Int.castRingHom Rp)
    simp only [map_natCast] at h'
    obtain ⟨a,b,he⟩ := h'
    have := MixedTest.complete_p p R
    have hs : IsUnit (n : Rp) := by
      apply isUnit_of_mul_isUnit_right (x := a)
      apply Ideal.isUnit_of_sub_one_mem_jacobson
      rw [show a * (n : Rp) - 1 = -(b * p) by
        rw [← he, sub_add_eq_sub_sub, sub_self, zero_sub]]
      exact IsAdicComplete.le_jacobson (Ideal.span {(p : Rp)})
        (neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    rw [← map_natCast (algebraMap Rp rat)]
    exact hs.map _

/-- Factor a specialization through the finite logarithm coefficient ring. -/
public theorem precision_factor [Fact p.Prime]
    (r : AdicCompletion (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h})
      (Polynomial ℤ ⊗[ℤ] R) →+* K)
    (hr : (r (algebraMap (Polynomial ℤ) _ h)) ^ m = 0) :
    ∃ k, RingHom.comp k (precMap R m) = r := by
  let A := Polynomial ℤ ⊗[ℤ] R
  let B := AdicCompletion (Ideal.span {algebraMap (Polynomial ℤ) A h}) A
  let I := Ideal.span {algebraMap (Polynomial ℤ) B h}
  let g := Ideal.Quotient.lift (I ^ m) r (by
    change I ^ m ≤ RingHom.ker r
    rw [Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_pow]
    exact hr)
  have hu : IsUnit (g ((m+1).factorial : _)) := by
    rw [map_natCast]
    exact unit_nat (Nat.factorial_pos _)
  refine ⟨IsLocalization.Away.lift _ hu,?_⟩
  ext1 z
  rw [precMap,RingHom.comp_apply,RingHom.comp_apply,IsLocalization.Away.lift_eq]
  rfl

end Localization

section Extension

variable {A B : Type} [CommRing A] [CommRing B] {p : ℕ}

/-- Every scalar on the rational truncation is an integral scalar divided
by a power of p. -/
public theorem denominators {W : Type} [CommRing W] (f : A →+* W)
    (g : W →+* B) (j : A →+* B) (he : g.comp f = j) (hf : Function.Surjective f)
    (hp : letI := g.toAlgebra; IsLocalization.Away (p : W) B) (b : B) :
    ∃ n : ℕ, ∃ a, (p : B)^n * b = j a := by
  let := g.toAlgebra
  obtain ⟨n,w,hw⟩ := IsLocalization.Away.surj (p : W) b
  obtain ⟨x,rfl⟩ := hf w
  rw [map_natCast,mul_comm] at hw
  exact ⟨n,x,hw.trans (RingHom.congr_fun he x)⟩

private theorem scale (p n : ℕ) (D : A →+ A) (x : A) :
    D ((p : A)^n * x) = (p : A)^n * D x := by
  rw [← Nat.cast_pow,← nsmul_eq_mul,← nsmul_eq_mul,map_nsmul]

private theorem extend_add (j : A →+* B) (hp : IsUnit (p : B))
    (h : ∀ b, ∃ n : ℕ, ∃ a, (p : B)^n * b = j a)
    (D : A →+ A) (hd : ∀ x, j x = 0 → j (D x) = 0) :
    ∃ T : B →+ B, ∀ a, T (j a) = j (D a) := by
  have he (a b : A) (hab : j a = j b) : j (D a) = j (D b) := by
    have h := hd (a-b) (by rw [map_sub,hab,sub_self])
    rwa [map_sub,map_sub,sub_eq_zero] at h
  have hu (x : B) : ∃ y : B, ∀ n : ℕ, ∀ a, (p : B)^n * x = j a → (p : B)^n * y = j (D a) := by
    obtain ⟨n,a,hx⟩ := h x
    obtain ⟨y,hy⟩ := (show (p : B)^n ∣ j (D a) from (hp.pow n).dvd)
    refine ⟨y,fun m b heq => ?_⟩
    apply (hp.pow n).mul_left_cancel
    have hm := he ((p : A)^m*a) ((p : A)^n*b) (by
      rw [map_mul,map_mul,map_pow,map_pow,map_natCast,← hx,← heq,mul_left_comm])
    rw [scale,scale,map_mul,map_mul,map_pow,map_pow,map_natCast] at hm
    rw [mul_left_comm,← hy,hm]
  choose T hT using hu
  have ha (x y : B) : T (x+y) = T x + T y := by
    obtain ⟨n,a,hx⟩ := h x
    obtain ⟨m,b,hy⟩ := h y
    apply (hp.pow (m+n)).mul_left_cancel
    have hs (z w : B) : (p : B)^(m+n) * (z+w) = (p : B)^m*((p : B)^n*z) +
        (p : B)^n*((p : B)^m*w) := by rw [pow_add]; ring
    rw [hT _ _ ((p : A)^m*a+(p : A)^n*b) (by
      rw [hs,hx,hy,map_add,map_mul,map_mul,map_pow,map_pow,map_natCast]),
      hs,hT x _ _ hx,hT y _ _ hy,map_add,scale,scale,map_add,map_mul,map_mul,map_pow,map_pow,map_natCast]
  exact ⟨AddMonoidHom.mk' T ha,fun a => by
    change T (j a) = _
    simpa only [pow_zero,one_mul] using hT (j a) 0 a (by rw [pow_zero,one_mul])⟩

private theorem scalar_rule {j : A →+* B} (hp : IsUnit (p : B))
    (h : ∀ b, ∃ n : ℕ, ∃ a, (p : B)^n * b = j a)
    (D : A →+ A) (s : A) (hd : ∀ x y, D (x*y) = D x * y + (x+s*D x)*D y)
    (T : B →+ B) (ht : ∀ a, T (j a) = j (D a)) (x y : B) :
    T (x*y) = T x * y + (x+j s*T x)*T y := by
  obtain ⟨n,a,ha⟩ := h x
  obtain ⟨m,b,hb⟩ := h y
  have hv := ht (a*b)
  simp only [hd,map_mul j,map_add j,← ht,← ha,← hb] at hv
  rw [← mul_mul_mul_comm,← pow_add,scale,scale,scale] at hv
  apply (hp.pow (n+m)).mul_left_cancel
  rw [hv,pow_add]
  ring

private theorem module_rule (j : A →+* B) (M : ModuleCat.{0} A)
    (σ : A →+* A) (D : A →+ A) (T : M →+ M)
    (ht : ∀ a x, T (a • x) = D a • x + σ a • T x)
    (δ : B →+ B) (s : B) (hδ : ∀ a, δ (j a) = j (D a))
    (hσ : ∀ a, j (σ a) = j a + s * δ (j a))
    (hd : ∀ x y, δ (x*y) = δ x * y + (x+s*δ x)*δ y) (h₁ : δ 1 = 0) :
    ∃ U : (extendScalars j).obj M →+ (extendScalars j).obj M,
      (∀ v, U (gen j M v) = gen j M (T v)) ∧
      ∀ x v, U (x • v) = δ x • v + (x+s*δ x) • U v := by
  let := j.toAlgebra
  let ρ : B →+* B :=
    { toFun := fun x => x + s*δ x
      map_zero' := by rw [map_zero,mul_zero,zero_add]
      map_one' := by rw [h₁,mul_zero,add_zero]
      map_add' x y := by rw [map_add,mul_add,add_add_add_comm]
      map_mul' x y := by rw [hd]; ring }
  have he (a : A) : ρ (j a) = j (σ a) := (hσ a).symm
  let u : M →+ (extendScalars j).obj M :=
    ((extendRestrictScalarsAdj j).unit.app M).hom.toAddMonoidHom
  have hu (a : A) (v : M) : u (a • v) = j a • u v := gen_scalar _ _ _ _
  let k : B →+ M →+ (extendScalars j).obj M :=
    AddMonoidHom.mk' (fun x => δ x • u + ρ x • u.comp T) (fun x y => by
      rw [map_add,map_add,add_smul,add_smul,add_add_add_comm])
  have hk (x : B) (v : M) : k x v = δ x • u v + ρ x • u (T v) := rfl
  have hb (a : A) (x : B) (v : M) : k (a • x) v = k x (a • v) := by
    rw [hk,hk,show a • x = x * j a from (Algebra.smul_def a x).trans (mul_comm ..),hd,hδ,map_mul,he,hu,ht,map_add,hu,hu,smul_add,
      add_smul,mul_smul,mul_smul,mul_smul,add_assoc]
    rfl
  let U : (extendScalars j).obj M →+ (extendScalars j).obj M :=
    TensorProduct.liftAddHom k hb
  have hU (x : B) (v : M) : U (x • gen j M v) = δ x • gen j M v + ρ x • gen j M (T v) := by
    change TensorProduct.liftAddHom k hb (x • ((1 : B) ⊗ₜ[A] v)) = _
    rw [← TensorProduct.tmul_eq_smul_one_tmul,TensorProduct.liftAddHom_tmul]
    exact hk x v
  refine ⟨U,fun v => by simpa only [one_smul,h₁,zero_smul,map_one,zero_add] using hU 1 v,?_⟩
  intro x v
  change U (x • v) = δ x • v + ρ x • U v
  refine gen_induct j M (fun v => U (x • v) = δ x • v + ρ x • U v) ?_ ?_ v
  · intro v w hv hw
    rw [smul_add,map_add,hv,hw,map_add,smul_add,smul_add,add_add_add_comm]
  intro y w
  rw [← mul_smul,hU,hU,hd,map_mul,smul_add,add_smul,mul_smul,mul_smul,mul_smul,add_assoc]
  rfl

/-- Scalar and module Jackson operators on the overlap. The only condition
on the kernel is stability under the original scalar operator. -/
public theorem specialize (j : A →+* B) (M : ModuleCat.{0} A) (hp : IsUnit (p : B))
    (h : ∀ b, ∃ n : ℕ, ∃ a, (p : B)^n * b = j a)
    (σ : A →+* A) (D : A →+ A) (T : M →+ M) (s : A) (hr : IsRegular s)
    (hq : ∀ a, σ a = a + s * D a)
    (ht : ∀ a x, T (a • x) = D a • x + σ a • T x)
    (hk : ∀ x, j x = 0 → j (D x) = 0) :
    ∃ (δ : B →+ B) (U : (extendScalars j).obj M →+ (extendScalars j).obj M),
      (∀ a, δ (j a) = j (D a)) ∧ (∀ v, U (gen j M v) = gen j M (T v)) ∧
      (∀ x v, U (x • v) = δ x • v + (x+j s*δ x) • U v) ∧
      (∀ x y, δ (x*y) = δ x * y + (x+j s*δ x)*δ y) := by
  obtain ⟨δ,hδ⟩ := extend_add j hp h D hk
  have hD (x y) : D (x*y) = D x * y + (x+s*D x)*D y := by
    apply hr.left
    dsimp only
    have he := map_mul σ x y
    rw [hq,hq,hq] at he
    rw [eq_sub_of_add_eq' he]
    ring
  have h₁ : D 1 = 0 := hr.left (by
    have he := hq 1
    rw [map_one,eq_comm,add_eq_left] at he
    exact he.trans (mul_zero _).symm)
  have hs (x) : j (σ x) = j x + j s * δ (j x) := by rw [hq,map_add,map_mul,hδ]
  have hd := scalar_rule hp h D s hD δ hδ
  obtain ⟨U,hU,hu⟩ := module_rule j M σ D T ht δ (j s) hδ hs hd
    (by rw [← map_one j,hδ,h₁,map_zero])
  exact ⟨δ,U,hδ,hU,hu,hd⟩

/-- Clear denominators simultaneously in all the coefficients of a vector. -/
public theorem clear_gen (j : A →+* B) (M : ModuleCat.{0} A)
    (h : ∀ b, ∃ n : ℕ, ∃ a, (p : B)^n * b = j a) (v : (extendScalars j).obj M) :
    ∃ n : ℕ, ∃ x, p^n • v = gen j M x := by
  refine gen_induct j M (fun v => ∃ n : ℕ, ∃ x, p^n • v = gen j M x) ?_ ?_ v
  · rintro x y ⟨n,a,ha⟩ ⟨m,b,hb⟩
    refine ⟨m+n,p^m • a + p^n • b,?_⟩
    rw [smul_add,pow_add,mul_smul,ha,mul_comm,mul_smul,hb]
    let u := ((extendRestrictScalarsAdj j).unit.app M).hom.toAddMonoidHom
    change p^m • u a + p^n • u b = u _
    rw [map_add,map_nsmul,map_nsmul]
  intro b v
  obtain ⟨n,a,ha⟩ := h b
  exact ⟨n,a • v,by rw [gen_scalar,← ha,mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul]⟩

end Extension
end Masullo.ADII.Scholze.PComplete
