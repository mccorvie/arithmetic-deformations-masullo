module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_PD
import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Frobenius_Imports

/-! # Frobenius on the p-completed classical difference ring

Paper: Ch Proposition 1.1.2, pp. 3–4. Use the divided monomial formula
to lift the translated Frobenius, then check the Frobenius congruence and
γ-stability on an arbitrary element by approximation modulo p.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open TauCeti
variable {A V : Type} [CommRing A] [CommRing V] {p : ℕ} [Fact p.Prime] {d : ℕ}
local notation "pI(" l "," D ")" => Ideal.span {((l : ℕ) : D)}
local notation "pc(" l "," D ")" => AdicCompletion (pI(l,D)) D
local notation "C" => pc(p,PDPoly A d)
local notation "ι" => inc p (PDPoly A d)
local notation "c" => RingHom.comp ι (algebraMap A (PDPoly A d))
local notation "ε(" i ")" => ι (PDPoly.X A d i)
local notation "π" => Ideal.Quotient.mk (pI(p,C))

theorem pd_regular (hp : IsRegular (p : A)) (d : ℕ) : IsRegular (p : pc(p,PDPoly A d)) := by
  have : Module.Free A (PDPoly A d) := Module.Free.of_basis (PDPoly.basis A d)
  have h := Module.Flat.isSMulRegular_of_isRegular (M := PDPoly A d) hp
  have hl : IsLeftRegular (p : PDPoly A d) := by
    intro x y he
    apply h
    simpa only [Algebra.smul_def,map_natCast] using he
  exact MixedTest.regular_p p ⟨hl,IsLeftRegular.right_of_commute (fun _ => mul_comm ..) hl⟩

theorem pd_complete (p d : ℕ) (A : Type) [CommRing A] :
    IsAdicComplete (pI(p,pc(p,PDPoly A d))) pc(p,PDPoly A d) :=
  MixedTest.complete_p p _

section Reduction

private theorem p_closed (p : ℕ) [Fact p.Prime] (D : Type) [CommRing D] :
    PowerClosed p (pI(p,D)) := by
  intro x hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
  refine ⟨(p : D) ^ (p-1) * y ^ p,Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _
    (Ideal.mem_span_singleton_self _) _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)),?_⟩
  rw [← mul_assoc, ← pow_succ',Nat.sub_add_cancel (Fact.out : p.Prime).pos,mul_pow]

private theorem red_p : (p : C ⧸ pI(p,C)) = 0 := by
  rw [← map_natCast π,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

private theorem pow_add_red (x y : C) :
    π ((x + y) ^ p) = π (x ^ p) + π (y ^ p) := by
  rw [map_pow,map_add,add_pow_prime_eq (Fact.out : p.Prime),red_p,
    zero_mul,zero_mul,zero_mul,add_zero,map_pow,map_pow]

-- For every positive PD monomial, and indeed for the whole augmentation
-- ideal, z^p = p! γ_p(z). This also handles sums of divided monomials.
private theorem pow_red {z : PDPoly A d} (hz : z ∈ PDPoly.augIdeal A d) :
    π ((ι z) ^ p) = 0 := by
  obtain ⟨n,hn⟩ := Nat.dvd_factorial (Fact.out : p.Prime).pos (le_refl p)
  rw [← map_pow,← DividedPowers.factorial_mul_dpow_eq_pow (PDPoly.gamma A d) hz,
    hn,Nat.cast_mul,map_mul ι,map_mul ι,map_natCast ι,map_mul,map_mul,map_natCast,
    red_p,zero_mul,zero_mul]

private theorem approximate (x : C) :
    ∃ (a : A) (z : PDPoly A d) (y : C), z ∈ PDPoly.augIdeal A d ∧
      x = c a + ι z + p * y := by
  obtain ⟨w,hw⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton _) 1 x
  rw [pow_one,Ideal.map_span,Set.image_singleton,map_natCast,Ideal.mem_span_singleton] at hw
  obtain ⟨y,hy⟩ := hw
  change x - ι w = p * y at hy
  obtain ⟨a,ha⟩ := pd_decompose w
  refine ⟨a,w - algebraMap A _ a,y,ha,?_⟩
  rw [RingHom.comp_apply,map_sub, add_comm (ι _), sub_add_cancel, ← hy,
    add_comm (ι _), sub_add_cancel]

end Reduction

section Lift

private theorem red_approx (x : C) (a : A) (z : PDPoly A d) (y : C)
    (hz : z ∈ PDPoly.augIdeal A d) (h : x = c a + ι z + p * y) :
    π (x ^ p) = π ((c a) ^ p) := by
  rw [h,pow_add_red,pow_add_red,pow_red hz,add_zero,map_pow π (p * y),map_mul,map_natCast,red_p,
    zero_mul,zero_pow (Fact.out : p.Prime).ne_zero,add_zero]

-- The digit formula in pd_lift annihilates the positive basis generators
-- under evaluation at zero. Thus x^p mod p depends only on the base
-- component. After division by p, cancellation in V gives kernel membership.
private theorem aug_exists (hp : IsRegular (p : A)) [IsAdicComplete (pI(p,A)) A]
    (g : A →+* V) (hg : PowerClosed p (RingHom.ker g)) (hv : IsLeftRegular (p : V)) :
    ∃ r : C →+* A, (∀ a, r (c a) = a) ∧ (∀ i, r (ε(i)) = 0) ∧
      PowerClosed p (RingHom.ker (g.comp r)) := by
  have h0 : PowerClosed p (⊥ : Ideal A) := by
    intro x hx
    rw [Ideal.mem_bot] at hx
    exact ⟨0,zero_mem _,by rw [hx,mul_zero,zero_pow (Fact.out : p.Prime).ne_zero]⟩
  obtain ⟨f,fc,fx,fi⟩ := pd_lift hp.left (RingHom.id A) h0 (fun _ : Fin d => 0)
    (fun _ => zero_mem _)
  obtain ⟨r,hr⟩ := complete_lift p f
  have rc (a) : r (c a) = a := (hr _).trans (fc a)
  refine ⟨r,rc,fun i => (hr _).trans (fx i),?_⟩
  intro x hx
  obtain ⟨a,z,y,hz,h⟩ := approximate x
  have he : π (x ^ p) = 0 := by
    obtain ⟨b,_,hb⟩ := hg (r x) hx
    have hrz : f z = 0 := fi hz
    have hxr : π (c (r x)) = π (c a) := by
      rw [h,map_add r,map_add r,rc,hr,hrz,add_zero,map_mul r,map_natCast r,map_add c,map_mul c,
        map_natCast c,map_add,map_mul,map_natCast,red_p,zero_mul,add_zero]
    rw [red_approx x a z y hz h,map_pow,← hxr,← map_pow,← map_pow c,← hb,
      map_mul c,map_natCast c,map_mul,map_natCast,red_p,zero_mul]
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  refine ⟨u,?_,hu.symm⟩
  rw [RingHom.mem_ker] at hx ⊢
  apply hv
  change (p : V) * _ = _ * 0
  rw [← map_natCast (g.comp r),← map_mul,← hu,map_pow,hx,zero_pow (Fact.out : p.Prime).ne_zero,
    mul_zero]

variable [DeltaRing p A]

private theorem diff_mem (x : A) (i : Fin d) :
    (ε(i) + c x) ^ p - c (DeltaRing.frobenius p A x) ∈ pI(p,C) := by
  rw [← Ideal.Quotient.eq,pow_add_red,pow_red (PDPoly.X_mem_augIdeal A d i),
    zero_add,DeltaRing.frobenius_apply,map_add c,map_mul c,map_natCast c,map_add,
    map_mul,map_natCast,red_p,zero_mul,add_zero,map_pow c]

private theorem frobenius_exists (hp : IsRegular (p : A)) (a : Fin d → A) :
    ∃ φ : C →+* C, DeltaRing.IsFrobeniusLift p φ ∧
      (∀ b, φ (c b) = c (DeltaRing.frobenius p A b)) ∧
      ∀ i, φ (ε(i) + c (a i)) = (ε(i) + c (a i)) ^ p := by
  have := pd_complete p d A
  -- If φ(εᵢ) = p yᵢ, pd_lift sends εᵢ^[n] to (p^n/n!) yᵢ^n,
  -- dividing only by the unit part of n! after the digit recursion.
  obtain ⟨f,fc,fx,fi⟩ := pd_lift (pd_regular hp d).left ((c).comp (DeltaRing.frobenius p A))
    (p_closed p C) _ (fun i => diff_mem (a i) i)
  obtain ⟨φ,hφ⟩ := complete_lift p f
  have hφc (b) : φ (c b) = c (DeltaRing.frobenius p A b) := (hφ _).trans (fc b)
  refine ⟨φ,?_,hφc,fun i => ?_⟩
  · apply (DeltaRing.isFrobeniusLift_iff_mk_eq _).mpr
    intro x
    obtain ⟨b,z,y,hz,h⟩ := approximate x
    have hf : π (f z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (fi hz)
    rw [red_approx x b z y hz h,h,map_add φ,map_add φ,hφc,hφ,map_mul φ,map_natCast φ,
      map_add,map_add,hf,add_zero,map_mul,map_natCast,red_p,zero_mul,add_zero,
      DeltaRing.frobenius_apply,map_add c,map_mul c,map_natCast c,map_add,map_mul,
      map_natCast,red_p,zero_mul,add_zero,map_pow c]
  rw [map_add φ,hφc,hφ,fx,sub_add_cancel]

/-- Paper: Ch Proposition 1.1.2, pp. 3–4. The classical ring admits
a δ-structure with translated rank-one variables and γ-stable point ideal. -/
theorem pd_target (hp : IsRegular (p : A)) [IsAdicComplete (pI(p,A)) A]
    (a : Fin d → A) (g : A →+* V) (hg : PowerClosed p (RingHom.ker g))
    (hv : IsLeftRegular (p : V)) :
    ∃ (δ : DeltaRing p C) (r : C →+* A), (∀ b, r (c b) = b) ∧
      (∀ i, r (ε(i)) = 0) ∧ PowerClosed p (RingHom.ker (g.comp r)) ∧
      (∀ b, c (DeltaRing.delta p b) = δ.delta (c b)) ∧
      ∀ i, δ.delta (ε(i) + c (a i)) = 0 := by
  obtain ⟨φ,hφ,hc,hx⟩ := frobenius_exists hp a
  obtain ⟨r,rc,rx,hr⟩ := aug_exists (d := d) hp g hg hv
  let δ := DeltaRing.ofFrobeniusLift (pd_regular hp d) φ hφ
  have h : DeltaRing.frobenius p C = φ := DeltaRing.frobenius_ofFrobeniusLift _ _ _
  have hd : DeltaRing.IsDeltaMap p c := by
    apply (DeltaRing.isDeltaMap_iff_comp_frobenius (pd_regular hp d) _).mpr
    rw [h]
    exact RingHom.ext fun b => (hc b).symm
  refine ⟨δ,r,rc,rx,hr,hd.map_delta,fun i => ?_⟩
  have ht := hx i
  rw [← h,DeltaRing.frobenius_apply] at ht
  apply (pd_regular hp d).left
  exact (add_left_cancel (ht.trans (add_zero _).symm)).trans (mul_zero _).symm

end Lift

end Masullo.ADII.Scholze.PComplete.ChEnvelope
