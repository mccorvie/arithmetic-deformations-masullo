module

public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Fibre
import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_PD_Imports

/-! # Evaluation of completed divided power polynomials by factorial cancellation

The only operation required on the image ideal is division of p-th powers by p.
In the classical fibre this operation is the reduction of q-γ. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open TauCeti
variable {A D : Type} [CommRing A] [CommRing D] {p : ℕ} [Fact p.Prime] {d : ℕ}
local notation "pI(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "pc(" p "," A ")" => AdicCompletion (pI(p,A)) A

section Digits

/-- Closure under x ↦ x^p / p, stated without choosing a quotient. -/
@[expose] def PowerClosed (p : ℕ) (L : Ideal D) : Prop :=
  ∀ x ∈ L, ∃ y ∈ L, (p : D) * y = x ^ p

-- The recursion follows Ch's digitPower. In the classical quotient the
-- element y below is the reduction of γ(x), by bar_closed and p-regularity.
private theorem digits {L : Ideal D} (h : PowerClosed p L) (x : D) (hx : x ∈ L) (n : ℕ) :
    ∃ z : D, (p : D) ^ multiplicity p n.factorial * z = x ^ n ∧ (n ≠ 0 → z ∈ L) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨1, by rw [Nat.factorial_zero, multiplicity_one_right, pow_zero, one_mul, pow_zero],
        fun h => (h rfl).elim⟩
    obtain ⟨y,hy,ey⟩ := h x hx
    obtain ⟨z,ez,hz⟩ := ih (n / p)
      (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Fact.out : p.Prime).one_lt) y hy
    have hv := (multiplicity_mul_div_factorial (p := p) n).symm.trans
      (multiplicity_factorial_mul (n / p))
    refine ⟨x ^ (n % p) * z,?_,fun _ => ?_⟩
    · rw [hv, pow_add, mul_comm (x ^ _), mul_mul_mul_comm, ez, ← mul_assoc,
        ← mul_pow, mul_comm _ (p : D), ey, ← pow_mul, ← pow_add, Nat.div_add_mod]
    by_cases hd : n / p = 0
    · have hm := Nat.div_add_mod n p
      rw [hd,mul_zero,zero_add] at hm
      rw [hm]
      exact L.mul_mem_right _ (Ideal.pow_mem_of_mem L hx n (Nat.pos_of_ne_zero hn))
    exact L.mul_mem_left _ (hz hd)

variable [IsAdicComplete (pI(p,D)) D]

private theorem prime_unit (p : ℕ) [Fact p.Prime] (D : Type) [CommRing D]
    [IsAdicComplete (pI(p,D)) D] (n : ℕ) : IsUnit (ordCompl[p] n.factorial : D) := by
  obtain ⟨a,b,hab⟩ := (Nat.coprime_ordCompl (Fact.out : p.Prime)
    (Nat.factorial_ne_zero n)).cast (R := D)
  apply isUnit_of_mul_isUnit_right (x := b)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson (pI(p,D))
  rw [← hab, sub_add_cancel_right]
  exact neg_mem (Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self _))

private theorem factorial_parts (p : ℕ) [Fact p.Prime] (D : Type) [CommRing D] (n : ℕ) :
    (p : D) ^ multiplicity p n.factorial * (ordCompl[p] n.factorial : D) =
      (n.factorial : D) := by
  rw [← Nat.factorization_def _ (Fact.out : p.Prime), ← Nat.cast_pow, ← Nat.cast_mul,
    Nat.ordProj_mul_ordCompl_eq_self]

private theorem factorial_reg (hp : IsLeftRegular (p : D)) (n : ℕ) :
    IsLeftRegular (n.factorial : D) := by
  rw [← factorial_parts p]
  exact (hp.pow _).mul (prime_unit p D n).isRegular.left

private theorem divided {L : Ideal D} (h : PowerClosed p L) (x : D) (hx : x ∈ L) (n : ℕ) :
    ∃ z : D, (n.factorial : D) * z = x ^ n ∧ (n ≠ 0 → z ∈ L) := by
  obtain ⟨z,ez,hz⟩ := digits h x hx n
  let u := (prime_unit p D n).unit
  refine ⟨(↑u⁻¹ : D) * z,?_, fun hn => L.mul_mem_left _ (hz hn)⟩
  rw [← factorial_parts p, mul_assoc]
  change _ * ((u : D) * _) = _
  rw [Units.mul_inv_cancel_left,ez]

end Digits

section Basis
variable {L : Ideal D} (y : Fin d → ℕ → D)
local notation "m(" α ")" => (∏ i, y i (α i))

private theorem choose_mul (hp : IsLeftRegular (p : D)) [IsAdicComplete (pI(p,D)) D]
    (x : D) (z : ℕ → D) (hz : ∀ n : ℕ, (n.factorial : D) * z n = x ^ n) (r s : ℕ) :
    z r * z s = ((r+s).choose r : D) * z (r+s) := by
  apply (factorial_reg hp r).mul (factorial_reg hp s)
  dsimp only
  have he : r.factorial * s.factorial * (r+s).choose r = (r+s).factorial := by
    rw [mul_comm _ ((r+s).choose r), ← mul_assoc, ← Nat.choose_mul_factorial_mul_factorial
      (Nat.le_add_right r s), Nat.add_sub_cancel_left]
  rw [mul_mul_mul_comm, hz, hz, ← pow_add, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, he,hz]

private theorem pd_zero : PDPoly.basis A d 0 = 1 := by
  simp only [PDPoly.basis_apply, Finsupp.coe_zero, Pi.zero_apply,
    DividedPowers.dpow_zero _ (PDPoly.X_mem_augIdeal _ _ _), Finset.prod_const_one]

/-- Separate the constant basis coefficient before reducing modulo p. -/
theorem pd_decompose (z : PDPoly A d) :
    ∃ a : A, z - algebraMap A _ a ∈ PDPoly.augIdeal A d := by
  refine ⟨(PDPoly.basis A d).repr z 0,?_⟩
  rw [PDPoly.mem_augIdeal_iff, map_sub, Finsupp.sub_apply, Algebra.algebraMap_eq_smul_one,
    ← pd_zero (A := A) (d := d), map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
    ite_eq_left rfl, smul_eq_mul, mul_one, sub_self]

private theorem span_ind {motive : PDPoly A d → Prop}
    (h : ∀ α, motive (PDPoly.basis A d α)) (hz : motive 0)
    (ha : ∀ x y, motive x → motive y → motive (x+y))
    (hs : ∀ (a : A) x, motive x → motive (a • x)) (x : PDPoly A d) : motive x := by
  have hx : x ∈ Submodule.span A (Set.range (PDPoly.basis A d)) := by
    rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ e => obtain ⟨i,rfl⟩ := e; exact h i
  | zero => exact hz
  | add x y _ _ h₁ h₂ => exact ha x y h₁ h₂
  | smul a x _ h => exact hs a x h

private theorem linear_mul [Algebra A D] (f : PDPoly A d →ₗ[A] D)
    (hm : ∀ α β, f (PDPoly.basis A d α * PDPoly.basis A d β) =
      f (PDPoly.basis A d α) * f (PDPoly.basis A d β)) :
    ∀ a b, f (a * b) = f a * f b := by
  apply span_ind (motive := fun a => ∀ b, f (a*b) = f a * f b)
  · intro α
    apply span_ind (motive := fun b => f (_ * b) = _ * f b) (hm α)
    · rw [mul_zero,map_zero,mul_zero]
    · intro x y hx hy
      rw [mul_add,map_add,hx,hy,map_add,mul_add]
    · intro a x hx
      rw [mul_smul_comm,map_smul,hx,map_smul,mul_smul_comm]
  · intro b
    rw [zero_mul,map_zero,zero_mul]
  · intro x y hx hy b
    rw [add_mul,map_add,hx,hy,map_add,add_mul]
  · intro a x hx b
    rw [smul_mul_assoc,map_smul,hx,map_smul,smul_mul_assoc]

variable [IsAdicComplete (pI(p,D)) D]

private theorem basis_lift (hp : IsLeftRegular (p : D)) (c : A →+* D) (x : Fin d → D)
    (hy : ∀ i (n : ℕ), (n.factorial : D) * y i n = x i ^ n) :
    ∃ f : PDPoly A d →+* D, (∀ a, f (algebraMap A _ a) = c a) ∧
      ∀ α, f (PDPoly.basis A d α) = m(α) := by
  let := c.toAlgebra
  let v (α : Fin d →₀ ℕ) := m(α)
  let f := (PDPoly.basis A d).constr A v
  have hf (α) : f (PDPoly.basis A d α) = m(α) :=
    Module.Basis.constr_basis _ _ _ _
  have h0 (i) : y i 0 = 1 := by
    simpa only [Nat.factorial_zero, Nat.cast_one,one_mul,pow_zero] using hy i 0
  have h1 : f 1 = 1 := by
    rw [← pd_zero (d := d) (A := A),hf]
    simp only [Finsupp.coe_zero, Pi.zero_apply,h0,Finset.prod_const_one]
  have hm : ∀ a b, f (a*b) = f a * f b := by
    apply linear_mul
    intro α β
    rw [PDPoly.basis_mul, ← Nat.cast_prod, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
      Nat.cast_prod,hf,hf,hf,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (choose_mul hp _ _ (hy i) _ _).symm
  let g : PDPoly A d →+* D := { f.toAddMonoidHom with map_one' := h1, map_mul' := hm }
  refine ⟨g,fun a => ?_,hf⟩
  change f (algebraMap A _ a) = _
  rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,Algebra.smul_def,mul_one]
  rfl

private theorem dp_eq (hp : IsLeftRegular (p : D)) (f : PDPoly A d →+* D)
    (i : Fin d) (n : ℕ) (z : D) (hz : (n.factorial : D) * z = f (PDPoly.X A d i) ^ n) :
    f ((PDPoly.gamma A d).dpow n (PDPoly.X A d i)) = z := by
  apply factorial_reg hp n
  dsimp only
  rw [hz, ← map_natCast f, ← map_mul, DividedPowers.factorial_mul_dpow_eq_pow _
    (PDPoly.X_mem_augIdeal A d i), map_pow]

/-- Evaluate each divided monomial by the product of the rescaled digits.
Multiplicativity uses the binomial structure constants. -/
theorem pd_lift (hp : IsLeftRegular (p : D)) (c : A →+* D) (hL : PowerClosed p L)
    (x : Fin d → D) (hx : ∀ i, x i ∈ L) :
    ∃ f : PDPoly A d →+* D, (∀ a, f (algebraMap A _ a) = c a) ∧
      (∀ i, f (PDPoly.X A d i) = x i) ∧ PDPoly.augIdeal A d ≤ L.comap f := by
  choose z hz hm using fun i n => divided hL _ (hx i) n
  obtain ⟨f,hc,hf⟩ := basis_lift z hp c x hz
  have hv (i) : f (PDPoly.X A d i) = x i := by
    have h : PDPoly.basis A d (Finsupp.single i 1) = PDPoly.X A d i := by
      rw [PDPoly.basis_apply, Finset.prod_eq_single i, Finsupp.single_eq_same,
        DividedPowers.dpow_one _ (PDPoly.X_mem_augIdeal _ _ _)]
      · intro j _ hji
        rw [Finsupp.single_eq_of_ne hji,DividedPowers.dpow_zero _ (PDPoly.X_mem_augIdeal _ _ _)]
      exact fun h => (h (Finset.mem_univ _)).elim
    rw [← h,hf,Finset.prod_eq_single i,Finsupp.single_eq_same]
    · simpa only [Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using hz i 1
    · intro j _ hji
      rw [Finsupp.single_eq_of_ne hji]
      simpa only [Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero] using hz j 0
    exact fun h => (h (Finset.mem_univ _)).elim
  refine ⟨f,hc,hv,?_⟩
  rw [PDPoly.augIdeal_eq_span,Ideal.span_le]
  rintro _ ⟨i,n,hn,rfl⟩
  rw [SetLike.mem_coe,Ideal.mem_comap,dp_eq hp f i n (z i n) (by rw [hv,hz])]
  exact hm i n hn.ne'

private theorem pd_ext (hp : IsLeftRegular (p : D)) (f g : PDPoly A d →+* D)
    (hc : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hx : ∀ i, f (PDPoly.X A d i) = g (PDPoly.X A d i)) : f = g := by
  apply RingHom.ext
  apply span_ind (motive := fun x => f x = g x)
  · intro α
    rw [PDPoly.basis_apply,map_prod,map_prod]
    refine Finset.prod_congr rfl fun i _ => dp_eq hp f i (α i) _ ?_
    rw [hx,← map_natCast g,← map_mul,DividedPowers.factorial_mul_dpow_eq_pow _
      (PDPoly.X_mem_augIdeal _ _ _),map_pow]
  · rw [map_zero,map_zero]
  · intro u v hu hv
    rw [map_add,map_add,hu,hv]
  · intro a u hu
    rw [Algebra.smul_def,map_mul,map_mul,hc,hu]

end Basis

section Completion

variable [IsAdicComplete (pI(p,D)) D]

/-- The canonical map of a ring into its p-adic completion. -/
@[expose] def inc (p : ℕ) (A : Type) [CommRing A] : A →+* pc(p,A) := algebraMap A _

theorem complete_lift (p : ℕ) [IsAdicComplete (pI(p,D)) D] (f : A →+* D) :
    ∃ g : pc(p,A) →+* D, ∀ x, g (inc p A x) = f x := by
  have h : Ideal.map f (pI(p,A)) ≤ pI(p,D) := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  exact ⟨AdicCompletion.liftOfComplete f h,AdicCompletion.liftOfComplete_algebraMap f h⟩

theorem complete_ext (f g : pc(p,A) →+* D)
    (h : ∀ a, f (inc p A a) = g (inc p A a)) : f = g := by
  have hm (u : pc(p,A) →+* D) : Ideal.map (inc p A) (pI(p,A)) ≤ (pI(p,D)).comap u := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,Ideal.map_span,Set.image_singleton,map_natCast]
  exact AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (hm f) (hm g) (RingHom.ext h)

/-- The completed divided power polynomials are determined by their
coefficients and variables on p-regular complete targets. -/
theorem completed_pd_ext (hp : IsLeftRegular (p : D)) (f g : pc(p,PDPoly A d) →+* D)
    (hc : ∀ a, f (inc p _ (algebraMap A (PDPoly A d) a)) =
      g (inc p _ (algebraMap A (PDPoly A d) a)))
    (hx : ∀ i, f (inc p _ (PDPoly.X A d i)) = g (inc p _ (PDPoly.X A d i))) : f = g :=
  complete_ext f g (RingHom.congr_fun (pd_ext hp (f.comp (inc p _)) (g.comp (inc p _)) hc hx))

end Completion

end Masullo.ADII.Scholze.PComplete.ChEnvelope
