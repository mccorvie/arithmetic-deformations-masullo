module

public import Masullo.PartI.Chapter3.Absolute.Frobenius.Finite
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Adic arguments for the Frobenius in Proposition I.3.5.2.2. -/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

section Adic
variable {B T : Type} [CommRing B] [CommRing T]

/-- Maps into rings in which both parameters are nilpotent factor at finite precision. -/
public theorem kills_power (p : Nat.Primes) (t : B) (f : B →+* T)
    (hp : IsNilpotent (p.val : T)) (ht : IsNilpotent (f t)) :
    ∃ n : ℕ, (Ideal.span {(p.val : B), t}) ^ n ≤ RingHom.ker f := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := ht
  refine ⟨i+j, ?_⟩
  rw [Ideal.span_insert]
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ?_)
  · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      map_pow, map_natCast, hi]
  · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, hj]

/-- Extension across a completion for maps killing a power of its ideal. -/
public theorem extend_quotient (I : Ideal B) (f : B →+* T) {n : ℕ} (hn : I ^ n ≤ RingHom.ker f) :
    ∃ g : AdicCompletion I B →+* T, ∀ x, g (algebraMap B _ x) = f x := by
  let k := Ideal.Quotient.lift _ f (fun _ hx => RingHom.mem_ker.mp (hn hx))
  exact ⟨k.comp (AdicCompletion.evalₐ I n).toRingHom, fun x => rfl⟩

/-- Every element of the completion is represented at finite precision. -/
public theorem approx (I : Ideal B) (hI : I.FG) (x : AdicCompletion I B) (n : ℕ) :
    ∃ b : B, x - algebraMap B _ b ∈ (I ^ n).map (algebraMap B (AdicCompletion I B)) := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  refine ⟨b, ?_⟩
  rw [← AdicCompletion.ker_evalₐ_eq_map_powTC hI, RingHom.mem_ker]
  change AdicCompletion.evalₐ I n (x - algebraMap B _ b) = 0
  rw [map_sub, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, Algebra.algebraMap_self_apply,
    hb, sub_self]

/-- Extension is unique into these finite targets, without an extra continuity hypothesis. -/
public theorem ext_quotient (I : Ideal B) (hI : I.FG) (f g : AdicCompletion I B →+* T)
    {n : ℕ} (hn : I ^ n ≤ RingHom.ker (f.comp (algebraMap B _)))
    (he : ∀ x, f (algebraMap B _ x) = g (algebraMap B _ x)) : f = g := by
  have he' : f.comp (algebraMap B _) = g.comp (algebraMap B _) := RingHom.ext he
  have hf : (I ^ n).map (algebraMap B _) ≤ RingHom.ker f := Ideal.map_le_iff_le_comap.mpr hn
  have hg : (I ^ n).map (algebraMap B _) ≤ RingHom.ker g :=
    Ideal.map_le_iff_le_comap.mpr (show I ^ n ≤ RingHom.ker (g.comp (algebraMap B _)) by
      rw [← he']; exact hn)
  refine RingHom.ext fun x => ?_
  obtain ⟨b, hb⟩ := approx I hI x n
  exact (sub_eq_zero.mp ((map_sub f _ _).symm.trans (RingHom.mem_ker.mp (hf hb)))).trans
    ((he b).trans (sub_eq_zero.mp ((map_sub g _ _).symm.trans (RingHom.mem_ker.mp (hg hb)))).symm)

private theorem cancel_pow (a t : B) (ht : Function.Injective (t * ·))
    (hc : ∀ x y, a * x = t * y → t ∣ x) (n : ℕ) (x y : B) (he : a * x = t ^ n * y) :
    t ^ n ∣ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ', mul_assoc] at he
    obtain ⟨z, rfl⟩ := hc x _ he
    rw [mul_left_comm] at he
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih z (ht he))

/-- Cancellation of p after increasing (p,h)-adic precision. -/
private theorem cancel_deeper (a t : B) (ht : Function.Injective (t * ·))
    (hc : ∀ x y, a * x = t * y → t ∣ x) (n : ℕ) (x : B)
    (he : a * x ∈ (Ideal.span {a,t}) ^ (n+1+n)) :
    x ∈ (Ideal.span {a,t}) ^ n := by
  rw [Ideal.span_insert] at he ⊢
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (Ideal.sup_pow_add_le_pow_sup_pow (n := n+1) (m := n) he)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu hv
  obtain ⟨b, rfl⟩ := hu
  obtain ⟨c, rfl⟩ := hv
  have hz : a * (x - a ^ n * b) = t ^ n * c := by
    rw [mul_sub, ← mul_assoc, ← pow_succ', ← huv, add_sub_cancel_left]
  have hm : x ∈ Ideal.span {a} ^ n ⊔ Ideal.span {t} ^ n := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow]
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ b),
      _, Ideal.mem_span_singleton.mpr (cancel_pow a t ht hc n _ _ hz), add_sub_cancel _ _⟩
  have hle : Ideal.span {a} ^ n ⊔ Ideal.span {t} ^ n ≤ (Ideal.span {a} ⊔ Ideal.span {t}) ^ n :=
    sup_le (Ideal.pow_right_mono le_sup_left n) (Ideal.pow_right_mono le_sup_right n)
  exact hle hm

private theorem closed_of_cancel (I : Ideal B) (a : B)
    (hc : ∀ (n : ℕ) (x : B), a * x ∈ I ^ (n+1+n) → x ∈ I ^ n)
    (x : AdicCompletion I B)
    (hx : ∀ n, ∃ b : B, AdicCompletion.evalₐ I n x = Ideal.Quotient.mk _ (a * b)) :
    algebraMap B (AdicCompletion I B) a ∣ x := by
  choose b hb using hx
  let y (n : ℕ) := b (n+1+n)
  have hy (m n : ℕ) (h : m ≤ n+1+n) :
      AdicCompletion.evalₐ I m x = Ideal.Quotient.mk _ (a * y n) := by
    rw [← AdicCompletion.factor_evalₐTC h x, hb]
    rfl
  have hC : AdicCompletion.IsAdicCauchy I B y := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have he := (hy (m+1+m) m le_rfl).symm.trans (hy (m+1+m) n (by omega))
    rw [Ideal.Quotient.eq, ← mul_sub] at he
    exact hc m _ he
  refine ⟨AdicCompletion.mk I B ⟨y, hC⟩, AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [map_mul, hy n n (by omega), map_mul]
  exact congrArg₂ (· * ·) (AdicCompletion.evalₐ_of I n a).symm
    (AdicCompletion.evalₐ_mk I n ⟨y, hC⟩).symm

/-- In this regular sequence, divisibility by p at every finite precision implies
divisibility in the limit. The quotients by p at precision 2n+1 agree modulo Iⁿ. -/
public theorem closed_multiple (a t : B) (ht : Function.Injective (t * ·))
    (hc : ∀ x y, a * x = t * y → t ∣ x) (I : Ideal B) (hI : I = Ideal.span {a,t})
    (x : AdicCompletion I B)
    (hx : ∀ n, ∃ b : B, AdicCompletion.evalₐ I n x = Ideal.Quotient.mk _ (a * b)) :
    algebraMap B (AdicCompletion I B) a ∣ x := by
  apply closed_of_cancel I a _ x hx
  rw [hI]
  exact cancel_deeper a t ht hc

private theorem cancel_parameter (a t : B) (ht : Function.Injective (t * ·))
    (hc : ∀ x y, a * x = t * y → t ∣ x) (n : ℕ) (x : B)
    (he : t * x ∈ Ideal.span {a,t} ^ (n+1+n)) :
    x ∈ Ideal.span {a,t} ^ n := by
  have hp (k : ℕ) (z : B) (hz : t ∣ a ^ k * z) : t ∣ z := by
    induction k with
    | zero => rwa [pow_zero, one_mul] at hz
    | succ k ih =>
      obtain ⟨y, hy⟩ := hz
      rw [pow_succ', mul_assoc] at hy
      exact ih (hc _ y hy)
  rw [Ideal.span_insert, Nat.add_comm (n+1) n] at he
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (Ideal.sup_pow_add_le_pow_sup_pow (n := n) (m := n+1) he)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu hv
  obtain ⟨b, rfl⟩ := hu
  obtain ⟨c, rfl⟩ := hv
  have hb : a ^ n * b = t * (x - t ^ n * c) := by
    rw [mul_sub, ← huv, ← mul_assoc, ← pow_succ', add_sub_cancel_right]
  obtain ⟨d, rfl⟩ := hp n b ⟨_, hb⟩
  rw [mul_left_comm, pow_succ' t, mul_assoc, ← mul_add] at huv
  rw [← ht huv]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
    (Ideal.subset_span (Set.mem_insert _ _)) n)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) n))

private theorem cancel_mod_deeper (a t : B)
    (hc : ∀ x y, a * x = t * y → t ∣ x) (n : ℕ) (x y : B)
    (he : a * x - t * y ∈ Ideal.span {a,t} ^ (n+1+1)) :
    ∃ b : B, x - t * b ∈ Ideal.span {a,t} ^ n := by
  rw [Ideal.span_insert] at he
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (Ideal.sup_pow_add_le_pow_sup_pow (n := n+1) (m := 1) he)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
  rw [pow_one, Ideal.mem_span_singleton] at hv
  obtain ⟨b, rfl⟩ := hu
  obtain ⟨c, rfl⟩ := hv
  have he' : a * (x - a ^ n * b) = t * (c + y) := by
    rw [mul_sub, ← mul_assoc, ← pow_succ', ← sub_add_cancel (a * x) (t * y),
      ← huv, add_assoc, add_sub_cancel_left, mul_add]
  obtain ⟨z, hz⟩ := hc _ _ he'
  refine ⟨z, ?_⟩
  rw [← hz, sub_sub_cancel]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n)

/-- Regularity of the pair (t,a) survives completion at its ideal. The first
cancellation holds with a loss of precision, sufficient for passing to the limit. -/
public theorem completed_regular (a t : B) (ht : Function.Injective (t * ·))
    (hc : ∀ x y, a * x = t * y → t ∣ x) (I : Ideal B) (hI : I = Ideal.span {a,t}) :
    let i := algebraMap B (AdicCompletion I B)
    Function.Injective (i t * ·) ∧ ∀ x y, i a * x = i t * y → i t ∣ x := by
  subst I
  let J := Ideal.span {a,t}
  let i := algebraMap B (AdicCompletion J B)
  have ev (n : ℕ) (b : B) : AdicCompletion.evalₐ J n (i b) = Ideal.Quotient.mk _ b := rfl
  constructor
  · intro x y hxy
    apply AdicCompletion.ext_evalₐ
    intro n
    let m := n+1+n
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m x)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m y)
    have he := congrArg (AdicCompletion.evalₐ J m) hxy
    change AdicCompletion.evalₐ J m (i t * x) = AdicCompletion.evalₐ J m (i t * y) at he
    rw [map_mul, map_mul, ev, ← hu, ← hv, ← map_mul, ← map_mul, Ideal.Quotient.eq,
      ← mul_sub] at he
    have hn : n ≤ m := by dsimp only [m]; omega
    rw [← AdicCompletion.factor_evalₐTC hn x, ← AdicCompletion.factor_evalₐTC hn y, ← hu, ← hv]
    exact Ideal.Quotient.eq.mpr (cancel_parameter a t ht hc n _ he)
  · intro x y hxy
    apply closed_of_cancel J t (cancel_parameter a t ht hc)
    intro n
    let m := n+1+1
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m x)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J m y)
    have he := congrArg (AdicCompletion.evalₐ J m) hxy
    change AdicCompletion.evalₐ J m (i a * x) = AdicCompletion.evalₐ J m (i t * y) at he
    rw [map_mul, map_mul, ev, ev, ← hu, ← hv, ← map_mul, ← map_mul, Ideal.Quotient.eq] at he
    obtain ⟨b, hb⟩ := cancel_mod_deeper a t hc n u v he
    have hn : n ≤ m := by dsimp only [m]; omega
    refine ⟨b, ?_⟩
    rw [← AdicCompletion.factor_evalₐTC hn x, ← hu]
    exact Ideal.Quotient.eq.mpr hb

end Adic

private theorem represent_powers {B E : Type} [CommRing B] [CommRing E]
    (p : Nat.Primes) (i : E →+* B) (t : E) (s : B) (hi : i t = s)
    (hrep : ∀ x : B, ∃ b, x - i b ∈ Ideal.span {(p.val : B), s}) (n : ℕ) (x : B) :
    ∃ b, x - i b ∈ (Ideal.span {(p.val : B), s}) ^ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact ⟨0, Submodule.mem_top⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := hrep x
    rw [Ideal.span_insert] at hb
    obtain ⟨a, ha, c, hc, he⟩ := Submodule.mem_sup.mp hb
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hc
    obtain ⟨z, hz⟩ := ih u
    obtain ⟨w, hw⟩ := ih v
    refine ⟨b + (p.val * z + t * w), ?_⟩
    rw [map_add, map_add, map_mul, map_mul, hi, map_natCast, ← sub_sub, ← he,
      add_sub_add_comm, ← mul_sub, ← mul_sub, pow_succ']
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _)) hz)
      (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) hw)

section Coefficients

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
  (p : Nat.Primes)

/-- The images of p and h are in the p-factor, so lifting the first residue
recursively gives representatives at every finite precision. -/
public theorem represent_pow (n : ℕ) (x : coefficient U) :
    ∃ b, x - includeAt U p b ∈ primeIdeal p (coefficient U) ^ n := by
  exact represent_powers p (includeAt U p) _ _ (includeAt_scalar U p h) (represent U p) n x

/-- Maps of the coefficient ring into finite (p,h)-adic targets are determined
on the p-factor. -/
public theorem ext_at {T : Type} [CommRing T] {f g : coefficient U →+* T}
    (hp : IsNilpotent (p.val : T)) (hh : IsNilpotent (f (parameter (coefficient U))))
    (he : ∀ x, f (includeAt U p x) = g (includeAt U p x)) : f = g := by
  let t := algebraMap (MvPolynomial (Fin e) S) (U.Ef U.J p)
    (algebraMap S (MvPolynomial (Fin e) S) h)
  have ht : f (parameter (coefficient U)) = g (parameter (coefficient U)) := by
    have hx := he t
    rwa [show includeAt U p t = _ from includeAt_scalar U p h] at hx
  obtain ⟨n, hn⟩ := kills_power p _ f hp hh
  obtain ⟨m, hm⟩ := kills_power p (parameter (coefficient U)) g hp (ht ▸ hh)
  refine RingHom.ext fun x => ?_
  obtain ⟨u, hu⟩ := represent_pow U p (n+m) x
  have eq (k : coefficient U →+* T) (hk : primeIdeal p (coefficient U) ^ (n+m) ≤ RingHom.ker k) :
      k x = k (includeAt U p u) := by
    rw [← sub_eq_zero, ← map_sub]
    exact hk hu
  exact (eq f ((Ideal.pow_le_pow_right (Nat.le_add_right n m)).trans hn)).trans
    ((he u).trans (eq g ((Ideal.pow_le_pow_right (Nat.le_add_left m n)).trans hm)).symm)

end Coefficients
end Masullo.ADII.Scholze.PrimeAction
