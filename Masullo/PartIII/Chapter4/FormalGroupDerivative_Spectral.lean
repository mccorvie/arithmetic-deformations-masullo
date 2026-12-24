module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_Mahler
public import Masullo.PartIII.Chapter4.FormalGroupDerivative_KoszulWeights
import Masullo.PartIII.Chapter4.FormalGroupDerivative_Spectral_Imports

/-! Projections for the one-direction complex in Complete (III.4.1.2.3–4),
pp. 305–306. The indicators of `p^a ∣ n` and `p^a ∣ n+1` give its two
projections. On the difference between levels `a` and `a+1`, the normalized
weight is a unit. Extend it by one off the difference to invert it in the
endomorphism algebra. Multiplication by the frame coordinate followed by
this projected inverse gives the contracting map. -/

noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux
open scoped Pointwise
open CategoryTheory

universe u
variable {S : Type u} {A : Type*} [CommRing S] [Ring A] [Algebra S A]
  {I : Ideal S} {p : ℕ} {m : ℕ → S}

/-- The multiplication law for the scalar weight function, with the
normalized function evaluated at the new parameter after multiplication
by a prime power. -/
public structure WeightLaw (I : Ideal S) (p : ℕ) (m : ℕ → S) where
  prime : p.Prime
  mem : (p : S) ∈ I
  norm : ℕ → ℕ → S
  mul : ∀ a k, m (p^a * k) = m (p^a) * norm a k
  zero : ∀ a, norm a 0 = 0
  residue : ∀ a k, norm a k ≡ (k : S) [SMOD I]
  period : ∀ a n k, norm a (k+p^n) ≡ norm a k [SMOD I^n]

/-- Relations of the divided Taylor operators with coordinate multiplication
and the deformed derivative. -/
public structure WeightCoordinate (I : Ideal S) (m : ℕ → S) (D : A) where
  E : BinomialSystem S A
  X : A
  reg : IsLeftRegular X
  shift : ∀ j, E.B (j+1) * X = X * (E.B (j+1) + E.B j)
  factors : ∀ j, j ≠ 0 → ∃ b, E.B j = X*b
  eval : E.Eval I m (X * D)

namespace WeightLaw
variable (L : WeightLaw I p m)

private def test (S : Type*) [CommRing S] (p a : ℕ) (b : Bool) (n : ℕ) : S :=
  if p^a ∣ (n + b.toNat) then 1 else 0

private def part (S : Type*) [CommRing S] (p a : ℕ) :=
  test S p a false - test S p (a+1) false

private def cut (p a : ℕ) (b : Bool) (f : ℕ → S) (n : ℕ) : S :=
  if p^a ∣ (n+b.toNat) then f ((n+b.toNat) / p^a) else 0

private theorem periodic_test {x n a : ℕ} (ha : a ≤ n) (b : Bool) :
    test S p a b (x+p^n) = test S p a b x := by
  rw [test,test,Nat.add_right_comm]
  simp only [Nat.dvd_add_left (pow_dvd_pow p ha)]

include L in
private theorem cut_period {a t : ℕ} (b : Bool) (f : ℕ → S)
    (hf : ∀ x, f (x+p^t) ≡ f x [SMOD I^t]) (x : ℕ) :
    cut p a b f (x+p^(a+t)) ≡ cut p a b f x [SMOD I^t] := by
  have he := pow_dvd_pow p (Nat.le_add_right a t)
  rw [cut,cut,Nat.add_right_comm]
  simp only [Nat.dvd_add_left he]
  split
  · rw [pow_add, Nat.add_mul_div_left _ _ (pow_pos L.prime.pos a)]
    exact hf _
  · exact SModEq.rfl

private def unitFn (a : ℕ) : ℕ → S :=
  1 + part S p a * (cut p a false (L.norm a) - 1)

private theorem unit_period (a t x : ℕ) :
    L.unitFn a (x+p^(a+(t+1))) ≡ L.unitFn a x [SMOD I^t] := by
  simp only [unitFn,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,part,
    periodic_test (show a ≤ a+(t+1) by omega),
    periodic_test (show a+1 ≤ a+(t+1) by omega)]
  have h := L.cut_period (a := a) false _ (L.period a (t+1)) x
  exact SModEq.rfl.add (SModEq.rfl.mul
    ((h.mono (Ideal.pow_le_pow_right (Nat.le_succ t))).sub SModEq.rfl))

private theorem unit_pow (a x : ℕ) :
    (L.unitFn a x) ^ (p-1) ≡ 1 [SMOD I] := by
  simp only [unitFn,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,part,
    test,cut,Bool.toNat_false,add_zero]
  by_cases hx : p^a ∣ x
  · rw [ite_eq_left hx,ite_eq_left hx]
    by_cases he : p^(a+1) ∣ x
    · rw [ite_eq_left he, sub_self,zero_mul,add_zero,one_pow]
    rw [ite_eq_right he,sub_zero,one_mul,add_sub_cancel]
    have hcop : (x / p^a).Coprime p := by
      apply Nat.Coprime.symm
      apply L.prime.coprime_iff_not_dvd.mpr
      intro hd
      apply he
      rw [pow_succ]
      exact (mul_dvd_mul_left _ hd).trans (by rw [Nat.mul_div_cancel' hx])
    apply ((L.residue a _).pow (p-1)).trans
    have h := (Nat.ModEq.pow_card_sub_one_eq_one L.prime hcop).symm.dvd
    obtain ⟨c,hc⟩ := h
    have hh := congrArg (Int.cast (R := S)) hc
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_pow,
      Nat.cast_one,Int.cast_pow,Int.cast_one] at hh
    rw [SModEq.sub_mem,hh]
    exact Ideal.mul_mem_right _ _ L.mem
  · have hy : ¬ p^(a+1) ∣ x := fun he ↦ hx ((pow_dvd_pow p (Nat.le_succ a)).trans he)
    rw [ite_eq_right hx,ite_eq_right hy,sub_self,zero_mul,add_zero,one_pow]

private theorem unit_lift [IsAdicComplete I A] {a : A}
    (h : a ≡ 1 [SMOD I • (⊤ : Submodule S A)]) : IsUnit a := by
  have hd : TauCeti.IsDerivedComplete I A := .of_isAdicComplete
  have hm : a-1 ∈ I.map (algebraMap S A) := by
    refine Submodule.smul_induction_on (SModEq.sub_mem.mp h) ?_ (fun _ _ ↦ add_mem)
    intro r hr x _
    rw [Algebra.smul_def, Algebra.commutes]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hr)
  have hu := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp
    (hd.map_le_jacobson hm) 1
  rwa [mul_one,add_sub_cancel] at hu

variable [IsAdicComplete I A] {D : A} (C : WeightCoordinate I m D)
include L in
private theorem projection (E : BinomialSystem S A) (a : ℕ) (b : Bool) :
    ∃ v, E.Eval I (test S p a b) v := by
  apply E.exists_eval L.prime L.mem
  intro _
  exact ⟨a, fun _ ↦ by rw [periodic_test le_rfl]⟩

private def P (L : WeightLaw I p m) (C : WeightCoordinate I m D) (a : ℕ) (b : Bool) : A :=
  (L.projection C.E a b).choose

private theorem evalP (a : ℕ) (b : Bool) :
    C.E.Eval I (test S p a b) (L.P C a b) := (L.projection C.E a b).choose_spec

private theorem P_start (b : Bool) : L.P C 0 b = 1 := by
  apply (L.evalP C _ _).eq (C.E.eval_one _)
  intro x
  simp only [test,pow_zero,one_dvd,ite_true, Pi.one_apply]

private theorem P_mul {a n : ℕ} (h : a ≤ n) (b : Bool) :
    L.P C n b * L.P C a b = L.P C n b := by
  apply ((L.evalP C _ _).mul (L.evalP C _ _)).eq (L.evalP C _ _)
  intro x
  simp only [Pi.mul_apply,test]
  split
  · rename_i hx
    rw [ite_eq_left ((pow_dvd_pow p h).trans hx),mul_one]
  · rw [zero_mul]

private theorem eval_comm {E : BinomialSystem S A} {f g : ℕ → S} {a b : A}
    (u : E.Eval I f a) (v : E.Eval I g b) : a*b = b*a :=
  (u.mul v).eq (v.mul u) (fun x ↦ congrFun (mul_comm f g) x)

private theorem P_shift (a : ℕ) :
    L.P C a false * C.X = C.X * L.P C a true :=
  (L.evalP C a false).shift (L.evalP C a true) (fun _ ↦ rfl) C.shift

private theorem P_edge (a : ℕ) : D * L.P C a false = L.P C a true * D := by
  apply C.reg
  change C.X * (D * _) = C.X * (_ * D)
  rw [← mul_assoc, eval_comm C.eval (L.evalP C _ _), ← mul_assoc, L.P_shift, mul_assoc]

private theorem P_divides (a : ℕ) : ∃ z : A, D * L.P C a false = m (p^a) • z := by
  obtain ⟨b,hb⟩ := C.E.exists_eval L.prime L.mem
    (f := cut p a false (L.norm a)) (fun t ↦ ⟨a+t,L.cut_period _ _ (L.period a t)⟩)
  have hz : cut p a false (L.norm a) 0 = 0 := by
    simp only [cut,Bool.toNat_false,add_zero,dvd_zero,ite_true,Nat.zero_div,L.zero]
  obtain ⟨z,rfl⟩ := hb.divisible hz C.factors
  refine ⟨z,C.reg ?_⟩
  change C.X * (D * _) = C.X * (m (p^a) • z)
  rw [← mul_assoc, mul_smul_comm]
  apply (C.eval.mul (L.evalP C _ _)).eq (hb.smul _)
  intro x
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,test,cut,Bool.toNat_false,add_zero]
  split
  · rename_i h
    rw [mul_one,← L.mul,Nat.mul_div_cancel' h]
  · rw [mul_zero,mul_zero]

private theorem evalU (a : ℕ) : ∃ u : Aˣ, C.E.Eval I (L.unitFn a) (u : A) := by
  obtain ⟨u,hu⟩ := C.E.exists_eval L.prime L.mem (f := L.unitFn a)
    (fun t ↦ ⟨a+(t+1), L.unit_period a t⟩)
  have h : IsUnit u := by
    apply (isUnit_pow_iff (show p-1 ≠ 0 by have := L.prime.two_le; omega)).mp
    apply unit_lift (I := I)
    have he := (hu.pow (p-1)).congr (C.E.eval_one I) (n := 1) (fun x ↦ by
      rw [pow_one,Pi.pow_apply,Pi.one_apply]; exact L.unit_pow a x)
    rwa [pow_one] at he
  exact ⟨h.unit,hu⟩

private def back (a : ℕ) : A :=
  (↑(L.evalU C a).choose⁻¹ : A) * (L.P C a false - L.P C (a+1) false) * C.X

private theorem lower (a : ℕ) : L.back C a * D = m (p^a) •
    (L.P C a false - L.P C (a+1) false) := by
  let u := (L.evalU C a).choose
  have hu : C.E.Eval I (L.unitFn a) (u : A) := (L.evalU C a).choose_spec
  have he := (L.evalP C a false).sub (L.evalP C (a+1) false)
  apply u.isUnit.mul_left_cancel
  change (u : A) * ((↑u⁻¹ * (L.P C a false - L.P C (a+1) false) * C.X) * D : A) = _
  rw [← mul_assoc (u : A), ← mul_assoc (u : A), ← mul_assoc (u : A),
    Units.mul_inv,one_mul,mul_assoc,mul_smul_comm]
  apply (he.mul C.eval).eq ((hu.mul he).smul _)
  intro x
  simp only [unitFn,part,Pi.mul_apply,Pi.one_apply,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,test,cut,Bool.toNat_false,add_zero]
  by_cases hx : p^a ∣ x
  · rw [ite_eq_left hx,ite_eq_left hx]
    by_cases hy : p^(a+1) ∣ x
    · rw [ite_eq_left hy,sub_self,zero_mul,mul_zero,mul_zero]
    rw [ite_eq_right hy, sub_zero, one_mul, one_mul, add_sub_cancel, mul_one,
      ← L.mul, Nat.mul_div_cancel' hx]
  · have hy : ¬p^(a+1) ∣ x := fun h ↦ hx ((pow_dvd_pow p (Nat.le_succ a)).trans h)
    rw [ite_eq_right hx,ite_eq_right hy, sub_self, zero_mul, mul_zero, mul_zero]

private theorem upper (a : ℕ) : D * L.back C a = m (p^a) •
    (L.P C a true - L.P C (a+1) true) := by
  let u := (L.evalU C a).choose
  have hu : C.E.Eval I (L.unitFn a) (u : A) := (L.evalU C a).choose_spec
  have he := (L.evalP C a false).sub (L.evalP C (a+1) false)
  have hc : Commute (C.X*D) (u : A) := eval_comm C.eval hu
  have h' : Commute (C.X*D) (↑u⁻¹ * (L.P C a false - L.P C (a+1) false) : A) :=
    hc.units_inv_right.mul_right (eval_comm C.eval he)
  apply C.reg
  change C.X * (D * _) = C.X * (_ • _)
  rw [← mul_assoc]
  have h := L.lower C a
  rw [back, mul_assoc] at h
  rw [back, ← mul_assoc (C.X*D), h'.eq, h, smul_mul_assoc, sub_mul, L.P_shift, L.P_shift,
    mul_smul_comm, mul_sub]

private theorem shifted (a : ℕ) :
    ∃ z, L.P C a true * (C.E.B 1 + 1) = (p : S)^a • z := by
  have hn (t x : ℕ) : ((x+p^t : ℕ) : S) ≡ (x : S) [SMOD I^t] := by
    rw [Nat.cast_add,Nat.cast_pow,SModEq.sub_mem,add_sub_cancel_left]
    exact Ideal.pow_mem_pow L.mem _
  obtain ⟨z,hz⟩ := C.E.exists_eval L.prime L.mem
    (f := cut p a true (fun n ↦ (n : S))) (fun t ↦ ⟨a+t,L.cut_period _ _ (hn t)⟩)
  refine ⟨z,((L.evalP C a true).mul ((C.E.eval_bin I 1).add (C.E.eval_one I))).eq
    (hz.smul _) (fun x ↦ ?_)⟩
  simp only [Pi.mul_apply,Pi.add_apply,Pi.one_apply,Pi.smul_apply,BinomialSystem.bin,test,
    cut,Bool.toNat_true,Nat.choose_one_right,smul_eq_mul]
  split
  · rename_i h
    rw [one_mul, ← Nat.cast_pow, ← Nat.cast_mul,Nat.mul_div_cancel' h,Nat.cast_add,Nat.cast_one]
  · rw [mul_zero,zero_mul]

private theorem falling_step (a n : ℕ) (z : A)
    (hz : L.P C a true * (C.E.B 1 + 1) = (p : S)^a • z) :
    ((n+1 : ℕ) : S) • (L.P C a true * C.E.B (n+1)) =
      (p : S)^a • (z * C.E.B n) - ((n+1 : ℕ) : S) • (L.P C a true * C.E.B n) := by
  have hc := eval_comm (C.E.eval_bin I 1) (C.E.eval_bin I n)
  rw [← smul_mul_assoc _ z, ← hz, mul_assoc, add_mul, hc, C.E.step, one_mul, mul_add, mul_add,
    mul_smul_comm,mul_smul_comm,Nat.cast_add,Nat.cast_one,add_smul (n : S) 1
      (L.P C a true * C.E.B n),one_smul]
  abel

private theorem falling (a n : ℕ) :
    ∃ z, (n.factorial : S) • (L.P C a true * C.E.B n) -
      ((n.factorial : S) * (-1)^n) • L.P C a true = (p : S)^a • z := by
  induction n with
  | zero =>
    rw [C.E.zero,mul_one,pow_zero,mul_one,sub_self]
    exact ⟨0,(smul_zero _).symm⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := L.shifted C a
    refine ⟨(n.factorial : S) • (z * C.E.B n) - ((n+1 : ℕ) : S) • y,?_⟩
    rw [Nat.factorial_succ,Nat.cast_mul,mul_comm ((n+1 : ℕ) : S),mul_smul,
      L.falling_step C a n z hz,smul_sub, smul_sub,smul_comm _ _ y, ← hy,smul_sub,
      smul_comm _ _ (z * C.E.B n), pow_succ, mul_neg_one,
      mul_neg, neg_smul,smul_comm (n.factorial : S) ((n+1 : ℕ) : S),
      mul_comm (n.factorial : S) ((n+1 : ℕ) : S),mul_assoc, mul_smul]
    abel

private theorem weighted (a n : ℕ) (b : S) :
    ∃ z, (n.factorial : S) • (L.P C a true * (b • C.E.B n)) -
      ((n.factorial : S) * (b * (-1)^n)) • L.P C a true = (p : S)^a • z := by
  obtain ⟨z,hz⟩ := L.falling C a n
  refine ⟨b • z,?_⟩
  rw [mul_smul_comm, smul_comm _ _ z, ← hz, smul_sub, smul_comm b (n.factorial : S),
    ← mul_smul b, mul_left_comm b]

private theorem back_comm {y : A} (hy : ∀ j, y * C.E.B j = C.E.B j * y)
    (hx : y * C.X = C.X * y) (a : ℕ) : y * L.back C a = L.back C a * y := by
  have hu := (L.evalU C a).choose_spec
  have hp := (L.evalP C a false).sub (L.evalP C (a+1) false)
  have h : Commute y (↑(L.evalU C a).choose : A) := hu.commutes hy
  exact (h.units_inv_right.mul_right (hp.commutes hy)).mul_right hx

section Construction

variable {V : ModuleCat.{u} S} {d : ℕ} (D₀ : Fin d → (V ⟶ V))
  (C₀ : ∀ i, WeightCoordinate I m (D₀ i).hom)
  [IsAdicComplete I (Module.End S V)]

include L in
/-- Paper: Complete (III.4.1.2.3–4), pp. 305–306. Apply binomial
interpolation to the indicators of weights `0,-1` modulo each prime power.
The normalized scalar is a unit on the difference with the next projection.
This gives the inverse there and the two falling factorial congruences. -/
public theorem directional
    (hB : ∀ i j, i ≠ j → ∀ n r, (C₀ i).E.B n * (C₀ j).E.B r =
      (C₀ j).E.B r * (C₀ i).E.B n)
    (hD : ∀ i j, i ≠ j → ∀ n, (D₀ j).hom * (C₀ i).E.B n =
      (C₀ i).E.B n * (D₀ j).hom)
    (hX : ∀ i j, i ≠ j → (D₀ j).hom * (C₀ i).X = (C₀ i).X * (D₀ j).hom) :
    ∃ W : DirectionalWeights (fun a ↦ m (p^a)) D₀,
      ∀ (a n : ℕ) (i : Fin d) (b : S), let q := W.proj i a true
        let U : V ⟶ V := ModuleCat.ofHom (b • (C₀ i).E.B n)
        let r : S := (n.factorial : S) * (b * (-1)^n)
        DivCong ((p : S)^a) ((n.factorial : S) • (q ≫ U)) (r • q) ∧
        DivCong ((p : S)^a) ((n.factorial : S) • (U ≫ q)) (r • q) := by
  refine ⟨⟨fun i a b ↦ ModuleCat.ofHom (L.P (C₀ i) a b),?_,?_,?_,?_,?_,?_,?_,?_,
    fun i a ↦ ModuleCat.ofHom (L.back (C₀ i) a),?_,?_,?_⟩,?_⟩
  · exact fun i b ↦ ModuleCat.hom_ext (L.P_start (C₀ i) b)
  · exact fun i _ b ↦ ModuleCat.hom_ext (L.P_mul (C₀ i) le_rfl b)
  · intro i a b
    apply ModuleCat.hom_ext
    exact (eval_comm (L.evalP (C₀ i) a b) (L.evalP (C₀ i) (a+1) b)).trans
      (L.P_mul (C₀ i) (Nat.le_succ a) b)
  · exact fun i a b ↦ ModuleCat.hom_ext (L.P_mul (C₀ i) (Nat.le_succ a) b)
  · intro i j hij a n b c
    apply ModuleCat.hom_ext
    exact (L.evalP (C₀ i) a b).commutes (fun k ↦
      ((L.evalP (C₀ j) n c).commutes (hB i j hij k)).symm)
  · exact fun i a ↦ ModuleCat.hom_ext (L.P_edge (C₀ i) a)
  · exact fun i j hij a b ↦ ModuleCat.hom_ext ((L.evalP (C₀ i) a b).commutes (hD i j hij))
  · intro i a
    obtain ⟨z,hz⟩ := L.P_divides (C₀ i) a
    exact ⟨ModuleCat.ofHom z,ModuleCat.hom_ext hz⟩
  · exact fun i a ↦ ModuleCat.hom_ext (L.lower (C₀ i) a)
  · exact fun i a ↦ ModuleCat.hom_ext (L.upper (C₀ i) a)
  · exact fun i j hij a ↦ ModuleCat.hom_ext (L.back_comm (C₀ i) (hD i j hij) (hX i j hij) a)
  · intro a n i b
    obtain ⟨z,hz⟩ := L.weighted (C₀ i) a n b
    have he := eval_comm (L.evalP (C₀ i) a true) (((C₀ i).E.eval_bin I n).smul b)
    rw [he] at hz
    refine ⟨⟨ModuleCat.ofHom z,ModuleCat.hom_ext hz⟩,⟨ModuleCat.ofHom z,?_⟩⟩
    rw [← he] at hz
    exact ModuleCat.hom_ext hz

end Construction
end WeightLaw

end Masullo.ADIII.FormalGroupDerivativeAux
