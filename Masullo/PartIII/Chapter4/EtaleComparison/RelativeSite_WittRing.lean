module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Regular.SMul
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

/-! The length-two ramified Witt ring used to construct the divided Frobenius on an
ordinary tensor product. Its operations satisfy the ring axioms over arbitrary coefficient
algebras, including those with uniformizer torsion. Polynomial lifts to a ring in which the
uniformizer is regular justify the two ghost-coordinate calculations. The ordinary Witt
section construction is the approach of `TauCeti.RingTheory.DeltaRing.TensorProduct`. -/

public section

noncomputable section

namespace Masullo.ADIII

/-- Two Witt coordinates over a commutative ring. The ramified ring operations depend on
the residue cardinality and the divided binomial coefficients. -/
structure RamifiedWittPair (A : Type) where
  first : A
  second : A

namespace RamifiedWittPair

variable {VL A B : Type} [CommRing VL] [CommRing A] [CommRing B]
  (π : VL) (Q : ℕ) (bin : ℕ → VL) (ι : VL →+* A)

private def lwCorrection (x y : A) : A :=
  ∑ i ∈ Finset.Ioo 0 Q, ι (bin i) * x ^ i * y ^ (Q - i)

private def lwZero : RamifiedWittPair A := ⟨0, 0⟩
private def lwOne : RamifiedWittPair A := ⟨1, 0⟩
private def lwAdd (x y : RamifiedWittPair A) : RamifiedWittPair A :=
  ⟨x.first + y.first, x.second + y.second - lwCorrection Q bin ι x.first y.first⟩
private def lwMul (x y : RamifiedWittPair A) : RamifiedWittPair A :=
  ⟨x.first * y.first, x.first ^ Q * y.second + y.first ^ Q * x.second + ι π * x.second * y.second⟩
private def lwNeg (x : RamifiedWittPair A) : RamifiedWittPair A :=
  ⟨-x.first, -x.second + lwCorrection Q bin ι (-x.first) x.first⟩

private def lwGhost (x : RamifiedWittPair A) : A × A :=
  (x.first, x.first ^ Q + ι π * x.second)

private def lwMap (f : A →+* B) (x : RamifiedWittPair A) : RamifiedWittPair B :=
  ⟨f x.first, f x.second⟩

private theorem lwMap_zero (f : A →+* B) : lwMap f (lwZero : RamifiedWittPair A) = lwZero := by
  simp only [lwMap, lwZero, map_zero]

private theorem lwMap_one (f : A →+* B) : lwMap f (lwOne : RamifiedWittPair A) = lwOne := by
  simp only [lwMap, lwOne, map_one, map_zero]

private theorem lwMap_add (f : A →+* B) (x y : RamifiedWittPair A) :
    lwMap f (lwAdd Q bin ι x y) = lwAdd Q bin (f.comp ι) (lwMap f x) (lwMap f y) := by
  simp only [lwMap, lwAdd, lwCorrection, map_add, map_sub, map_sum, map_mul, map_pow,
    RingHom.comp_apply]

private theorem lwMap_mul (f : A →+* B) (x y : RamifiedWittPair A) :
    lwMap f (lwMul π Q ι x y) = lwMul π Q (f.comp ι) (lwMap f x) (lwMap f y) := by
  simp only [lwMap, lwMul, map_add, map_mul, map_pow, RingHom.comp_apply]

private theorem lwCorrection_mul (hQ : 0 < Q)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) (x y : A) :
    x ^ Q + y ^ Q + ι π * lwCorrection Q bin ι x y = (x + y) ^ Q := by
  have h (i : ℕ) (hi : i ∈ Finset.Ioo 0 Q) : ι π * ι (bin i) = (Q.choose i : A) := by
    rw [← map_mul, hbin i hi, map_natCast]
  calc
    _ = x ^ Q + y ^ Q + ∑ i ∈ Finset.Ioo 0 Q, x ^ i * y ^ (Q - i) * (Q.choose i : A) := by
      rw [lwCorrection, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [← h i hi]
      ring
    _ = ∑ i ∈ Finset.Icc 0 Q, x ^ i * y ^ (Q - i) * (Q.choose i : A) := by
      simp_rw [Finset.Icc_eq_cons_Ico zero_le, Finset.Ico_eq_cons_Ioo hQ]
      simp [-Finset.cons_eq_insert, add_assoc]
    _ = _ := by rw [add_pow, ← Nat.Ico_zero_eq_range, Finset.Ico_add_one_right_eq_Icc]

private theorem lwGhost_injective (hπ : IsSMulRegular A (ι π)) : Function.Injective (lwGhost π Q ι) := by
  intro x y h
  have h₀ : x.first = y.first := congrArg Prod.fst h
  have h₁ : x.first ^ Q + ι π * x.second = y.first ^ Q + ι π * y.second := congrArg Prod.snd h
  rw [h₀] at h₁
  have he := hπ (add_left_cancel h₁)
  cases x; cases y; congr

private theorem lwGhost_zero (hQ : 0 < Q) : lwGhost π Q ι (lwZero : RamifiedWittPair A) = 0 := by
  simp only [lwGhost, lwZero, zero_pow hQ.ne', mul_zero, add_zero, Prod.zero_eq_mk]

private theorem lwGhost_one : lwGhost π Q ι (lwOne : RamifiedWittPair A) = 1 := by
  simp only [lwGhost, lwOne, one_pow, mul_zero, add_zero, Prod.one_eq_mk]

private theorem lwGhost_add (hQ : 0 < Q)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) (x y : RamifiedWittPair A) :
    lwGhost π Q ι (lwAdd Q bin ι x y) = lwGhost π Q ι x + lwGhost π Q ι y := by
  apply Prod.ext
  · rfl
  · change (x.first + y.first) ^ Q + ι π *
      (x.second + y.second - lwCorrection Q bin ι x.first y.first) = _
    rw [← lwCorrection_mul π Q bin ι hQ hbin]
    change _ = (x.first ^ Q + ι π * x.second) + (y.first ^ Q + ι π * y.second)
    ring

private theorem lwGhost_mul (x y : RamifiedWittPair A) :
    lwGhost π Q ι (lwMul π Q ι x y) = lwGhost π Q ι x * lwGhost π Q ι y := by
  apply Prod.ext
  · rfl
  · change (x.first * y.first) ^ Q + ι π *
      (x.first ^ Q * y.second + y.first ^ Q * x.second + ι π * x.second * y.second) =
        (x.first ^ Q + ι π * x.second) * (y.first ^ Q + ι π * y.second)
    rw [mul_pow]
    ring

private theorem lwNeg_add (x : RamifiedWittPair A) : lwAdd Q bin ι (lwNeg Q bin ι x) x = lwZero := by
  cases x
  simp only [lwAdd, lwNeg, lwZero, neg_add_cancel, add_right_comm, zero_add, sub_self]

/-- The two-coordinate ramified Witt ring is defined by its integral addition and
multiplication polynomials. Polynomial lifts allow the ghost calculation even when
the target has uniformizer torsion. -/
@[instance_reducible] def ring (hQ : 0 < Q) (hπ : IsSMulRegular VL π)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) : CommRing (RamifiedWittPair A) := by
  let P := MvPolynomial A VL
  let j : VL →+* P := MvPolynomial.C
  let ev : P →+* A := MvPolynomial.eval₂Hom ι id
  have hι : ev.comp j = ι := RingHom.ext fun r => MvPolynomial.eval₂_C _ _ _
  let lift (x : RamifiedWittPair A) : RamifiedWittPair P := ⟨MvPolynomial.X x.first, MvPolynomial.X x.second⟩
  have hl (x : RamifiedWittPair A) : lwMap ev (lift x) = x := by
    rcases x with ⟨a, b⟩
    exact congrArg₂ RamifiedWittPair.mk (MvPolynomial.eval₂Hom_X' ι id a) (MvPolynomial.eval₂Hom_X' ι id b)
  have hreg : IsSMulRegular P (j π) := by
    intro x y h
    ext m
    apply hπ
    exact (MvPolynomial.coeff_C_mul _ _ _).symm.trans
      ((congrArg (fun z : P => z.coeff m) h).trans (MvPolynomial.coeff_C_mul _ _ _))
  have hinj := lwGhost_injective π Q j hreg
  have hAdd := lwGhost_add π Q bin j hQ hbin
  have hMul := lwGhost_mul π Q j
  have hZero := lwGhost_zero π Q j hQ
  have hOne := lwGhost_one π Q j
  have h_add_assoc (x y z : RamifiedWittPair A) :
      lwAdd Q bin ι (lwAdd Q bin ι x y) z = lwAdd Q bin ι x (lwAdd Q bin ι y z) := by
    have h : lwAdd Q bin j (lwAdd Q bin j (lift x) (lift y)) (lift z) =
        lwAdd Q bin j (lift x) (lwAdd Q bin j (lift y) (lift z)) :=
      hinj (by simp only [hAdd, add_assoc])
    simpa only [lwMap_add, hι, hl] using congrArg (lwMap ev) h
  have h_zero_add (x : RamifiedWittPair A) :
      lwAdd Q bin ι lwZero x = x := by
    have h : lwAdd Q bin j lwZero (lift x) = lift x := hinj (by simp only [hAdd, hZero, zero_add])
    simpa only [lwMap_add, lwMap_zero, hι, hl] using congrArg (lwMap ev) h
  have h_add_zero (x : RamifiedWittPair A) :
      lwAdd Q bin ι x lwZero = x := by
    have h : lwAdd Q bin j (lift x) lwZero = lift x := hinj (by simp only [hAdd, hZero, add_zero])
    simpa only [lwMap_add, lwMap_zero, hι, hl] using congrArg (lwMap ev) h
  have h_add_comm (x y : RamifiedWittPair A) :
      lwAdd Q bin ι x y = lwAdd Q bin ι y x := by
    have h : lwAdd Q bin j (lift x) (lift y) = lwAdd Q bin j (lift y) (lift x) :=
      hinj (by simp only [hAdd, add_comm])
    simpa only [lwMap_add, hι, hl] using congrArg (lwMap ev) h
  have h_mul_assoc (x y z : RamifiedWittPair A) :
      lwMul π Q ι (lwMul π Q ι x y) z = lwMul π Q ι x (lwMul π Q ι y z) := by
    have h : lwMul π Q j (lwMul π Q j (lift x) (lift y)) (lift z) =
        lwMul π Q j (lift x) (lwMul π Q j (lift y) (lift z)) :=
      hinj (by simp only [hMul, mul_assoc])
    simpa only [lwMap_mul, hι, hl] using congrArg (lwMap ev) h
  have h_one_mul (x : RamifiedWittPair A) :
      lwMul π Q ι lwOne x = x := by
    have h : lwMul π Q j lwOne (lift x) = lift x := hinj (by simp only [hMul, hOne, one_mul])
    simpa only [lwMap_mul, lwMap_one, hι, hl] using congrArg (lwMap ev) h
  have h_mul_one (x : RamifiedWittPair A) :
      lwMul π Q ι x lwOne = x := by
    have h : lwMul π Q j (lift x) lwOne = lift x := hinj (by simp only [hMul, hOne, mul_one])
    simpa only [lwMap_mul, lwMap_one, hι, hl] using congrArg (lwMap ev) h
  have h_mul_comm (x y : RamifiedWittPair A) :
      lwMul π Q ι x y = lwMul π Q ι y x := by
    have h : lwMul π Q j (lift x) (lift y) = lwMul π Q j (lift y) (lift x) :=
      hinj (by simp only [hMul, mul_comm])
    simpa only [lwMap_mul, hι, hl] using congrArg (lwMap ev) h
  have h_zero_mul (x : RamifiedWittPair A) :
      lwMul π Q ι lwZero x = lwZero := by
    have h : lwMul π Q j lwZero (lift x) = lwZero := hinj (by simp only [hMul, hZero, zero_mul])
    simpa only [lwMap_mul, lwMap_zero, hι, hl] using congrArg (lwMap ev) h
  have h_mul_zero (x : RamifiedWittPair A) :
      lwMul π Q ι x lwZero = lwZero := by
    have h : lwMul π Q j (lift x) lwZero = lwZero := hinj (by simp only [hMul, hZero, mul_zero])
    simpa only [lwMap_mul, lwMap_zero, hι, hl] using congrArg (lwMap ev) h
  have h_left_distrib (x y z : RamifiedWittPair A) :
      lwMul π Q ι x (lwAdd Q bin ι y z) =
      lwAdd Q bin ι (lwMul π Q ι x y) (lwMul π Q ι x z) := by
    have h : lwMul π Q j (lift x) (lwAdd Q bin j (lift y) (lift z)) =
        lwAdd Q bin j (lwMul π Q j (lift x) (lift y)) (lwMul π Q j (lift x) (lift z)) :=
      hinj (by simp only [hMul, hAdd, mul_add])
    simpa only [lwMap_mul, lwMap_add, hι, hl] using congrArg (lwMap ev) h
  have h_right_distrib (x y z : RamifiedWittPair A) :
      lwMul π Q ι (lwAdd Q bin ι x y) z =
      lwAdd Q bin ι (lwMul π Q ι x z) (lwMul π Q ι y z) := by
    have h : lwMul π Q j (lwAdd Q bin j (lift x) (lift y)) (lift z) =
        lwAdd Q bin j (lwMul π Q j (lift x) (lift z)) (lwMul π Q j (lift y) (lift z)) :=
      hinj (by simp only [hMul, hAdd, add_mul])
    simpa only [lwMap_mul, lwMap_add, hι, hl] using congrArg (lwMap ev) h
  letI : Zero (RamifiedWittPair A) := ⟨lwZero⟩
  letI : One (RamifiedWittPair A) := ⟨lwOne⟩
  letI : Add (RamifiedWittPair A) := ⟨lwAdd Q bin ι⟩
  letI : Mul (RamifiedWittPair A) := ⟨lwMul π Q ι⟩
  letI : Neg (RamifiedWittPair A) := ⟨lwNeg Q bin ι⟩
  exact
    { zero := lwZero
      one := lwOne
      add := lwAdd Q bin ι
      mul := lwMul π Q ι
      neg := lwNeg Q bin ι
      nsmul := nsmulRec
      zsmul := zsmulRec
      npow := npowRec
      add_assoc := h_add_assoc
      zero_add := h_zero_add
      add_zero := h_add_zero
      add_comm := h_add_comm
      neg_add_cancel := lwNeg_add Q bin ι
      mul_assoc := h_mul_assoc
      one_mul := h_one_mul
      mul_one := h_mul_one
      mul_comm := h_mul_comm
      zero_mul := h_zero_mul
      mul_zero := h_mul_zero
      left_distrib := h_left_distrib
      right_distrib := h_right_distrib }

/-- The zeroth coordinate is a ring homomorphism. -/
def firstHom (hQ : 0 < Q) (hπ : IsSMulRegular VL π)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) : letI := ring π Q bin ι hQ hπ hbin; RamifiedWittPair A →+* A := by
  letI := ring π Q bin ι hQ hπ hbin
  exact
    { toFun := RamifiedWittPair.first
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

/-- The second ghost coordinate is a ring homomorphism. -/
def secondGhostHom (hQ : 0 < Q) (hπ : IsSMulRegular VL π)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) : letI := ring π Q bin ι hQ hπ hbin; RamifiedWittPair A →+* A := by
  letI := ring π Q bin ι hQ hπ hbin
  exact
    { toFun := fun x => (lwGhost π Q ι x).2
      map_one' := congrArg Prod.snd (lwGhost_one π Q ι)
      map_zero' := congrArg Prod.snd (lwGhost_zero π Q ι hQ)
      map_mul' := fun x y => congrArg Prod.snd (lwGhost_mul π Q ι x y)
      map_add' := fun x y => congrArg Prod.snd (lwGhost_add π Q bin ι hQ hbin x y) }

/-- The zero Witt pair has both entries zero. -/
theorem zero_def (hQ : 0 < Q) (hπ : IsSMulRegular VL π)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) : letI := ring π Q bin ι hQ hπ hbin; (0 : RamifiedWittPair A) = ⟨0, 0⟩ := by rfl

/-- The unit Witt pair has first entry one and second entry zero. -/
theorem one_def (hQ : 0 < Q) (hπ : IsSMulRegular VL π)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) : letI := ring π Q bin ι hQ hπ hbin; (1 : RamifiedWittPair A) = ⟨1, 0⟩ := by rfl

/-- Addition in the ramified two-coordinate Witt ring. -/
theorem add_def (hQ : 0 < Q) (hπ : IsSMulRegular VL π)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) (x y : RamifiedWittPair A) :
    letI := ring π Q bin ι hQ hπ hbin
    x + y = ⟨x.first + y.first, x.second + y.second -
      ∑ i ∈ Finset.Ioo 0 Q, ι (bin i) * x.first ^ i * y.first ^ (Q - i)⟩ := by rfl

/-- Multiplication in the ramified two-coordinate Witt ring. -/
theorem mul_def (hQ : 0 < Q) (hπ : IsSMulRegular VL π)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) (x y : RamifiedWittPair A) :
    letI := ring π Q bin ι hQ hπ hbin
    x * y = ⟨x.first * y.first,
      x.first ^ Q * y.second + y.first ^ Q * x.second + ι π * x.second * y.second⟩ := by rfl

/-- The first ghost coordinate is the first entry. -/
theorem firstHom_apply (hQ : 0 < Q) (hπ : IsSMulRegular VL π)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) (x : RamifiedWittPair A) :
    firstHom π Q bin ι hQ hπ hbin x = x.first := by rfl

/-- The second ghost coordinate is the lifted power operation. -/
theorem secondGhostHom_apply (hQ : 0 < Q) (hπ : IsSMulRegular VL π)
    (hbin : ∀ i ∈ Finset.Ioo 0 Q, π * bin i = (Q.choose i : VL)) (x : RamifiedWittPair A) :
    secondGhostHom π Q bin ι hQ hπ hbin x = x.first ^ Q + ι π * x.second := by rfl

end RamifiedWittPair

end Masullo.ADIII
