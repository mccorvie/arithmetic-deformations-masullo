module

public import Masullo.GeneralBases.PDPoly
public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Linear
public import TauCeti.RingTheory.DeltaRing.QDividedPower
import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Fibre_Imports

/-!
# The classical fibre of the relative q-PD envelope

Paper: Ch Proposition 1.1.2, pp. 3–4. Clear the p-part of each factorial
by induction on the base-p digits. Cancellation takes place only in the
special fibre where it is justified by the q-PD pair axiom.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChRetraction

open TauCeti

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {A E D : Type} [CommRing A] [CommRing E] [CommRing D]

section Digits

variable [DeltaRing p E]

/-- Paper: Ch (1.1.1), p. 3. Remove the least significant digit and
apply the p-th q-divided power to the argument for the remaining digits. -/
@[expose] def digitPower (p : ℕ) [hp : Fact p.Prime] {E : Type} [CommRing E] [DeltaRing p E]
    (q : E) (n : ℕ) (x : E) : E :=
  if _hn : n = 0 then 1 else
    x ^ (n % p) * digitPower p q (n / p) (QCrys.gamma p q x)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hn) hp.out.one_lt

theorem digitPower_zero (q x : E) : digitPower p q 0 x = 1 := by
  rw [digitPower, dite_eq_left rfl]

theorem digitPower_one (q x : E) : digitPower p q 1 x = x := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [digitPower, dite_eq_right one_ne_zero, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp,
    digitPower_zero, pow_one, mul_one]

private theorem gamma_special {q : E} (π : E →+* D) (hq : π q = 1)
    {x : E} (hx : x ∈ QCrys.frobeniusPreimageIdeal p q) :
    (p : D) * π (QCrys.gamma p q x) = π x ^ p := by
  have h := congrArg π (QCrys.pAnalog_mul_gamma hx)
  rw [DeltaRing.frobenius_apply, map_mul, map_add, QCrys.map_qInteger, hq,
    QCrys.qInteger_one_left, mul_add, map_add, map_pow, map_mul, map_natCast] at h
  exact add_right_cancel h

private theorem digit_clear {q : E} (π : E →+* D) (hq : π q = 1)
    {L : Ideal E} (hr : IsRegular (QCrys.qInteger q p)) (hL : L ≤ QCrys.gammaIdeal hr L)
    (n : ℕ) {x : E} (hx : x ∈ L) :
    (p : D) ^ multiplicity p n.factorial * π (digitPower p q n x) = π x ^ n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, digitPower_zero, map_one, Nat.factorial_zero, multiplicity_one_right, pow_zero,
        one_mul, pow_zero]
    obtain ⟨_, hx', hg⟩ := (QCrys.mem_gammaIdeal hr).mp (hL hx)
    have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Fact.out : p.Prime).one_lt
    have hv := (multiplicity_mul_div_factorial (p := p) n).symm.trans
      (multiplicity_factorial_mul (n / p))
    rw [digitPower, dite_eq_right hn, map_mul, map_pow, hv, pow_add, mul_comm (π x ^ _),
      mul_mul_mul_comm, ih _ hlt hg, ← mul_assoc, ← mul_pow, mul_comm _ (p : D),
      gamma_special π hq hx', ← pow_mul, ← pow_add, Nat.div_add_mod]

/-- The part of the multi-factorial prime to p. -/
@[expose] def factorialUnit (p : ℕ) (α : Fin d →₀ ℕ) : ℕ :=
  ∏ i, ordCompl[p] (α i).factorial

/-- Paper: Ch (1.1.1), p. 3. Zero exponents contribute the factor one. -/
@[expose] def gammaProduct (p : ℕ) [Fact p.Prime] {E : Type} [CommRing E] [DeltaRing p E]
    (q : E) (x : Fin d → E) (α : Fin d →₀ ℕ) : E :=
  ∏ i, digitPower p q (α i) (x i)

theorem gammaProduct_zero (q : E) (x : Fin d → E) : gammaProduct p q x 0 = 1 := by
  simp only [gammaProduct, Finsupp.coe_zero, Pi.zero_apply, digitPower_zero, Finset.prod_const_one]

theorem gammaProduct_single (q : E) (x : Fin d → E) (i : Fin d) (n : ℕ) :
    gammaProduct p q x (Finsupp.single i n) = digitPower p q n (x i) := by
  rw [gammaProduct, Finset.prod_eq_single i, Finsupp.single_eq_same]
  · intro j _ hji
    rw [Finsupp.single_eq_of_ne hji, digitPower_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

/-- Paper: Ch Proposition 1.1.2, p. 4. In any p-regular specialization at q = 1
the digit product is the ordinary divided monomial times the prime-to-p factorial. -/
theorem gammaProduct_special {q : E} (π : E →+* D) (hq : π q = 1)
    (hp : IsLeftRegular (p : D)) {L : Ideal E}
    (hr : IsRegular (QCrys.qInteger q p)) (hL : L ≤ QCrys.gammaIdeal hr L)
    (x : Fin d → E) (hx : ∀ i, x i ∈ L) (ι : PDPoly A d →+* D)
    (he : ∀ i, π (x i) = ι (PDPoly.X A d i)) (α : Fin d →₀ ℕ) :
    π (gammaProduct p q x α) = (factorialUnit p α : D) * ι (PDPoly.basis A d α) := by
  rw [gammaProduct, factorialUnit, PDPoly.basis_apply, map_prod, map_prod, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  let n := α i
  apply hp.pow (multiplicity p n.factorial)
  dsimp only
  have hfac : (p : D) ^ multiplicity p n.factorial * (ordCompl[p] n.factorial : D) =
      (n.factorial : D) := by
    rw [← Nat.factorization_def _ (Fact.out : p.Prime), ← Nat.cast_pow, ← Nat.cast_mul,
      Nat.ordProj_mul_ordCompl_eq_self]
  rw [digit_clear π hq hr hL n (hx i), he, ← mul_assoc, hfac, ← map_natCast ι,
    ← map_mul, DividedPowers.factorial_mul_dpow_eq_pow _ (PDPoly.X_mem_augIdeal A d i), map_pow]

end Digits

/-- The multiplier is a unit over any complete base whose ideal contains p. -/
theorem factorialUnit_isUnit {I : Ideal A} [IsAdicComplete I A] (h : (p : A) ∈ I)
    (α : Fin d →₀ ℕ) : IsUnit (factorialUnit p α : A) := by
  have hc : p.Coprime (factorialUnit p α) := by
    apply Nat.Coprime.prod_right
    exact fun i _ => Nat.coprime_ordCompl (Fact.out : p.Prime) (Nat.factorial_ne_zero _)
  obtain ⟨a, b, hab⟩ := hc.cast (R := A)
  apply isUnit_of_mul_isUnit_right (x := b)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson I
  rw [← hab, sub_add_cancel_right]
  exact neg_mem (I.mul_mem_left a h)

section Fibre

variable {ι : Type} {C : Type} [CommRing C]

private theorem lift_dvd {r s x : A} (hx : Ideal.Quotient.mk (Ideal.span {s}) r ∣
    Ideal.Quotient.mk (Ideal.span {s}) x) : x ∈ Ideal.span {r, s} := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
  obtain ⟨c, hc⟩ := hy
  exact Ideal.mem_span_pair.mpr ⟨b, c, by rw [mul_comm c, ← hc, mul_comm b, add_sub_cancel]⟩

private theorem mem_finsupp_smul {J : Ideal A} {x : ι →₀ A} (hx : ∀ i, x i ∈ J) :
    x ∈ J • (⊤ : Submodule A (ι →₀ A)) := by
  classical
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← mul_one (x i), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem_smul (hx i) Submodule.mem_top

variable [Algebra A E] [Algebra C D]

local notation "pI(" p "," D ")" => Ideal.span {((p : ℕ) : D)}
local notation "pc(" p "," D ")" => AdicCompletion (pI(p,D)) D
local notation "inc(" p "," D ")" => algebraMap D pc(p,D)

private theorem combination_map (σ : A →+* C) (π : E →+* pc(p,D))
    (hc : ∀ a, π (algebraMap A E a) = inc(p,D) (algebraMap C D (σ a)))
    (b : Module.Basis ι C D) (v : ι → E) (hv : ∀ i, π (v i) = inc(p,D) (b i)) (x : ι →₀ A) :
    π (Finsupp.linearCombination A v x) =
      inc(p,D) (b.repr.symm (Finsupp.mapRange σ (map_zero σ) x)) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.mapRange_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.mapRange_add (map_add σ), map_add,
      map_add]
  | single i a =>
    rw [Finsupp.linearCombination_single, Algebra.smul_def, map_mul, hc, hv,
      Finsupp.mapRange_single, Module.Basis.repr_symm_single, Algebra.smul_def, map_mul]

private theorem completion_mem (y : pc(p,D)) :
    AdicCompletion.evalOneₐ (pI(p,D)) y = 0 ↔ (p : pc(p,D)) ∣ y := by
  change y ∈ RingHom.ker (AdicCompletion.evalOneₐ (pI(p,D))).toRingHom ↔ _
  rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _),
    Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton]

private theorem fibre_mem (t : A)
    (e : (E ⧸ Ideal.span {algebraMap A E t}) ≃+* pc(p,D)) (y : E) :
    y ∈ Ideal.span {(p : A), t} • (⊤ : Submodule A E) ↔
      AdicCompletion.evalOneₐ (pI(p,D)) (e (Ideal.Quotient.mk _ y)) = 0 := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_span, Set.image_insert_eq,
    Set.image_singleton, map_natCast, completion_mem]
  constructor
  · intro hy
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hy
    rw [map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _), mul_zero, add_zero, map_mul, map_natCast, map_natCast]
    exact dvd_mul_left _ _
  · intro hy
    apply lift_dvd
    obtain ⟨z, hz⟩ := hy
    exact ⟨e.symm z, e.injective (by rw [map_mul, e.apply_symm_apply, map_natCast, map_natCast, hz])⟩

private theorem eval_inc (x : D) :
    AdicCompletion.evalOneₐ (pI(p,D)) (inc(p,D) x) = Ideal.Quotient.mk _ x := by
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.evalOneₐ_of]

/-- Paper: Ch (1.1.2), p. 4. A linear combination of lifts of a basis of
the classical polynomial algebra induces an isomorphism after completion.
The quotient at t is the p-completion, so taking the next quotient at p
recovers the uncompleted polynomial algebra modulo p. -/
theorem bijective_of_classical_fibre {I : Ideal A} (hI : I.FG) (t : A)
    (hIJ : I ≤ Ideal.span {(p : A), t}) {k : ℕ} (hk : Ideal.span {(p : A), t} ^ k ≤ I)
    [IsAdicComplete I E] (hf : Foundations.PrismaticSite.IsCompletelyFlatModule A I
      (ModuleCat.of A E))
    [Algebra (A ⧸ Ideal.span {t}) D]
    (s : E) (ht : algebraMap A E t = s) (e : (E ⧸ Ideal.span {s}) ≃+* pc(p,D))
    (hc : ∀ a, e (Ideal.Quotient.mk _ (algebraMap A E a)) =
      inc(p,D) (algebraMap (A ⧸ Ideal.span {t}) D (Ideal.Quotient.mk _ a)))
    (b : Module.Basis ι (A ⧸ Ideal.span {t}) D) (v : ι → E)
    (hv : ∀ i, e (Ideal.Quotient.mk _ (v i)) = inc(p,D) (b i)) :
    Function.Bijective (extend I (Finsupp.linearCombination A v)) := by
  subst s
  let σ := Ideal.Quotient.mk (Ideal.span {t})
  let π := e.toRingHom.comp (Ideal.Quotient.mk _)
  have he (x) : e (Ideal.Quotient.mk _ (Finsupp.linearCombination A v x)) =
      inc(p,D) (b.repr.symm (Finsupp.mapRange σ (map_zero σ) x)) :=
    combination_map σ π hc b v hv x
  refine bijective_extend hI (Submodule.fg_span (Set.toFinite _)) hIJ hk hf _ ?_ ?_
  · intro y
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
      (AdicCompletion.evalOneₐ (pI(p,D)) (e (Ideal.Quotient.mk _ y)))
    obtain ⟨x, hx⟩ := Finsupp.mapRange_surjective σ (map_zero σ) Ideal.Quotient.mk_surjective
      (b.repr z)
    refine ⟨x, (fibre_mem t e _).mpr ?_⟩
    rw [map_sub, map_sub, map_sub, he, eval_inc, hx, b.repr.symm_apply_apply, hz, sub_self]
  · intro x hx
    rw [fibre_mem t e, he, eval_inc, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
    obtain ⟨z, hz⟩ := hx
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (A ⧸ Ideal.span {t})] at hz
    have hy := congrArg b.repr hz
    rw [b.repr.apply_symm_apply, map_smul] at hy
    apply mem_finsupp_smul
    intro i
    apply lift_dvd
    rw [map_natCast]
    exact ⟨b.repr z i, DFunLike.congr_fun hy i⟩

end Fibre

end Masullo.ADII.Scholze.PComplete.ChRetraction
