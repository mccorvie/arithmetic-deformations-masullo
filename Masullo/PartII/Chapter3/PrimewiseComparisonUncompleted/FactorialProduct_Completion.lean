module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Rings

/-!
# Completion detected at finite levels

Paper: Complete II.3.7.1.1–2, pp. 201–203. Identify a ring as the joint
completion of the factorial ring by the kernel and image of the canonical
map at every precision. Keep track of the unit of completion.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct

open AdicCompletion
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

private theorem descend (I : Ideal S) {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I S) :
    Ideal.Quotient.factorPow I h (evalₐ I n x) = evalₐ I m x := by
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I S x
  rw [evalₐ_mk, evalₐ_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I h x

/-- A map presenting all the quotients induces an equivalence with
the adic completion of its source, over the prescribed map. -/
theorem completion_equiv (K : Ideal R) (I : Ideal S) (t : R →+* AdicCompletion I S)
    (hk : ∀ n, RingHom.ker ((evalₐ I n).toRingHom.comp t) = K ^ n)
    (hs : ∀ n, Function.Surjective ((evalₐ I n).toRingHom.comp t)) :
    ∃ e : AdicCompletion K R ≃+* AdicCompletion I S,
      (∀ x, e (algebraMap R _ x) = t x) ∧
      ∀ n z x, evalₐ K n z = Ideal.Quotient.mk (K ^ n) x →
        evalₐ I n (e z) = evalₐ I n (t x) := by
  let b (n : ℕ) : R ⧸ K ^ n ≃+* S ⧸ I ^ n :=
    (Ideal.quotEquivOfEq (hk n).symm).trans (RingHom.quotientKerEquivOfSurjective (hs n))
  have hb (n : ℕ) (x : R) : b n (Ideal.Quotient.mk _ x) = evalₐ I n (t x) := by
    change (RingHom.quotientKerEquivOfSurjective (hs n))
      (Ideal.quotEquivOfEq (hk n).symm (Ideal.Quotient.mk _ x)) = _
    rw [Ideal.quotEquivOfEq_mk]
    exact RingHom.quotientKerEquivOfSurjective_apply_mk (hs n) x
  have hmn {m n : ℕ} (h : m ≤ n) (x : R ⧸ K ^ n) :
      Ideal.Quotient.factorPow I h (b n x) = b m (Ideal.Quotient.factorPow K h x) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hb, descend]
    exact (hb m x).symm
  let a : AdicCompletion K R →+* AdicCompletion I S :=
    liftRingHom I (fun n => (b n).toRingHom.comp (evalₐ K n).toRingHom)
      (fun {m n} h => RingHom.ext fun x => (hmn h _).trans (congrArg (b m) (descend K h x)))
  have ha (n) (x) : evalₐ I n (a x) = b n (evalₐ K n x) :=
    evalₐ_liftRingHom _ _ _ _ _
  let c : AdicCompletion I S →+* AdicCompletion K R :=
    liftRingHom K (fun n => (b n).symm.toRingHom.comp (evalₐ I n).toRingHom)
      (fun {m n} h => RingHom.ext fun x => by
        apply (b m).injective
        change b m (Ideal.Quotient.factorPow K h ((b n).symm (evalₐ I n x))) =
          b m ((b m).symm (evalₐ I m x))
        rw [← hmn h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, descend])
  have hc (n) (x) : evalₐ K n (c x) = (b n).symm (evalₐ I n x) :=
    evalₐ_liftRingHom _ _ _ _ _
  have hi : Function.Bijective a := by
    constructor
    · intro x y e
      apply ext_evalₐ
      intro n
      apply (b n).injective
      rw [← ha, ← ha, e]
    · intro x
      refine ⟨c x, ext_evalₐ fun n => ?_⟩
      rw [ha, hc, RingEquiv.apply_symm_apply]
  refine ⟨RingEquiv.ofBijective a hi, fun x => ext_evalₐ fun n => ?_, fun n z x hz => ?_⟩
  · change evalₐ I n (a (algebraMap R _ x)) = _
    exact (ha _ _).trans ((congrArg (b n) (evalₐ_of K n x)).trans (hb n x))
  · exact (ha n z).trans ((congrArg (b n) hz).trans (hb n x))

end Masullo.ADIV.PrimewiseComparisonUncompleted.FactorialProduct
