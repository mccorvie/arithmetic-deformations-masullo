module

public import Masullo.PartI.Chapter3.Absolute.ParameterChange.OrdersWaveExact

public section
namespace Masullo.ADII.Scholze.Parameter

/-- Paper: Complete Proposition I.3.5.2.1, p. 100, clause c2.
Reduction from (p,h)ⁿ to (p,h)ᵐ on the factorial Habiro envelope commutes with
Frobenius. This is the compatibility in printed Lemma I.3.5.2.1(i), pp. 99–100. -/
theorem factorialFrobeniusMod_factor {ι R : Type*} [CommRing R] [Algebra (Polynomial ℤ) R]
    (U : Presentation (MvPolynomial ι (Polynomial ℤ)) R) (hU : U.IsEnvelopePresentation)
    (p : Nat.Primes) {m n : ℕ+} (hmn : m ≤ n) :
    let I : Ideal U.factorialHabiroEnvelope :=
      Ideal.span {(p.val : U.factorialHabiroEnvelope), U.toFactorialHabiroEnvelope (parameter (U.Bf U.J))}
    let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) hmn)
    f.comp (factorialFrobeniusMod U hU p n) = (factorialFrobeniusMod U hU p m).comp f := by
  intro I f
  apply RingHom.ext
  intro y
  obtain ⟨x, rfl⟩ := factorialQuotient_includeFraction_surjective U hU p n y
  exact (congrArg f (factorialFrobeniusMod_include U hU p n x)).trans
    (factorialFrobeniusMod_include U hU p m x).symm

end Masullo.ADII.Scholze.Parameter
