module

public import Masullo.PartI.Chapter1.Envelopes.IntegralSpecialFibre
import Masullo.PartI.Chapter1.Completion.FactorialCompletionLimit
import Masullo.PartI.Chapter1.Envelopes.LocalEquationsAllOrders

/-! The rational truncation of `B⁺` and regularity of `h` on `B` in Complete Proposition
I.1.2.4.1, p. 34. -/

public section

namespace Masullo.ADII

open scoped TensorProduct
local notation "S" => Polynomial ℤ

universe u v
variable {P : Type u} [CommRing P] [Algebra S P] {R : Type v} [CommRing R] [Algebra S R]

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. The map from `P/h^a P` to `B⁺/h^a B⁺`
is an isomorphism after rationalization, as in Equation (I.1.2.4.2). -/
theorem Presentation.allOrders_rational_trunc (U : Presentation P R) (a : ℕ) :
    Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := CommAlgCat.of P (U.toAmbient.allOrders U.J)) (Algebra.ofId _ _) a).toRingHom) := by
  let B := U.toAmbient.Bf U.J
  let D := CommAlgCat.of P (U.toAmbient.allOrders U.J)
  let i := truncMap (T := CommAlgCat.of P P) (T' := B) (Algebra.ofId _ _) a
  let j := truncMap (T := B) (T' := D) (U.toAmbient.toAllOrders U.J) a
  let k := truncMap (T := CommAlgCat.of P P) (T' := D) (Algebra.ofId _ _) a
  have hcomp : j.toRingHom.comp i.toRingHom = k.toRingHom := by
    refine RingHom.ext fun x => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (reduction D a) ((U.toAmbient.toAllOrders U.J).commutes b)
  let e := RingEquiv.ofBijective j.toRingHom
    (U.toAmbient.toAllOrders_trunc_bijective U.J a)
  have hj : Function.Bijective (rationalMap j.toRingHom) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℤ] ℚ) e.toIntAlgEquiv).bijective
  change Function.Bijective (rationalMap k.toRingHom)
  rw [← hcomp]
  change Function.Bijective (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
    (j.toRingHom.toIntAlgHom.comp i.toRingHom.toIntAlgHom))
  rw [Algebra.TensorProduct.map_id_comp]
  exact hj.comp (U.envelope_rational_trunc a)

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Multiplication by `h` is injective on
the tensor product `B` of the prime-wise fraction algebras. -/
theorem Ambient.Bf_h_regular (L : Ambient P) (J : Ideal P) :
    Function.Injective (algebraMap P (L.Bf J) (algebraMap S P h) * ·) := by
  intro x y hxy
  apply L.toAllOrders_injective J
  apply L.allOrders_h_regular J
  simpa only [map_mul, AlgHom.commutes] using congrArg (L.toAllOrders J) hxy

-- Both clauses apply to the toric presentation of Example I.1.2.4.2 with nonzero truncations.
example : ∃ U : Setup (Polynomial S) S,
    U.ε Polynomial.X = -1 ∧
    Function.Injective
      (algebraMap (Polynomial S) (U.toAmbient.Bf U.toPresentation.J)
        (algebraMap S (Polynomial S) h) * ·) ∧
    ∀ a : ℕ, 1 ≤ a →
      Nontrivial (trunc (CommAlgCat.of (Polynomial S) (U.toAmbient.allOrders U.toPresentation.J)) a) ∧
      Function.Bijective (rationalMap (truncMap (T := CommAlgCat.of (Polynomial S) (Polynomial S))
        (T' := CommAlgCat.of (Polynomial S) (U.toAmbient.allOrders U.toPresentation.J))
        (Algebra.ofId _ _) a).toRingHom) := by
  obtain ⟨U, -, hε, -, -, -, -, -, -, -, -, -, ha⟩ := integralSpecialFibre_witness
  exact ⟨U, hε, U.toAmbient.Bf_h_regular U.toPresentation.J,
    fun a hpos => ⟨(ha a hpos).2, U.toPresentation.allOrders_rational_trunc a⟩⟩

end Masullo.ADII
