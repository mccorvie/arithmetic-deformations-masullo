module

public import Masullo.PartI.Chapter1.Envelopes.IntegralSpecialFibre
import Masullo.PartI.Chapter3.HodgeTate.EnlargedCompletionsWaveExact_Imports

/-! The inclusion, rational finite quotients and regularity of the uncompleted Adams
algebra of all orders in Complete Proposition I.1.2.4.1. -/

public section
noncomputable section

namespace Masullo.ADII

open CategoryTheory
open scoped TensorProduct

local notation "S" => Polynomial ℤ

universe u v
variable {P : Type u} [CommRing P] [Algebra S P]
variable {R : Type v} [CommRing R] [Algebra S R]

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Clause c1. The inclusion
`B ⊂ B⁺` induces an isomorphism modulo every positive power of `h`. -/
theorem Setup.toAllOrders_trunc_isIso (U : Setup P R) (a : ℕ) (_ha : 1 ≤ a) :
    IsIso (CommAlgCat.ofHom (truncMap (T := U.toAmbient.Bf U.toPresentation.J)
      (T' := CommAlgCat.of P (U.toAmbient.allOrders U.toPresentation.J))
      (U.toAmbient.toAllOrders U.toPresentation.J) a)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (U.toAmbient.toAllOrders_trunc_bijective U.toPresentation.J a)

section RationalComparison

private theorem sw344_09_rationalMap_comp {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
    (f : A →+* B) (g : B →+* D) :
    rationalMap (g.comp f) = (rationalMap g).comp (rationalMap f) := by
  apply Algebra.TensorProduct.ext'
  intro r x
  simp only [rationalMap, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.id_apply,
    RingHom.toIntAlgHom_apply, RingHom.comp_apply]

private theorem sw344_09_isIso_of_bijective {K : Type*} {A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : Function.Bijective f) :
    IsIso (CommAlgCat.ofHom f) :=
  (CommAlgCat.isoMk (AlgEquiv.ofBijective f hf)).isIso_hom

end RationalComparison

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Clause c5. After rationalizing,
the coefficient map from `P/h^a P` to `B⁺/h^a B⁺` is an isomorphism for every `a ≥ 1`. -/
theorem Setup.allOrders_rational_trunc_isIso (U : Setup P R) (a : ℕ) (_ha : 1 ≤ a) :
    IsIso (CommAlgCat.ofHom (rationalMap (truncMap (T := CommAlgCat.of P P)
      (T' := CommAlgCat.of P (U.toAmbient.allOrders U.toPresentation.J))
      (Algebra.ofId _ _) a).toRingHom)) := by
  apply sw344_09_isIso_of_bijective
  let B := U.toAmbient.Bf U.toPresentation.J
  let D := CommAlgCat.of P (U.toAmbient.allOrders U.toPresentation.J)
  let f := truncMap (T := CommAlgCat.of P P) (T' := B) (Algebra.ofId _ _) a
  let g := truncMap (T := B) (T' := D) (U.toAmbient.toAllOrders U.toPresentation.J) a
  let k := truncMap (T := CommAlgCat.of P P) (T' := D) (Algebra.ofId _ _) a
  have hgf : g.toRingHom.comp f.toRingHom = k.toRingHom := by
    refine RingHom.ext fun x => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (reduction D a) ((U.toAmbient.toAllOrders U.toPresentation.J).commutes b)
  let e := AlgEquiv.ofBijective g (U.toAmbient.toAllOrders_trunc_bijective U.toPresentation.J a)
  let eℚ := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℤ] ℚ) e.toRingEquiv.toIntAlgEquiv
  change Function.Bijective (rationalMap k.toRingHom)
  rw [← hgf, sw344_09_rationalMap_comp]
  exact eℚ.bijective.comp (U.toPresentation.Bf_rational_trunc a)

/-- Paper: Complete Proposition I.1.2.4.1, p. 34. Clause c7.
Multiplication by `h` is injective on `B⁺`. -/
theorem Setup.allOrders_mul_h_injective (U : Setup P R) :
    Function.Injective
      (algebraMap P (U.toAmbient.allOrders U.toPresentation.J) (algebraMap S P h) * ·) :=
  U.toAmbient.allOrders_h_regular U.toPresentation.J

section Witness

local notation "P₁" => Polynomial S

private theorem sw344_09_rational_coefficients_nontrivial (U : Setup P₁ S) {a : ℕ} (ha : 1 ≤ a) :
    Nontrivial (ℚ ⊗[ℤ] trunc (CommAlgCat.of P₁ P₁) a) := by
  let f : P₁ →+* ℚ :=
    (Int.castRingHom ℚ).comp ((Polynomial.evalRingHom 1).comp U.ε.toRingHom)
  have hh : f (algebraMap S P₁ h) = 0 := by
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
      Algebra.algebraMap_self_apply, Polynomial.coe_evalRingHom, h, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  let g : trunc (CommAlgCat.of P₁ P₁) a →+* ℚ :=
    Ideal.Quotient.lift (level (algebraMap S P₁ h) a) f (by
      intro x hx
      rw [level, Ideal.span_singleton_pow] at hx
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, map_pow, hh, zero_pow (by omega), zero_mul])
  exact (g.toIntAlgHom.liftEquiv ℤ ℚ (trunc (CommAlgCat.of P₁ P₁) a) ℚ).toRingHom.domain_nontrivial

/-- The presentation `S[T] → S` given by `T ↦ -1` has one relatively regular equation.
The mixed-order fraction at six lies outside `B`, the element `h` is nonzero in `B⁺`,
and the integral and rational quotients in the two comparisons are nonzero. -/
theorem enlargedCompletionsWaveExact_witness :
    ∃ U : Setup P₁ S, U.indices = Set.Iio 1 ∧ U.ε Polynomial.X = -1 ∧
      (∀ s, U.x s = Polynomial.X + 1) ∧
      (∃ z : U.toAmbient.allOrders U.toPresentation.J,
        (z : Localization (adamsDenoms P₁)) =
          U.toAmbient.adamsFraction (Polynomial.X + 1) (m := 6) (by norm_num) ∧
        z ∉ Set.range (U.toAmbient.toAllOrders U.toPresentation.J)) ∧
      algebraMap P₁ (U.toAmbient.allOrders U.toPresentation.J) (algebraMap S P₁ h) ≠ 0 ∧
      ∀ a : ℕ, 1 ≤ a →
        Nontrivial (trunc (U.toAmbient.Bf U.toPresentation.J) a) ∧
        Nontrivial (trunc (CommAlgCat.of P₁ (U.toAmbient.allOrders U.toPresentation.J)) a) ∧
        Nontrivial (ℚ ⊗[ℤ] trunc (CommAlgCat.of P₁ P₁) a) ∧
        Nontrivial (ℚ ⊗[ℤ] trunc (CommAlgCat.of P₁ (U.toAmbient.allOrders U.toPresentation.J)) a) := by
  obtain ⟨U, hi, hε, hxs, -, z, hz, hnot, -, -, -, -, hnt⟩ := integralSpecialFibre_witness
  refine ⟨U, hi, hε, hxs, ⟨z, hz, hnot⟩, ?_, fun a ha => ?_⟩
  · have hh : h ≠ 0 := by
      simpa only [h, map_one] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
    intro hzero
    have hzero' := congrArg (U.toAmbient.allOrders U.toPresentation.J).val hzero
    rw [AlgHom.commutes, map_zero] at hzero'
    apply hh
    apply Polynomial.C_injective
    rw [map_zero]
    apply U.toAmbient.algebraMap_adams_injective
    rw [map_zero]
    exact hzero'
  · let D := CommAlgCat.of P₁ (U.toAmbient.allOrders U.toPresentation.J)
    let f := rationalMap (truncMap (T := CommAlgCat.of P₁ P₁) (T' := D)
      (Algebra.ofId _ _) a).toRingHom
    have hsource : Nontrivial (ℚ ⊗[ℤ] trunc (CommAlgCat.of P₁ P₁) a) :=
      sw344_09_rational_coefficients_nontrivial U ha
    have hf : IsIso (CommAlgCat.ofHom f) := U.allOrders_rational_trunc_isIso a ha
    have hinj := (ConcreteCategory.bijective_of_isIso (CommAlgCat.ofHom f)).injective
    exact ⟨(hnt a ha).1, (hnt a ha).2, hsource, hinj.nontrivial⟩

end Witness

end Masullo.ADII
