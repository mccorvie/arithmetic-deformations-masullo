module

public import Masullo.PartI.Chapter2.Globalisation.EnvelopeFiltrations

/-! # Jackson differentiation in the common cyclotomic localization

Complete, Lemma I.1.5.1.1, pp. 40–41, and Theorem I.2.3.5.1, p. 69.
Multiplication identifies the derivative on the tensor product `B` with the Jackson
difference on its image `F`. Both sit in the localization used to define `B⁺`.
Adjoining the mixed-order Adams fractions to this image gives `B⁺`. -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open Masullo.ADII Masullo.ADII.Scholze.RelativeNerve

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

/-- The substitution `σ_i : X_i ↦ q X_i` preserves the cyclotomic denominators. -/
theorem adamsDenoms_le_shift (i : Fin e) :
    adamsDenoms P[e] ≤ (adamsDenoms P[e]).comap (jacksonShift i).toRingHom.toMonoidHom := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  exact Submonoid.subset_closure ⟨m, hm, (jacksonShift i).commutes _⟩

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The substitution `σ_i : X_i ↦ q X_i` on the common
localization `P[1/t_m : m > 1]`. -/
@[expose] def shiftAdams (i : Fin e) : Localization (adamsDenoms P[e]) →+* Localization (adamsDenoms P[e]) :=
  IsLocalization.map _ (jacksonShift i).toRingHom (adamsDenoms_le_shift i)

/-- Paper: Complete §I.1.5.1, p. 40. The image of the Jackson denominator `h X_i` in
the localization at the cyclotomic polynomials. -/
@[expose] def k (i : Fin e) : Localization (adamsDenoms P[e]) :=
  algebraMap P[e] _ (MvPolynomial.C h * MvPolynomial.X i)

section

private theorem k_regular (i : Fin e) : IsRegular (k i) := by
  have hh : h ≠ 0 := by
    simpa only [h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hX : MvPolynomial.C h * (MvPolynomial.X i : P[e]) ≠ 0 :=
    mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero i)
  exact isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap (adamsDenoms P[e]) (Localization (adamsDenoms P[e]))
      (mem_nonZeroDivisors_of_ne_zero hX))

private theorem denominator_scalar {s : P[e]} (hs : s ∈ adamsDenoms P[e]) :
    ∃ a : S, algebraMap S P[e] a = s := by
  have hle : adamsDenoms P[e] ≤ MonoidHom.mrange (algebraMap S P[e]) := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨m, -, rfl⟩
    exact ⟨Polynomial.cyclotomic m ℤ, rfl⟩
  exact hle hs

private theorem shiftAdams_algebraMap (i : Fin e) (x : P[e]) :
    shiftAdams i (algebraMap P[e] _ x) = algebraMap P[e] _ (jacksonShift i x) :=
  IsLocalization.map_eq (g := (jacksonShift i).toRingHom) (adamsDenoms_le_shift i) x

end

attribute [local instance] jacksonBase in
/-- Paper: Complete Lemma I.1.5.1.1 (proof), p. 41. After multiplication into the common
localization, the derivative on the tensor product satisfies the Jackson difference equation. -/
theorem incl_derivative (i : Fin e) (b : U.toAmbient.Bf U.J) :
    k i * inclF U (toF U (fractionPartial U i b)) =
      shiftAdams i (inclF U (toF U b)) - inclF U (toF U b) := by
  obtain ⟨s, hs, x, hx⟩ := exists_clear U b
  obtain ⟨a, rfl⟩ := denominator_scalar hs
  -- Differentiate the cleared equation a · b = x using S-linearity.
  have hd : algebraMap P[e] (U.toAmbient.Bf U.J) (algebraMap S P[e] a) * fractionPartial U i b =
      algebraMap P[e] _ (jacksonPolynomial i x) := by
    rw [← fractionPartial_coeff, ← hx, ← Algebra.smul_def, ← Algebra.smul_def]
    exact (map_smul (fractionPartial U i) a b).symm
  -- In the localization, the shift fixes a and multiplication by a is invertible.
  have hx' := congrArg (U.toAmbient.multiplication U.J) hx
  have hd' := congrArg (U.toAmbient.multiplication U.J) hd
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at hx' hd'
  have hσ := congrArg (shiftAdams i) hx'
  rw [map_mul, shiftAdams_algebraMap, AlgHom.commutes, shiftAdams_algebraMap] at hσ
  rw [inclF_toF, inclF_toF]
  apply (IsLocalization.map_units (Localization (adamsDenoms P[e])) ⟨_, hs⟩).mul_left_cancel
  rw [mul_left_comm, hd', mul_sub, hσ, hx', ← map_sub, ← jacksonPolynomial_difference]
  exact (map_mul (algebraMap P[e] _) _ _).symm

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The Jackson operator `∂_{q,i}` of the common
localization preserves `F`: for `z` in `F` there is exactly one `w` in `F` with
`h X_i w = σ_i(z) − z`. -/
theorem existsUnique_partialF (i : Fin e) (z : FV U) : ∃! w : FV U,
    algebraMap P[e] _ (MvPolynomial.C h * MvPolynomial.X i) * inclF U w =
      shiftAdams i (inclF U z) - inclF U z := by
  obtain ⟨b, rfl⟩ := (toF_bijective U).surjective z
  refine ⟨toF U (fractionPartial U i b), incl_derivative U i b, fun w hw => inclF_injective U ?_⟩
  exact (k_regular i).left (hw.trans (incl_derivative U i b).symm)

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The Jackson operator `∂_{q,i}` on `F`. -/
@[expose] def partialF (i : Fin e) (z : FV U) : FV U := (existsUnique_partialF U i z).exists.choose

theorem partialF_spec (i : Fin e) (z : FV U) :
    algebraMap P[e] _ (MvPolynomial.C h * MvPolynomial.X i) * inclF U (partialF U i z) =
      shiftAdams i (inclF U z) - inclF U z :=
  (existsUnique_partialF U i z).exists.choose_spec

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The Jackson operators on the polynomial
presentations agree in the two descriptions of the envelope. -/
theorem toF_fractionPartial (i : Fin e) (b : U.toAmbient.Bf U.J) :
    toF U (fractionPartial U i b) = partialF U i (toF U b) := by
  exact (existsUnique_partialF U i (toF U b)).unique (incl_derivative U i b)
    (partialF_spec U i (toF U b))

end Masullo.Complete.Globalisation
