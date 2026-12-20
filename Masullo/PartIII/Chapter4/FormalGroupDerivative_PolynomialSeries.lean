module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_PrincipalQuotient
public import Masullo.PartIII.Chapter1.Principalizers.FramedComplex
public import StacksFrontier.RingTheory.DeRham.Complex
import Masullo.PartIII.Chapter4.FormalGroupDerivative_PolynomialSeries_Imports

/-! Polynomial series and their scalar quotients in Complete, (III.4.1.3.1), p. 308. -/

public section

noncomputable section

namespace Masullo.ADIII.FormalGroupDerivativeAux

open CategoryTheory CochainComplex.DerivedExtensionScalars HomologicalComplex NumberField
open scoped Pointwise TensorProduct ChangeOfRings

private theorem X_pow_dvd_of_dvd_mul {A : Type*} [CommRing A]
    (s : PowerSeries A) (hs : Function.Injective fun a : A ↦ s.constantCoeff * a)
    (n : ℕ) (f : PowerSeries A) (hf : PowerSeries.X ^ n ∣ s * f) :
    PowerSeries.X ^ n ∣ f := by
  induction n generalizing f with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    have hsf : PowerSeries.X ∣ s * f := (dvd_pow_self _ n.succ_ne_zero).trans hf
    have hc := PowerSeries.X_dvd_iff.mp hsf
    rw [map_mul] at hc
    have hf₀ : f.constantCoeff = 0 := hs (hc.trans (mul_zero _).symm)
    obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.mpr hf₀
    obtain ⟨z, hz⟩ := hf
    have hgz : s * g = PowerSeries.X ^ n * z := PowerSeries.X_mul_cancel (by
      rw [← mul_left_comm s, hz, pow_succ', mul_assoc])
    obtain ⟨q, hq⟩ := ih g ⟨z, hgz⟩
    exact ⟨q, by rw [hq, pow_succ', mul_assoc]⟩

section FrameDivisibility
open NumberField
universe u
variable {F : Type*} {H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {d : ℕ} {R : Type u} [CommRing R] [Algebra (𝓞 H) R]

private theorem series_family_div {B A ι : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (s : PowerSeries B)
    (hs : Function.Injective (fun a : A ↦ algebraMap B A s.constantCoeff * a))
    (n : ℕ) (a b : ι → PowerSeries A)
    (hab : s • a = (PowerSeries.X (R := B)) ^ n • b) :
    ∃ c : ι → PowerSeries A, a = (PowerSeries.X (R := B)) ^ n • c := by
  let g := PowerSeries.map (algebraMap B A)
  have hX : g (PowerSeries.X ^ n) = PowerSeries.X ^ n := by
    exact (map_pow g PowerSeries.X n).trans (congrArg (· ^ n) (PowerSeries.map_X (algebraMap B A)))
  have hc : (g s).constantCoeff = algebraMap B A s.constantCoeff := by
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply (g s)).symm.trans
      ((PowerSeries.coeff_map (algebraMap B A) 0 s).trans
        (congrArg (algebraMap B A) (PowerSeries.coeff_zero_eq_constantCoeff_apply s)))
  have hi : Function.Injective (fun x : A ↦ (g s).constantCoeff * x) := by
    rw [hc]
    exact hs
  have he (j : ι) : ∃ z, a j = PowerSeries.X ^ n * z := by
    have hj : g s * a j = g (PowerSeries.X ^ n) * b j := congrFun hab j
    rw [hX] at hj
    exact X_pow_dvd_of_dvd_mul (g s) hi n (a j) ⟨b j, hj⟩
  choose z hz using he
  refine ⟨z, funext fun j ↦ ?_⟩
  exact (hz j).trans (congrArg (· * z j) hX.symm)

/-- A scalar having regular constant coefficient can be cancelled modulo each power of the parameter on framed terms. -/
theorem framed_term_div
    {f : MvPolynomial (Fin d) (𝓞 H) →ₐ[𝓞 H] R} (t : FrameTaylor f)
    (s : PowerSeries (𝓞 H))
    (hs : Function.Injective (fun a : R ↦ algebraMap (𝓞 H) R s.constantCoeff * a))
    (i : ℤ) (n : ℕ) :
    let Y := ((M.framedComplex t).extend ComplexShape.embeddingUpNat).X i
    let I := Ideal.span {PowerSeries.X (R := 𝓞 H)}
    ∀ x : Y, s • x ∈ (I ^ n • ⊤ : Submodule (PowerSeries (𝓞 H)) Y) →
      x ∈ (I ^ n • ⊤ : Submodule (PowerSeries (𝓞 H)) Y) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    let e := ((M.framedComplex t).extendXIso ComplexShape.embeddingUpNat
      (i := k) rfl).toLinearEquiv
    intro Y I x hx
    obtain ⟨b, hb⟩ := (mem_principal_pow (PowerSeries.X (R := 𝓞 H)) n (s • x)).mp hx
    have he := congrArg e hb
    rw [map_smul, map_smul] at he
    obtain ⟨z, hz⟩ := series_family_div (ι := Fin k ↪o Fin d) s hs n (e x) (e b) he
    let y : (M.framedComplex t).X k := z
    refine (mem_principal_pow (PowerSeries.X (R := 𝓞 H)) n x).mpr ⟨e.symm y, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply y]
    exact hz
  · have h := ModuleCat.isZero_iff_subsingleton.mp ((M.framedComplex t).isZero_extend_X
      ComplexShape.embeddingUpNat i (fun k hk ↦ hi (hk ▸ Int.natCast_nonneg k)))
    intro Y I x _
    have h0 : x = 0 := h.elim _ _
    rw [h0]
    exact Submodule.zero_mem _

/-- The incoming differential at degree zero vanishes in the extension by zero. -/
theorem extend_f_zero {B : Type u} [CommRing B] (K : CochainComplex (ModuleCat.{u} B) ℕ) :
    ((K.extend ComplexShape.embeddingUpNat).sc 0).f = 0 := by
  have he : (ComplexShape.up ℤ).prev 0 = -1 :=
    (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (-1 : ℤ) 0 (by decide))
  have hz : CategoryTheory.Limits.IsZero
      ((K.extend ComplexShape.embeddingUpNat).X ((ComplexShape.up ℤ).prev 0)) := by
    rw [he]
    exact K.isZero_extend_X ComplexShape.embeddingUpNat (-1)
      (fun k hk ↦ by change (k : ℤ) = -1 at hk; omega)
  exact hz.eq_of_src _ _

end FrameDivisibility
section RestrictedQuotient

variable {B σ : Type*} [CommRing B]

/-- The power series of coefficients at a fixed polynomial monomial. -/
@[expose] def polynomialSeriesCoeff (m : σ →₀ ℕ)
    (a : PowerSeries (MvPolynomial σ B)) : PowerSeries B :=
  PowerSeries.mk fun k ↦ (PowerSeries.coeff k a).coeff m

private theorem polynomialSeriesCoeff_smul (m : σ →₀ ℕ)
    (s : PowerSeries B) (a : PowerSeries (MvPolynomial σ B)) :
    polynomialSeriesCoeff m (s • a) =
      s * polynomialSeriesCoeff m a := by
  apply PowerSeries.ext
  intro k
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply'']
  simp only [polynomialSeriesCoeff, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    PowerSeries.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.algebraMap_eq,
    MvPolynomial.coeff_C_mul]

/-- Divisibility of a series of polynomials is equivalent to divisibility of each monomial coefficient series when the constant coefficient is regular. -/
theorem smul_iff_forall_polynomialSeriesCoeff_dvd
    (s : PowerSeries B) (hs : Function.Injective fun a : B ↦ s.constantCoeff * a)
    (a : PowerSeries (MvPolynomial σ B)) :
    (∃ b : PowerSeries (MvPolynomial σ B), a = s • b) ↔
      ∀ m, s ∣ polynomialSeriesCoeff m a := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨b, rfl⟩ m
    exact ⟨_, polynomialSeriesCoeff_smul m s b⟩
  intro ha
  choose b hb using ha
  let support (k : ℕ) := (Finset.range (k + 1)).biUnion fun j ↦ (PowerSeries.coeff j a).support
  let z : PowerSeries (MvPolynomial σ B) := PowerSeries.mk fun k ↦
    ∑ m ∈ support k, MvPolynomial.monomial m (PowerSeries.coeff k (b m))
  have hz (m : σ →₀ ℕ) : polynomialSeriesCoeff m z = b m := by
    apply PowerSeries.ext
    intro k
    simp only [polynomialSeriesCoeff, z, PowerSeries.coeff_mk, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ support k
    · rw [Finset.sum_eq_single_of_mem m hm]
      · rw [ite_eq_left rfl]
      · intro j _ hj
        exact ite_eq_right hj
    · have ha₀ : PowerSeries.X ^ (k + 1) ∣ polynomialSeriesCoeff m a := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro j hj
        have hjm : m ∉ (PowerSeries.coeff j a).support :=
          fun h ↦ hm (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, h⟩)
        simpa only [polynomialSeriesCoeff, PowerSeries.coeff_mk, Finsupp.single_eq_same]
          using (MvPolynomial.notMem_support_iff.mp hjm)
      rw [hb] at ha₀
      have hb₀ := PowerSeries.X_pow_dvd_iff.mp
        (X_pow_dvd_of_dvd_mul s hs _ (b m) ha₀) k k.lt_succ_self
      rw [hb₀]
      apply Finset.sum_eq_zero
      intro j hj
      have hjm : j ≠ m := fun h ↦ hm (h ▸ hj)
      rw [ite_eq_right hjm]
  refine ⟨z, ?_⟩
  apply PowerSeries.ext
  intro k
  apply MvPolynomial.ext
  intro m
  have h := congrArg (PowerSeries.coeff k)
    ((hb m).trans ((congrArg (s * ·) (hz m).symm).trans
      (polynomialSeriesCoeff_smul m s z).symm))
  simpa only [polynomialSeriesCoeff, PowerSeries.coeff_mk] using h

end RestrictedQuotient

/-- A principal power-series quotient by a series with regular constant coefficient is parameter-adically complete. -/
theorem complete_mod_series {A : Type*} [CommRing A]
    (s : PowerSeries A) (hs : Function.Injective fun a : A ↦ s.constantCoeff * a) :
    IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {s}) PowerSeries.X})
      (PowerSeries A ⧸ Ideal.span {s}) := by
  have h := IsAdicComplete.quotient_span_singleton
    (I := Ideal.span {PowerSeries.X (R := A)}) (ξ := s)
    (fun n x hx ↦ by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
      exact X_pow_dvd_of_dvd_mul s hs n x hx)
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

section PolynomialZero

universe u
variable {B A : Type u} [CommRing B] [CommRing A] (b : B →+* A)

private def extendPolyIso (d : ℕ) :
    (ModuleCat.extendScalars.{u,u,u} b).obj (ModuleCat.of B (MvPolynomial (Fin d) B)) ≅
      ModuleCat.of A (MvPolynomial (Fin d) A) := by
  let : Algebra B A := b.toAlgebra
  exact (MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) B A).toLinearEquiv.toModuleIso

/-- Degree zero of the scalar-extended polynomial de Rham complex is the polynomial module over the range ring. -/
def polynomialDegreeZeroIso (d : ℕ) :
    (ModuleCat.extendScalars.{u,u,u} b).obj
        ((KaehlerDifferential.deRhamComplex B (MvPolynomial (Fin d) B)).X 0) ≅
      ModuleCat.of A (MvPolynomial (Fin d) A) :=
  let P := MvPolynomial (Fin d) B
  (ModuleCat.extendScalars.{u,u,u} b).mapIso
    (((exteriorPower.zeroEquiv P (KaehlerDifferential B P)).restrictScalars B).toModuleIso) ≪≫
    extendPolyIso b d

/-- The degree-zero scalar-extension identification on the adjunction unit. -/
theorem polynomialDegreeZeroIso_tmul (d : ℕ)
    (x : (KaehlerDifferential.deRhamComplex B (MvPolynomial (Fin d) B)).X 0) :
    (polynomialDegreeZeroIso b d).hom ((1 : A) ⊗ₜ[B,b] x) =
      MvPolynomial.map b (exteriorPower.zeroEquiv (MvPolynomial (Fin d) B)
        (KaehlerDifferential B (MvPolynomial (Fin d) B)) x) := by
  let : Algebra B A := b.toAlgebra
  change MvPolynomial.algebraTensorAlgEquiv B A ((1 : A) ⊗ₜ[B]
    (exteriorPower.zeroEquiv (MvPolynomial (Fin d) B)
      (KaehlerDifferential B (MvPolynomial (Fin d) B)) x)) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rfl

end PolynomialZero
section ClosedPolynomial

universe u
variable {B : Type u} [CommRing B] (h₀ : B)
local notation "J" => Ideal.span (Singleton.singleton h₀ : Set B)
local notation "A" => B ⧸ J
local notation "q₀" => Ideal.Quotient.mk J

/-- The unit onto a principal quotient module is surjective. -/
theorem polyQuotientUnit_surj (N : ModuleCat.{u} B) :
    Function.Surjective (fun x : N ↦ (1 : A) ⊗ₜ[B,q₀] x) := (fibre_unit_exact q₀ h₀ Ideal.Quotient.mk_surjective Ideal.mk_ker N).2

private theorem polyQuotientUnit_eq_zero (N : ModuleCat.{u} B) (y : N) :
    ((1 : A) ⊗ₜ[B,q₀] y) = 0 ↔ ∃ z : N, y = h₀ • z := by
  rw [← ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
  exact ((fibre_unit_exact q₀ h₀ Ideal.Quotient.mk_surjective Ideal.mk_ker N).1 y).trans
    ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩⟩

/-- A zero cycle of the scalar-extended polynomial de Rham complex has all partial derivatives zero in the quotient polynomial algebra. -/
theorem quotientPolynomial_closed (d : ℕ) (x :
    (ModuleCat.extendScalars.{u,u,u} q₀).obj
      ((KaehlerDifferential.deRhamComplex B (MvPolynomial (Fin d) B)).X 0))
    (hx : (ModuleCat.extendScalars.{u,u,u} q₀).map
      ((KaehlerDifferential.deRhamComplex B (MvPolynomial (Fin d) B)).d 0 1) x = 0)
    (i : Fin d) :
    MvPolynomial.pderiv i ((polynomialDegreeZeroIso q₀ d).hom x) = 0 := by
  let P := MvPolynomial (Fin d) B
  let K := KaehlerDifferential.deRhamComplex B P
  obtain ⟨y, hy⟩ := polyQuotientUnit_surj h₀ (K.X 0) x
  change ((1 : A) ⊗ₜ[B,q₀] y) = x at hy
  have hdy : (1 : A) ⊗ₜ[B,q₀] (K.d 0 1 y) = 0 := by
    exact (ModuleCat.ExtendScalars.map_tmul q₀ (K.d 0 1) 1 y).symm.trans
      ((congrArg ((ModuleCat.extendScalars.{u,u,u} q₀).map (K.d 0 1)).hom hy).trans hx)
  obtain ⟨z, hz⟩ := (polyQuotientUnit_eq_zero h₀ (K.X 1) _).mp hdy
  let e := exteriorPower.zeroEquiv P (KaehlerDifferential B P)
  let e₁ := exteriorPower.oneEquiv P (KaehlerDifferential B P)
  let l : (K.X 1) →ₗ[B] P :=
    (((Finsupp.lapply i).comp (KaehlerDifferential.mvPolynomialBasis B (Fin d)).repr.toLinearMap).comp
      e₁.toLinearMap).restrictScalars B
  have hD : l (K.d 0 1 y) = MvPolynomial.pderiv i (e y) := by
    change (KaehlerDifferential.mvPolynomialBasis B (Fin d)).repr (e₁ (K.d 0 1 y)) i = _
    erw [KaehlerDifferential.deRhamComplex_d, KaehlerDifferential.oneEquiv_deRhamDifferential_zero,
      KaehlerDifferential.mvPolynomialBasis_repr_apply]
  have hq : q₀ h₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  erw [← hy, polynomialDegreeZeroIso_tmul, MvPolynomial.pderiv_map, ← hD, hz, map_smul,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C, hq, map_zero, zero_mul]

/-- The class of the pth power of the variable is closed after quotienting by p. -/
theorem quotientPolynomial_pow_cycle (p : ℕ) (hh : h₀ = (p : B)) :
    let P := MvPolynomial (Fin 1) B
    let K := KaehlerDifferential.deRhamComplex B P
    let x := (polynomialDegreeZeroIso q₀ 1).inv (MvPolynomial.X 0 ^ p)
    (ModuleCat.extendScalars.{u,u,u} q₀).map (K.d 0 1) x = 0 := by
  let P := MvPolynomial (Fin 1) B
  let K := KaehlerDifferential.deRhamComplex B P
  let e := exteriorPower.zeroEquiv P (KaehlerDifferential B P)
  let e₁ := exteriorPower.oneEquiv P (KaehlerDifferential B P)
  let f : P := MvPolynomial.X 0
  let y : K.X 0 := e.symm (f ^ p)
  have hy : (polynomialDegreeZeroIso q₀ 1).hom ((1 : A) ⊗ₜ[B,q₀] y) = MvPolynomial.X 0 ^ p := by
    rw [polynomialDegreeZeroIso_tmul, show e y = f ^ p from e.apply_symm_apply _, map_pow,
      MvPolynomial.map_X]
  have h : (polynomialDegreeZeroIso q₀ 1).inv (MvPolynomial.X 0 ^ p) =
      ((1 : A) ⊗ₜ[B,q₀] y) := by
    rw [← hy]
    exact (polynomialDegreeZeroIso q₀ 1).toLinearEquiv.symm_apply_apply _
  have hd : K.d 0 1 y = h₀ • e₁.symm (f ^ (p - 1) • KaehlerDifferential.D B P f) := by
    apply e₁.injective
    erw [KaehlerDifferential.deRhamComplex_d, KaehlerDifferential.oneEquiv_deRhamDifferential_zero,
      show e y = f ^ p from e.apply_symm_apply _, Derivation.leibniz_pow]
    rw [show h₀ • (e₁.symm (f ^ (p - 1) • KaehlerDifferential.D B P f)) =
      (algebraMap B P h₀) • (e₁.symm (f ^ (p - 1) • KaehlerDifferential.D B P f)) from
        (IsScalarTower.algebraMap_smul P _ _).symm, map_smul, e₁.apply_symm_apply,
      hh, map_natCast, Nat.cast_smul_eq_nsmul]
  dsimp only
  erw [h, ModuleCat.ExtendScalars.map_tmul]
  exact (polyQuotientUnit_eq_zero h₀ (K.X 1) _).mpr ⟨_, hd⟩

end ClosedPolynomial

end Masullo.ADIII.FormalGroupDerivativeAux
