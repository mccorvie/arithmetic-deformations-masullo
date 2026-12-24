module

public import Masullo.PartIII.Chapter4.FormalGroupDerivative_PrimeComparison
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.PartIII.Chapter4.FormalGroupDerivative_RegularCoordinate_Imports

/-! Regularity on a prime-completed framed coefficient module. -/

noncomputable section
namespace Masullo.ADIII.FormalGroupDerivativeAux
open CategoryTheory NumberField
open scoped Pointwise
universe u

variable {B R : Type u} [CommRing B] [CommRing R] [Algebra B R]
local notation "PS" => PowerSeries B
local notation "z" => PowerSeries.X (R := B)
local notation "V" => ModuleCat.of (PowerSeries B) (PowerSeries R)

private theorem series_mem_pow (n : ℕ) (x : PowerSeries R) :
    x ∈ (Ideal.span {z} ^ n • ⊤ : Submodule (PS) (PowerSeries R)) ↔
    ∀ j < n, PowerSeries.coeff j x = 0 := by
  rw [mem_principal_pow, ← PowerSeries.X_pow_dvd_iff]
  change (∃ y, x = PowerSeries.map (algebraMap B R) (z^n) * y) ↔ _
  rw [map_pow,PowerSeries.map_X]
  rfl

/-- Integer regularity on coefficients implies the lattice conditions for
formal series, including regularity modulo each parameter power. -/
public theorem series_lattice (hR : ∀ n : ℕ, n ≠ 0 → IsSMulRegular R (n : R)) :
    ComparisonLattice z (V) := by
  constructor
  · change IsAdicComplete (Ideal.span {z}) (PowerSeries R)
    rw [← IsAdicComplete.map_algebraMap_iff (S := PowerSeries R), Ideal.map_span,
      Set.image_singleton]
    have hx : algebraMap (PS) (PowerSeries R) z = PowerSeries.X := PowerSeries.map_X _
    rw [hx]
    infer_instance
  · intro x y h
    change PowerSeries.map (algebraMap B R) z * x = PowerSeries.map (algebraMap B R) z * y at h
    rw [PowerSeries.map_X] at h
    exact PowerSeries.X_mul_cancel h
  · intro n m hm
    change IsSMulRegular (PowerSeries R ⧸ (Ideal.span {z} ^ n • ⊤ :
      Submodule (PS) (PowerSeries R))) (m : PS)
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro x hx
    rw [series_mem_pow] at hx ⊢
    intro j hj
    apply (hR m hm).right_eq_zero_of_smul
    have h := hx j hj
    rw [Nat.cast_smul_eq_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul R] at h
    exact h

private theorem map_injective {S : Type u} [CommRing S] {A : ModuleCat.{u} S}
    (p : {p : ℕ // p.Prime}) (u : A ⟶ A)
    (h : ∀ n : ℕ, ∀ x : A, ∀ y : A, u x = (p.val : S)^n • y → ∃ w, x = (p.val : S)^n • w) :
    Function.Injective (((primeFunctor S p).map u).hom) := by
  let J := Ideal.span {(p.val : S)}
  have he (n : ℕ) : Function.Injective (u.hom.reduceModIdeal (J^n)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero,mem_principal_pow] at hx
    rw [Submodule.Quotient.mk_eq_zero,mem_principal_pow]
    obtain ⟨y,hy⟩ := hx
    exact h n a y hy
  intro x y hxy
  apply AdicCompletion.ext
  intro n
  apply he n
  exact congrArg (fun a : AdicCompletion J A ↦ a.val n) hxy

section Chart
variable [IsDomain B] [CharZero B] {d : ℕ} {f : MvPolynomial (Fin d) B →ₐ[B] R}

private theorem chart_reg (hf : f.toRingHom.Etale) (i : Fin d) (m : ℕ) (hm : m ≠ 0)
    (x y : R) (h : f (MvPolynomial.X i) * x = (m : R) * y) : ∃ w, x = (m : R)*w := by
  let P := MvPolynomial (Fin d) B
  let : Algebra P R := f.toRingHom.toAlgebra
  have : Module.Flat P R := (RingHom.Etale.iff_flat_and_formallyUnramified.mp hf).1
  have hr : RingTheory.Sequence.IsWeaklyRegular P [(m : P),MvPolynomial.X i] := by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨(IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hm)).left, ?_⟩
    rw [TauCeti.isSMulRegular_quotSMulTop_iff]
    intro a b he
    have hd : MvPolynomial.C (m : B) ∣ a := by
      apply (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mpr
      intro j
      rw [← MvPolynomial.coeff_X_mul j i a]
      apply (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp
      rw [map_natCast]
      exact ⟨b,he.symm⟩
    rw [map_natCast] at hd
    obtain ⟨w,hw⟩ := hd
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w,Submodule.mem_top,hw.symm⟩
  have hr' := hr.of_flat (S := R)
  rw [List.map_cons, List.map_singleton, map_natCast, RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hr'
  have he := TauCeti.isSMulRegular_quotSMulTop_iff.mp hr'.2 x y h.symm
  obtain ⟨w,_,hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp he
  exact ⟨w,hw.symm⟩

/-- In an étale chart each coordinate remains regular modulo all prime
powers. This lets us cancel its action on completed series. -/
public theorem regular_chart_map (hf : f.toRingHom.Etale) (p : {p : ℕ // p.Prime}) (i : Fin d)
    (u : (V) ⟶ (V)) (hu : ∀ (x : PowerSeries R) (k : ℕ),
      PowerSeries.coeff k (u x) = f (MvPolynomial.X i) * PowerSeries.coeff k x) :
    IsLeftRegular ((primeFunctor (PS) p).map u).hom := by
  have he : Function.Injective ((primeFunctor (PS) p).map u).hom := by
    apply map_injective
    intro n x y hx
    rw [← Nat.cast_pow] at hx ⊢
    have hm (k : ℕ) : f (MvPolynomial.X i) * PowerSeries.coeff k x =
        ((p.val^n : ℕ) : R) * PowerSeries.coeff k y := by
      have h := congrArg (PowerSeries.coeff k) hx
      rw [hu, Nat.cast_smul_eq_nsmul,map_nsmul,nsmul_eq_mul] at h
      exact h
    choose w hw using fun k ↦ chart_reg (f := f) hf i _ (pow_ne_zero n p.property.ne_zero) _ _ (hm k)
    refine ⟨PowerSeries.mk w,PowerSeries.ext fun k ↦ ?_⟩
    rw [Nat.cast_smul_eq_nsmul,map_nsmul,nsmul_eq_mul,PowerSeries.coeff_mk,hw]
  intro a b h
  exact LinearMap.ext fun x ↦ he (LinearMap.congr_fun h x)

end Chart

end Masullo.ADIII.FormalGroupDerivativeAux
