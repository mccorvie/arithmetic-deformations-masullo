module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerTorusTower
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Frobenius_Imports

/-!
# Relative Frobenius on étale charts

The affine argument works even for the zero ring. The relative Frobenius
is étale, and the reduction in the opposite direction makes both composites
absolute Frobenius. The diagonal is thus both nilpotent and open and closed.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleKummerTower

open KummerTorus Ideal TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]

section Diagonal

private theorem diagonal [Algebra A B] [Algebra.Etale A B] (hz : (p : B) = 0)
    (h : ∀ b : B, ∃ a, algebraMap A B a = b ^ p) (b : B) :
    (1 : B) ⊗ₜ[A] b = b ⊗ₜ[A] (1 : B) := by
  nontriviality B ⊗[A] B
  have : CharP (B ⊗[A] B) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by simpa only [map_natCast, map_zero] using congrArg (algebraMap B (B ⊗[A] B)) hz)
  have hn : KaehlerDifferential.ideal A B ≤ nilradical _ := by
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := h y
    apply mem_nilradical.mpr
    refine ⟨p, ?_⟩
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      one_pow, ← ha, sub_eq_zero]
    simpa only [Algebra.smul_def, mul_one] using
      (TensorProduct.smul_tmul (R := A) a (1 : B) (1 : B)).symm
  obtain ⟨e, he, hsp⟩ : ∃ e, IsIdempotentElem e ∧
      KaehlerDifferential.ideal A B = Ideal.span {e} :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg A B)).mp <|
      (Ideal.cotangent_subsingleton_iff _).mp <| inferInstanceAs <|
        Subsingleton (KaehlerDifferential A B)
  have he0 := he.eq_zero_of_isNilpotent (mem_nilradical.mp
    (hn (hsp.symm ▸ Ideal.mem_span_singleton_self e)))
  have hb := KaehlerDifferential.one_smul_sub_smul_one_mem_ideal A b
  rw [hsp, he0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot, sub_eq_zero] at hb
  exact hb

private theorem etale_bijective (f : A →+* B) (hf : f.Etale) (g : B →+* A)
    (hz : (p : B) = 0) (h : ∀ a, g (f a) = a ^ p) (h' : ∀ b, f (g b) = b ^ p) :
    Function.Bijective f := by
  let := f.toAlgebra
  have : Algebra.Etale A B := hf
  have : Module.Flat A B := Algebra.Smooth.flat _ _
  have : Module.FaithfullyFlat A B := by
    apply Module.FaithfullyFlat.of_comap_surjective
    intro P
    refine ⟨PrimeSpectrum.comap g P, PrimeSpectrum.ext ?_⟩
    ext x
    change g (f x) ∈ P.asIdeal ↔ x ∈ P.asIdeal
    rw [h, P.isPrime.pow_mem_iff_mem p hp.out.pos]
  refine ⟨FaithfulSMul.algebraMap_injective A B, fun b => ?_⟩
  let N := LinearMap.range (Algebra.linearMap A B)
  have h1 : N.mkQ 1 = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨1, map_one f⟩
  have hb := diagonal (A := A) hz (fun y => ⟨g y, h' y⟩) b
  have hb' := congrArg (N.mkQ.lTensor B) hb
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, h1, TensorProduct.tmul_zero,
    Module.FaithfullyFlat.one_tmul_eq_zero_iff] at hb'
  exact (Submodule.Quotient.mk_eq_zero N).mp hb'

end Diagonal

private theorem mod_etale (f : A →+* B) (hf : f.Etale)
    {I : Ideal A} {J : Ideal B} (h : I ≤ J.comap f) (e : J = I.map f) :
    (Ideal.quotientMap J f h).Etale := by
  subst J
  let := f.toAlgebra
  have : Algebra.Etale A B := hf
  have : Algebra.Etale (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm
  exact RingHom.etale_algebraMap.mpr this

private theorem etale_cancel {D : Type} [CommRing D] (u : D →+* A) (f : A →+* B)
    (hu : u.Etale) (hf : (f.comp u).Etale) : f.Etale := by
  let := u.toAlgebra
  let := f.toAlgebra
  let := (f.comp u).toAlgebra
  have : Algebra.Etale D A := hu
  have : Algebra.Etale D B := hf
  have : IsScalarTower D A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.Etale.of_restrictScalars D A B

/-- Étale base change preserves bijectivity of Frobenius from modulo π to modulo πᵖ. -/
theorem etale_frobenius (f : A →+* B) (hf : f.Etale) {π : A}
    (h : π ^ p ∣ (p : A)) (h' : f π ^ p ∣ (p : B))
    (hb : Function.Bijective (frobeniusModPow p h)) :
    Function.Bijective (frobeniusModPow p h') := by
  have e : span {f π} = (span {π}).map f := by rw [Ideal.map_span, Set.image_singleton]
  have e' : span {f π ^ p} = (span {π ^ p}).map f := by
    rw [Ideal.map_span, Set.image_singleton, map_pow]
  let u := Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp e.ge)
  let v := Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp e'.ge)
  have he : (frobeniusModPow p h').Etale := by
    apply etale_cancel u _ (mod_etale f hf _ e)
    have eq : (frobeniusModPow p h').comp u = v.comp (frobeniusModPow p h) := by
      apply Ideal.Quotient.ringHom_ext
      ext x
      simp only [u, v, RingHom.comp_apply, Ideal.quotientMap_mk, frobeniusModPow_mk, map_pow]
    rw [eq]
    exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective hb) (mod_etale f hf _ e')
  let g := Ideal.Quotient.factor (show span {f π ^ p} ≤ span {f π} from
    span_singleton_le_span_singleton.mpr (dvd_pow_self _ hp.out.ne_zero))
  apply etale_bijective _ he g (p := p)
  · rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton]
    exact h'
  all_goals
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [g, frobeniusModPow_mk, Ideal.Quotient.factor_mk, map_pow]

/-- The image of p remains regular after étale base change. -/
theorem etale_regular (f : A →+* B) (hf : f.Etale) (hr : (p : A) ∈ A⁰) : (p : B) ∈ B⁰ := by
  let := f.toAlgebra
  have : Algebra.Etale A B := hf
  have : Module.Flat A B := Algebra.Smooth.flat _ _
  have hm : IsSMulRegular B (p : A) :=
    Module.IsTorsionFree.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr hr)
  have hl := ((isSMulRegular_algebraMap_iff B).mpr hm).isLeftRegular
  rw [map_natCast] at hl
  exact isRegular_iff_mem_nonZeroDivisors.mp
    ((Commute.isRegular_iff (fun _ => mul_comm _ _)).mpr hl)

/-- Regularity on the completed model. -/
theorem completion_regular (hr : (p : A) ∈ A⁰) : (p : PComp(p, A)) ∈ (PComp(p, A))⁰ := by
  simpa only [map_natCast] using isRegular_iff_mem_nonZeroDivisors.mp
    (isRegular_iff_mem_nonZeroDivisors.mpr hr).adicCompletion

private theorem root_complete [IsAdicComplete (span {(p : A)}) A] (a : A) (ha : a ^ p = p) :
    IsAdicComplete (span {a}) A := by
  have : IsAdicComplete (span {a} ^ p) A := by
    rw [span_singleton_pow, ha]
    infer_instance
  exact .of_pow hp.out.ne_zero

/-- The p-completion of an étale algebra over a p-regular integral
perfectoid ring with a p-th root of p is integral perfectoid. -/
theorem etale_perfectoid [IsIntegralPerfectoid p A] [IsAdicComplete (span {(p : A)}) A]
    (hr : (p : A) ∈ A⁰) (a : A) (ha : a ^ p = p) (f : A →+* B) (hf : f.Etale) :
    IsIntegralPerfectoid p PComp(p, B) := by
  have he : f a ^ p = p := by rw [← map_pow, ha, map_natCast]
  have hreg : f a ∈ B⁰ := (TauCeti.pow_mem_nonZeroDivisors_iff hp.out.ne_zero).mp
    (he.symm ▸ etale_regular f hf hr)
  have := root_complete a ha
  have hb := etale_frobenius f hf (dvd_of_eq ha) (dvd_of_eq he)
    (IsIntegralPerfectoid.frobeniusModPow_bijective _)
  have := isIntegralPerfectoid_adicCompletion_of_bijective_frobeniusModPow hreg (dvd_of_eq he) hb
  refine .of_ringEquiv (AdicCompletion.equivOfPowLe (I := span {f a})
    (J := span {(p : B)}) ⟨p, ?_⟩ ⟨1, ?_⟩).toRingEquiv
  · rw [span_singleton_pow, he]
  · rw [pow_one, span_singleton_le_span_singleton]
    exact (dvd_pow_self _ hp.out.ne_zero).trans (dvd_of_eq he)

/-- The open bounded image of the model suffices for perfectoidness.
No identification with the power-bounded subring is required. -/
theorem generic_perfectoid [IsIntegralPerfectoid p A] [IsAdicComplete (span {(p : A)}) A]
    (hr : (p : A) ∈ A⁰) (a : A) (ha : a ^ p = p) :
    letI := completeSpace_of_hasBasis (GenericRing.basis p A) hr
    letI := t2Space_of_hasBasis (GenericRing.basis p A) hr
    IsPerfectoidTateRing p (GenericRing p A) := by
  let h := GenericRing.basis p A
  let := completeSpace_of_hasBasis h hr
  let := t2Space_of_hasBasis h hr
  let f := algebraMap A (GenericRing p A)
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ eq => away_injective (B := GenericRing p A) hr (congrArg Subtype.val eq),
      f.rangeRestrict_surjective⟩
  have he : e a ^ p = p := by rw [← map_pow, ha, map_natCast]
  have ht : IsPseudoUniformizer (f a) := by
    have ht := isPseudoUniformizer_algebraMap_of_hasBasis h
    rw [← ha, map_pow] at ht
    exact isPseudoUniformizer_iff.mpr
      ⟨(isUnit_pow_iff hp.out.ne_zero).mp ht.isUnit,
        (isTopologicallyNilpotent_pow_iff hp.out.ne_zero).mp ht.isTopologicallyNilpotent⟩
  have := root_complete a ha
  exact IsPerfectoidTateRing.of_bijective_frobeniusModPow
    (isOpen_range_algebraMap_of_hasBasis h) (isBounded_range_algebraMap_of_hasBasis h)
    (π := e a) ht (dvd_of_eq he)
    (etale_frobenius e.toRingHom (.of_bijective e.bijective) (dvd_of_eq ha) _
      (IsIntegralPerfectoid.frobeniusModPow_bijective _))

end Masullo.Foundations.PrismaticSite.EtaleKummerTower
