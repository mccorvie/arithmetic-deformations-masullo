module

public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.RingHom.Etale
import TauCeti.Algebra.Ring.Hom

/-!
# Lifting a finite étale branch out of the separated specialization
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open TensorProduct

universe u

variable {A B R L : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing L]

theorem integral_into_domain [IsDomain L] [TauCeti.IsAbsolutelyIntegrallyClosed R]
    (f : A →+* B) (hf : f.IsIntegral) (x : A →+* R) (y : B →+* L)
    (v : R →+* L) (hv : Function.Injective v) (h : y.comp f = v.comp x) :
    ∃ z : B →+* R, z.comp f = x ∧ v.comp z = y := by
  have he (a : B) : ∃ r, v r = y a := by
    have ha := (hf a).map y
    rw [h] at ha
    obtain ⟨F, hF, he⟩ := ha.of_comp
    obtain ⟨r, _, hr⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero v hF he
    exact ⟨r, hr⟩
  let z := y.codRestrictOfInjective v hv he
  have hz : v.comp z = y := y.codRestrictOfInjective_comp v hv he
  exact ⟨z, RingHom.ext fun a => hv ((RingHom.congr_fun hz _).trans (RingHom.congr_fun h a)), hz⟩

section Section

variable [IsDomain R] [TauCeti.IsAbsolutelyIntegrallyClosed R]
    [Algebra R B] [Module.Finite R B] [Module.Flat R B] [IsDomain L]

private theorem through_prime (x : B →+* L) :
    ∃ z : B →+* R, z.comp (algebraMap R B) = RingHom.id _ ∧
      (x.comp (algebraMap R B)).comp z = x := by
  let Q := RingHom.ker x
  have : Q.IsPrime := RingHom.ker_isPrime x
  obtain ⟨P, hp, hP, hover⟩ := Q.exists_ideal_le_liesOver_of_le
    (q := Q.under R) (p := ⊥) bot_le
  let q := Ideal.Quotient.mk P
  let v := q.comp (algebraMap R B)
  have hv : Function.Injective v := by
    apply (RingHom.injective_iff_ker_eq_bot v).mpr
    rw [P.over_def (⊥ : Ideal R)]
    exact Ideal.ext fun a => Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨z, hz, he⟩ := integral_into_domain (algebraMap R B)
    (fun b => (Algebra.IsIntegral.isIntegral (R := R) b : IsIntegral R b)) (RingHom.id R) q v hv rfl
  refine ⟨z, hz, RingHom.ext fun b => ?_⟩
  apply sub_eq_zero.mp
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
  exact hp (Ideal.Quotient.eq.mp (RingHom.congr_fun he b))

end Section

/-- Lift the specified branch of a finite étale algebra across an
arbitrary specialization of an absolutely integrally closed domain. -/
theorem lift_branch [IsDomain R] [TauCeti.IsAbsolutelyIntegrallyClosed R] [IsDomain L]
    (f : A →+* B) (hf : f.Finite) (he : f.Etale)
    (x : A →+* R) (v : R →+* L) (y : B →+* L) (h : y.comp f = v.comp x) :
    ∃ z : B →+* R, z.comp f = x ∧ v.comp z = y := by
  let _ := f.toAlgebra
  let _ := x.toAlgebra
  let _ := (v.comp x).toAlgebra
  have : Module.Finite A B := hf
  have : Algebra.Etale A B := he
  let l : R →ₐ[A] L := { v with commutes' := fun _ => rfl }
  let r : B →ₐ[A] L := { y with commutes' := RingHom.congr_fun h }
  let q := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  let j : B →ₐ[A] R ⊗[A] B := Algebra.TensorProduct.includeRight
  have hl : q.toRingHom.comp (algebraMap R _) = v :=
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeLeft l r
      (fun _ _ => Commute.all _ _))
  have hr : q.toRingHom.comp j.toRingHom = y :=
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeRight' l r
      (fun _ _ => Commute.all _ _))
  obtain ⟨z, hz, hq⟩ := through_prime (R := R) q.toRingHom
  rw [hl] at hq
  have hj : j.toRingHom.comp f = (algebraMap R _).comp x :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm
  refine ⟨z.comp j.toRingHom, ?_, ?_⟩
  · rw [RingHom.comp_assoc, hj, ← RingHom.comp_assoc, hz, RingHom.id_comp]
  · rw [← RingHom.comp_assoc, hq, hr]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
