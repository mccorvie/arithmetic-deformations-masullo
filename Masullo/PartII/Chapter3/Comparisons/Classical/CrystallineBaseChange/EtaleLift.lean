module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.DeltaRing.Basic
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Etale.Deformation.Completion

/-! Complete II.3.8.2.1, p. 208. Completed étale lifts of an étale algebra on
a closed fibre, stated with ring homomorphisms so that the target may be
regarded over the base through several maps. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.EtaleLift

open TauCeti DeltaRing
open scoped TensorProduct

universe u

variable {B : Type u} [CommRing B] (I : Ideal B)

private theorem lift_unique {E C : Type u} [CommRing E] [Algebra B E] [Algebra.Etale B E]
    [CommRing C] (hI : I.FG) (f : B →+* C) (hC : IsAdicComplete (I.map f) C)
    (h : E →+* C ⧸ I.map f) (hf : ∀ b, h (algebraMap B E b) = Ideal.Quotient.mk _ (f b)) :
    ∃! g : AdicCompletion (I.map (algebraMap B E)) E →+* C,
      (∀ b, g (algebraMap B _ b) = f b) ∧
        ∀ x : E, Ideal.Quotient.mk _ (g (algebraMap E _ x)) = h x := by
  let := f.toAlgebra
  have : IsAdicComplete (I.map (algebraMap B C)) C := hC
  let h' : E →ₐ[B] C ⧸ I.map (algebraMap B C) := { h with commutes' := hf }
  let e := Algebra.FormallyEtale.adicCompletionHomEquiv (A := E) (S := C) I hI
  refine ⟨(e.symm h').toRingHom, ⟨(e.symm h').commutes, fun x =>
    Algebra.FormallyEtale.mk_adicCompletionHomEquiv_symm_apply I hI h' x⟩, ?_⟩
  rintro g ⟨hg, hx⟩
  let g' : AdicCompletion (I.map (algebraMap B E)) E →ₐ[B] C := { g with commutes' := hg }
  have : g' = e.symm h' := e.injective (by
    rw [Equiv.apply_symm_apply, Algebra.FormallyEtale.adicCompletionHomEquiv_apply]
    exact AlgHom.ext hx)
  exact RingHom.ext fun x => DFunLike.congr_fun this x

private theorem regular_completion {E : Type u} [CommRing E] {e : E} (J : Ideal E)
    (hJ : J = Ideal.span {e}) (he : IsRegular e) : IsRegular (algebraMap E (AdicCompletion J E) e) := by
  subst hJ
  exact he.adicCompletion

/-- An étale algebra on the closed fibre B/I lifts to an I-complete B-algebra
W. Regular elements of B remain regular, and maps from W to an I-complete
ring are determined freely by their restrictions to B and to the fibre. -/
theorem exists_lift (hI : I.FG) (D : Type u) [CommRing D] [Algebra (B ⧸ I) D]
    [Algebra.Etale (B ⧸ I) D] :
    ∃ (W : Type u) (_ : CommRing W) (a : B →+* W) (r : W →+* D),
      Function.Surjective r ∧ RingHom.ker r = I.map a ∧
      (∀ b, r (a b) = algebraMap (B ⧸ I) D (Ideal.Quotient.mk I b)) ∧
      IsAdicComplete (I.map a) W ∧ (∀ b, I = Ideal.span {b} → IsRegular b → IsRegular (a b)) ∧
      ∀ (C : Type u) [CommRing C] (f : B →+* C), IsAdicComplete (I.map f) C →
        ∀ h : D →+* C ⧸ I.map f,
          (∀ b, h (algebraMap (B ⧸ I) D (Ideal.Quotient.mk I b)) = Ideal.Quotient.mk _ (f b)) →
          ∃! g : W →+* C, (∀ b, g (a b) = f b) ∧ ∀ x, Ideal.Quotient.mk _ (g x) = h (r x) := by
  obtain ⟨L⟩ := EtaleDeformation.nonempty.{u, u} I D
  let E := L.carrier
  let W := AdicCompletion (I.map (algebraMap B E)) E
  let q := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W I).trans (L.completionMarking hI)
  let r : W →+* D := q.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk (I.map (algebraMap B W)))
  have hr (x : W) : r x = L.completionMarking hI (1 ⊗ₜ x) :=
    congrArg (L.completionMarking hI) (Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk W I x)
  have hker : RingHom.ker r = I.map (algebraMap B W) := by
    ext x
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff q q.injective
  have hb (b : B) : r (algebraMap B W b) = algebraMap (B ⧸ I) D (Ideal.Quotient.mk I b) := by
    exact q.commutes (Ideal.Quotient.mk I b)
  have hc : IsAdicComplete (I.map (algebraMap B W)) W := L.isAdicComplete_completion hI
  refine ⟨W, inferInstance, algebraMap B W, r, q.surjective.comp Ideal.Quotient.mk_surjective,
    hker, hb, hc, ?_, ?_⟩
  · intro b hb' h
    subst hb'
    have : Module.Flat B E := Algebra.Smooth.flat B E
    have h₁ : IsSMulRegular E b := Module.Flat.isSMulRegular_of_isRegular h
    have h₂ : IsSMulRegular E (algebraMap B E b) := (isSMulRegular_algebraMap_iff E).mpr h₁
    have h₃ : IsRegular (algebraMap B E b) := isLeftRegular_iff_isRegular.mp h₂
    rw [IsScalarTower.algebraMap_apply B E W]
    exact regular_completion _ (by rw [Ideal.map_span, Set.image_singleton]) h₃
  · intro C _ f hC h hf
    let e : E →+* D := r.comp (algebraMap E W)
    have he (b) : (h.comp e) (algebraMap B E b) = Ideal.Quotient.mk _ (f b) := by
      rw [← hf, ← hb, IsScalarTower.algebraMap_apply B E W]
      rfl
    obtain ⟨g, ⟨hg, hx⟩, hu⟩ := lift_unique I hI f hC (h.comp e) he
    refine ⟨g, ⟨hg, fun x => ?_⟩, fun k hk => hu k ⟨hk.1, fun x => hk.2 _⟩⟩
    obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow (hI.map (algebraMap B E)) 1 x
    rw [pow_one, Ideal.map_map, ← IsScalarTower.algebraMap_eq] at hy
    have h₁ : r x = r (algebraMap E W y) := by
      rw [← sub_eq_zero, ← map_sub]
      exact (hker ▸ hy : _ ∈ RingHom.ker r)
    have h₂ : Ideal.Quotient.mk (I.map f) (g x) = Ideal.Quotient.mk _ (g (algebraMap E W y)) := by
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      have h₃ : (I.map (algebraMap B W)).map g = I.map f := by
        rw [Ideal.map_map]
        exact congrArg (fun k => I.map k) (RingHom.ext hg)
      exact h₃ ▸ Ideal.mem_map_of_mem g hy
    rw [h₁, h₂, hx]
    rfl

section Delta

variable (l : ℕ) [hl : Fact l.Prime]
local notation:max "m" B:arg => Ideal.span {(l : B)}

private theorem map_prime {A C : Type u} [CommRing A] [CommRing C] (f : A →+* C) :
    (m A).map f = m C := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private def power {A : Type u} [CommRing A] (h : (l : A) = 0) : A →+* A where
  toFun x := x ^ l
  map_zero' := zero_pow hl.out.ne_zero
  map_one' := one_pow l
  map_mul' x y := mul_pow x y l
  map_add' x y := by rw [add_pow_prime_eq hl.out, h, zero_mul, zero_mul, zero_mul, add_zero]

private theorem prime_zero {A : Type u} [CommRing A] : (l : A ⧸ m A) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (m A))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private theorem frobenius_mod {A : Type u} [CommRing A] [DeltaRing l A] (x : A) :
    Ideal.Quotient.mk (m A) (frobenius l A x) = Ideal.Quotient.mk (m A) x ^ l := by
  rw [← map_pow]
  exact (isFrobeniusLift_frobenius l A).mk_eq x

/-- Over a δ-ring in which the prime is regular the completed étale lift has a
unique compatible δ-structure. A δ-map into a complete δ-ring in which the prime
is regular is determined by its restriction to the base and its reduction. -/
theorem exists_delta_lift [DeltaRing l B] (hB : IsRegular (l : B)) (D : Type u) [CommRing D]
    [Algebra (B ⧸ m B) D] [Algebra.Etale (B ⧸ m B) D] :
    ∃ (W : Type u) (_ : CommRing W) (_ : DeltaRing l W) (a : B →+* W) (r : W →+* D),
      IsDeltaMap l a ∧ Function.Surjective r ∧ RingHom.ker r = m W ∧
      (∀ b, r (a b) = algebraMap (B ⧸ m B) D (Ideal.Quotient.mk _ b)) ∧
      IsAdicComplete (m W) W ∧ IsRegular (l : W) ∧
      ∀ (C : Type u) [CommRing C] [DeltaRing l C] (f : B →+* C), IsAdicComplete (m C) C →
        IsRegular (l : C) → IsDeltaMap l f → ∀ h : D →+* C ⧸ m C,
          (∀ b, h (algebraMap (B ⧸ m B) D (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk _ (f b)) →
          ∃! g : W →+* C, IsDeltaMap l g ∧ (∀ b, g (a b) = f b) ∧
            ∀ x, Ideal.Quotient.mk _ (g x) = h (r x) := by
  obtain ⟨W, _, a, r, hr, hk, hb, hc, hreg, hu⟩ :=
    exists_lift (m B) (Submodule.fg_span_singleton _) D
  rw [map_prime] at hk hc
  have hp : IsRegular (l : W) := by simpa only [map_natCast] using hreg _ rfl hB
  replace hu : ∀ (C : Type u) [CommRing C] (f : B →+* C), IsAdicComplete (m C) C →
      ∀ h : D →+* C ⧸ m C,
        (∀ b, h (algebraMap (B ⧸ m B) D (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk _ (f b)) →
        ∃! g : W →+* C, (∀ b, g (a b) = f b) ∧ ∀ x, Ideal.Quotient.mk _ (g x) = h (r x) := by
    intro C _ f hC
    have h := hu C f
    rw [map_prime] at h
    exact h hC
  let e := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hr)
  have he (x : W) : e.symm (r x) = Ideal.Quotient.mk _ x :=
    e.injective ((e.apply_symm_apply _).trans rfl)
  obtain ⟨φ, ⟨hφ, hφr⟩, _⟩ := hu W (a.comp (frobenius l B)) hc
    ((power l (prime_zero l)).comp e.symm.toRingHom) (fun b => by
      rw [← hb]
      change e.symm (r (a b)) ^ l = Ideal.Quotient.mk _ (a (frobenius l B b))
      have h := congrArg (Ideal.quotientMap (m W) a
        (Ideal.map_le_iff_le_comap.mp (map_prime l a).le)) (frobenius_mod l b)
      rw [he]
      exact (h.trans (map_pow _ _ _)).symm)
  have hf : IsFrobeniusLift l φ := (isFrobeniusLift_iff_mk_eq φ).mpr fun x => by
    rw [hφr, map_pow, ← he x]
    rfl
  let d : DeltaRing l W := ofFrobeniusLift hp φ hf
  have hd : frobenius l W = φ := frobenius_ofFrobeniusLift hp φ hf
  have ha : IsDeltaMap l a := (isDeltaMap_iff_comp_frobenius hp a).mpr
    (RingHom.ext fun b => (hφ b).symm.trans (RingHom.congr_fun hd (a b)).symm)
  refine ⟨W, inferInstance, d, a, r, ha, hr, hk, hb, hc, hp, ?_⟩
  intro C _ _ f hC hpC hδ h hh
  obtain ⟨g, ⟨hg, hgr⟩, hg'⟩ := hu C f hC h hh
  refine ⟨g, ⟨?_, hg, hgr⟩, fun k hk => hg' k hk.2⟩
  apply (isDeltaMap_iff_comp_frobenius hpC g).mpr
  have hpow (b : B) : ((power l (prime_zero l)).comp h) (algebraMap (B ⧸ m B) D
      (Ideal.Quotient.mk _ b)) = Ideal.Quotient.mk _ ((frobenius l C).comp f b) := by
    refine (congrArg (· ^ l) (hh b)).trans (frobenius_mod l (f b)).symm
  apply (hu C ((frobenius l C).comp f) hC ((power l (prime_zero l)).comp h) hpow).unique
  · constructor
    · intro b
      exact (congrArg g (ha.map_frobenius b).symm).trans ((hg _).trans (hδ.map_frobenius b))
    · intro x
      refine (hgr _).trans ?_
      have h₁ : r (frobenius l W x) = r x ^ l := by
        apply e.symm.injective
        rw [map_pow, he, he, frobenius_mod]
      exact (congrArg h h₁).trans (map_pow h _ _)
  · constructor
    · exact fun b => congrArg (frobenius l C) (hg b)
    · exact fun x => (frobenius_mod l (g x)).trans (congrArg (· ^ l) (hgr x))

end Delta

end Masullo.ADIV.PrimeComparison.EtaleLift
