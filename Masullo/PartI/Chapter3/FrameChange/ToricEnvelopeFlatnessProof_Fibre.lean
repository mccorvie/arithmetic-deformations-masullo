module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Pointed
public import Masullo.GeneralBases.PDPoly
public import Mathlib.RingTheory.TensorProduct.Basic
import Masullo.PartI.Chapter3.FrameChange.ToricEnvelopeFlatnessProof_Fibre_Imports

/-! # The classical and characteristic p fibres of the pointed envelope -/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open scoped TensorProduct

section DividedMonomials

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S]

private theorem mul_of_basis {E D ι : Type} [CommRing E] [CommRing D]
    [Algebra S E] [Algebra S D] (b : Module.Basis ι S E) (e : E ≃ₗ[S] D)
    (h : ∀ i j, e (b i * b j) = e (b i) * e (b j)) (x y : E) :
    e (x * y) = e x * e y := by
  have hx : e.toLinearMap.comp (LinearMap.mulRight S y) =
      (LinearMap.mulRight S (e y)).comp e.toLinearMap := by
    apply b.ext
    intro i
    have hy : e.toLinearMap.comp (LinearMap.mulLeft S (b i)) =
        (LinearMap.mulLeft S (e (b i))).comp e.toLinearMap :=
      b.ext (h i)
    exact LinearMap.congr_fun hy y
  exact LinearMap.congr_fun hx x

private theorem pd_change (d : ℕ) :
    Nonempty ((S ⊗[A] PDPoly A d) ≃ₐ[S] PDPoly S d) := by
  let b := (PDPoly.basis A d).baseChange S
  let e := b.equiv (PDPoly.basis S d) (Equiv.refl _)
  have he (i) : e (b i) = PDPoly.basis S d i := Module.Basis.equiv_apply ..
  refine ⟨AlgEquiv.ofLinearEquiv e (mul_of_basis b e ?_)⟩
  intro i j
  rw [he, he, PDPoly.basis_mul, ← Nat.cast_prod, ← nsmul_eq_mul]
  have hm : b i * b j = (∏ k, (i k + j k).choose (i k)) • b (i + j) := by
    dsimp only [b]
    rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, PDPoly.basis_mul, ← Nat.cast_prod,
      ← nsmul_eq_mul, Module.Basis.baseChange_apply, TensorProduct.tmul_smul]
  rw [hm, map_nsmul, he]

local notation "pI(" l "," B ")" => Ideal.span {((l : ℕ) : B)}
local notation "pc(" l "," B ")" => AdicCompletion (pI(l,B)) B

private theorem reduce_completion (A U : Type) [CommRing A] [CommRing U] [Algebra A U]
    (p : ℕ) :
    Nonempty (((A ⧸ pI(p,A)) ⊗[A] U) ≃ₐ[A ⧸ pI(p,A)] ((A ⧸ pI(p,A)) ⊗[A] pc(p,U))) := by
  have h := completion_reduction (U := U) (Submodule.fg_span_singleton (p : A)) 1
  rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

private theorem pc_change (p d : ℕ) (hp : (p : S) = 0) :
    Nonempty ((S ⊗[A] pc(p,PDPoly A d)) ≃ₐ[S] PDPoly S d) := by
  let K := pI(p,A)
  have hk : K ≤ RingHom.ker (algebraMap A S) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast, hp]
  let := (Ideal.Quotient.lift K (algebraMap A S) hk).toAlgebra
  have : IsScalarTower A (A ⧸ K) S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨e⟩ := reduce_completion A (PDPoly A d) p
  obtain ⟨u⟩ := pd_change (A := A) (S := S) d
  exact ⟨(Algebra.TensorProduct.cancelBaseChange A (A ⧸ K) S S _).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl e.symm).trans
      ((Algebra.TensorProduct.cancelBaseChange A (A ⧸ K) S S _).trans u))⟩

end DividedMonomials

section Fibre

private theorem tensor_fibre {A E : Type} [CommRing A] [CommRing E] [Algebra A E]
    (I : Ideal A) (J : Ideal E) (hJ : I.map (algebraMap A E) = J) [Algebra (A ⧸ I) (E ⧸ J)]
    (hc : ∀ a, algebraMap (A ⧸ I) (E ⧸ J) (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk J (algebraMap A E a)) :
    Nonempty (((A ⧸ I) ⊗[A] E) ≃ₐ[A ⧸ I] (E ⧸ J)) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor E I
  refine ⟨e.symm.trans (AlgEquiv.ofCommutes (Ideal.quotEquivOfEq hJ) ?_)⟩
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (Ideal.quotEquivOfEq_mk hJ _).trans (hc a).symm

open Ch ChToric
local instance instPrimeToricFibre (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
    {T : Test p R} {F : ZFrame d R} (W : Pointed T F)
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "hT(" T ")" => hElt p B(T)
local notation "H(" T ")" => Ideal.span {hT(T)}
local notation "bar(" T ")" => B(T) ⧸ H(T)
local notation "pI(" A ")" => Ideal.span {(p.val : A)}
local notation "C" => PDPoly (bar(T)) d
local notation "pc" => AdicCompletion (pI(C)) C
local notation "K" => Ideal.span {(p.val : B(T)), hT(T)}

/-- The base arrow carries the principal ideal (h) onto its extension. -/
public theorem Pointed.maps_h_ideal : (H(T)).map ρ(W.base) = H(W.U) := by
  rw [Ideal.map_span, Set.image_singleton,
    show ρ(W.base) (hT(T)) = hT(W.U) from W.base.hom.map.hom.commutes _]

/-- The relative structure map on the classical fibres. -/
@[expose] public def Pointed.classicalMap : (bar(T)) →+* (bar(W.U)) :=
  Ideal.quotientMap _ ρ(W.base) (Ideal.map_le_iff_le_comap.mp W.maps_h_ideal.le)

private theorem special_alg :
    letI := W.classicalMap.toAlgebra
    Nonempty ((bar(W.U)) ≃ₐ[bar(T)] pc) := by
  let := W.classicalMap.toAlgebra
  refine ⟨AlgEquiv.ofCommutes W.special ?_⟩
  intro a
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact W.special_C a

/-- Paper: Complete I.3.5.7.3, p. 113, and BS Lemma 16.10(3), p. 110.
After killing h the envelope is p-completely flat. Multiplication by p is
injective on both fibres, and reduction modulo p has a divided monomial basis. -/
public theorem Pointed.classical_completelyFlat :
    letI := W.classicalMap.toAlgebra
    IsCompletelyFlatModule (bar(T)) (pI(bar(T))) (ModuleCat.of (bar(T)) (bar(W.U))) := by
  let := W.classicalMap.toAlgebra
  refine completelyFlat_principal _ (bar_regular T).left ?_ ?_
  · rw [map_natCast]
    exact (bar_regular W.U).left
  let S := (bar(T)) ⧸ pI(bar(T))
  have hp : (p.val : S) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (pI(bar(T)))), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨e⟩ := special_alg W
  obtain ⟨u⟩ := pc_change (A := bar(T)) p.val d hp
  have : Module.Free S (PDPoly S d) := Module.Free.of_basis (PDPoly.basis S d)
  exact Module.Flat.of_linearEquiv ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans u).toLinearEquiv

/-- Paper: Complete I.3.5.7.3, p. 113. The ordinary fibre at (p,h) is the
divided power polynomial algebra on the d coordinates, with no completion. -/
public theorem Pointed.special_mod_p :
    letI := ρ(W.base).toAlgebra
    Nonempty (((B(T) ⧸ K) ⊗[B(T)] B(W.U)) ≃ₐ[B(T) ⧸ K] PDPoly (B(T) ⧸ K) d) := by
  let := ρ(W.base).toAlgebra
  let := W.classicalMap.toAlgebra
  let S := B(T) ⧸ K
  have hp : (p.val : S) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk K), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert ..)
  have hk : H(T) ≤ K := Ideal.span_mono (Set.subset_insert ..)
  let := (Ideal.Quotient.factor hk).toAlgebra
  have : IsScalarTower B(T) (bar(T)) S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a⟩ := tensor_fibre (H(T)) (H(W.U)) W.maps_h_ideal (fun _ => rfl)
  obtain ⟨e⟩ := special_alg W
  obtain ⟨u⟩ := pc_change (A := bar(T)) p.val d hp
  exact ⟨(Algebra.TensorProduct.cancelBaseChange B(T) (bar(T)) S S B(W.U)).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl (a.trans e)).trans u)⟩

/-- The divided monomials give freeness at the closed fibre, in particular
the flatness required in degree zero of the derived reduction. -/
public theorem Pointed.special_free :
    letI := ρ(W.base).toAlgebra
    Module.Free (B(T) ⧸ K) ((B(T) ⧸ K) ⊗[B(T)] B(W.U)) := by
  let := ρ(W.base).toAlgebra
  obtain ⟨e⟩ := W.special_mod_p
  exact Module.Free.of_basis ((PDPoly.basis (B(T) ⧸ K) d).map e.symm.toLinearEquiv)

end Fibre

end Masullo.ADII.Scholze.PComplete.ChEnvelope
