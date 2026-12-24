module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Models
public import TauCeti.RingTheory.PiTensorProduct.Map
import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Split_Imports

/-!
# Normalization of a split finite algebra

Paper: Complete I.3.5.3.1, p. 102. Finite étale realizations of a split
algebra have the product plus ring. The idempotents are integral, so
all the pointwise integral sections occur.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale PiTensorProduct
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open AnalyticSite
open scoped TensorProduct

section
variable {A : TateChart.{0}} {K L : Type} [CommRing K] [CommRing L]
  {i : A.R →+* K} {j : A.R →+* L} {I : Type} [Finite I]

private theorem idem_mem {R : Type} [CommRing R] (N : Subring R)
    [IsIntegrallyClosedIn N R] {x : R} (h : x * x = x) : x ∈ N := by
  apply Subring.isIntegrallyClosedIn_iff.mp inferInstance
  refine isIntegral_iff_exists_pow_add_sum_mul_eq_zero.mpr
    ⟨1, fun i => if i = 0 then 0 else -1, fun i _ => ?_, ?_⟩
  · dsimp only
    split
    · exact N.zero_mem
    · exact N.neg_mem N.one_mem
  · simp [Finset.sum_range_succ, pow_two, h]

private theorem coord_mem (B : FiniteModel A i) (C : FiniteModel A j)
    (r : K →+* L) (h : r.comp i = j) {x : B.chart.R} (hx : x ∈ B.chart.pair.plus) :
    C.coord.symm (r (B.coord x)) ∈ C.chart.pair.plus := by
  rw [← B.pairMap_apply C r h, RingEquiv.symm_apply_apply]
  exact (B.pairMap C r h).map_mem_plus x hx

/-- Pointwise membership in the normalized ring of a product chart. -/
theorem split_mem (B : FiniteModel A i) (C : FiniteModel A j)
    (e : L ≃+* (I → K)) (he : ∀ x a, e (j x) a = i x) (x : C.chart.R) :
    x ∈ C.chart.pair.plus ↔ ∀ a, B.coord.symm (e (C.coord x) a) ∈ B.chart.pair.plus := by
  classical
  let f := C.coord.trans e
  let d : K →+* L := e.symm.toRingHom.comp (Pi.constRingHom I K)
  have hd : d.comp i = j := by
    ext y
    apply e.injective
    change e (e.symm _) = _
    rw [RingEquiv.apply_symm_apply]
    exact funext fun a => (he y a).symm
  constructor
  · intro hx a
    exact coord_mem C B ((Pi.evalRingHom _ a).comp e.toRingHom)
      (RingHom.ext fun y => he y a) hx
  · intro hx
    have := C.chart.pair.isRingOfIntegralElements.isIntegrallyClosedIn
    let := Fintype.ofFinite I
    let u (a : I) := f.symm (Pi.single a 1)
    let v (a : I) := C.coord.symm (d (f x a))
    have hu (a : I) : f (u a) = Pi.single a 1 := f.apply_symm_apply _
    have hv (a b : I) : f (v a) b = f x a := by
      change e (C.coord (C.coord.symm (e.symm _))) b = _
      rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      rfl
    have h : (∑ a, u a * v a) = x := by
      apply f.injective
      ext b
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single b]
      · rw [map_mul, Pi.mul_apply, hu, Pi.single_eq_same, one_mul, hv]
      · intro a _ ha
        rw [map_mul, Pi.mul_apply, hu, Pi.single_eq_of_ne (Ne.symm ha), zero_mul]
      · simp
    rw [← h]
    apply Subring.sum_mem
    intro a _
    apply Subring.mul_mem
    · apply idem_mem
      apply f.injective
      rw [map_mul, hu]
      ext b
      by_cases he : b = a
      · subst b
        simp
      · simp [Pi.single_eq_of_ne he]
    · have g := coord_mem B C d hd (hx a)
      rw [RingEquiv.apply_symm_apply] at g
      exact g

/-- A finite étale chart for any algebra given with a finite product splitting. -/
def splitModel [IsStronglyNoetherian A.R] (hi : i.Finite ∧ i.Etale)
    (e : L ≃+* (I → K)) (he : ∀ x a, e (j x) a = i x) : FiniteModel A j := by
  let := i.toAlgebra
  have : Module.Finite A.R K := hi.1
  have : Algebra.Etale A.R K := hi.2
  let r := algebraMap A.R (I → K)
  have h : r.Finite ∧ r.Etale :=
    ⟨inferInstanceAs (Module.Finite A.R (I → K)), inferInstanceAs (Algebra.Etale A.R (I → K))⟩
  let B := FiniteModel.realize (A := A) r h
  refine ⟨B.chart, B.map, B.finite, B.coord.trans e.symm, fun x => ?_⟩
  apply e.injective
  rw [RingEquiv.trans_apply, B.over, RingEquiv.apply_symm_apply]
  exact funext fun a => (he x a).symm

end

section
variable {S R K : Type} [CommRing S] [CommRing R] [CommRing K] [Algebra R K]
    (e : S ≃+* R) (i : S →+* K) (n : ℕ)

local notation "T" => (⨂[R] _ : Fin (n+1), K)

/-- The scalar map on the tensor power, after changing the base by an isomorphism. -/
@[expose] def tensorBase : S →+* T :=
  (algebraMap R T).comp e.toRingHom

theorem single_over (hi : ∀ x, algebraMap R K (e x) = i x) (t : Fin (n+1)) :
    (singleAlgHom (R := R) (A := fun _ => K) t).toRingHom.comp i =
      tensorBase (K := K) e n := by
  ext x
  rw [RingHom.comp_apply, ← hi, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  rfl

theorem tensor_universal (hi : ∀ x, algebraMap R K (e x) = i x)
    {D : Type} [CommRing D] (r : S →+* D) (u : Fin (n+1) → (K →+* D))
    (h : ∀ t, (u t).comp i = r) :
    ∃! v : T →+* D, v.comp (tensorBase (K := K) e n) = r ∧
      ∀ t, v.comp (singleAlgHom t).toRingHom = u t := by
  let := (r.comp e.symm.toRingHom).toAlgebra
  have hc (t : Fin (n+1)) (x : R) : u t (algebraMap R K x) = algebraMap R D x := by
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [hi]
    change _ = r (e.symm (e x))
    rw [RingEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (h t) x
  let a (t : Fin (n+1)) : K →ₐ[R] D := { u t with commutes' := hc t }
  let v : T →ₐ[R] D := productMapTC a
  refine ⟨v.toRingHom, ⟨?_, ?_⟩, ?_⟩
  · ext x
    change v (algebraMap R T (e x)) = r x
    rw [AlgHom.commutes]
    exact congrArg r (e.symm_apply_apply x)
  · intro t
    exact RingHom.ext (productMap_singleAlgHomTC a t)
  · rintro w ⟨hw,h'⟩
    have hwr (x : R) : w (algebraMap R T x) = algebraMap R D x := by
      obtain ⟨x,rfl⟩ := e.surjective x
      change _ = r (e.symm (e x))
      rw [RingEquiv.symm_apply_apply]
      exact DFunLike.congr_fun hw x
    let W : T →ₐ[R] D := { w with commutes' := hwr }
    have hW : W = v := by
      apply algHom_ext
      intro t
      exact (AlgHom.ext (fun x => DFunLike.congr_fun (h' t) x) :
        W.comp (singleAlgHom t) = a t).trans (productMap_comp_singleAlgHomTC a t).symm
    exact congrArg AlgHom.toRingHom hW

end

end Masullo.Foundations.PrismaticSite.AOmega
