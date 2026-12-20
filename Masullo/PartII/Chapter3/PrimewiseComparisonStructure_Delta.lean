module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Base
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.DeltaRing.Basic
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Delta_Imports

/-!
# The δ-structure of the joint completion

Complete, Theorem II.3.7.1.2, p. 202. At a fixed prime, comparison with
the single-prime algebra is an isomorphism at each joint precision.
Carry its completed δ-structure across the resulting ring equivalence.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders
open TauCeti
open scoped nonZeroDivisors

universe u
section

-- The inverse-limit calculation of OriginalComparison, with arbitrary level equivalences.
private theorem pcs_limit {A C : Type u} [CommRing A] [CommRing C]
    (K : Ideal A) (J : Ideal C) (i : A →+* C)
    (b : ∀ n : ℕ, A ⧸ K ^ n ≃+* C ⧸ J ^ n)
    (hb : ∀ n a, b n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (i a)) :
    ∃ e : AdicCompletion J C ≃+* AdicCompletion K A,
      ∀ a, e (algebraMap C _ (i a)) = algebraMap A _ a := by
  have hfac {m n : ℕ} (hmn : m ≤ n) (x : A ⧸ K ^ n) :
      Ideal.Quotient.factorPow J hmn (b n x) = b m (Ideal.Quotient.factorPow K hmn x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (congrArg _ (hb n a)).trans (hb m a).symm
  have hev {R : Type _} [CommRing R] (Q : Ideal R) {m n : ℕ} (hmn : m ≤ n)
      (x : AdicCompletion Q R) : Ideal.Quotient.factorPow Q hmn (AdicCompletion.evalₐ Q n x) =
        AdicCompletion.evalₐ Q m x := by
    obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective Q R x
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk Q hmn x
  let u : AdicCompletion J C →+* AdicCompletion K A :=
    AdicCompletion.liftRingHom K
      (fun n => (b n).symm.toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom)
      (fun {m n} hmn => RingHom.ext fun x => by
        refine (b m).injective ?_
        refine (hfac hmn _).symm.trans ?_
        refine (congrArg _ ((b n).apply_symm_apply _)).trans ?_
        exact (hev _ hmn x).trans ((b m).apply_symm_apply _).symm)
  let v : AdicCompletion K A →+* AdicCompletion J C :=
    AdicCompletion.liftRingHom J
      (fun n => (b n).toRingHom.comp (AdicCompletion.evalₐ K n).toRingHom)
      (fun {m n} hmn => RingHom.ext fun x =>
        (hfac hmn _).trans (congrArg (b m) (hev _ hmn x)))
  have hu (n x) : AdicCompletion.evalₐ K n (u x) =
      (b n).symm (AdicCompletion.evalₐ J n x) := AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
  have hv (n x) : AdicCompletion.evalₐ J n (v x) =
      b n (AdicCompletion.evalₐ K n x) := AdicCompletion.evalₐ_liftRingHom _ _ _ _ _
  refine ⟨RingEquiv.ofRingHom u v (RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_)
    (RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_), fun a =>
      AdicCompletion.ext_evalₐ fun n => ?_⟩
  · exact (hu n _).trans ((congrArg _ (hv n x)).trans ((b n).symm_apply_apply _))
  · exact (hv n _).trans ((congrArg _ (hu n x)).trans ((b n).apply_symm_apply _))
  · refine (hu n _).trans ((b n).symm_apply_eq.mpr ?_)
    refine (AdicCompletion.evalₐ_of _ n (i a)).trans ?_
    refine (hb n a).symm.trans (congrArg (b n) ?_)
    exact (AdicCompletion.evalₐ_of _ n a).symm

private theorem pcs_equiv {A S T : Type u} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] (H : Ideal A) (f : S →ₐ[A] T)
    (hi : Function.Injective f) (hc : MixedOrders.Clears H f) :
    ∃ e : AdicCompletion (H.map (algebraMap A T)) T ≃+*
      AdicCompletion (H.map (algebraMap A S)) S,
      ∀ x, e (algebraMap T _ (f x)) = algebraMap S _ x := by
  let b (n : ℕ) := ((Ideal.quotEquivOfEq (Ideal.map_pow (algebraMap A S) H n).symm).trans
    (hc.modPowEquiv hi n).toRingEquiv).trans
    (Ideal.quotEquivOfEq (Ideal.map_pow (algebraMap A T) H n))
  apply pcs_limit _ _ f.toRingHom b
  intro n a
  simp only [b, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    AlgEquiv.coe_toRingEquiv, MixedOrders.Clears.modPowEquiv_mk, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]

private theorem pcs_delta_equiv {S T : Type u} [CommRing S] [CommRing T]
    {p : ℕ} [Fact p.Prime] [DeltaRing p S] (e : T ≃+* S) :
    ∃ δ : DeltaRing p T, ∀ x : T,
      e (δ.delta x) = DeltaRing.delta p (e x) := by
  let δ : DeltaRing p T :=
    { delta := fun x => e.symm (DeltaRing.delta p (e x))
      delta_zero := by rw [map_zero, DeltaRing.delta_zero, map_zero]
      delta_one := by rw [map_one, DeltaRing.delta_one, map_zero]
      delta_add := fun x y => by
        simp only [map_add, DeltaRing.delta_add, DeltaRing.map_addCorrection, e.symm_apply_apply]
      delta_mul := fun x y => by
        simp only [map_mul, DeltaRing.delta_mul, map_add, map_natCast, map_pow, e.symm_apply_apply] }
  exact ⟨δ, fun _ => e.apply_symm_apply _⟩

private theorem pcs_transport {S T R : Type u} [CommRing S] [CommRing T] [CommRing R]
    {p : ℕ} [Fact p.Prime] [DeltaRing p S] (I : Ideal S) (hp : (p : S) ∈ I)
    (e : T ≃+* AdicCompletion I S) (a : R →+* S) (b : R →+* T)
    (he : ∀ x, e (b x) = algebraMap S (AdicCompletion I S) (a x)) (φ : R →+* R)
    (h : ∀ x, a (φ x) = a x ^ p + p * DeltaRing.delta p (a x)) :
    ∃ δ : DeltaRing p T, ∀ x : R, b (φ x) = b x ^ p + p * δ.delta (b x) := by
  let := DeltaRing.adicCompletion hp
  obtain ⟨d,hd⟩ := pcs_delta_equiv (p := p) e
  refine ⟨d, fun x => e.injective ?_⟩
  rw [map_add, map_mul, map_pow, map_natCast, hd, he, he, h, map_add, map_mul, map_natCast,
    map_pow, DeltaRing.delta_adicCompletion_algebraMap hp]

end
section

variable {A : Type u} [CommRing A] {G : Prism A} (N : Normalized G) (σ : Type u)
  (K : Ideal (MvPolynomial σ A)) (p : Nat.Primes) (k : Choice)

local notation "P" => MvPolynomial σ A
local notation "V" => Localization (Algebra.algebraMapSubmonoid P N.denoms)
local notation "L" => Localization (Algebra.algebraMapSubmonoid P (N.primeDenoms p))
local notation "U" => primeFractions N σ p K
local notation "F" => adams N σ k K
local notation "H" => (Ideal.span {(p.val : A)} ⊔ G.I)
local notation "ν" => (AlgHom.comp (primeInclude N σ p) (Subalgebra.val U))

private theorem pcs_unit (q : Nat.Primes) (hq : q ≠ p) :
    ∀ d ∈ N.primeDenoms q, IsUnit (Ideal.Quotient.mk H d) := by
  let g := Ideal.Quotient.mk H
  have hu : IsUnit (g (q.val : A)) := by
    have hc : IsCoprime (p.val : A) (q.val : A) := by
      simpa only [map_natCast] using ((Nat.coprime_primes p.property q.property).mpr
        fun h => hq (Subtype.ext h.symm)).isCoprime.map (Int.castRingHom A)
    obtain ⟨a, c, h⟩ := hc
    refine IsUnit.of_mul_eq_one (g c) ?_
    rw [← map_mul, ← map_one g, Ideal.Quotient.eq]
    refine Ideal.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨-a, ?_⟩)
    linear_combination -h
  have hs : G.I ≤ RingHom.ker g := by rw [Ideal.mk_ker]; exact le_sup_right
  have h : N.primeDenoms q ≤ (IsUnit.submonoid _).comap g := by
    refine Submonoid.closure_le.mpr ?_
    rintro d (hd | ⟨j,rfl⟩)
    · exact (Set.mem_singleton_iff.mp hd).symm ▸ hu
    · change IsUnit (g _)
      rw [PrimeReduction.map_d N g hs q j, ← map_natCast g]
      exact hu
  exact fun _ hd => h hd

private theorem pcs_inj : Function.Injective ν := by
  let := N.torsionFree
  have hreg : N.denoms ≤ nonZeroDivisors A := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ (⟨k, hk, rfl⟩ | ⟨n, hn, rfl⟩)
    · refine mem_nonZeroDivisors_iff_left.mpr fun x hx => ?_
      exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hk).mp
        (by simpa only [zsmul_eq_mul] using hx)
    · exact (isLeftRegular_iff_isRegular.mp (N.regular n hn)).mem_nonZeroDivisors
  let M := Algebra.algebraMapSubmonoid P N.denoms
  have hi : Function.Injective (algebraMap P (Localization M)) := by
    apply IsLocalization.injective (M := M)
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    ext m
    apply mem_nonZeroDivisors_iff_left.mp (hreg ha)
    simpa only [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using congrArg (fun f : P => f.coeff m) hx
  have h : Function.Injective (primeInclude N σ p) := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq
      (Algebra.algebraMapSubmonoid P (N.primeDenoms p)) (primeInclude N σ p).toRingHom).mpr ?_
    intro x y
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    exact ⟨fun h => ((primeInclude N σ p).commutes x).symm.trans
      ((congrArg (primeInclude N σ p) h).trans ((primeInclude N σ p).commutes y)),
      fun h => congrArg _ (hi h)⟩
  exact fun _ _ hxy => Subtype.ext (h hxy)

private theorem pcs_clear_prime (z : fractions N σ K) :
    ∃ d : A, IsUnit (Ideal.Quotient.mk H d) ∧ ∃ y : U, algebraMap A V d * z.val = ν y := by
  let B := (ν).range
  let E := ⋃ q : Nat.Primes, primeInclude N σ q '' (primeFractions N σ q K : Set _)
  have h : B ≤ fractions N σ K := by
    rintro _ ⟨y,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p,y.val,y.property,rfl⟩)
  have he : fractions N σ K ≤ Algebra.adjoin P ((B : Set V) ∪ E) :=
    Algebra.adjoin_mono Set.subset_union_right
  have hd (x : V) (hx : x ∈ E) :
      ∃ d : A, IsUnit (Ideal.Quotient.mk H d) ∧ algebraMap A V d * x ∈ B := by
    obtain ⟨q,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
    by_cases hq : q = p
    · subst q
      exact ⟨1, isUnit_one.map _, by rw [map_one, one_mul]; exact ⟨⟨y,hy⟩,rfl⟩⟩
    obtain ⟨⟨w,s⟩, hs⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid P (N.primeDenoms q)) y
    obtain ⟨d, hd, heq⟩ := s.property
    refine ⟨d, pcs_unit N p q hq d hd, ?_⟩
    rw [IsScalarTower.algebraMap_apply A P V, heq, mul_comm, ← (primeInclude N σ q).commutes,
      ← map_mul, hs, AlgHom.commutes]
    exact B.algebraMap_mem _
  obtain ⟨d,hd,y,hy⟩ := MixedOrders.clears_of_generators H h E he hd z
  obtain ⟨w, hw⟩ := y.property
  exact ⟨d, hd, w, (congrArg Subtype.val hy).trans hw.symm⟩

private theorem pcs_clear (z : F) :
    ∃ d : A, IsUnit (Ideal.Quotient.mk H d) ∧ ∃ y : U, algebraMap A V d * z.val = ν y := by
  cases k with
  | primePower => exact pcs_clear_prime N σ K p z
  | all =>
    have hunit (n : ℕ) (hn : MixedOrders.IsMixed n) : IsUnit (Ideal.Quotient.mk G.I (N.d n)) :=
      (N.residue_mixed n hn).symm ▸ isUnit_one
    have hc := (MixedOrders.clears (fractions N σ K) K (psiNat G σ) N.d
      (mixed_isUnit N σ) hunit).mono (show G.I ≤ H from le_sup_right)
    obtain ⟨a,ha,w,hw⟩ := hc z
    obtain ⟨d,hd,y,hy⟩ := pcs_clear_prime N σ K p w
    have he : algebraMap A V a * z.val = w.val := congrArg Subtype.val hw
    exact ⟨d*a, by rw [map_mul]; exact hd.mul ha, y, by rw [map_mul, mul_assoc, he, hy]⟩

local notation "HU" => Ideal.map (algebraMap A U) H
local notation "HF" => Ideal.map (algebraMap A F) H
local notation "C" => AdicCompletion HU U
local notation "D" => AdicCompletion HF F
local notation "j" => RingHom.comp (algebraMap U C) (algebraMap P U)
local notation "l" => RingHom.comp (algebraMap F D) (algebraMap P F)

private theorem pcs_local :
    ∃ e : D ≃+* C, ∀ x : P, e (l x) = j x := by
  have hsub : fractions N σ K ≤ F := by
    cases k with
    | primePower => exact le_rfl
    | all => exact MixedOrders.le_fractions _ _ _ _ _
  let f := (ν).codRestrict (F) fun y =>
    hsub (Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, y.val, y.property, rfl⟩))
  have hi : Function.Injective (f.restrictScalars A) :=
    fun _ _ h => pcs_inj N σ K p (congrArg Subtype.val h)
  have hc : MixedOrders.Clears H (f.restrictScalars A) := by
    intro z
    obtain ⟨d,hd,y,hy⟩ := pcs_clear N σ K p k z
    exact ⟨d,hd,y,Subtype.ext hy⟩
  obtain ⟨e, he⟩ := pcs_equiv H _ hi hc
  exact ⟨e, fun x => (congrArg (fun z => e (algebraMap F D z)) (f.commutes x).symm).trans
    (he (algebraMap P U x))⟩

/-- The completions for the two choices of orders agree on all
polynomials, via the common completion for the single prime. -/
theorem jointAdams_choices (k' : Choice) :
    let F' := adams N σ k' K
    let D' := AdicCompletion (Ideal.map (algebraMap A F') H) F'
    ∃ e : D ≃+* D', ∀ x : P, e (l x) = algebraMap F' D' (algebraMap P F' x) := by
  intro F' D'
  obtain ⟨u, hu⟩ := pcs_local N σ K p k
  obtain ⟨v, hv⟩ := pcs_local N σ K p k'
  exact ⟨u.trans v.symm, fun x => (congrArg v.symm ((hu x).trans
    (hv x).symm)).trans (v.symm_apply_apply _)⟩

local instance pcs_prime : Fact p.val.Prime := ⟨p.property⟩

private theorem pcs_local_delta :
    ∃ δ : DeltaRing p.val U, ∀ x : P,
      algebraMap P U (polyPsi G σ p.val p.property.ne_zero x) =
        algebraMap P U x ^ p.val + p.val * δ.delta (algebraMap P U x) := by
  obtain ⟨δ, hφ, hδ, _⟩ := PrimeReduction.localizedDelta_spec N σ p
  let := δ
  have closed (x : L) (hx : x ∈ U) : DeltaRing.delta p.val x ∈ U := by
    rw [hδ]
    exact Algebra.mem_sInf.mpr fun S h => h.2 x ((show U ≤ S from sInf_le h) hx)
  refine ⟨DeltaRing.subring (U).toSubring closed, fun x => Subtype.ext ?_⟩
  have hd := DeltaRing.coe_delta_subring (U).toSubring closed (algebraMap P U x)
  have h := primePhi_algebraMap N σ p x
  rw [← hφ, DeltaRing.frobenius_apply] at h
  exact h.symm.trans (congrArg (fun t => (algebraMap P L x) ^ p.val + p.val * t) hd.symm)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The toric Frobenius extends
to the joint completion of either Adams algebra as a δ-Frobenius. -/
theorem jointAdams_delta :
    ∃ δ : DeltaRing p.val D, ∀ x : P, l (polyPsi G σ p.val p.property.ne_zero x) =
      l x ^ p.val + p.val * δ.delta (l x) := by
  obtain ⟨δ, hδ⟩ := pcs_local_delta N σ K p
  let := δ
  have hp : (p.val : ↥U) ∈ HU := by
    rw [← map_natCast (algebraMap A U)]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  obtain ⟨e,he⟩ := pcs_local N σ K p k
  exact pcs_transport HU hp e (algebraMap P U) l he (polyPsi G σ p.val p.property.ne_zero) hδ

end
end Masullo.ADIV.AllOrders
