module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham
public import Masullo.PartII.Chapter3.Crystals.UncompletedTaylorBridge

import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.Algebra.Module.LocalizedModule.Away
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts

/-!

To check integrability and factorial divisibility, work on principal opens over framed
affine charts. Change coordinates on the generators and then extend by the Leibniz rule.
Divisibility by a fixed factorial can be tested on a finite principal cover.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Realization
open scoped TensorProduct
open KaehlerDifferential
universe u

-- The coordinate calculations are the private helpers of GeneralBases/Sec6b.
section
private def etaleKaehlerBasis {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) :
    Module.Basis (Fin d) R (KaehlerDifferential A R) :=
  letI : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  haveI : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  haveI : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  ((KaehlerDifferential.mvPolynomialBasis A (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial (Fin d) A) R)

private theorem etaleKaehlerBasis_apply {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j : Fin d) :
    etaleKaehlerBasis t ht j = KaehlerDifferential.D A R (t j) := by
  let : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  have : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  dsimp only [etaleKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D]
  show KaehlerDifferential.D A R (MvPolynomial.aeval (R := A) t (MvPolynomial.X j)) = _
  rw [MvPolynomial.aeval_X]

private def etaleCoordDeriv {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j : Fin d) :
    Derivation A R R :=
  ((etaleKaehlerBasis t ht).coord j).compDer (KaehlerDifferential.D A R)

private theorem etaleCoordDeriv_apply_coord {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j i : Fin d) :
    etaleCoordDeriv t ht j (t i) = if j = i then 1 else 0 := by
  change (etaleKaehlerBasis t ht).coord j (KaehlerDifferential.D A R (t i)) = _
  rw [← etaleKaehlerBasis_apply t ht i, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

private theorem etale_derivation_eq_zero {A R M : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R)
    (δ : Derivation A R M) (hδ : ∀ i, δ (t i) = 0) :
    ∀ x, δ x = 0 := by
  let : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  have : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  let : Module (MvPolynomial (Fin d) A) M :=
    Module.compHom M (algebraMap (MvPolynomial (Fin d) A) R)
  have : IsScalarTower (MvPolynomial (Fin d) A) R M :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A (MvPolynomial (Fin d) A) M :=
    IsScalarTower.of_algebraMap_smul fun a m ↦ by
      change algebraMap (MvPolynomial (Fin d) A) R (algebraMap A _ a) • m = a • m
      rw [← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have hvan : ∀ p : MvPolynomial (Fin d) A, δ (algebraMap (MvPolynomial (Fin d) A) R p) = 0 := by
    have hcomp : δ.compAlgebraMap (MvPolynomial (Fin d) A) = 0 := by
      apply MvPolynomial.derivation_ext
      intro i
      change δ (MvPolynomial.aeval (R := A) t (MvPolynomial.X i)) = 0
      rw [MvPolynomial.aeval_X]
      exact hδ i
    intro p
    exact DFunLike.congr_fun hcomp p
  let δ' : Derivation (MvPolynomial (Fin d) A) R M :=
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun p x ↦ by
        show δ (algebraMap (MvPolynomial (Fin d) A) R p * x) =
          algebraMap (MvPolynomial (Fin d) A) R p • δ x
        rw [Derivation.leibniz, hvan p, smul_zero, add_zero]
      map_one_eq_zero' := δ.map_one_eq_zero
      leibniz' := δ.leibniz }
  intro x
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (Fin d) A) R) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have h0 : KaehlerDifferential.D (MvPolynomial (Fin d) A) R x = 0 := Subsingleton.elim _ _
  have hcomp := Derivation.liftKaehlerDifferential_comp_D δ' x
  rw [h0, map_zero] at hcomp
  exact hcomp.symm

private theorem etaleCoordDeriv_commute {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (i j : Fin d) (x : R) :
    etaleCoordDeriv t ht i (etaleCoordDeriv t ht j x) =
      etaleCoordDeriv t ht j (etaleCoordDeriv t ht i x) := by
  let θi := etaleCoordDeriv t ht i
  let θj := etaleCoordDeriv t ht j
  let δ : Derivation A R R :=
    { toFun := fun r ↦ θi (θj r) - θj (θi r)
      map_add' := fun a b ↦ by
        simp only [map_add]
        abel
      map_smul' := fun a r ↦ by
        simp only [Derivation.map_smul_of_tower, smul_sub, RingHom.id_apply]
      map_one_eq_zero' := by
        show θi (θj 1) - θj (θi 1) = 0
        simp only [Derivation.map_one_eq_zero, map_zero, sub_self]
      leibniz' := fun a b ↦ by
        show θi (θj (a * b)) - θj (θi (a * b)) =
          a • (θi (θj b) - θj (θi b)) + b • (θi (θj a) - θj (θi a))
        simp only [Derivation.leibniz, map_add, smul_eq_mul]
        ring }
  have h0 : δ x = 0 := etale_derivation_eq_zero t ht δ (fun k ↦ by
    show θi (θj (t k)) - θj (θi (t k)) = 0
    rw [etaleCoordDeriv_apply_coord t ht j k, etaleCoordDeriv_apply_coord t ht i k]
    split_ifs <;> simp only [Derivation.map_one_eq_zero, map_zero, sub_self]) x
  exact sub_eq_zero.mp h0

private def RingHomModule {R S : Type*} [CommRing R] [CommRing S] (_ : R →+* S) : Type _ := S

private instance instRingHomModuleAddCommGroup {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    AddCommGroup (RingHomModule f) :=
  inferInstanceAs (AddCommGroup S)

private instance instRingHomModuleModule {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Module R (RingHomModule f) :=
  Module.compHom S f

private instance instRingHomModuleBaseModule {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] (f : R →+* S) : Module A (RingHomModule f) :=
  Module.compHom S (f.comp (algebraMap A R))

private instance instRingHomModuleTower {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] (f : R →+* S) : IsScalarTower A R (RingHomModule f) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private theorem etaleCoordDeriv_iterate_dvd {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j : Fin d) (k : ℕ) (x : R) :
    ∃ y : R, ((etaleCoordDeriv t ht j)^[k]) x = k.factorial • y := by
  let : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  have : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  let I : ℕ → Ideal (Polynomial R) := fun r ↦ Ideal.span {Polynomial.X ^ (r + 1)}
  let Q : ℕ → Type _ := fun r ↦ Polynomial R ⧸ I r
  let mk : ∀ r, Polynomial R →+* Q r := fun r ↦ Ideal.Quotient.mk (I r)
  let cR : ∀ r, R →+* Q r := fun r ↦ (mk r).comp Polynomial.C
  let cA : ∀ r, A →+* Q r := fun r ↦ (cR r).comp (algebraMap A R)
  let : Algebra A (Q k) := (cA k).toAlgebra
  let shift : Fin d → Q k := fun i ↦
    mk k (Polynomial.C (t i) + if i = j then Polynomial.X else 0)
  let : Algebra (MvPolynomial (Fin d) A) (Q k) :=
    (MvPolynomial.aeval (R := A) shift).toRingHom.toAlgebra
  let J : Ideal (Q k) := Ideal.span {mk k Polynomial.X}
  have hJ : IsNilpotent J := by
    refine ⟨k + 1, ?_⟩
    rw [Ideal.zero_eq_bot, Ideal.span_singleton_pow, ← map_pow, Ideal.span_singleton_eq_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let g0 : R →+* Q k ⧸ J := (Ideal.Quotient.mk J).comp (cR k)
  have hg0 : ∀ p : MvPolynomial (Fin d) A,
      g0 (algebraMap (MvPolynomial (Fin d) A) R p) = algebraMap (MvPolynomial (Fin d) A) (Q k ⧸ J) p := by
    have heq : g0.comp (MvPolynomial.aeval (R := A) t).toRingHom =
        (Ideal.Quotient.mk J).comp (MvPolynomial.aeval (R := A) shift).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, g0, cR, shift]
        rw [map_add, map_add]
        have hxi : Ideal.Quotient.mk J (mk k (if i = j then Polynomial.X else 0)) = 0 := by
          split_ifs
          · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
          · simp only [map_zero]
        rw [hxi, add_zero]
    intro p
    exact DFunLike.congr_fun heq p
  let g : R →ₐ[MvPolynomial (Fin d) A] Q k ⧸ J :=
    { g0 with commutes' := hg0 }
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_lift J hJ g
  let proj : ∀ r, r ≤ k → Q k →+* Q r := fun r hr ↦
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow Polynomial.X (Nat.succ_le_succ hr)))
  let φr : ∀ r, r ≤ k → R →+* Q r := fun r hr ↦ (proj r hr).comp φ.toRingHom
  let step : ∀ r, Q (r + 1) →+* Q r := fun r ↦
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow Polynomial.X (Nat.le_succ (r + 1))))
  have hstep_proj : ∀ r (hr : r + 1 ≤ k) (q : Q k),
      step r (proj (r + 1) hr q) = proj r (Nat.le_of_succ_le hr) q := by
    intro r hr q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl
  let derivQ : ∀ r, Q (r + 1) →+ Q r := fun r ↦
    QuotientAddGroup.lift (I (r + 1)).toAddSubgroup
      ((mk r).toAddMonoidHom.comp Polynomial.derivative.toAddMonoidHom) (by
        intro p hp
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hp
        show mk r (Polynomial.derivative p) = 0
        rw [hq, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
        refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.add_mem _ ?_ ?_)
        · refine Ideal.mem_span_singleton.mpr ⟨Polynomial.C ((r + 1 + 1 : ℕ) : R) * q, ?_⟩
          simp only [Nat.add_sub_cancel]
          ring
        · exact Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left
            (pow_dvd_pow Polynomial.X (Nat.le_succ (r + 1))) _))
  have hderivQ_mk : ∀ r (p : Polynomial R), derivQ r (mk (r + 1) p) = mk r (Polynomial.derivative p) :=
    fun _ _ ↦ rfl
  have hderivQ_mul : ∀ r (a b : Q (r + 1)),
      derivQ r (a * b) = step r a * derivQ r b + step r b * derivQ r a := by
    intro r a b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    show mk r (Polynomial.derivative (p * q)) =
      mk r p * mk r (Polynomial.derivative q) + mk r q * mk r (Polynomial.derivative p)
    rw [Polynomial.derivative_mul, map_add, map_mul, map_mul]
    ring
  have hderiv_comm : ∀ r (hr : r + 1 ≤ k) (y : R),
      derivQ r (φr (r + 1) hr y) = φr r (Nat.le_of_succ_le hr) (etaleCoordDeriv t ht j y) := by
    intro r hr
    let hr' : r ≤ k := Nat.le_of_succ_le hr
    let θj := etaleCoordDeriv t ht j
    have hstep_φ : ∀ y : R, step r (φr (r + 1) hr y) = φr r hr' y :=
      fun y ↦ hstep_proj r hr (φ y)
    have hsmul_φr : ∀ (a : A) (y : R), φr (r + 1) hr (a • y) =
        mk (r + 1) (Polynomial.C (algebraMap A R a)) * φr (r + 1) hr y := by
      intro a y
      rw [Algebra.smul_def, map_mul]
      congr 1
      have ha : algebraMap A R a = algebraMap (MvPolynomial (Fin d) A) R (MvPolynomial.C a) :=
        (MvPolynomial.aeval_C t a).symm
      rw [ha]
      change proj (r + 1) hr (φ (algebraMap (MvPolynomial (Fin d) A) R (MvPolynomial.C a))) = _
      rw [φ.commutes]
      change proj (r + 1) hr (MvPolynomial.aeval (R := A) shift (MvPolynomial.C a)) = _
      rw [MvPolynomial.aeval_C, ← ha]
      rfl
    let δ : Derivation A R (RingHomModule (φr r hr')) :=
      { toFun := fun y ↦ derivQ r (φr (r + 1) hr y) - φr r hr' (θj y)
        map_add' := fun a b ↦ by
          show (derivQ r (φr (r + 1) hr (a + b)) - φr r hr' (θj (a + b)) : Q r) =
            (derivQ r (φr (r + 1) hr a) - φr r hr' (θj a)) +
              (derivQ r (φr (r + 1) hr b) - φr r hr' (θj b))
          simp only [map_add]
          abel
        map_smul' := fun a y ↦ by
          show (derivQ r (φr (r + 1) hr (a • y)) - φr r hr' (θj (a • y)) : Q r) =
            φr r hr' (algebraMap A R a) * (derivQ r (φr (r + 1) hr y) - φr r hr' (θj y))
          rw [hsmul_φr a y, hderivQ_mul, Derivation.map_smul_of_tower, Algebra.smul_def, map_mul]
          have hc0 : derivQ r (mk (r + 1) (Polynomial.C (algebraMap A R a))) = 0 := by
            rw [hderivQ_mk, Polynomial.derivative_C, map_zero]
          have hstep_c : step r (mk (r + 1) (Polynomial.C (algebraMap A R a))) =
              φr r hr' (algebraMap A R a) := by
            have h1 : φr (r + 1) hr (algebraMap A R a) =
                mk (r + 1) (Polynomial.C (algebraMap A R a)) := by
              simpa only [Algebra.smul_def, mul_one, map_one] using hsmul_φr a 1
            rw [← h1]
            exact hstep_φ (algebraMap A R a)
          rw [hc0, mul_zero, add_zero, hstep_c, mul_sub]
        map_one_eq_zero' := by
          show (derivQ r (φr (r + 1) hr 1) - φr r hr' (θj 1) : Q r) = 0
          rw [map_one, Derivation.map_one_eq_zero, map_zero, sub_zero]
          exact (hderivQ_mk r 1).trans (by rw [Polynomial.derivative_one, map_zero])
        leibniz' := fun a b ↦ by
          show (derivQ r (φr (r + 1) hr (a * b)) - φr r hr' (θj (a * b)) : Q r) =
            φr r hr' a * (derivQ r (φr (r + 1) hr b) - φr r hr' (θj b)) +
            φr r hr' b * (derivQ r (φr (r + 1) hr a) - φr r hr' (θj a))
          rw [map_mul, hderivQ_mul, hstep_φ, hstep_φ, Derivation.leibniz, map_add,
            smul_eq_mul, smul_eq_mul, map_mul, map_mul]
          ring }
    intro y
    have h0 : (δ y : Q r) = 0 := etale_derivation_eq_zero t ht δ (fun i ↦ by
      show (derivQ r (φr (r + 1) hr (t i)) - φr r hr' (θj (t i)) : Q r) = 0
      have hti : φ (t i) = shift i := by
        have h1 : t i = algebraMap (MvPolynomial (Fin d) A) R (MvPolynomial.X i) :=
          (MvPolynomial.aeval_X t i).symm
        rw [h1, φ.commutes]
        exact MvPolynomial.aeval_X shift i
      have h1 : φr (r + 1) hr (t i) =
          mk (r + 1) (Polynomial.C (t i) + if i = j then Polynomial.X else 0) := by
        change proj (r + 1) hr (φ (t i)) = _
        rw [hti]
        rfl
      rw [h1, hderivQ_mk, etaleCoordDeriv_apply_coord t ht j i]
      by_cases hij : j = i
      · subst hij
        simp only [↓reduceIte, Polynomial.derivative_add, Polynomial.derivative_C,
          Polynomial.derivative_X, zero_add, map_one, sub_self]
      · have hji : i ≠ j := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, add_zero, Polynomial.derivative_C, map_zero, sub_self]) y
    exact sub_eq_zero.mp h0
  have hcast : ∀ {a b : ℕ} (hab : a = b) (ha : a ≤ k) (hb : b ≤ k) (p : Polynomial R) (y : R),
      mk a p = φr a ha y → mk b p = φr b hb y := by
    rintro a _ rfl _ _ p y h
    exact h
  have hind : ∀ (m r : ℕ) (hmr : m + r ≤ k) (y : R) (p : Polynomial R),
      mk (m + r) p = φr (m + r) hmr y →
      mk r ((Polynomial.derivative^[m]) p) = φr r (Nat.le_trans (Nat.le_add_left r m) hmr)
        (((etaleCoordDeriv t ht j)^[m]) y) := by
    intro m
    induction m with
    | zero =>
      intro r hmr y p hp
      exact hcast (Nat.zero_add r) hmr (Nat.le_trans (Nat.le_add_left r 0) hmr) p y hp
    | succ m ih =>
      intro r hmr y p hp
      have hmr' : (m + r) + 1 ≤ k := by omega
      have hp' : mk ((m + r) + 1) p = φr ((m + r) + 1) hmr' y :=
        hcast (Nat.succ_add m r) hmr hmr' p y hp
      have h1 : mk (m + r) (Polynomial.derivative p) =
          φr (m + r) (Nat.le_of_succ_le hmr') (etaleCoordDeriv t ht j y) := by
        rw [← hderivQ_mk (m + r) p, ← hderiv_comm (m + r) hmr' y]
        exact congrArg (derivQ (m + r)) hp'
      have h2 := ih r (Nat.le_of_succ_le hmr') (etaleCoordDeriv t ht j y) (Polynomial.derivative p) h1
      simpa only [Function.iterate_succ_apply] using h2
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (φ x)
  have hpk : mk k p = φr k le_rfl x := by
    change mk k p = proj k le_rfl (φ x)
    rw [← hp]
    rfl
  have hfinal := hind k 0 (by omega) x p (hcast (Nat.add_zero k).symm le_rfl (by omega) p x hpk)
  let ev0 : Q 0 →+* R :=
    Ideal.Quotient.lift (I 0) (Polynomial.evalRingHom 0) (by
      intro q hq
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hq
      simp only [hu, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (Nat.succ_ne_zero 0), zero_mul])
  let evk : Q k →+* R := ev0.comp (proj 0 (Nat.zero_le k))
  have hev_φ : ∀ y : R, evk (φ y) = y := by
    let evJ : Q k ⧸ J →+* R :=
      Ideal.Quotient.lift J evk (by
        intro q hq
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hq
        rw [hu, map_mul]
        have hx0 : evk (mk k Polynomial.X) = 0 := by
          show Polynomial.eval 0 Polynomial.X = 0
          exact Polynomial.eval_X
        rw [hx0, zero_mul])
    intro y
    have h1 : evk (φ y) = evJ (Ideal.Quotient.mk J (φ y)) := rfl
    rw [h1]
    have h2 : Ideal.Quotient.mk J (φ y) = g y := DFunLike.congr_fun hφ y
    rw [h2]
    show Polynomial.eval 0 (Polynomial.C y) = y
    exact Polynomial.eval_C
  have hcoeff := congrArg ev0 hfinal
  have hlhs : ev0 (mk 0 ((Polynomial.derivative^[k]) p)) = k.factorial • p.coeff k := by
    show ((Polynomial.derivative^[k]) p).eval 0 = _
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, Nat.zero_add,
      Nat.descFactorial_self]
  have hrhs : ev0 (φr 0 (Nat.zero_le k) (((etaleCoordDeriv t ht j)^[k]) x)) =
      ((etaleCoordDeriv t ht j)^[k]) x := hev_φ _
  rw [hlhs, hrhs] at hcoeff
  exact ⟨p.coeff k, hcoeff.symm⟩
end

section Iterates
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

private def forms_nil (T : M →+ M) (q : ℕ) (x : M) : Prop :=
  ∃ k : ℕ, ∃ y : M, T^[k] x = q • y

private theorem forms_later (T : M →+ M) (q : ℕ) (x : M) (hx : forms_nil T q x) :
    ∃ k : ℕ, ∀ j ≥ k, ∃ y : M, T^[j] x = q • y := by
  obtain ⟨k,y,h⟩ := hx
  refine ⟨k, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact ⟨y,h⟩
  | succ j _ ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨T z, by rw [Function.iterate_succ_apply', hz, map_nsmul]⟩

private theorem forms_nil_add (T : M →+ M) (q : ℕ) (x y : M)
    (hx : forms_nil T q x) (hy : forms_nil T q y) : forms_nil T q (x+y) := by
  obtain ⟨k,hk⟩ := forms_later T q x hx
  obtain ⟨l,hl⟩ := forms_later T q y hy
  obtain ⟨a,ha⟩ := hk (max k l) (le_max_left _ _)
  obtain ⟨b,hb⟩ := hl (max k l) (le_max_right _ _)
  have hadd (n : ℕ) : T^[n] (x+y) = T^[n] x + T^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  exact ⟨max k l, a+b, by rw [hadd, ha, hb, smul_add]⟩

private theorem forms_nil_mul (T : M →+ M) (δ : R → R)
    (h : ∀ a x, T (a • x) = a • T x + δ a • x) (q : ℕ) (a : R) (x : M)
    (ha : ∃ l : ℕ, ∃ b : R, δ^[l] a = q • b) (hx : forms_nil T q x) :
    forms_nil T q (a • x) := by
  obtain ⟨l,b,hb⟩ := ha
  obtain ⟨k,y,hy⟩ := hx
  induction k generalizing x a l with
  | zero =>
    have he : x = q • y := hy
    exact ⟨0,a • y, by rw [Function.iterate_zero_apply, he, smul_comm]⟩
  | succ k ih =>
    induction l generalizing a with
    | zero =>
      have he : a = q • b := hb
      exact ⟨0,b • x, by rw [Function.iterate_zero_apply, he, smul_assoc]⟩
    | succ l il =>
      have hp : forms_nil T q (a • T x) := ih a (T x) (l+1) hb (by
        rw [← Function.iterate_succ_apply]; exact hy)
      have hq : forms_nil T q (δ a • x) := il (δ a) (by
        rw [← Function.iterate_succ_apply]; exact hb)
      obtain ⟨n,z,hz⟩ := forms_nil_add T q _ _ hp hq
      exact ⟨n+1,z,by rw [Function.iterate_succ_apply, h, hz]⟩
end Iterates

section Frames
variable {S R M P : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [AddCommGroup P] [Module R P] {d : ℕ} (t : Fin d → R)
  (c : TauCeti.ModuleConnection (D S R) P)

-- Extract coefficients against the dual basis.
private def forms_eval (b : Module.Basis (Fin d) R Ω[R⁄S]) (j : Fin d) :
    P ⊗[R] Ω[R⁄S] →ₗ[R] P :=
  (TensorProduct.rid R P).toLinearMap.comp ((b.coord j).lTensor P)

private theorem forms_eval_sum (b : Module.Basis (Fin d) R Ω[R⁄S]) (j : Fin d)
    (v : Fin d → P) :
    forms_eval b j (∑ i, v i ⊗ₜ[R] b i) = v j := by
  rw [map_sum, Finset.sum_eq_single j]
  · simp only [forms_eval, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ↓reduceIte,
      LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, one_smul]
  · intro i _ hi
    simp only [forms_eval, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hi,
      ↓reduceIte, TensorProduct.tmul_zero, map_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

private theorem forms_expand (b : Module.Basis (Fin d) R Ω[R⁄S]) (z : P ⊗[R] Ω[R⁄S]) :
    z = ∑ i, forms_eval b i z ⊗ₜ[R] b i := by
  induction z using TensorProduct.inductionOn with
  | tmul x w =>
    calc
      _ = x ⊗ₜ[R] (∑ i, b.repr w i • b i) := congrArg (fun a => x ⊗ₜ[R] a) (b.sum_repr w).symm
      _ = _ := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [forms_eval, LinearMap.comp_apply, LinearMap.lTensor_tmul,
          LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul, Module.Basis.coord_apply,
          TensorProduct.smul_tmul]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ← hx, ← hy]

-- Descend on the sum of coordinate bounds for the given section modulo q.
-- The other bounds survive a coordinate step because the operators commute.
private theorem frame_induct {r : ℕ} (θ : Fin r → (M →+ M))
    (hc : ∀ i j x, θ i (θ j x) = θ j (θ i x)) (q : ℕ) (Q : M → Prop)
    (hzero : ∀ x, Q (q • x)) (hstep : ∀ x, (∀ i, Q (θ i x)) → Q x)
    (x : M) (h : ∀ i, forms_nil (θ i) q x) : Q x := by
  choose k y hy using h
  suffices ∀ n : ℕ, ∀ (z : M) (b : Fin r → ℕ), (∑ i, b i) = n →
      (∀ i, ∃ w, (θ i)^[b i] z = q • w) → Q z from
    this _ x k rfl (fun i => ⟨y i, hy i⟩)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z b hn hz
    apply hstep
    intro j
    obtain ⟨w, hw⟩ := hz j
    by_cases h : b j = 0
    · rw [h, Function.iterate_zero_apply] at hw
      rw [hw, map_nsmul]
      exact hzero _
    let b' (i : Fin r) := if i = j then b i - 1 else b i
    have lt : (∑ i, b' i) < n := by
      rw [← hn]
      apply Finset.sum_lt_sum
      · intro i _
        dsimp only [b']
        split <;> omega
      · exact ⟨j, Finset.mem_univ _, by simp only [b', ↓reduceIte]; omega⟩
    apply ih _ lt (θ j z) b' rfl
    intro i
    by_cases hij : i = j
    · subst i
      exact ⟨w, by rw [← Function.iterate_succ_apply, show (b' j).succ = b j by
        simp only [b', ↓reduceIte]; omega, hw]⟩
    · obtain ⟨v,hv⟩ := hz i
      have comm : Function.Commute (θ i) (θ j) := hc i j
      refine ⟨θ j v, ?_⟩
      rw [show b' i = b i from ite_eq_right hij, comm.iterate_left (b i) z, hv, map_nsmul]

private theorem frame_nil_sum {r : ℕ} (T : P →+ P) (q : ℕ) (a : Fin r → P)
    (h : ∀ i, forms_nil T q (a i)) :
    forms_nil T q (∑ i, a i) := by
  suffices ∀ s : Finset (Fin r), forms_nil T q (∑ i ∈ s, a i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by rw [Finset.sum_empty, Function.iterate_zero_apply, smul_zero]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact forms_nil_add T q _ _ (h i) ih

private theorem frame_commute {r : ℕ} (s : Fin r → R) (e : M →+ P)
    (θ : Fin r → (M →+ M)) (hc : ∀ i j x, θ i (θ j x) = θ j (θ i x))
    (T : Fin d → (P →+ P)) (δ : Fin d → R → R)
    (hL : ∀ i a x, T i (a • x) = a • T i x + δ i a • x)
    (hres : ∀ i x, T i (e x) = ∑ j, δ i (s j) • e (θ j x))
    (i j : Fin d) (comm : ∀ a, δ i (δ j a) = δ j (δ i a)) (v : M) :
    T i (T j (e v)) = T j (T i (e v)) := by
  have hex (a b : Fin d) : T a (T b (e v)) =
      (∑ k, ∑ l, (δ b (s k) * δ a (s l)) • e (θ l (θ k v))) +
      ∑ k, δ a (δ b (s k)) • e (θ k v) := by
    rw [hres, map_sum]
    simp only [hL, hres, Finset.smul_sum, Finset.sum_add_distrib, mul_smul]
  rw [hex, hex]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm, hc]
  · simp only [comm]

-- On a chart over a framed open it suffices to prescribe the connection on
-- the restrictions of the original sections. These sections span by cartesianity.
theorem frame_arbitraryFrame
    (ht : letI := (MvPolynomial.aeval (R := S) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) S) R)
    (e : M →+ P) (hs : Submodule.span R (Set.range e) = ⊤)
    {r : ℕ} (s : Fin r → R) (θ : Fin r → (M →+ M))
    (he : ∀ x, c (e x) = ∑ i, e (θ i x) ⊗ₜ[R] D S R (s i))
    (hc : ∀ i j x, θ i (θ j x) = θ j (θ i x))
    (hn : ∀ (n : ℕ+) i x, ∃ k : ℕ, ∀ j ≥ k, ∃ y : M, ((θ i)^[j]) x = (n : ℕ).factorial • y) :
    ∃ T : Fin d → (P →+ P),
      (∀ x, c x = ∑ i, T i x ⊗ₜ[R] D S R (t i)) ∧
      (∀ i j x, T i (T j x) = T j (T i x)) ∧
      ∀ (n : ℕ+) i x, ∃ k : ℕ, ∀ j ≥ k, ∃ y : P, ((T i)^[j]) x = (n : ℕ).factorial • y := by
  let b := etaleKaehlerBasis t ht
  let T (i : Fin d) := (forms_eval (P := P) b i).toAddMonoidHom.comp c.toAddMonoidHom
  have hT (i : Fin d) (x : P) : T i x = forms_eval b i (c x) := rfl
  have hb (i : Fin d) : b i = D S R (t i) := etaleKaehlerBasis_apply t ht i
  let δ (i : Fin d) := etaleCoordDeriv t ht i
  have hres (i : Fin d) (x : M) : T i (e x) = ∑ j, δ i (s j) • e (θ j x) := by
    rw [hT, he, map_sum]
    rfl
  have hL (i : Fin d) (a : R) (x : P) : T i (a • x) = a • T i x + δ i a • x := by
    rw [hT, c.leibniz, map_add, map_smul, hT]
    rfl
  have hspan (x : P) : x ∈ Submodule.span R (Set.range e) := hs.symm ▸ Submodule.mem_top
  refine ⟨T, fun x => ?_, fun i j x => ?_, fun n i x => ?_⟩
  · simp_rw [← hb, hT]
    exact forms_expand b (c x)
  · induction hspan x using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v,rfl⟩ := h
      exact frame_commute s e θ hc T (fun l => δ l) hL hres i j
        (etaleCoordDeriv_commute t ht i j) v
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul a x _ hx =>
      have hδ : δ i (δ j a) = δ j (δ i a) := etaleCoordDeriv_commute t ht i j a
      simp only [hL, map_add, hx, hδ]
      abel
  · apply forms_later
    induction hspan x using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v,rfl⟩ := h
      refine frame_induct θ hc (n : ℕ).factorial
        (fun z => forms_nil (T i) (n : ℕ).factorial (e z)) ?_ ?_ v ?_
      · intro z
        exact ⟨0, e z, by rw [Function.iterate_zero_apply, map_nsmul]⟩
      · intro z hz
        have h : forms_nil (T i) (n : ℕ).factorial (T i (e z)) := by
          rw [hres]
          apply frame_nil_sum
          intro j
          exact forms_nil_mul (T i) (δ i) (hL i) _ _ _
            ⟨(n : ℕ), etaleCoordDeriv_iterate_dvd t ht i n _⟩ (hz j)
        obtain ⟨k,w,hw⟩ := h
        exact ⟨k+1,w,by rw [Function.iterate_succ_apply, hw]⟩
      · intro j
        obtain ⟨k,hk⟩ := hn n j v
        exact ⟨k,hk k le_rfl⟩
    | zero => exact ⟨0,0,by rw [Function.iterate_zero_apply, smul_zero]⟩
    | add x y _ _ hx hy => exact forms_nil_add _ _ x y hx hy
    | smul a x _ hx =>
      exact forms_nil_mul (T i) (δ i) (hL i) _ a x
        ⟨(n : ℕ), etaleCoordDeriv_iterate_dvd t ht i n a⟩ hx

end Frames

section Local
open Filter
variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module R M] {d : ℕ}

-- Use the ideal of scalars which eventually lie in the radical of the
-- annihilator modulo q. This gives a global bound with no choice of subcover.
private theorem frame_localDvd (x : ℕ → M) (q : ℕ)
    (h : ∀ p : PrimeSpectrum R, ∃ b ∉ p.asIdeal, ∃ (W : ModuleCat.{u} R)
      (f : M →ₗ[R] W), IsLocalizedModule.Away b f ∧
        ∃ k : ℕ, ∀ j ≥ k, ∃ y : W, f (x j) = q • y) :
    ∃ k : ℕ, ∀ j ≥ k, ∃ y : M, x j = q • y := by
  let I (j : ℕ) : Ideal R :=
    { carrier := {r | ∃ y : M, r • x j = q • y}
      zero_mem' := ⟨0, by rw [zero_smul, smul_zero]⟩
      add_mem' := by
        rintro a b ⟨u,hu⟩ ⟨v,hv⟩
        exact ⟨u+v, by rw [add_smul, hu, hv, smul_add]⟩
      smul_mem' := by
        rintro a b ⟨v,hv⟩
        exact ⟨a • v, by rw [smul_eq_mul, mul_smul, hv, smul_comm a]⟩ }
  let J : Ideal R :=
    { carrier := {r | ∀ᶠ j in atTop, r ∈ (I j).radical}
      zero_mem' := Eventually.of_forall (fun j => (I j).radical.zero_mem)
      add_mem' := fun ha hb => (ha.and hb).mono fun j hj => (I j).radical.add_mem hj.1 hj.2
      smul_mem' := fun a _ hb => hb.mono fun j hj => (I j).radical.smul_mem a hj }
  have h1 : (1 : R) ∈ J := by
    by_contra hn
    obtain ⟨p,hp,le⟩ := Ideal.exists_le_maximal J fun e => hn ((Ideal.eq_top_iff_one _).mp e)
    obtain ⟨b,hb,W,f,hf,k,hk⟩ := h ⟨p,hp.isPrime⟩
    apply hb
    apply le
    apply eventually_atTop.2
    refine ⟨k,fun j hj => ?_⟩
    obtain ⟨y,hy⟩ := hk j hj
    obtain ⟨l,z,hz⟩ := IsLocalizedModule.Away.surj f b y
    have he : f (b^l • x j) = f (q • z) := by
      rw [map_smul, hy, smul_comm (b^l), hz, map_nsmul]
    obtain ⟨m,hm⟩ := IsLocalizedModule.Away.exists_of_eq b he
    exact ⟨m+l, b^m • z, by rw [pow_add, mul_smul, hm, smul_comm (b^m)]⟩
  obtain ⟨k,hk⟩ := eventually_atTop.1 (show ∀ᶠ j in atTop, (1 : R) ∈ (I j).radical from h1)
  refine ⟨k, fun j hj => ?_⟩
  obtain ⟨l,y,hy⟩ := hk j hj
  exact ⟨y, by simpa only [one_pow, one_smul] using hy⟩

-- A localized frame over the same coordinates recovers the coefficients
-- of the restricted section by applying the dual basis to its connection.
private theorem frame_restrictFrame {B P : Type u} [CommRing B] [Algebra S B]
    [AddCommGroup P] [Module B P] (t : Fin d → R) (t' : Fin d → B)
    (ht' : letI := (MvPolynomial.aeval (R := S) t').toRingHom.toAlgebra
           Algebra.Etale (MvPolynomial (Fin d) S) B)
    (c : TauCeti.ModuleConnection (D S R) M) (c' : TauCeti.ModuleConnection (D S B) P)
    (f : M →+ P) (g : M ⊗[R] Ω[R⁄S] →+ P ⊗[B] Ω[B⁄S])
    (hg : ∀ x i, g (x ⊗ₜ[R] D S R (t i)) = f x ⊗ₜ[B] D S B (t' i))
    (hfg : ∀ x, g (c x) = c' (f x))
    (T : Fin d → (M →+ M)) (T' : Fin d → (P →+ P))
    (h : ∀ x, c x = ∑ i, T i x ⊗ₜ[R] D S R (t i))
    (h' : ∀ x, c' x = ∑ i, T' i x ⊗ₜ[B] D S B (t' i)) :
    ∀ i, Function.Semiconj f (T i) (T' i) := by
  intro i x
  have eq := hfg x
  rw [h, map_sum, h'] at eq
  simp_rw [hg, ← etaleKaehlerBasis_apply t' ht'] at eq
  let a := etaleKaehlerBasis t' ht'
  exact (forms_eval_sum a i (fun l => f (T l x))).symm.trans
    ((congrArg (forms_eval a i) eq).trans (forms_eval_sum a i (fun l => T' l (f x))))

theorem frame_patchFrame (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := S) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) S) R)
    (c : TauCeti.ModuleConnection (D S R) M)
    (h : ∀ T : Fin d → (M →+ M), (∀ x, c x = ∑ i, T i x ⊗ₜ[R] D S R (t i)) →
      ∀ p : PrimeSpectrum R, ∃ r ∉ p.asIdeal, ∃ (W : ModuleCat.{u} R) (f : M →ₗ[R] W),
        IsLocalizedModule.Away r f ∧ ∃ U : Fin d → (W →+ W),
        (∀ i, Function.Semiconj f (T i) (U i)) ∧
        (∀ i j x, U i (U j x) = U j (U i x)) ∧
        ∀ (n : ℕ+) i x, ∃ k : ℕ, ∀ j ≥ k, ∃ y : W, ((U i)^[j]) x = (n : ℕ).factorial • y) :
    ∃ T : Fin d → (M →+ M),
      (∀ x, c x = ∑ i, T i x ⊗ₜ[R] D S R (t i)) ∧
      (∀ i j x, T i (T j x) = T j (T i x)) ∧
      ∀ (n : ℕ+) i x, ∃ k : ℕ, ∀ j ≥ k, ∃ y : M, ((T i)^[j]) x = (n : ℕ).factorial • y := by
  let b := etaleKaehlerBasis t ht
  let T (i : Fin d) := (forms_eval (P := M) b i).toAddMonoidHom.comp c.toAddMonoidHom
  have hc (x : M) : c x = ∑ i, T i x ⊗ₜ[R] D S R (t i) := by
    simp_rw [← etaleKaehlerBasis_apply t ht]
    exact forms_expand b (c x)
  refine ⟨T, hc, fun i j x => ?_, fun n i x => ?_⟩
  · let z := T i (T j x) - T j (T i x)
    suffices ∃ k : ℕ, ∀ l ≥ k, ∃ y : M, z = (0 : ℕ) • y by
      obtain ⟨k,hk⟩ := this
      obtain ⟨y,hy⟩ := hk k le_rfl
      exact sub_eq_zero.mp (hy.trans (zero_smul _ _))
    apply frame_localDvd (R := R) (fun _ => z) 0
    intro p
    obtain ⟨r,hr,W,f,hf,U,he,hu,-⟩ := h T hc p
    refine ⟨r,hr,W,f,hf,0,fun _ _ => ⟨0,?_⟩⟩
    dsimp only [z]
    rw [map_sub, he i, he j, he j, he i, hu, sub_self, smul_zero]
  · apply frame_localDvd (R := R) (fun j => (T i)^[j] x) (n : ℕ).factorial
    intro p
    obtain ⟨r,hr,W,f,hf,U,he,_,hu⟩ := h T hc p
    obtain ⟨k,hk⟩ := hu n i (f x)
    refine ⟨r,hr,W,f,hf,k,fun j hj => ?_⟩
    obtain ⟨y,hy⟩ := hk j hj
    exact ⟨y, ((he i).iterate_right j x).trans hy⟩

end Local

section Site
open AlgebraicGeometry CategoryTheory Opposite ModuleCat
open Masullo.PartII.Chapter2
open scoped AlgebraicGeometry

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "A₀" => A ⧸ G.I

private theorem frame_etale {U V : X.AffineEtale} (g : V ⟶ U) {d : ℕ} (t : Fin d → U.left.unop)
    (ht : letI := (chartScalars f U).toAlgebra
          letI := (MvPolynomial.aeval (R := A₀) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A₀) U.left.unop) :
    letI := (chartScalars f V).toAlgebra
    letI := (MvPolynomial.aeval (R := A₀) (fun i => g.left.unop (t i))).toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial (Fin d) A₀) V.left.unop := by
  let := (chartScalars f V).toAlgebra
  let := (chartScalars f U).toAlgebra
  let := g.left.unop.hom.toAlgebra
  let s := fun i => g.left.unop (t i)
  let := (MvPolynomial.aeval (R := A₀) t).toRingHom.toAlgebra
  let := (MvPolynomial.aeval (R := A₀) s).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) A₀) U.left.unop := ht
  have h : Etale ((Scheme.AffineEtale.Spec X).map g).left := inferInstance
  have he : g.left.unop.hom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := g.left.unop)).mp h
  have := he.toAlgebra
  have hcomp : g.left.unop.hom.comp (MvPolynomial.aeval (R := A₀) t).toRingHom =
      (MvPolynomial.aeval (R := A₀) s).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (congrArg g.left.unop.hom (MvPolynomial.aeval_C (R := A₀) t a)).trans
        ((RingHom.congr_fun (chartScalars_comp f g) a).trans (MvPolynomial.aeval_C (R := A₀) s a).symm)
    · intro i
      exact (congrArg g.left.unop.hom (MvPolynomial.aeval_X (R := A₀) t i)).trans
        (MvPolynomial.aeval_X (R := A₀) s i).symm
  have : IsScalarTower (MvPolynomial (Fin d) A₀) U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun p => (RingHom.congr_fun hcomp p).symm
  exact Algebra.Etale.comp _ U.left.unop _

private theorem frame_away {R S : Type u} [CommRing R] [CommRing S]
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (g : R →+* S) (r : R) (hl : letI := g.toAlgebra; IsLocalization.Away r S)
    (a : M ⟶ (restrictScalars g).obj N)
    (ha : IsIso (((extendRestrictScalarsAdj g).homEquiv M N).symm a)) :
    IsLocalizedModule.Away r a.hom := by
  let := g.toAlgebra
  have : IsLocalization.Away r S := hl
  let : Module R N := Module.compHom N g
  have : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  let l : M →ₗ[R] N := a.hom
  let e := (extendRestrictScalarsAdj g).homEquiv M N
  suffices IsLocalizedModule (.powers r) l from this
  rw [isLocalizedModule_iff_isBaseChange (.powers r) S]
  exact IsBaseChange.of_equiv (asIso (e.symm a)).toLinearEquiv fun x =>
    congrArg (fun k : M ⟶ (restrictScalars g).obj N => k x) (e.apply_symm_apply a)

/-- A cartesian module with compatible connections on affine étale charts. -/
public structure EtaleConnection where
  M : PresheafOfModules.{u} (affineEtaleRings X ⋙ forget₂ CommRingCat RingCat)
  cart : ADIV.FiniteCartesian (affineEtaleRings X) M
  D (U : X.AffineEtale) :
    letI := (chartScalars f U).toAlgebra
    TauCeti.ModuleConnection (KaehlerDifferential.D (A ⧸ G.I) U.left.unop) (fiber M U)
  natural {U V : X.AffineEtale} (g : V ⟶ U) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    ∃ e : fiber M U ⊗[U.left.unop] KaehlerDifferential (A ⧸ G.I) U.left.unop →+
          fiber M V ⊗[V.left.unop] KaehlerDifferential (A ⧸ G.I) V.left.unop,
      (∀ m t, e (m ⊗ₜ[U.left.unop] KaehlerDifferential.D (A ⧸ G.I) U.left.unop t) =
        (show fiber M V from M.map g.op m) ⊗ₜ[V.left.unop]
          KaehlerDifferential.D (A ⧸ G.I) V.left.unop (g.left.unop t)) ∧
      ∀ m, e (D U m) = D V (M.map g.op m)

variable {f} (E : EtaleConnection f)

-- The chart receives generators from a connection in some coordinates.
-- The coordinates here need not be the ones for which flatPD is requested.
def frame_generated (V : X.AffineEtale) : Prop :=
  letI := (chartScalars f V).toAlgebra
  ∃ (P : AddCommGrpCat.{u}) (e : P →+ fiber E.M V), Submodule.span V.left.unop (Set.range e) = ⊤ ∧
    ∃ (r : ℕ) (s : Fin r → V.left.unop) (θ : Fin r → (P →+ P)),
    (∀ x, E.D V (e x) = ∑ i, e (θ i x) ⊗ₜ[V.left.unop] KaehlerDifferential.D A₀ V.left.unop (s i)) ∧
    (∀ i j x, θ i (θ j x) = θ j (θ i x)) ∧
    ∀ (n : ℕ+) i x, ∃ k : ℕ, ∀ j ≥ k, ∃ y : P, ((θ i)^[j]) x = (n : ℕ).factorial • y

def frame_toMIC
    (cover : ∀ (U : X.AffineEtale) (p : PrimeSpectrum U.left.unop),
      ∃ r ∉ p.asIdeal, ∃ (V : X.AffineEtale) (g : V ⟶ U),
        (letI := g.left.unop.hom.toAlgebra; IsLocalization.Away r V.left.unop) ∧
        frame_generated E V) : EtaleMIC f where
  M := E.M
  cart := E.cart
  D := E.D
  natural := E.natural
  sheaf := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
    rw [isSheaf_iff_isSheaf_of_type]
    exact fun _ S hS => projective_sheafFor E.M E.cart S (affineEtaleRings_isSheaf X S hS)
  flatPD U d t := by
    let := (chartScalars f U).toAlgebra
    let := (MvPolynomial.aeval (R := A₀) t).toRingHom.toAlgebra
    intro ht
    apply frame_patchFrame t ht (E.D U)
    intro T hT p
    obtain ⟨r,hr,V,g,hl,hgen⟩ := cover U p
    let := (chartScalars f V).toAlgebra
    obtain ⟨P,e,hs,k,s,θ,hθ,hc,hn⟩ := hgen
    let t' : Fin d → V.left.unop := fun i => g.left.unop (t i)
    have ht' := frame_etale f g t ht
    obtain ⟨T',hT',hcomm,hnil⟩ := frame_arbitraryFrame t' (E.D V) ht' e hs s θ hθ hc hn
    have hcart := E.cart.2 g.op
    rw [chartPullback_eq] at hcart
    let W := (restrictScalars g.left.unop.hom).obj (fiber E.M V)
    let a : fiber E.M U ⟶ W := E.M.map g.op
    refine ⟨r, hr, W, a.hom, frame_away (N := fiber E.M V) g.left.unop.hom r hl a hcart,
      T', ?_, hcomm, hnil⟩
    obtain ⟨l,hl',hD⟩ := E.natural g
    exact frame_restrictFrame t t' ht' (E.D U) (E.D V) a.hom.toAddMonoidHom l
      (fun x i => hl' x (t i)) hD T T' hT hT'

end Site

section Connect
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open Masullo.PartII.Chapter2 CompletionBridge
section
open GlobalCris
variable {H : GlobalCris.Situation.{u}}
private theorem smooth_exists_etale_basicOpen_cover [Smooth H.f] (c : GlobalCris.Chart H) :
    ∃ s : Set c.base.R, Ideal.span s = ⊤ ∧ ∀ g ∈ s,
      ∃ (d : ℕ) (t : Fin d → Γ(H.X, H.X.basicOpen g)),
        letI : Algebra c.A Γ(H.X, H.X.basicOpen g) :=
          (H.f.appLE c.V.1 (H.X.basicOpen g) ((H.X.basicOpen_le g).trans c.over)).hom.toAlgebra
        letI := (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
        Algebra.Etale (MvPolynomial (Fin d) c.A) Γ(H.X, H.X.basicOpen g) := by
  have hsm : (H.f.appLE c.V.1 c.U.1 c.over).hom.Smooth := H.f.smooth_appLE c.V.2 c.U.2 c.over
  have : Algebra.Smooth c.A c.base.R := hsm
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth c.A c.base.R
  refine ⟨s, hs, fun g hg ↦ ?_⟩
  have hstd_g : (algebraMap c.A (Localization.Away g)).IsStandardSmooth :=
    RingHom.isStandardSmooth_algebraMap.mpr (hstd g hg)
  obtain ⟨d, φ, hφ_comp, hφ_et⟩ := hstd_g.exists_etale_mvPolynomial
  let : Algebra c.A Γ(H.X, H.X.basicOpen g) :=
    (H.f.appLE c.V.1 (H.X.basicOpen g) ((H.X.basicOpen_le g).trans c.over)).hom.toAlgebra
  let : Algebra c.base.R Γ(H.X, H.X.basicOpen g) :=
    (H.X.presheaf.map (homOfLE (H.X.basicOpen_le g)).op).hom.toAlgebra
  have : IsScalarTower c.A c.base.R Γ(H.X, H.X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      change (H.f.appLE c.V.1 (H.X.basicOpen g) _).hom a =
        (H.X.presheaf.map (homOfLE (H.X.basicOpen_le g)).op).hom ((H.f.appLE c.V.1 c.U.1 c.over).hom a)
      exact (ConcreteCategory.congr_hom (H.f.appLE_map c.over (homOfLE (H.X.basicOpen_le g)).op) a).symm
  have hloc : IsLocalization.Away g Γ(H.X, H.X.basicOpen g) := c.U.2.isLocalization_basicOpen g
  let e : Localization.Away g ≃ₐ[c.base.R] Γ(H.X, H.X.basicOpen g) :=
    IsLocalization.algEquiv (Submonoid.powers g) _ _
  let t : Fin d → Γ(H.X, H.X.basicOpen g) := fun i ↦ e (φ (MvPolynomial.X i))
  refine ⟨d, t, ?_⟩
  let : Algebra (MvPolynomial (Fin d) c.A) (Localization.Away g) := φ.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) c.A) (Localization.Away g) := hφ_et
  let : Algebra (MvPolynomial (Fin d) c.A) Γ(H.X, H.X.basicOpen g) :=
    (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
  have hcomm : e.toRingHom.comp φ = (MvPolynomial.aeval (R := c.A) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show e (φ (MvPolynomial.C a)) = MvPolynomial.aeval (R := c.A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
      have h1 : φ (MvPolynomial.C a) = algebraMap c.A (Localization.Away g) a :=
        RingHom.congr_fun hφ_comp a
      rw [h1, IsScalarTower.algebraMap_apply c.A c.base.R (Localization.Away g),
        e.commutes, ← IsScalarTower.algebraMap_apply c.A c.base.R Γ(H.X, H.X.basicOpen g)]
    · intro i
      show e (φ (MvPolynomial.X i)) = MvPolynomial.aeval (R := c.A) t (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X]
  let e' : Localization.Away g ≃ₐ[MvPolynomial (Fin d) c.A] Γ(H.X, H.X.basicOpen g) :=
    AlgEquiv.ofCommutes e.toRingEquiv (fun p ↦ RingHom.congr_fun hcomm p)
  exact Algebra.Etale.of_equiv e'
private theorem frame_framed [Smooth H.f] (x : H.X) :
    ∃ c : GlobalCris.Chart H, x ∈ c.U.1 ∧ ∃ (d : ℕ) (t : Fin d → c.base.R),
      letI := (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
      Algebra.Etale (MvPolynomial (Fin d) c.A) c.base.R := by
  obtain ⟨B,hx⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top H.X).ge (Set.mem_univ x))
  obtain ⟨V,hv⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top H.S.scheme).ge (Set.mem_univ (H.f x)))
  obtain ⟨a,ha,hxa⟩ := B.2.exists_basicOpen_le (V := H.f ⁻¹ᵁ V.1) ⟨x,hv⟩ hx
  let c : GlobalCris.Chart H := ⟨V,⟨_,B.2.basicOpen a⟩,ha⟩
  obtain ⟨s,hs,hstd⟩ := smooth_exists_etale_basicOpen_cover c
  obtain ⟨g,hg⟩ := TopologicalSpace.Opens.mem_iSup.mp (c.U.2.self_le_iSup_basicOpen_iff.mpr hs hxa)
  let u : GlobalCris.Chart H :=
    ⟨c.V,⟨_,c.U.2.basicOpen g.val⟩,(H.X.basicOpen_le g.val).trans c.over⟩
  exact ⟨u,hg,hstd g.val g.property⟩
end

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G) [Smooth f]

local notation "A₀" => A ⧸ G.I
local notation "Bundles" => UncompletedTaylorBundle N f
local notation "Zar" => zariskiToEtale X
local notation "Res" => PresheafOfModules.pushforward₀OfCommRingCat (Zar) (affineEtaleRings X)

/-- Étale modules with integrable quasi-nilpotent connections realizing the given bundles. -/
public structure EtaleObjects where
  obj (M : Bundles) : EtaleMIC f
  sections (M : Bundles) (U : X.AffineZariskiSite) :
    M.sheaf.val.obj (op U.toOpens) ≃+ fiber (obj M).M ((Zar).obj U)
  scalar (M : Bundles) (U : X.AffineZariskiSite) (a : Γ(X, U.toOpens))
      (v : M.sheaf.val.obj (op U.toOpens)) :
    sections M U (a • v) = (show ((Zar).obj U).left.unop from a) • sections M U v
  restrict (M : Bundles) {U V : X.AffineZariskiSite} (g : V ⟶ U) (v : M.sheaf.val.obj (op U.toOpens)) :
    sections M V (M.sheaf.val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map g).op v) =
      (obj M).M.map ((Zar).map g).op (sections M U v)
  connection (M : Bundles) (c : GlobalCris.Chart (uncompletedSituation f)) :
    let U : X.AffineZariskiSite := c.U
    let W := (Zar).obj U
    letI := (chartScalars f W).toAlgebra
    ∃ e : c.sections M.sheaf ⊗[c.base.R] KaehlerDifferential c.A c.base.R ≃+
        fiber (obj M).M W ⊗[W.left.unop] KaehlerDifferential A₀ W.left.unop,
      (∀ v t, e (v ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R t) =
        sections M U v ⊗ₜ[W.left.unop] KaehlerDifferential.D A₀ W.left.unop t) ∧
      ∀ v, e (M.conn.nabla c v) = (obj M).D W (sections M U v)

/-- Étale connections extending the given bundles and their connections on affine opens. -/
public structure ExtensionData where
  obj (M : Bundles) : EtaleConnection f
  sections (M : Bundles) (U : X.AffineZariskiSite) :
    M.sheaf.val.obj (op U.toOpens) ≃+ fiber (obj M).M ((Zar).obj U)
  scalar (M : Bundles) (U : X.AffineZariskiSite) (a : Γ(X, U.toOpens))
      (v : M.sheaf.val.obj (op U.toOpens)) :
    sections M U (a • v) = (show ((Zar).obj U).left.unop from a) • sections M U v
  restrict (M : Bundles) {U V : X.AffineZariskiSite} (g : V ⟶ U) (v : M.sheaf.val.obj (op U.toOpens)) :
    sections M V (M.sheaf.val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map g).op v) =
      (obj M).M.map ((Zar).map g).op (sections M U v)
  connection (M : Bundles) (c : GlobalCris.Chart (uncompletedSituation f)) :
    let U : X.AffineZariskiSite := c.U
    let W := (Zar).obj U
    letI := (chartScalars f W).toAlgebra
    ∃ e : c.sections M.sheaf ⊗[c.base.R] KaehlerDifferential c.A c.base.R ≃+
        fiber (obj M).M W ⊗[W.left.unop] KaehlerDifferential A₀ W.left.unop,
      (∀ v t, e (v ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R t) =
        sections M U v ⊗ₜ[W.left.unop] KaehlerDifferential.D A₀ W.left.unop t) ∧
      ∀ v, e (M.conn.nabla c v) = (obj M).D W (sections M U v)

variable {f N} (R : ExtensionData f N)

private theorem frame_spans {B C : Type u} [CommRing B] [CommRing C]
    {P : ModuleCat.{u} B} {Q : ModuleCat.{u} C} {L : Type u} [AddCommGroup L]
    (g : B →+* C) (a : P ⟶ (ModuleCat.restrictScalars g).obj Q)
    (ha : IsIso (((ModuleCat.extendRestrictScalarsAdj g).homEquiv P Q).symm a))
    (e : L ≃+ P) :
    Submodule.span C (Set.range (fun x => (show Q from a (e x)))) = ⊤ := by
  let := g.toAlgebra
  obtain ⟨l,hl⟩ := DiagonalChart.scalar_extension_tmul g a ha
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨z,rfl⟩ := l.surjective y
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul c m =>
    obtain ⟨v,rfl⟩ := e.surjective m
    rw [hl]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨v,rfl⟩)

attribute [local instance_reducible] GlobalCris.Chart.base GlobalCris.Chart.sections

private theorem frame_over (M : Bundles) (c : GlobalCris.Chart (uncompletedSituation f))
    {d : ℕ} (t : Fin d → c.base.R)
    (ht : letI := (MvPolynomial.aeval (R := c.A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) c.A) c.base.R)
    {V : X.AffineEtale} (g : V ⟶ (Zar).obj c.U) : frame_generated (R.obj M) V := by
  obtain ⟨θ,hθ,hc⟩ := M.integrable c d t ht
  obtain ⟨φ,hφ,hn⟩ := M.quasiNilpotent c d t ht
  have eq : θ = φ := by
    funext i
    apply AddMonoidHom.ext
    intro x
    have h := (hθ x).symm.trans (hφ x)
    simp_rw [← etaleKaehlerBasis_apply t ht] at h
    let b := etaleKaehlerBasis t ht
    exact (forms_eval_sum b i (fun j => θ j x)).symm.trans
      ((congrArg (forms_eval b i) h).trans (forms_eval_sum b i (fun j => φ j x)))
  subst φ
  let W := (Zar).obj c.U
  let := (chartScalars f W).toAlgebra
  let := (chartScalars f V).toAlgebra
  let E := R.obj M
  let a := E.M.map g.op
  let e : c.sections M.sheaf →+ fiber E.M V :=
    a.hom.toAddMonoidHom.comp (R.sections M c.U).toAddMonoidHom
  have hcart := E.cart.2 g.op
  rw [chartPullback_eq] at hcart
  refine ⟨AddCommGrpCat.of (c.sections M.sheaf), e,
    frame_spans (P := fiber E.M W) (Q := fiber E.M V) g.left.unop.hom a hcart
      (R.sections M c.U), d, fun j => g.left.unop (t j), θ, ?_, hc, hn⟩
  intro x
  obtain ⟨u,hu,hD⟩ := R.connection M c
  obtain ⟨l,hl,hL⟩ := E.natural g
  refine (hL (R.sections M c.U x)).symm.trans ?_
  refine (congrArg l (hD x).symm).trans ?_
  rw [hθ x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg l (hu _ _)).trans (hl _ _)

private theorem frame_cover (M : Bundles) (U : X.AffineEtale) (p : PrimeSpectrum U.left.unop) :
    ∃ r ∉ p.asIdeal, ∃ (V : X.AffineEtale) (g : V ⟶ U),
      (letI := g.left.unop.hom.toAlgebra; IsLocalization.Away r V.left.unop) ∧
      frame_generated (R.obj M) V := by
  have heq : (uncompletedSituation f).f = f := by
    change f ≫ Spec.map (𝟙 _) = f
    rw [Spec.map_id, Category.comp_id]
  have : Smooth (uncompletedSituation f).f := heq.symm ▸ ‹Smooth f›
  obtain ⟨c,hc,d,t,ht⟩ := frame_framed (H := uncompletedSituation f) (U.hom p)
  let B : X.AffineZariskiSite := c.U
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp
    ((U.hom ⁻¹ᵁ B.toOpens).isOpen.mem_nhds (show p ∈ U.hom ⁻¹ᵁ B.toOpens from hc))
  let b := CommRingCat.ofHom (algebraMap U.left.unop (Localization.Away r))
  have : Etale U.hom := U.prop
  let V := Scheme.AffineEtale.mk (Spec.map b ≫ U.hom)
  let i : V ⟶ U := MorphismProperty.CostructuredArrow.homMk b.op trivial rfl
  have h : Set.range V.hom ⊆ Set.range B.2.fromSpec := by
    rw [B.2.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    apply hsub
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).le ⟨z,rfl⟩
  let l := IsOpenImmersion.lift B.2.fromSpec V.hom h
  let g : V ⟶ (Zar).obj B := MorphismProperty.CostructuredArrow.homMk (Spec.preimage l).op trivial
    ((congrArg (· ≫ B.2.fromSpec) (Spec.map_preimage l)).trans (IsOpenImmersion.lift_fac _ _ h))
  have hl : IsLocalization.Away r (Localization.Away r) := inferInstance
  have hl' : @IsLocalization.Away _ _ r (Localization.Away r) _
      (algebraMap U.left.unop (Localization.Away r)).toAlgebra := by
    rw [toAlgebra_algebraMap]
    exact hl
  exact ⟨r, hr, V, i, hl',
    frame_over R M c t ht g⟩

/-- Paper: Complete Theorem II.3.4.1.3, p. 183. The extended connections are integrable
and quasi-nilpotent in all étale coordinates. -/
public def ExtensionData.toObjects (R : ExtensionData f N) : EtaleObjects f N :=
    { obj := fun M => frame_toMIC (R.obj M) (frame_cover R M)
      sections := R.sections
      scalar := R.scalar
      restrict := R.restrict
      connection := R.connection }
end Connect
end Masullo.ADIV.UncompletedCoefficientComparison.Realization
