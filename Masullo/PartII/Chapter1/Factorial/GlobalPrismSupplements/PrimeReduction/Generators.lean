module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Base
public import TauCeti.RingTheory.DeltaRing.Basic
import TauCeti.RingTheory.DeltaRing.Subring
import TauCeti.RingTheory.DeltaRing.Quotient
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Coordinates
import Mathlib.RingTheory.Flat.TorsionFree

/-! # The delta algebra of a single-prime fibre

Complete Lemma II.1.3.3.1, pp. 145–146. Adapted from the private calculations in
Adams/DiagonalFibre.lean for the uncompleted all-orders prism.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders.PrimeReduction

open TauCeti

universe u v w

variable {A : Type u} [CommRing A] {G : Prism A} (N : Normalized G) (σ : Type w)
local notation "B" => MvPolynomial σ A
local notation "Sp" p => Algebra.algebraMapSubmonoid B (N.primeDenoms p)
local notation "Sall" => Algebra.algebraMapSubmonoid B N.denoms

/-- Residues at prime-power orders under any map killing I. -/
theorem map_d {T : Type*} [CommRing T] (s : A →+* T) (hs : G.I ≤ RingHom.ker s)
    (p : Nat.Primes) (j : ℕ) : s (N.d (p.val ^ (j + 1))) = (p.val : T) := by
  let b := Ideal.Quotient.lift G.I s hs
  exact (congrArg b (N.residue_primePow p j)).trans (map_natCast b _)

open DeltaRing

private theorem pred301_polyPsi_dvd {σ : Type w} (p : Nat.Primes) (b : MvPolynomial σ A) :
    ∃ d : MvPolynomial σ A,
      polyPsi G σ p.val p.property.ne_zero b - b ^ p.val = (p.val : MvPolynomial σ A) * d := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨d, hd⟩ := G.lambda.natCast_dvd_adams_sub_pow p.property a
    refine ⟨MvPolynomial.C d, ?_⟩
    rw [← MvPolynomial.algebraMap_eq, polyPsi_C, G.psi_apply, ← map_pow, ← map_sub, hd,
      map_mul, map_natCast, MvPolynomial.algebraMap_eq]
  | add a b ha hb =>
    obtain ⟨da, hda⟩ := ha
    obtain ⟨db, hdb⟩ := hb
    obtain ⟨t, ht⟩ := (Commute.all a b).exists_add_pow_prime_eq p.property
    refine ⟨da + db - a * b * t, ?_⟩
    rw [map_add, ht]
    linear_combination hda + hdb
  | mul_X b i ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨MvPolynomial.X i ^ p.val * d, ?_⟩
    rw [map_mul, polyPsi_X, mul_pow]
    linear_combination (MvPolynomial.X i ^ p.val) * hd

variable (p : Nat.Primes)

/-- The localized delta structure agrees with the specified operator and preserves polynomials. -/
theorem localizedDelta_spec [Fact p.val.Prime] :
    let S := Localization (Sp p)
    let i := algebraMap B S
    ∃ D : DeltaRing p.val S, letI := D
      frobenius p.val S = primePhi N σ p ∧
      (∀ z : S, delta p.val z = primeDelta N σ p z) ∧
      ∀ x : B, ∃ y : B, delta p.val (i x) = i y := by
  intro S i
  have hu : IsUnit (p.val : S) := by
    have := IsLocalization.map_units S (⟨_, (p.val : A),
      Submonoid.subset_closure (Or.inl rfl), rfl⟩ : Sp p)
    simpa only [map_natCast] using this
  have hl : IsFrobeniusLift p.val (primePhi N σ p) :=
    ⟨fun _ => (isUnit_iff_dvd_one.mp hu).trans (one_dvd _)⟩
  let D := ofFrobeniusLift hu.isRegular (primePhi N σ p) hl
  have hφ : frobenius p.val S = primePhi N σ p :=
    frobenius_ofFrobeniusLift hu.isRegular _ hl
  refine ⟨D, hφ, ?_, ?_⟩
  · intro z
    apply hu.mul_left_cancel
    exact add_left_cancel ((frobenius_apply z).symm.trans
      ((RingHom.congr_fun hφ z).trans (primePhi_eq N σ p z)))
  · intro x
    obtain ⟨y, hy⟩ := pred301_polyPsi_dvd (G := G) p x
    refine ⟨y, hu.mul_left_cancel ?_⟩
    have h := (frobenius_apply (p := p.val) (i x)).symm.trans
      ((RingHom.congr_fun hφ _).trans (primePhi_algebraMap N σ p x))
    rw [sub_eq_iff_eq_add'.mp hy, map_add, map_pow, map_mul, map_natCast] at h
    exact add_left_cancel h

private theorem pred301_prime_fraction_properties (K : Ideal B) (p : Nat.Primes) :
    let F := primeFractions N σ p K
    (∀ x ∈ K, primeFraction N σ p x ∈ F) ∧
      ∀ z ∈ F, primeDelta N σ p z ∈ F := by
  let S := Localization (Sp p)
  let F := primeFractions N σ p K
  have mem {x : S} (h : ∀ H : Subalgebra B S, (∀ x ∈ K, primeFraction N σ p x ∈ H) ∧
      (∀ z ∈ H, primeDelta N σ p z ∈ H) → x ∈ H) : x ∈ F := by
    exact Algebra.mem_sInf.mpr h
  refine ⟨fun x hx => mem (fun H h => h.1 x hx), ?_⟩
  intro x hx
  exact mem (fun H h => h.2 x ((show F ≤ H from sInf_le h) hx))

private theorem pred301_prime_scalar_delta (x : A) :
    primeDelta N σ p (algebraMap B (Localization (Sp p)) (algebraMap A B x)) =
    algebraMap B _ (algebraMap A B (canonicalDelta G.lambda p x)) := by
  let S := Localization (Sp p)
  have hu : IsUnit (p.val : S) := by
    have := IsLocalization.map_units S (⟨_, (p.val : A),
      Submonoid.subset_closure (Or.inl rfl), rfl⟩ : Sp p)
    simpa only [map_natCast] using this
  have h := primePhi_eq N σ p (algebraMap B S (algebraMap A B x))
  rw [primePhi_algebraMap, polyPsi_C, G.psi_apply, adams_eq_pow_add_delta G.lambda G.special p x] at h
  apply hu.mul_left_cancel
  symm
  simpa only [S, map_add, map_mul, map_pow, map_natCast, add_right_inj] using h

private theorem pred301_delta_base_mem (N : Normalized G) {x : A} (hx : x ∈ G.I) : canonicalDelta G.lambda p x ∈ G.I := by
  let q := Ideal.Quotient.mk G.I
  have : IsAddTorsionFree (A ⧸ G.I) := by
    have := N.flat
    have : HasUniqueDiv (A ⧸ G.I) := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    infer_instance
  have he := congrArg q (adams_eq_pow_add_delta G.lambda G.special p x)
  have hφ : q (G.lambda.adams p.val x) = 0 := by
    rw [← G.special.coe_adamsRingHom p.property.ne_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (N.psi_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ hx))
  rw [hφ, map_add, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_pow p.property.ne_zero,
    zero_add, map_mul, map_natCast, ← nsmul_eq_mul] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((nsmul_eq_zero_iff_right p.property.ne_zero).mp he.symm)

/-- The reductions of the actual fractions are additive and Frobenius-semilinear in
the numerator. They generate the fibre as a delta algebra over the coefficients. -/
theorem prime_fibre_generators (K : Ideal B) (p : Nat.Primes) :
    let F := primeFractions N σ p K
    let i := algebraMap B F
    let H := G.I.map (i.comp (algebraMap A B))
    let q := Ideal.Quotient.mk H
    let c := q.comp i
    letI : Fact p.val.Prime := ⟨p.property⟩
    ∃ dT : DeltaRing p.val (F ⧸ H), letI := dT
      ∃ b : K →+ F ⧸ H,
        (∀ x : K, frobenius p.val _ (c x) = p.val * b x) ∧
        (∀ (r : B) (x : K), b (r • x) = frobenius p.val _ (c r) * b x) ∧
        (∀ x : K, x.val ∈ G.I.map (algebraMap A B) → b x ∈ c.range) ∧
        (∀ r : B, delta p.val (c r) ∈ c.range) ∧
        (∀ D' : Subring (F ⧸ H), c.range ≤ D' → (∀ x, b x ∈ D') →
          (∀ z ∈ D', delta p.val z ∈ D') → D' = ⊤) := by
  let S := Localization (Sp p)
  let F := primeFractions N σ p K
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨dS, hφS, hδS, hpoly⟩ := localizedDelta_spec N σ p
  let : DeltaRing p.val S := dS
  have hS : ∀ z ∈ F, delta p.val z ∈ F := fun z hz =>
    (hδS z).symm ▸ (pred301_prime_fraction_properties N σ K p).2 z hz
  let : DeltaRing p.val F := DeltaRing.subring F.toSubring hS
  let i := algebraMap B F
  let ca := i.comp (algebraMap A B)
  let H := G.I.map ca
  let q := Ideal.Quotient.mk H
  let c := q.comp i
  have hδ (x : A) : delta p.val (ca x) = ca (canonicalDelta G.lambda p x) :=
    Subtype.ext ((coe_delta_subring F.toSubring hS (ca x)).trans ((hδS _).trans (pred301_prime_scalar_delta N σ p x)))
  have hstable : ∀ z ∈ H, delta p.val z ∈ H := by
    have he : H = Ideal.span (ca '' (G.I : Set A)) := by rw [← Ideal.map_span, Ideal.span_eq]
    rw [he, forall_delta_mem_span_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [hδ, ← he]
    exact Ideal.mem_map_of_mem ca (pred301_delta_base_mem p N hx)
  let : DeltaRing p.val (F ⧸ H) := DeltaRing.quotient H hstable
  have hq : IsDeltaMap p.val q := isDeltaMap_quotient_mk hstable
  let f := polyPsi G σ p.val p.property.ne_zero
  let d := algebraMap A B (N.d p.val)
  let k := algebraMap B S
  have hu : IsUnit (k d) := IsLocalization.map_units S
    (⟨d, primeDenom_mem N σ p⟩ : Sp p)
  have hf (r : B) : k d * primeFraction N σ p r = k (f r) := mul_primeFraction N σ p r
  have hφ (r : B) : frobenius p.val F (i r) = i (f r) := by
    apply Subtype.ext
    refine ((isDeltaMap_subtype_subring F.toSubring hS).map_frobenius (i r)).trans ?_
    exact (RingHom.congr_fun hφS (k r)).trans (primePhi_algebraMap N σ p r)
  let bF : K →+ F :=
    { toFun := fun x => ⟨primeFraction N σ p x, (pred301_prime_fraction_properties N σ K p).1 x x.property⟩
      map_zero' := Subtype.ext (hu.mul_left_cancel (by change k d * primeFraction N σ p 0 = k d * 0; rw [hf, map_zero, map_zero, mul_zero]))
      map_add' := fun x y => Subtype.ext (hu.mul_left_cancel (by
        change k d * primeFraction N σ p (x.val+y.val) = k d * (_ + _)
        rw [mul_add, hf, hf, hf, map_add, map_add])) }
  let b := q.toAddMonoidHom.comp bF
  have hsm (r : B) (x : K) : b (r • x) = frobenius p.val _ (c r) * b x := by
    change q (bF (r • x)) = frobenius p.val _ (q (i r)) * q (bF x)
    rw [← hq.map_frobenius, hφ, ← map_mul]
    apply congrArg q
    apply Subtype.ext
    apply hu.mul_left_cancel
    change k d * primeFraction N σ p (r * x.val) = k d * (k (f r) * primeFraction N σ p x)
    rw [hf, map_mul, map_mul, mul_left_comm, hf]
  have hd : q (ca (N.d p.val)) = (p.val : F ⧸ H) := by
    have h := map_d N (q.comp ca)
      (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ca hx)) p 0
    rw [Nat.zero_add, pow_one] at h
    exact h
  refine ⟨inferInstance, b, ?_, hsm, ?_, ?_, ?_⟩
  · intro x
    change frobenius p.val _ (q (i x.val)) = p.val * q (bF x)
    rw [← hq.map_frobenius, hφ, ← hd, ← map_mul]
    exact congrArg q (Subtype.ext (hf x).symm)
  · intro x hx
    have hdvd : f x.val ∈ Ideal.span {d} := by
      have hle : G.I.map (algebraMap A B) ≤ (Ideal.span {d}).comap f := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro a ha
        have ha' : G.psi p.val p.property.ne_zero a ∈ Ideal.span {N.d p.val} := by
          rw [N.generates _ p.property.one_lt]
          exact G.map_I_le _ p.property.one_lt (Ideal.mem_map_of_mem _ ha)
        obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp ha'
        have he := polyPsi_C G σ p.val p.property.ne_zero a
        exact Ideal.mem_span_singleton.mpr ⟨_, he.trans ((congrArg (algebraMap A B) hv).trans (map_mul _ _ _))⟩
      exact hle hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hdvd
    exact ⟨y, congrArg q (Subtype.ext (hu.mul_left_cancel (by
      change k d * k y = k d * primeFraction N σ p x
      rw [hf, hy, map_mul])))⟩
  · intro r
    obtain ⟨y, hy⟩ := hpoly r
    refine ⟨y, (hq.map_delta _).symm ▸ congrArg q (Subtype.ext ?_)⟩
    exact hy.symm.trans (coe_delta_subring F.toSubring hS (i r)).symm
  · intro D' hc hb hs
    let U : Subalgebra B F := {D'.comap q with algebraMap_mem' := fun r => hc ⟨r, rfl⟩}
    have hle : F ≤ U.map F.val := by
      apply sInf_le
      refine ⟨fun x hx => ⟨bF ⟨x, hx⟩, hb ⟨x, hx⟩, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨delta p.val z, ?_, (coe_delta_subring F.toSubring hS z).trans (hδS _)⟩
      change q (delta p.val z) ∈ D'
      rw [hq.map_delta]
      exact hs _ hz
    apply top_unique
    intro z _
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y', hy', hy⟩ := hle y.property
    exact (Subtype.ext hy : y' = y) ▸ hy'

/-- The reduced fractions give successive p-power divisions for every equation. -/
theorem prime_fibre_towers (K : Ideal B) (p : Nat.Primes) :
    let F := primeFractions N σ p K
    let c := (algebraMap B F).comp (algebraMap A B)
    let q := Ideal.Quotient.mk (G.I.map c)
    ∃ w : K → ℕ → F ⧸ G.I.map c,
      (∀ x, w x 0 = q (algebraMap B F x.val)) ∧
      ∀ x j, w x j ^ p.val = (p.val : F ⧸ G.I.map c) * w x (j+1) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨dT, b, hb, _, _, _, _⟩ := prime_fibre_generators N σ K p
  let := dT
  exact divisionTowers _ b hb

/-- A primewise algebra maps to the algebra generated by all primes. -/
@[expose] def prime_to_fraction (K : Ideal B) (p : Nat.Primes) :
    primeFractions N σ p K →+* fractions N σ K :=
  (((primeInclude N σ p).toRingHom).comp (primeFractions N σ p K).val.toRingHom).codRestrict
    (fractions N σ K).toSubring (fun y => Algebra.subset_adjoin (Set.mem_iUnion.mpr
      ⟨p, y.val, y.property, rfl⟩))

/-- Inclusion of a prime factor preserves coefficients. -/
theorem prime_to_fraction_coeff (K : Ideal B) (p : Nat.Primes)
    (x : B) : prime_to_fraction N σ K p (algebraMap B _ x) = algebraMap B _ x := by
  exact Subtype.ext ((primeInclude N σ p).commutes x)

/-- The subring obtained by clearing factors prime to p. -/
@[expose] def primeSaturation {T : Type*} [CommRing T] (S : Subring T) (p : Nat.Primes) : Subring T where
  carrier := {z | ∃ k : ℕ, ¬p.val ∣ k ∧ (k : T) * z ∈ S}
  zero_mem' := ⟨1, p.property.not_dvd_one, by simpa only [mul_zero] using S.zero_mem⟩
  one_mem' := ⟨1, p.property.not_dvd_one, by simpa only [Nat.cast_one, mul_one] using S.one_mem⟩
  neg_mem' := by
    rintro x ⟨k,hk,hx⟩
    exact ⟨k,hk, by simpa only [mul_neg] using S.neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨k,hk,hx⟩ ⟨l,hl,hy⟩
    refine ⟨k*l, fun h => (p.property.dvd_mul.mp h).elim hk hl, ?_⟩
    rw [Nat.cast_mul, show (k : T)*l*(x+y) = l*(k*x)+k*(l*y) by ring]
    exact S.add_mem (S.mul_mem (natCast_mem S _) hx) (S.mul_mem (natCast_mem S _) hy)
  mul_mem' := by
    rintro x y ⟨k,hk,hx⟩ ⟨l,hl,hy⟩
    refine ⟨k*l, fun h => (p.property.dvd_mul.mp h).elim hk hl, ?_⟩
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact S.mul_mem hx hy

/-- Every global denominator becomes invertible after rational specialization. -/
theorem rational_denominators {Q : Type*} [CommRing Q] [Algebra ℚ Q]
    (g : B →+* Q) (hg : G.I ≤ RingHom.ker (g.comp (algebraMap A B))) :
    ∀ s : Sall, IsUnit (g s.val) := by
  let b := Ideal.Quotient.lift G.I (g.comp (algebraMap A B)) hg
  have h : N.denoms ≤ (IsUnit.submonoid Q).comap (g.comp (algebraMap A B)).toMonoidHom := by
    apply Submonoid.closure_le.mpr
    rintro _ (⟨z, hz, rfl⟩ | ⟨n, hn, rfl⟩)
    · change IsUnit ((g.comp (algebraMap A B)) (z : A))
      rw [map_intCast, ← map_intCast (algebraMap ℚ Q)]
      exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hz)).map _
    · change IsUnit (b (Ideal.Quotient.mk G.I (N.d n)))
      by_cases hpow : IsPrimePow n
      · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        rw [N.residue_primePow ⟨p,hp⟩ k, map_natCast, ← map_natCast (algebraMap ℚ Q)]
        exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)).map _
      · rw [N.residue_mixed n ⟨hn, hpow⟩, map_one]
        exact isUnit_one
  rintro ⟨_, d, hd, rfl⟩
  exact h hd

end Masullo.ADIV.AllOrders.PrimeReduction
