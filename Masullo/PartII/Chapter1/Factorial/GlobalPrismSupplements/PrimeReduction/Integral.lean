module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Base
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Generators
import Masullo.ForMathlib.RingTheory.DividedPowers.PrimePowerEnvelope

/-! # Integral specialization and generation by prime towers

Complete Lemma II.1.3.3.1, pp. 145–146. Adapted from the private calculations in
Adams/DiagonalFibre.lean for the uncompleted all-orders prism.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders.PrimeReduction

open TauCeti DividedPowers

universe u v w

section

variable {p : ℕ} {W : Type*} [CommRing W] [Fact p.Prime] [DeltaRing p W]

private def pred301_powerTower (hu : IsUnit (p : W)) (z : W) : ℕ → W
  | 0 => z
  | j+1 => ↑hu.unit⁻¹ * (pred301_powerTower hu z j) ^ p

private theorem pred301_powerTower_spec (hu : IsUnit (p : W)) (z : W) (j : ℕ) :
    (p : W) * pred301_powerTower hu z (j+1) = pred301_powerTower hu z j ^ p := by
  rw [pred301_powerTower, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem pred301_tower_delta_mem (hu : IsUnit (p : W)) (H : Subring W)
    (z : W) (hv : ∀ j, pred301_powerTower hu z j ∈ H) (hz : DeltaRing.delta p z ∈ H) (n : ℕ) :
    DeltaRing.delta p (pred301_powerTower hu z n) ∈ H := by
  let v := pred301_powerTower hu z
  have hpow := pred301_powerTower_spec hu z
  let φ := DeltaRing.frobenius p W
  have hφ (j : ℕ) : ∃ w ∈ H, φ (v j) = p * w := by
    induction j with
    | zero =>
      refine ⟨v 1 + DeltaRing.delta p z, H.add_mem (hv 1) hz, ?_⟩
      rw [mul_add, hpow 0]
      exact DeltaRing.frobenius_apply _
    | succ j ih =>
      obtain ⟨w, hw, he⟩ := ih
      refine ⟨(p : W) ^ (p-2) * w ^ p, H.mul_mem (H.pow_mem ((p : H).property) _) (H.pow_mem hw _), ?_⟩
      apply hu.mul_left_cancel
      have h := congrArg φ (hpow j)
      simp only [map_mul, map_natCast, map_pow] at h
      calc
        (p : W) * φ (v (j+1)) = (φ (v j)) ^ p := h
        _ = ((p : W) * w) ^ p := by rw [he]
        _ = p * (p * ((p : W) ^ (p-2) * w ^ p)) := by
          rw [mul_pow, ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_add]
          congr 2
          have := (Fact.out : p.Prime).two_le
          omega
  obtain ⟨w, hw, he⟩ := hφ n
  have hδ : DeltaRing.delta p (v n) = w - v (n+1) := by
    apply hu.mul_left_cancel
    rw [mul_sub, hpow n, ← he, DeltaRing.frobenius_apply]
    ring
  exact hδ ▸ H.sub_mem hw (hv _)

private theorem pred301_tower_integral {B R Q : Type*} [CommRing B] [CommRing R] [CommRing Q]
    {J : Ideal R} (γ : DividedPowers J) (e : R →+* Q)
    (k : B →+* W) (ev : W →+* Q) (hu : IsUnit (p : W)) (K : Ideal B)
    (hk : ∀ x, ev (k x) ∈ e.range)
    (hK : ∀ x ∈ K, ∃ d ∈ J, ev (k x) = e d)
    (hδ : ∀ x, ∃ y, DeltaRing.delta p (k x) = k y) :
    ∃ H : Subring W, (∀ x, k x ∈ H) ∧
      (∀ x ∈ K, pred301_powerTower hu (k x) 1 + DeltaRing.delta p (k x) ∈ H) ∧
      (∀ z ∈ H, DeltaRing.delta p z ∈ H) ∧ ∀ z ∈ H, ev z ∈ e.range := by
  let := k.toAlgebra
  let T : Set W := {z | ∃ x ∈ K, ∃ j, z = pred301_powerTower hu (k x) j}
  let H := Algebra.adjoin B T
  have hv {x} (hx : x ∈ K) (j : ℕ) : pred301_powerTower hu (k x) j ∈ H :=
    Algebra.subset_adjoin ⟨x, hx, j, rfl⟩
  have hd (x : B) : DeltaRing.delta p (k x) ∈ H := by
    obtain ⟨y, hy⟩ := hδ x
    exact hy ▸ H.algebraMap_mem y
  refine ⟨H.toSubring, H.algebraMap_mem, fun x hx => H.add_mem (hv hx 1) (hd x), ?_, ?_⟩
  · intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, hx, j, rfl⟩ := hz
      exact pred301_tower_delta_mem hu H.toSubring _ (hv hx) (hd x) j
    | algebraMap x => exact hd x
    | add x y hx hy hdx hdy =>
      have he := DeltaRing.map_addCorrection H.val (⟨x, hx⟩ : H) (⟨y, hy⟩ : H) (p := p)
      rw [DeltaRing.delta_add]
      exact H.add_mem (H.add_mem hdx hdy) (he ▸ Subtype.property _)
    | mul x y hx hy hdx hdy =>
      rw [DeltaRing.delta_mul]
      exact H.add_mem (H.add_mem (H.mul_mem (H.pow_mem hx _) hdy)
        (H.mul_mem (H.pow_mem hy _) hdx))
        (H.mul_mem (H.mul_mem (H.natCast_mem _) hdx) hdy)
  · intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, hx, j, rfl⟩ := hz
      obtain ⟨d, hd, hxd⟩ := hK x hx
      refine ⟨PrimePowerEnvelope.pdTower γ p d j, ?_⟩
      induction j with
      | zero => exact hxd.symm
      | succ j ih =>
        apply (hu.map ev).mul_left_cancel
        rw [map_natCast, ← map_natCast e p, ← map_mul, ← PrimePowerEnvelope.pdTower_pow γ
          (Fact.out : p.Prime).pos hd, map_pow, ih, ← map_pow, ← pred301_powerTower_spec,
          map_mul, map_natCast, map_natCast]
    | algebraMap x => exact hk x
    | add x y _ _ hx hy => rw [map_add]; exact e.range.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact e.range.mul_mem hx hy

end

section

private def pred301_iterateHom {B : Type*} [CommRing B] (φ : B →+* B) : ℕ → B →+* B
  | 0 => RingHom.id _
  | j+1 => (pred301_iterateHom φ j).comp φ

private theorem pred301_dpow_mem_range {B : Type*} [CommRing B] {J : Ideal B} (γ : DividedPowers J)
    (S : Subring B) (x : B) (hx : x ∈ J)
    (hw : ∀ p : Nat.Primes, ∀ j, PrimePowerEnvelope.pdTower γ p.val x j ∈ S) (n : ℕ) :
    γ.dpow n x ∈ S := by
  let y := γ.dpow n x
  let H : Ideal ℤ := S.toAddSubgroup.toIntSubmodule.comap (LinearMap.toSpanSingleton ℤ B y)
  let a := Submodule.IsPrincipal.generator H
  have hI := Ideal.span_singleton_generator H
  by_contra hnot
  have hnu : ¬ IsUnit a := fun ha => hnot (by
    have h1 : (1 : ℤ) ∈ H := H.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem H) ha ▸ Submodule.mem_top
    change (1 : ℤ) • y ∈ S at h1
    rwa [one_smul] at h1)
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (fun h => hnu (Int.isUnit_iff_natAbs_eq.mpr h))
  let ℓ : Nat.Primes := ⟨p,hp⟩
  have hm := PrimePowerEnvelope.dpow_mem_of_tower γ ℓ (RingHom.id _) (primeSaturation S ℓ)
    (fun k hk z hz => by
      obtain ⟨l,hl,hh⟩ := hz
      exact ⟨l*k, fun h => (hp.dvd_mul.mp h).elim hl hk, by simpa only [Nat.cast_mul, mul_assoc] using hh⟩)
    hx (fun j => ⟨1,hp.not_dvd_one, by simpa only [Nat.cast_one, one_mul, RingHom.id_apply] using hw ℓ j⟩) n 0
  obtain ⟨k,hk,hky⟩ := hm
  have hkH : (k : ℤ) ∈ H := by
    change (k : ℤ) • y ∈ S
    change (k : B) * y ∈ S at hky
    simpa only [zsmul_eq_mul, Int.cast_natCast] using hky
  exact hk (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd.mpr hpa).trans
    (Ideal.mem_span_singleton.mp (hI.symm ▸ hkH))))

variable {A : Type u} [CommRing A] {G : Prism A} (N : Normalized G) (σ : Type w)
local notation "B" => MvPolynomial σ A
local notation "Sp" p => Algebra.algebraMapSubmonoid B (N.primeDenoms p)
local notation "Sall" => Algebra.algebraMapSubmonoid B N.denoms

private theorem pred301_prime_integral {R Q : Type*} [CommRing R] [CommRing Q] [Algebra ℚ Q]
    (K : Ideal B) {J : Ideal R} (γ : DividedPowers J)
    (e : R →+* Q) (f : B →+* R) (hK : K ≤ J.comap f)
    (p : Nat.Primes) (t : Localization (Sp p) →+* Q)
    (ht : ∀ x : B, t (algebraMap B _ x) = e (f x))
    (hd : G.I ≤ RingHom.ker (f.comp (algebraMap A B))) :
    ∀ z ∈ primeFractions N σ p K, t z ∈ e.range := by
  let S := Localization (Sp p)
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨dS, hφ, hδS, hpoly⟩ := localizedDelta_spec N σ p
  let : DeltaRing p.val S := dS
  let φ := DeltaRing.frobenius p.val S
  let i := algebraMap B S
  let W := ℕ → Q
  let ev := Pi.evalRingHom (fun _ : ℕ => Q) 0
  let α : S →+* W := RingHom.pi (fun j => t.comp (pred301_iterateHom φ j))
  let k := α.comp i
  let shift : W →+* W := RingHom.pi (fun j => Pi.evalRingHom (fun _ : ℕ => Q) (j+1))
  have hu : IsUnit (p.val : W) := by
    rw [← map_natCast (algebraMap ℚ W)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)).map _
  have hlift : DeltaRing.IsFrobeniusLift p.val shift := ⟨fun _ => (isUnit_iff_dvd_one.mp hu).trans (one_dvd _)⟩
  let := DeltaRing.ofFrobeniusLift hu.isRegular shift hlift
  have hα : DeltaRing.IsDeltaMap p.val α := by
    apply (DeltaRing.isDeltaMap_iff_comp_frobenius hu.isRegular α).mpr
    rw [DeltaRing.frobenius_ofFrobeniusLift]
    rfl
  have hspec (x : B) : φ (i x) = i (polyPsi G σ p.val p.property.ne_zero x) :=
    (RingHom.congr_fun hφ _).trans (primePhi_algebraMap N σ p x)
  have hδ (x : B) : ∃ y, DeltaRing.delta p.val (k x) = k y := by
    obtain ⟨y, hy⟩ := hpoly x
    exact ⟨y, (hα.map_delta _).symm.trans (congrArg α hy)⟩
  obtain ⟨H, hcoeff, hdiv, hstable, hev⟩ := pred301_tower_integral γ e k ev hu K
    (fun x => ⟨f x, (ht x).symm⟩) (fun x hx => ⟨f x, hK hx, ht x⟩)
    hδ
  let T : Subalgebra B S := { H.comap α with algebraMap_mem' := hcoeff }
  -- The chosen generators at later orders need only be associates of the iterates.
  -- Every actual iterate of d_p still specializes to p since ψ preserves I.
  have hden (j : ℕ) (a : A) (ha : a - p.val ∈ G.I) :
      t (pred301_iterateHom φ j (i (algebraMap A B a))) = (p.val : Q) := by
    induction j generalizing a with
    | zero =>
      rw [pred301_iterateHom, RingHom.id_apply, ht]
      have h : (f.comp (algebraMap A B)) (a - p.val) = 0 := hd ha
      rw [map_sub, map_natCast, sub_eq_zero] at h
      exact (congrArg e h).trans (map_natCast e _)
    | succ j ih =>
      rw [pred301_iterateHom, RingHom.comp_apply, hspec, polyPsi_C]
      apply ih
      have h := N.psi_I p.val p.property.ne_zero (Ideal.mem_map_of_mem _ ha)
      rwa [map_sub, map_natCast] at h
  have hd' : k (algebraMap A B (N.d p.val)) = p.val := by
    funext j
    apply hden j
    apply Ideal.Quotient.eq.mp
    rw [map_natCast]
    simpa using N.residue_primePow p 0
  have hsub : primeFractions N σ p K ≤ T := by
    apply sInf_le
    constructor
    · intro x hx
      have hm : i (algebraMap A B (N.d p.val)) * primeFraction N σ p x = φ (i x) :=
        (mul_primeFraction N σ p x).trans (hspec x).symm
      have hfrac : α (primeFraction N σ p x) = pred301_powerTower hu (k x) 1 + DeltaRing.delta p.val (k x) := by
        apply hu.mul_left_cancel
        have hm' := congrArg α hm
        rw [map_mul] at hm'
        rw [hα.map_frobenius, DeltaRing.frobenius_apply] at hm'
        rw [mul_add, pred301_powerTower_spec]
        change k (algebraMap A B (N.d p.val)) * _ = _ at hm'
        rw [hd'] at hm'
        exact hm'
      change α _ ∈ H
      rw [hfrac]
      exact hdiv x hx
    · intro z hz
      change α _ ∈ H
      rw [← hδS, hα.map_delta]
      exact hstable _ hz
  intro z hz
  exact hev _ (hsub hz)

/-- Extend a map to an integral PD ring by testing its primewise images after
embedding the target in a rational algebra. -/
theorem pd_fraction_lift {R Q : Type*} [CommRing R] [CommRing Q] [Algebra ℚ Q]
    (K : Ideal B) {J : Ideal R} (γ : DividedPowers J)
    (e : R →+* Q) (hinj : Function.Injective e) (f : B →+* R) (hK : K ≤ J.comap f)
    (hf : G.I ≤ RingHom.ker (f.comp (algebraMap A B))) :
    ∃ ρ : fractions N σ K →+* R, ρ.comp (algebraMap B _) = f := by
  let S := Sall
  let Z := Localization S
  let F := fractions N σ K
  let g := e.comp f
  have hu := rational_denominators N σ g (fun _ hx =>
    (congrArg e (RingHom.mem_ker.mp (hf hx))).trans (map_zero e))
  let t : Z →+* Q := IsLocalization.lift (M := S) hu
  have ht (x : B) : t (algebraMap B Z x) = e (f x) := IsLocalization.lift_eq hu x
  have hF : ∀ z : F, t z.val ∈ e.range := by
    intro z
    let T : Subalgebra B Z := { e.range.comap t with algebraMap_mem' := fun x => ⟨f x, (ht x).symm⟩ }
    apply (show F ≤ T from ?_) z.property
    apply Algebra.adjoin_le
    rintro _ ⟨_, ⟨p, rfl⟩, y, hy, rfl⟩
    apply pred301_prime_integral N σ K γ e f hK p (t.comp (primeInclude N σ p).toRingHom) _ hf y hy
    intro x
    exact (congrArg t ((primeInclude N σ p).commutes x)).trans (ht x)
  let b₀ := t.comp (Subalgebra.val F).toRingHom
  let eq := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  let b := eq.symm.toRingHom.comp (b₀.codRestrict e.range hF)
  have hb : b.comp (algebraMap B F) = f := by
    apply RingHom.ext
    intro x
    apply eq.injective
    exact (eq.apply_symm_apply _).trans (Subtype.ext (ht x))
  exact ⟨b, hb⟩

private theorem pred301_towers_in_range {R : Type*} (K : Ideal B)
    [CommRing R] [HasUniqueDiv R] {J : Ideal R} (γ : DividedPowers J) (q : fractions N σ K →+* R)
    (hc : ∀ a ∈ G.I, q (algebraMap B _ (algebraMap A B a)) = 0)
    (x : K) (hx : q (algebraMap B _ x.val) ∈ J) (p : Nat.Primes) (j : ℕ) :
    PrimePowerEnvelope.pdTower γ p.val (q (algebraMap B _ x.val)) j ∈ q.range := by
  let Fp := primeFractions N σ p K
  let F := fractions N σ K
  let c := (algebraMap B Fp).comp (algebraMap A B)
  let g := prime_to_fraction N σ K p
  have hg (y : B) : g (algebraMap B Fp y) = algebraMap B F y := prime_to_fraction_coeff N σ K p y
  have hI : G.I.map c ≤ RingHom.ker (q.comp g) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact (congrArg q (hg (algebraMap A B a))).trans (hc a ha)
  let t := Ideal.Quotient.lift (G.I.map c) (q.comp g) hI
  obtain ⟨w, hw, hpow⟩ := prime_fibre_towers N σ K p
  let v := PrimePowerEnvelope.pdTower γ p.val (q (algebraMap B _ x.val))
  have he (k : ℕ) : t (w x k) = v k := by
    induction k with
    | zero => rw [hw]; exact congrArg q (hg x.val)
    | succ k ih =>
      apply nsmul_right_injective p.property.ne_zero
      simp only [nsmul_eq_mul]
      have hh := congrArg t (hpow x k)
      simp only [map_pow, map_mul, map_natCast] at hh
      exact hh.symm.trans ((congrArg (· ^ p.val) ih).trans (PrimePowerEnvelope.pdTower_pow
        γ p.property.pos hx k))
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := G.I.map c) (w x j)
  exact ⟨g b, (congrArg t hb).trans (he j)⟩

/-- The image contains the divided powers of each equation. -/
theorem powers_in_range {R : Type*} (K : Ideal B)
    [CommRing R] [HasUniqueDiv R] {J : Ideal R} (γ : DividedPowers J) (q : fractions N σ K →+* R)
    (hc : ∀ a ∈ G.I, q (algebraMap B _ (algebraMap A B a)) = 0)
    (x : K) (hx : q (algebraMap B _ x.val) ∈ J) (n : ℕ) :
    γ.dpow n (q (algebraMap B _ x.val)) ∈ q.range :=
  pred301_dpow_mem_range γ q.range _ hx (pred301_towers_in_range N σ K γ q hc x hx) n

end

end Masullo.ADIV.AllOrders.PrimeReduction
