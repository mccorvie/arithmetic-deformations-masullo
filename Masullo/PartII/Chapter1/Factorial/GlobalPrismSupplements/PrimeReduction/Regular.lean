module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.ReductionDefs
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Coordinates
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Generators
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Integer flatness of the uncompleted Adams fibre

Complete Lemma II.1.3.3.1, pp. 145–146. Adapted from the private calculations in
Adams/DiagonalFibre.lean for the uncompleted all-orders prism.
-/

public section
noncomputable section
namespace Masullo.ADIV.AllOrders.PrimeReduction

open TauCeti Crystalline
open scoped TensorProduct

universe u v w

private theorem pred301_int_flat_of_prime_regular {B : Type*} [CommRing B]
    (h : ∀ p : Nat.Primes, IsRegular (p.val : B)) : Module.Flat ℤ B := by
  have hall (n : ℕ) : n ≠ 0 → IsRegular (n : B) := by
    induction n using Nat.recOnMul with
    | zero => exact fun hn => (hn rfl).elim
    | one => exact fun _ => by rw [Nat.cast_one]; exact isRegular_one
    | prime p hp => exact fun _ => h ⟨p,hp⟩
    | mul a b ha hb =>
      intro hn
      rw [Nat.cast_mul]
      exact (ha (left_ne_zero_of_mul hn)).mul (hb (right_ne_zero_of_mul hn))
  have : HasUniqueDiv B := ⟨fun {n} hn x y hxy => (hall n hn).left
    (by simpa only [nsmul_eq_mul] using hxy)⟩
  infer_instance

private theorem pred301_quotient_coeff_mem_aux {A : Type*} [CommRing A] {B T B₀ : Type u} [CommRing B] [CommRing T] [CommRing B₀]
    [Module.Flat ℤ B₀] (i : B →+* T) (qP : B →+* B₀) (I : Ideal A) (j : A →+* B)
    (hker : RingHom.ker qP = I.map j) (f₀ : T →+* ℚ ⊗[ℤ] B₀)
    (hcoeff : f₀.comp i = Algebra.TensorProduct.includeRight.toRingHom.comp qP)
    (p : Nat.Primes) (b : B) (hb : (p.val : T ⧸ I.map (i.comp j)) * Ideal.Quotient.mk _ (i b) = 0) :
    b ∈ I.map j := by
  let e : B₀ →+* ℚ ⊗[ℤ] B₀ := Algebra.TensorProduct.includeRight.toRingHom
  have hinj : Function.Injective e := Module.Flat.tensorProduct_mk_injective ℤ B₀ ℚ
  have h₀ : I.map (i.comp j) ≤ RingHom.ker f₀ := by
    rw [← Ideal.map_map, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hcoeff, ← hker]
    exact fun x hx => (congrArg e (RingHom.mem_ker.mp hx)).trans (map_zero e)
  let k := Ideal.Quotient.lift (I.map (i.comp j)) f₀ h₀
  have hh := congrArg k hb
  rw [map_mul, map_natCast, map_zero] at hh
  have hpoly : k (Ideal.Quotient.mk _ (i b)) = e (qP b) := RingHom.congr_fun hcoeff b
  rw [hpoly] at hh
  have hun : IsUnit (p.val : ℚ ⊗[ℤ] B₀) :=
    (map_natCast (algebraMap ℚ (ℚ ⊗[ℤ] B₀)) p.val) ▸
      ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℚ) ≠ 0)).map
        (algebraMap ℚ _))
  exact hker ▸ (show b ∈ RingHom.ker qP from hinj ((hun.mul_right_eq_zero.mp hh).trans (map_zero e).symm))

/-- Test prime cancellation on flat-coordinate opens. On opens defined by equations, the first
division relation already kills prime torsion. -/
private theorem pred301_regular_on_coordinate_cover {K : DividedPowerRing.{u}} {B T : Type u}
    [CommRing B] [CommRing T] [Algebra K B] (J : Ideal B) (c : B →+* T)
    (hc : HasLocalFlatCoordinates (A := K) J) (p : ℕ)
    (hdiv : ∀ x ∈ J, (p : T) ∣ c x ^ p)
    (hlocal : ∀ g ∈ flatCoordinateElements (A := K) J, IsRegular (p : Localization.Away (c g))) :
    IsRegular (p : T) := by
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  change z ∈ (⊥ : Ideal T)
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem (⊥ : Ideal T)
    (c '' (flatCoordinateElements (A := K) J ∪ (J : Set B)))
    (by rw [← Ideal.map_span, span_flatCoordinateElements_union_eq_top hc, Ideal.map_top])
  rintro ⟨_, g, hg, rfl⟩
  rcases hg with hg | hg
  · let V := Localization.Away (c g)
    have h := congrArg (algebraMap T V) hz
    rw [map_mul, map_natCast, map_zero] at h
    have hzero := (isLeftRegular_iff_right_eq_zero_of_mul.mp (hlocal g hg).left) _ h
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c g)) V z).mp hzero
    exact ⟨n, hn⟩
  · obtain ⟨y, hy⟩ := hdiv g hg
    exact ⟨p, show c g ^ p * z = 0 by rw [hy, mul_comm (p : T) y, mul_assoc, hz, mul_zero]⟩

variable {A : Type u} [CommRing A] {G : Prism A} (N : Normalized G) (σ : Type w)
local notation "B" => MvPolynomial σ A
local notation "Sp" p => Algebra.algebraMapSubmonoid B (N.primeDenoms p)
local notation "Sall" => Algebra.algebraMapSubmonoid B N.denoms

private theorem pred301_prime_clears {R : Type*} [CommRing R] (K : Ideal B) (p : Nat.Primes)
    (f : primeFractions N σ p K →+* R) (c : B →+* R) (hc : f.comp (algebraMap B _) = c)
    (hd : ∀ j, c (algebraMap A B (N.d (p.val ^ (j + 1)))) = (p.val : R)) (z : primeFractions N σ p K) :
    ∃ (n : ℕ) (b : B), (p.val : R)^n * f z = c b := by
  have hm : (Sp p) ≤ (Submonoid.powers (p.val : R)).comap c := by
    rintro _ ⟨a, ha, rfl⟩
    have h : N.primeDenoms p ≤ (Submonoid.powers (p.val : R)).comap (c.comp (algebraMap A B)) := by
      apply Submonoid.closure_le.mpr
      rintro _ (rfl | ⟨j,rfl⟩)
      · change (c.comp (algebraMap A B)) (p.val : A) ∈ Submonoid.powers (p.val : R)
        rw [map_natCast]
        exact Submonoid.mem_powers _
      · change c (algebraMap A B (N.d (p.val ^ (j + 1)))) ∈ Submonoid.powers (p.val : R)
        rw [hd]
        exact Submonoid.mem_powers _
    exact h ha
  obtain ⟨⟨b,s⟩,hs⟩ := IsLocalization.surj (Sp p) z.val
  have h : z * algebraMap B _ s.val = algebraMap B _ b := Subtype.ext hs
  obtain ⟨n,hn⟩ := hm s.property
  change (p.val : R) ^ n = c s.val at hn
  refine ⟨n,b,?_⟩
  rw [hn, ← RingHom.congr_fun hc s.val, ← RingHom.congr_fun hc b, RingHom.comp_apply,
    RingHom.comp_apply, mul_comm, ← map_mul, h]

/-- A prime cancels on the full fibre if it cancels on its single-prime factor and the rational
specialization detects coefficients. -/
private theorem pred301_prime_regular_global (K : Ideal B)
    (p : Nat.Primes) (V : Type*) [CommRing V] (u : primeFractions N σ p K →+* V)
    (hu : Function.Surjective u) (hpV : IsRegular (p.val : V))
    (hdV : ∀ j, u (algebraMap B _ (algebraMap A B (N.d (p.val ^ (j + 1))))) = (p.val : V))
    (R : Type*) [CommRing R] (q : fractions N σ K →+* R) (hq : Function.Surjective q)
    (hd : ∀ (ℓ : Nat.Primes) j, q (algebraMap B _ (algebraMap A B (N.d (ℓ.val ^ (j + 1))))) = (ℓ.val : R))
    (v : V →+* R) (hv : v.comp u = q.comp (prime_to_fraction N σ K p))
    (hc : ∀ b : B, (p.val : R) * q (algebraMap B _ b) = 0 → u (algebraMap B _ b) = 0) :
    IsRegular (p.val : R) := by
  let F := fractions N σ K
  let c := q.comp (algebraMap B F)
  have hcoef (b : B) : v (u (algebraMap B _ b)) = c b :=
    (RingHom.congr_fun hv _).trans (congrArg q (prime_to_fraction_coeff N σ K p b))
  have hvr (z : V) (hz : (p.val : R) * v z = 0) : z = 0 := by
    obtain ⟨z,rfl⟩ := hu z
    obtain ⟨n,b,he⟩ := pred301_prime_clears N σ K p u _ rfl hdV z
    change (p.val : V)^n * u z = u (algebraMap B _ b) at he
    have hzero : (p.val : R) * c b = 0 := by
      rw [← hcoef, ← he, map_mul, map_pow, map_natCast, mul_left_comm, hz, mul_zero]
    apply (hpV.pow n).left
    exact he.trans ((hc b hzero).trans (mul_zero _).symm)
  let H := primeSaturation v.range p
  have hH (x : R) : x ∈ H := by
    obtain ⟨x,rfl⟩ := hq x
    have hincl (z : F) : q z ∈ H := by
      obtain ⟨z,hz⟩ := z
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨_,⟨ℓ,rfl⟩,y,hy,rfl⟩ := hz
        let z' : primeFractions N σ ℓ K := ⟨y,hy⟩
        let i := prime_to_fraction N σ K ℓ
        have hh : q (i z') ∈ H := by
          by_cases h : ℓ = p
          · subst ℓ
            exact ⟨1,p.property.not_dvd_one,by rw [Nat.cast_one,one_mul]; exact ⟨_, RingHom.congr_fun hv z'⟩⟩
          · have hi : (q.comp i).comp (algebraMap B _) = c :=
              RingHom.ext fun x => congrArg q (prime_to_fraction_coeff N σ K ℓ x)
            obtain ⟨j,b,hb⟩ := pred301_prime_clears N σ K ℓ (q.comp i) c hi (hd ℓ) z'
            have hne : ¬ p.val ∣ ℓ.val ^ j := by
              intro hdvd
              exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property ℓ.property).mp
                (p.property.dvd_of_dvd_pow hdvd)).symm)
            exact ⟨ℓ.val ^ j, hne, ⟨_, (hcoef b).trans (by simpa only [Nat.cast_pow, RingHom.comp_apply] using hb.symm)⟩⟩
        exact hh
      | algebraMap b =>
        exact ⟨1,p.property.not_dvd_one,by rw [Nat.cast_one,one_mul]; exact ⟨_,hcoef b⟩⟩
      | add x y hx hy h₁ h₂ =>
        change q ((⟨x,hx⟩ : F) + ⟨y,hy⟩) ∈ H
        rw [q.map_add]
        exact H.add_mem h₁ h₂
      | mul x y hx hy h₁ h₂ =>
        change q ((⟨x,hx⟩ : F) * ⟨y,hy⟩) ∈ H
        rw [q.map_mul]
        exact H.mul_mem h₁ h₂
    exact hincl x
  apply isLeftRegular_iff_isRegular.mp
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro x hx
  obtain ⟨k,hk,z,hz⟩ := hH x
  have hzx : (k : R) * x = 0 := hz.symm.trans ((congrArg v (hvr z (by
    rw [hz, mul_left_comm, hx, mul_zero]))).trans (map_zero _))
  have hcop : IsCoprime (p.val : ℤ) (k : ℤ) := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using (p.property.coprime_iff_not_dvd.mpr hk))
  obtain ⟨a,b,he⟩ := hcop.map (Int.castRingHom R)
  simp only [map_natCast] at he
  calc
    x = (a * p.val + b * k) * x := by rw [he,one_mul]
    _ = 0 := by rw [add_mul,mul_assoc,mul_assoc,hx,hzx,mul_zero,mul_zero,zero_add]

private theorem pred301_specialize {T V : Type*} [CommRing T] [CommRing V]
    (S : Submonoid T) (F : Subalgebra T (Localization S)) (g : T →+* V)
    (hu : ∀ s : S, IsUnit (g s.val)) :
    ∃ f : F →+* V, f.comp (algebraMap T F) = g := by
  let t : Localization S →+* V := IsLocalization.lift (M := S) hu
  exact ⟨t.comp F.val.toRingHom, RingHom.ext (IsLocalization.lift_eq hu)⟩

private theorem pred301_fraction_coefficient_mem {B₀ : Type (max u w)} [CommRing B₀]
    (S : Submonoid B) (hs : S ≤ Sall) (F : Subalgebra B (Localization S))
    (qP : B →+* B₀) (hker : RingHom.ker qP = G.I.map (algebraMap A B)) [Module.Flat ℤ B₀]
    (p : Nat.Primes) (b : B)
    (hb : (p.val : F ⧸ G.I.map ((algebraMap B F).comp (algebraMap A B))) *
      Ideal.Quotient.mk _ (algebraMap B F b) = 0) :
    b ∈ G.I.map (algebraMap A B) := by
  let e : B₀ →+* ℚ ⊗[ℤ] B₀ := Algebra.TensorProduct.includeRight.toRingHom
  have hI : G.I ≤ RingHom.ker ((e.comp qP).comp (algebraMap A B)) := by
    intro x hx
    have hz : algebraMap A B x ∈ RingHom.ker qP := hker.symm ▸ Ideal.mem_map_of_mem _ hx
    exact (congrArg e (RingHom.mem_ker.mp hz)).trans (map_zero e)
  have hu (s : S) : IsUnit ((e.comp qP) s.val) :=
    rational_denominators N σ (e.comp qP) hI ⟨s.val, hs s.property⟩
  obtain ⟨f₀, hcoeff⟩ := pred301_specialize S F (e.comp qP) hu
  exact pred301_quotient_coeff_mem_aux (algebraMap B F) qP G.I (algebraMap A B) hker f₀ hcoeff p b hb

private theorem pred301_regular_fraction_fibre {B₀ : Type (max u w)} [CommRing B₀] (K : Ideal B)
    (qP : B →+* B₀) (hker : RingHom.ker qP = G.I.map (algebraMap A B)) [Module.Flat ℤ B₀]
    (hp : ∀ p : Nat.Primes, let Fp := primeFractions N σ p K
      IsRegular (p.val : Fp ⧸ G.I.map ((algebraMap B Fp).comp (algebraMap A B)))) :
    ∀ p : Nat.Primes, IsRegular (p.val : fractions N σ K ⧸ G.I.map ((algebraMap B (fractions N σ K)).comp (algebraMap A B))) := by
  let F := fractions N σ K
  let J := G.I.map ((algebraMap B (fractions N σ K)).comp (algebraMap A B))
  let c := (algebraMap B F).comp (algebraMap A B)
  let R := F ⧸ J
  let q := Ideal.Quotient.mk J
  have hJ : J = G.I.map c := rfl
  intro p
  let Fp := primeFractions N σ p K
  let c' := (algebraMap B Fp).comp (algebraMap A B)
  let u := Ideal.Quotient.mk (G.I.map c')
  let i := prime_to_fraction N σ K p
  have hi (x : A) : i (c' x) = c x := prime_to_fraction_coeff N σ K p (algebraMap A B x)
  have hcomp : i.comp c' = c := RingHom.ext hi
  have hH : (G.I.map c').map i ≤ J := (Ideal.map_map _ _).trans_le (hcomp ▸ hJ.ge)
  let v := Ideal.quotientMap J i (Ideal.map_le_iff_le_comap.mp hH)
  refine pred301_prime_regular_global N σ K p _ u Ideal.Quotient.mk_surjective (hp p) ?_ R q
    Ideal.Quotient.mk_surjective ?_ v rfl ?_
  · exact map_d N (u.comp c') (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)) p
  · exact map_d N (q.comp c) (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hJ.symm ▸ Ideal.mem_map_of_mem c hx))
  · intro b hb
    have hmem := pred301_fraction_coefficient_mem N σ Sall le_rfl F qP hker p b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.map_map (algebraMap A B) (algebraMap B Fp)) ▸ Ideal.mem_map_of_mem (algebraMap B Fp) hmem

private theorem pred301_fraction_regular_of_flat_coordinates
    {B₀ : Type (max u w)} {R ι : Type*} [CommRing B₀] [CommRing R]
    [Algebra R B₀] [Module.Flat ℤ B₀]
    (K : Ideal B) (J : Ideal B₀) (π : B →+* B₀) (hsur : Function.Surjective π)
    (hker : RingHom.ker π = G.I.map (algebraMap A B)) (hK : K = J.comap π)
    (p : Nat.Primes) (hp : IsRegular (p.val : R)) (g : B₀) (t : ι → Localization.Away g)
    (ht : J.map (algebraMap B₀ _) = Ideal.span (Set.range t))
    (hflat : (MvPolynomial.aeval t : MvPolynomial ι R →ₐ[R] Localization.Away g).toRingHom.Flat) :
    let F := primeFractions N σ p K
    let i := algebraMap B F
    let H := G.I.map (i.comp (algebraMap A B))
    ∀ c : B₀ →+* F ⧸ H, c.comp π = (Ideal.Quotient.mk H).comp i →
      IsRegular (p.val : Localization.Away (c g)) := by
  intro F i H c hc
  let q := Ideal.Quotient.mk H
  have hcomp (z : B) : c (π z) = q (i z) := RingHom.congr_fun hc z
  have hinc : Function.Injective c := by
    apply (injective_iff_map_eq_zero c).mpr
    intro z hz
    obtain ⟨r, rfl⟩ := hsur z
    apply RingHom.mem_ker.mp
    rw [hker]
    apply pred301_fraction_coefficient_mem N σ (Sp p) (algebraMapSubmonoid_le N σ p) F π hker p r
    change (p.val : F ⧸ H) * q (i r) = 0
    rw [← hcomp, hz, mul_zero]
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨dT, b, hb, hm, hJ, hδ, hgen⟩ := prime_fibre_generators N σ K p
  let : TauCeti.DeltaRing p.val (F ⧸ H) := dT
  have hrange : (q.comp i).range = c.range := by
    rw [← hc]
    ext z
    exact ⟨fun ⟨y, hy⟩ => ⟨π y, hy⟩, fun ⟨y, hy⟩ => by
      obtain ⟨r, rfl⟩ := hsur y
      exact ⟨r, hy⟩⟩
  refine regular_from_local_coordinates p.val hp π hsur K J hK c hinc b ?_ ?_ ?_ ?_ ?_ g t ht hflat
  · intro z
    rw [hcomp]
    exact hb z
  · intro r z
    rw [hcomp]
    exact hm r z
  · intro z hz
    exact hrange ▸ hJ z (hker ▸ hz)
  · intro r
    obtain ⟨y, rfl⟩ := hsur r
    rw [hcomp, ← hrange]
    exact hδ y
  · intro S hs
    exact hgen S (hrange.symm ▸ hs)

private theorem pred301_prime_regular {B₀ : Type (max u w)} [CommRing B₀] [Module.Flat ℤ B₀]
    (K : Ideal B) (J : Ideal B₀) (π : B →+* B₀) (hsur : Function.Surjective π)
    (hker : RingHom.ker π = G.I.map (algebraMap A B)) (hK : K = J.comap π)
    (L : DividedPowerRing.{max u w}) (hL : L.ideal = ⊥) [Module.Flat ℤ L] [Algebra L B₀]
    (hcoord : HasLocalFlatCoordinates (A := L) J) (p : Nat.Primes) :
    let F := primeFractions N σ p K
    IsRegular (p.val : F ⧸ G.I.map ((algebraMap B F).comp (algebraMap A B))) := by
  intro F
  let i := algebraMap B F
  let H := G.I.map (i.comp (algebraMap A B))
  let q := Ideal.Quotient.mk H
  have hle : RingHom.ker π ≤ RingHom.ker (q.comp i) := by
    rw [hker, Ideal.map_le_iff_le_comap, RingHom.comap_ker]
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (i.comp (algebraMap A B)) hx)
  let c := π.liftOfSurjective hsur ⟨q.comp i,hle⟩
  have hc : c.comp π = q.comp i := π.liftOfSurjective_comp hsur _
  refine pred301_regular_on_coordinate_cover (K := L) J c hcoord p.val ?_ ?_
  · intro x hx
    obtain ⟨y, rfl⟩ := hsur x
    have hy : y ∈ K := hK.symm ▸ (show y ∈ J.comap π from hx)
    obtain ⟨w, hw₀, hw⟩ := prime_fibre_towers N σ K p
    have he : c (π y) = w ⟨y, hy⟩ 0 :=
      (RingHom.congr_fun hc y).trans (hw₀ ⟨y, hy⟩).symm
    exact ⟨w ⟨y, hy⟩ 1, (congrArg (· ^ p.val) he).trans (hw ⟨y, hy⟩ 0)⟩
  · rintro g ⟨d, t, hflat, ht⟩
    rw [hL, Ideal.map_bot, bot_sup_eq] at ht
    have : HasUniqueDiv L := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
    have hr : IsRegular (p.val : L) := isLeftRegular_iff_isRegular.mp fun x y he =>
      nsmul_right_injective p.property.ne_zero (by simpa only [nsmul_eq_mul] using he)
    exact pred301_fraction_regular_of_flat_coordinates N σ K J π hsur hker hK p hr g t ht hflat c hc

/-- Every prime acts regularly on the special fibre of the global fraction algebra. -/
theorem fibre_flat {R : Type v} [CommRing R] [Algebra (A ⧸ G.I) R]
    (U : Presentation G R σ) :
    let F := fractions N σ U.K
    Module.Flat ℤ (F ⧸ G.I.map (algebraMap A F)) := by
  intro F
  let P₀ := MvPolynomial σ (A ⧸ G.I)
  let π : B →+* P₀ := MvPolynomial.map (Ideal.Quotient.mk G.I)
  have hs : Function.Surjective π := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = G.I.map (algebraMap A B) :=
    (MvPolynomial.ker_map (Ideal.Quotient.mk G.I)).trans (congrArg (Ideal.map (algebraMap A B)) Ideal.mk_ker)
  have hK : U.K = U.baseKernel.comap π := by
    apply Ideal.ext
    intro z
    exact (congrArg (· = 0) (MvPolynomial.eval₂Hom_map_hom (Ideal.Quotient.mk G.I)
      U.gen (algebraMap (A ⧸ G.I) R) z)).symm.to_iff
  have := N.flat
  have : Module.Flat ℤ P₀ := Module.Flat.trans ℤ (A ⧸ G.I) P₀
  obtain ⟨_, L, hL, hZ, alg, hc⟩ := presentation_flat U N
  rw [IsScalarTower.algebraMap_eq A B F]
  exact pred301_int_flat_of_prime_regular (pred301_regular_fraction_fibre N σ U.K π hker
    (pred301_prime_regular N σ U.K U.baseKernel π hs hker hK L hL hc))

end Masullo.ADIV.AllOrders.PrimeReduction
