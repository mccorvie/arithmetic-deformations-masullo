module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Relations
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Points_Imports

/-! # Reading the divided Frobenius coordinates on regular test rings

Complete III.4.4.1.1, pp. 336–337. For two readings with identical Q-th
powers, the Frobenius readings agree after clearing denominators. The
ideal of differences then admits division of Q-th powers by the scale.
-/

public section
noncomputable section
namespace Masullo.ADIII.HTPresentation

open CategoryTheory NumberField IsDedekindDomain
open scoped TensorProduct Simplicial

section Divisibility

variable {D : Type} [CommRing D] {Q p e : ℕ} {π : D}

private theorem weight_extend {Q n b : ℕ} (hQ : 1 < Q) (hn : n ≤ b) :
    qFactorialVal Q n = ∑ j ∈ Finset.Icc 1 b, n / Q ^ j := by
  rw [qFactorialVal]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun j hj hjn ↦ ?_
  have hnj : n < j := by simp only [Finset.mem_Icc] at hj hjn; omega
  exact Nat.div_eq_of_lt (hnj.trans (Nat.lt_pow_self hQ))

private theorem weight_step {Q : ℕ} (hQ : 1 < Q) (n : ℕ) :
    qFactorialVal Q n = n / Q + qFactorialVal Q (n / Q) := by
  have hback (f : ℕ → ℕ) (b : ℕ) :
      (∑ j ∈ Finset.range b, f (j + 1)) = ∑ j ∈ Finset.Icc 1 b, f j := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add' f 0 b (c := 1), zero_add]
    exact congrArg (fun s : Finset ℕ ↦ ∑ j ∈ s, f j) (Finset.Ico_succ_right_eq_Icc 1 b)
  rw [weight_extend hQ (Nat.le_succ n), weight_extend hQ (Nat.div_le_self n Q),
    ← hback (fun j ↦ n / Q ^ j), ← hback (fun j ↦ n / Q / Q ^ j),
    Finset.sum_range_succ']
  simp only [Nat.div_div_eq_div_mul, pow_succ', pow_zero, mul_one]
  rw [add_comm]

private theorem dividedOfIdeal (hQ : 1 < Q) (I : Ideal D)
    (hI : ∀ x ∈ I, ∃ y ∈ I, x ^ Q = π * y) (x : D) (hx : x ∈ I) :
    Divided π (qFactorialVal Q) x := by
  intro n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simp [qFactorialVal]
    obtain ⟨y, hy, he⟩ := hI x hx
    rw [weight_step hQ n, pow_add]
    calc
      _ ∣ (π * y) ^ (n / Q) * x ^ (n % Q) := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl (ih (n / Q)
          (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hQ) y hy)) _
      _ = x ^ n := by rw [← he, ← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem differenceIdeal {E : Type} [CommRing E] (u v : E →+* D)
    (hp : p.Prime) (he : Q = p ^ e) (hk : π ∣ (p : D))
    (h : ∀ x, ∃ y, (u x) ^ Q + π * u y = (v x) ^ Q + π * v y) :
    let I := Ideal.span (Set.range fun x => u x - v x)
    ∀ x ∈ I, ∃ y ∈ I, x ^ Q = π * y := by
  intro I
  obtain ⟨k, hk⟩ := hk
  have corr (x y : D) (hx : x ∈ I) :
      ∃ z ∈ I, (x + y) ^ Q = x ^ Q + y ^ Q + π * z := by
    obtain ⟨r, -, hr⟩ := AdamsFibre.correction hp he (⊤ : Subring D) (x := x) (y := y)
      trivial trivial
    exact ⟨k * x * y * r, I.mul_mem_right _ (I.mul_mem_right _ (I.mul_mem_left _ hx)),
      by rw [hr, hk]; ring⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨y, hy⟩ := h z
    obtain ⟨r, hr, h₁⟩ := corr (u z - v z) (v z) (Ideal.subset_span ⟨z, rfl⟩)
    rw [sub_add_cancel] at h₁
    refine ⟨-(u y - v y) - r, I.sub_mem (I.neg_mem (Ideal.subset_span ⟨y, rfl⟩)) hr, ?_⟩
    linear_combination hy - h₁
  | zero => exact ⟨0, I.zero_mem, by rw [mul_zero, zero_pow (by rw [he]; exact pow_ne_zero _ hp.ne_zero)]⟩
  | add x y hx _ ih jh =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨b, hb, hb'⟩ := jh
    obtain ⟨c, hc, hc'⟩ := corr x y hx
    exact ⟨a+b+c, I.add_mem (I.add_mem ha hb) hc, by rw [hc', ha', hb', mul_add, mul_add]⟩
  | smul a x _ ih =>
    obtain ⟨b, hb, hb'⟩ := ih
    exact ⟨a^Q * b, I.mul_mem_left _ hb, by rw [smul_eq_mul, mul_pow, hb', mul_left_comm]⟩

end Divisibility

section Prime

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (K : Ideal (MvPolynomial ι (PowerSeries (𝓞 H))))
    {D : Type} [CommRing D]

local notation "S" => PowerSeries (𝓞 H)
local notation "P" => MvPolynomial ι (PowerSeries (𝓞 H))
local notation "A" => primeEnvelope M v K
local notation "E" => adamsEnvelope M K
local notation "L" => Localization (primeDenoms M v ι)
local notation "ψ" => polyFrobenius M v ι
local notation "a" => algebraMap P A

private def fromPrime : A →ₐ[P] E :=
  ((includePrimeLoc M v ι).comp (primeEnvelope M v K).val).codRestrict
    E fun x => Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, x.val, x.property, rfl⟩)

private theorem ghost (u w : A →+* D) (hψ : ∀ x, u (a (ψ x)) = w (a (ψ x)))
    (hreg : ∀ j : ℕ, IsLeftRegular (u (a (ψ (MvPolynomial.C (M.divisionFactor v (j + 1)))))))
    (x : A) :
    ∃ y : A, y.val = dividedFrobenius M v ι x.val ∧
      u (x ^ v.asIdeal.absNorm + algebraMap (𝓞 H) A (c.pi v) * y) =
        w (x ^ v.asIdeal.absNorm + algebraMap (𝓞 H) A (c.pi v) * y) := by
  let y : A := ⟨_, Algebra.mem_sInf.mpr (fun B h => h.2 _ (Algebra.mem_sInf.mp x.property B h))⟩
  let b := x ^ v.asIdeal.absNorm + algebraMap (𝓞 H) A (c.pi v) * y
  have hb : b.val = locFrobenius M v ι x.val := by
    change x.val ^ v.asIdeal.absNorm + algebraMap (𝓞 H) L (c.pi v) *
      dividedFrobenius M v ι x.val = _
    rw [dividedFrobenius, (existsUnique_dividedFrobenius M v ι _).exists.choose_spec, add_sub_cancel]
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (primeDenoms M v ι) x.val
  have he : a (ψ s.val) * b = a (ψ p) := by
    apply Subtype.ext
    change algebraMap P L (ψ s.val) * b.val = algebraMap P L (ψ p)
    have h := congrArg (locFrobenius M v ι) hs
    rw [map_mul, locFrobenius, IsLocalization.map_eq, IsLocalization.map_eq] at h
    rw [hb, mul_comm]
    exact h
  have reg : ∀ z ∈ primeDenoms M v ι, IsLeftRegular (u (a (ψ z))) := by
    intro z hz
    induction hz using Submonoid.closure_induction with
    | mem z hz => obtain ⟨j, rfl⟩ := hz; exact hreg j
    | one => rw [map_one, map_one, map_one]; exact isRegular_one.left
    | mul z z' _ _ hz hz' => rw [map_mul, map_mul, map_mul]; exact hz.mul hz'
  refine ⟨y, rfl, reg _ s.property ?_⟩
  change u (a (ψ s.val)) * u b = u (a (ψ s.val)) * w b
  rw [← map_mul, he, hψ, hψ, ← map_mul, he]

private theorem ghostValue {B : Type} [CommRing B] (u w : B →+* D) (r : B) (hr : u r = w r)
    (x y : B) (Q : ℕ) (h : u (x ^ Q + r * y) = w (x ^ Q + r * y)) :
    u x ^ Q + u r * u y = w x ^ Q + u r * w y := by
  rw [map_add, map_add, map_pow, map_pow, map_mul, map_mul, ← hr] at h
  exact h

private theorem prime_ext (u w : A →+* D) (ha : ∀ x, u (a x) = w (a x))
    (hreg : ∀ j : ℕ, IsLeftRegular (u (a (ψ (MvPolynomial.C (M.divisionFactor v (j + 1)))))))
    (hπ : IsLeftRegular (u (algebraMap (𝓞 H) A (c.pi v))))
    (hb : ∀ x : A, (∃ p ∈ K, a (ψ p) = algebraMap S A (M.divisionFactor v 1) * x) → u x = w x) :
    ∀ x, u x = w x := by
  let B := u.eqLocus w
  let U : Subalgebra P L :=
    { (B.map (A).val.toRingHom).toSubsemiring with
      algebraMap_mem' := fun p => ⟨a p, ha p, rfl⟩ }
  have h : A ≤ U := by
    apply sInf_le
    refine ⟨?_, ?_⟩
    · intro p hp
      let x : A := ⟨primeFraction M v p, Algebra.mem_sInf.mpr fun _ h => h.1 p hp⟩
      refine ⟨x, hb x ⟨p, hp, ?_⟩, rfl⟩
      apply Subtype.ext
      change algebraMap P L (ψ p) = algebraMap P L (MvPolynomial.C (M.divisionFactor v 1)) *
        primeFraction M v p
      rw [primeFraction, Localization.mk_eq_mk'_apply]
      exact (IsLocalization.mk'_spec' _ _ _).symm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, he⟩ := ghost M v K u w (fun p => ha _) hreg x
      have hcoe : u (algebraMap (𝓞 H) A (c.pi v)) = w (algebraMap (𝓞 H) A (c.pi v)) :=
        ha (MvPolynomial.C (PowerSeries.C (c.pi v)))
      refine ⟨y, show u y = w y from hπ ?_, hy⟩
      change u x = w x at hx
      have hg := ghostValue u w _ hcoe x y v.asIdeal.absNorm he
      rw [hx] at hg
      exact add_left_cancel hg
  intro x
  obtain ⟨y, hy, he⟩ := h x.property
  exact (show y = x from Subtype.ext he) ▸ (show u y = w y from hy)

private theorem global_ext (u w : E →+* D)
    (hv : ∀ x, u (fromPrime M v K x) = w (fromPrime M v K x))
    (ho : ∀ b : HeightOneSpectrum (𝓞 F), b ≠ v → ∀ j : ℕ,
      IsUnit (u (algebraMap S E (M.divisionFactor b (j + 1))))) : ∀ x, u x = w x := by
  let l := algebraMap P E
  have he (x : P) : u (l x) = w (l x) := by
    have h := hv (a x)
    rw [AlgHom.commutes] at h
    exact h
  rintro ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨b, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    let y : primeEnvelope M b K := ⟨z, hz⟩
    by_cases h : b = v
    · subst b
      exact hv ⟨z, hz⟩
    obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (primeDenoms M b ι) z
    have eq : fromPrime M b K y * l s.val = l p := by
      have H := congrArg (includePrimeLoc M b ι) hs
      rw [map_mul, AlgHom.commutes, AlgHom.commutes] at H
      exact Subtype.ext H
    have hi : ∀ t ∈ primeDenoms M b ι, IsUnit (u (l t)) := by
      intro t ht
      induction ht using Submonoid.closure_induction with
      | mem t ht => obtain ⟨j, rfl⟩ := ht; exact ho b h j
      | one => rw [map_one, map_one]; exact isUnit_one
      | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact hx.mul hy
    change u (fromPrime M b K y) = w (fromPrime M b K y)
    apply (hi _ s.property).mul_right_cancel
    rw [← map_mul, eq, he, he, ← map_mul, eq]
  | algebraMap r => exact he r
  | add x y hx hy ih jh =>
    exact (map_add u (⟨x,hx⟩ : E) ⟨y,hy⟩).trans
      ((congrArg₂ (· + ·) ih jh).trans (map_add w _ _).symm)
  | mul x y hx hy ih jh =>
    exact (map_mul u (⟨x,hx⟩ : E) ⟨y,hy⟩).trans
      ((congrArg₂ (· * ·) ih jh).trans (map_mul w _ _).symm)

private theorem constant_span (j : ℕ) :
    Ideal.span {(M.divisionFactor v (j + 1)).constantCoeff} =
      v.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) := by
  rw [M.divisionFactor_constantCoeff]
  let f := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).toAlgHom
  have hf : f.toRingHom.comp (algebraMap (𝓞 F) (𝓞 H)) = algebraMap (𝓞 F) (𝓞 H) :=
    RingHom.ext f.commutes
  change Ideal.span {f.toRingHom (c.pi v)} = _
  simpa only [Ideal.map_span, Set.image_singleton, Ideal.map_map, hf] using
    congrArg (Ideal.map f.toRingHom) (c.generates v)

/-- The denominators away from v are units at the chosen point of the disc. -/
theorem otherUnit {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal)
    (f : S →+* D) (hf : ∀ x, x.constantCoeff ∉ w.asIdeal → IsUnit (f x))
    (b : HeightOneSpectrum (𝓞 F)) (hb : b ≠ v) (j : ℕ) : IsUnit (f (M.divisionFactor b (j+1))) := by
  apply hf
  intro h
  have he : b.asIdeal.map (algebraMap (𝓞 F) (𝓞 H)) ≤ w.asIdeal := by
    rw [← constant_span M b j]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)
  apply hb
  apply HeightOneSpectrum.ext
  apply b.isMaximal.eq_of_le v.isPrime.ne_top
  rw [hw.over]
  exact Ideal.map_le_iff_le_comap.mp he

private theorem denom_regular (f : S →+* D) (ht : f (M.divisionFactor v 1) = 0)
    (hπ : IsLeftRegular (f (PowerSeries.C (c.pi v)))) (j : ℕ) :
    IsLeftRegular (f (M.globalFrobenius v (M.divisionFactor v (j + 1)))) := by
  let x := M.divisionFactor v (j + 1)
  have hd : PowerSeries.X ∣ x - PowerSeries.C x.constantCoeff := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hz : f (M.globalFrobenius v PowerSeries.X) = 0 := by
    rw [M.globalFrobenius_X, ← M.X_mul_firstDivisionFactor, map_mul, show f (M.firstDivisionFactor v)
      = 0 from ht, mul_zero]
  have h := map_dvd (f.comp (M.globalFrobenius v)) hd
  rw [map_sub, RingHom.comp_apply, hz, zero_dvd_iff, sub_eq_zero, RingHom.comp_apply,
    RingHom.comp_apply, M.globalFrobenius_C] at h
  have hs : RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) x.constantCoeff =
      (M.divisionFactor v (j+1+1)).constantCoeff := by
    rw [M.divisionFactor_constantCoeff v (j+1), pow_succ',
      show x.constantCoeff = _ from M.divisionFactor_constantCoeff v j]
    rfl
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
    ((c.generates v).trans (constant_span M v (j+1)).symm)
  rw [show M.divisionFactor v (j+1) = x from rfl, h, hs, ← hu, map_mul, map_mul]
  exact hπ.mul ((u.isUnit.map PowerSeries.C).map f).isRegular.left

private theorem fractionTest (u w : E →+* D) (f : S →+* D)
    (hu : ∀ s, u (algebraMap S E s) = f s) (hw : ∀ s, w (algebraMap S E s) = f s)
    (ht : f (M.divisionFactor v 1) = 0)
    (ho : ∀ b : HeightOneSpectrum (𝓞 F), b ≠ v → ∀ j : ℕ, IsUnit (f (M.divisionFactor b (j+1))))
    (hπ : IsLeftRegular (f (PowerSeries.C (c.pi v))))
    (hp : ∀ i : ι, u (algebraMap P E (MvPolynomial.X i ^ v.asIdeal.absNorm)) =
      w (algebraMap P E (MvPolynomial.X i ^ v.asIdeal.absNorm))) :
    (∀ x, Divided (f (PowerSeries.C (c.pi v))) (qFactorialVal v.asIdeal.absNorm) (u x - w x)) ∧
      ((∀ i : ι, u (algebraMap P E (MvPolynomial.X i)) = w (algebraMap P E (MvPolynomial.X i))) →
        (∀ (p : P) (_ : p ∈ K) (y : E), algebraMap P E (ψ p) = M.divisionFactor v 1 • y →
          u y = w y) → ∀ x, u x = w x) := by
  let j := fromPrime M v K
  let U := u.comp j.toRingHom
  let W := w.comp j.toRingHom
  let π := f (PowerSeries.C (c.pi v))
  have hs (x : P) : U (a x) = u (algebraMap P E x) := congrArg u (j.commutes x)
  have hs' (x : P) : W (a x) = w (algebraMap P E x) := congrArg w (j.commutes x)
  have hC (s : S) : U (a (MvPolynomial.C s)) = f s := (hs _).trans (hu s)
  have hC' (s : S) : W (a (MvPolynomial.C s)) = f s := (hs' _).trans (hw s)
  have he : U.comp ((a).comp ψ) = W.comp ((a).comp ψ) := by
    ext i
    · simp only [RingHom.comp_apply, polyFrobenius, MvPolynomial.eval₂Hom_C, hC, hC']
    · simp only [RingHom.comp_apply, polyFrobenius, MvPolynomial.eval₂Hom_X', hs, hs', hp]
  have hr (n : ℕ) :
      IsLeftRegular (U (a (ψ (MvPolynomial.C (M.divisionFactor v (n+1)))))) := by
    simp only [polyFrobenius, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, hC]
    exact denom_regular M v f ht hπ n
  have h₁ : U (algebraMap (𝓞 H) A (c.pi v)) = π := hC _
  have h₂ : W (algebraMap (𝓞 H) A (c.pi v)) = π := hC' _
  have hother (b) (hb : b ≠ v) (n : ℕ) :
      IsUnit (u (algebraMap S E (M.divisionFactor b (n+1)))) := hu _ |>.symm ▸ ho b hb n
  constructor
  · have hd : π ∣ (residueChar v : D) := by
      have h : c.pi v ∣ (residueChar v : 𝓞 H) := by
        rw [← Ideal.mem_span_singleton, c.generates, ← map_natCast (algebraMap (𝓞 F) (𝓞 H))]
        apply Ideal.mem_map_of_mem
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
        exact ringChar.Nat.cast_ringChar
      simpa only [map_natCast] using! map_dvd (f.comp PowerSeries.C) h
    have hI := differenceIdeal U W (residueChar_prime v)
      (absNorm_eq_residueChar_pow_inertiaDeg v) hd (fun x => by
        obtain ⟨y, -, hy⟩ := ghost M v K U W (DFunLike.congr_fun he) hr x
        have hy' := ghostValue U W _ (h₁.trans h₂.symm) x y _ hy
        rw [h₁] at hy'
        exact ⟨y, hy'⟩)
    let I := Ideal.span (Set.range fun x => U x - W x)
    let q := Ideal.Quotient.mk I
    have eq := global_ext M v K (q.comp u) (q.comp w)
      (fun x => Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨x, rfl⟩))
      (fun b hb n => (hother b hb n).map q)
    exact fun x => dividedOfIdeal (HeightOneSpectrum.one_lt_absNorm v) I hI _
      (Ideal.Quotient.eq.mp (eq x))
  · intro hx hb
    have ha : U.comp a = W.comp a := by
      ext i
      · simp only [RingHom.comp_apply, hC, hC']
      · simp only [RingHom.comp_apply, hs, hs', hx]
    have hπ' : IsLeftRegular (U (algebraMap (𝓞 H) A (c.pi v))) := h₁.symm ▸ hπ
    refine global_ext M v K _ _ (prime_ext M v K U W (DFunLike.congr_fun ha) hr hπ' ?_) hother
    rintro x ⟨p, hp, h⟩
    apply hb p hp (j x)
    have eq := congrArg j h
    rw [map_mul, AlgHom.commutes, show algebraMap S A (M.divisionFactor v 1) =
      a (MvPolynomial.C (M.divisionFactor v 1)) from rfl, AlgHom.commutes] at eq
    rw [Algebra.smul_def]
    exact eq

end Prime

section Collapse

open SimplexCategory

variable {B D S O T ι : Type} [CommRing B] [CommRing D] [CommRing S] [CommRing O] [CommRing T]
    [Algebra S B] [Algebra O T]

/-- Agreement on the collapsed simplex and on the differences of the
variables implies agreement on every divided polynomial lift. -/
private theorem collapsePolynomial (t : S) (ht : IsSMulRegular B t) (u w : B →+* D)
    (m : B →ₐ[S] B) (hm : ∀ x, u (m x) = w (m x))
    (l : MvPolynomial ι S →+* B) (hC : ∀ c, m (l (MvPolynomial.C c)) = l (MvPolynomial.C c))
    (hX : ∀ i, u (l (MvPolynomial.X i)) = w (l (MvPolynomial.X i)))
    (hd : ∀ i, ∃ z, l (MvPolynomial.X i) - m (l (MvPolynomial.X i)) = t • z ∧ u z = w z)
    (p : MvPolynomial ι S) (y : B) (hy : l p = t • y) : u y = w y := by
  have h (q : MvPolynomial ι S) : ∃ a, l q - m (l q) = t • a ∧ u a = w a := by
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨0, by rw [hC, sub_self, smul_zero], by rw [map_zero, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨a, ha, ea⟩ := hx
      obtain ⟨b, hb, eb⟩ := hy
      exact ⟨a+b, by rw [map_add, map_add, add_sub_add_comm, ha, hb, smul_add],
        by rw [map_add, map_add, ea, eb]⟩
    | mul_X x i hx =>
      obtain ⟨a, ha, ea⟩ := hx
      obtain ⟨b, hb, eb⟩ := hd i
      refine ⟨l (MvPolynomial.X i) * a + m (l x) * b, ?_, ?_⟩
      · rw [map_mul, map_mul, smul_add, ← mul_smul_comm, ← mul_smul_comm, ← ha, ← hb]
        ring
      · rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, hX, hm, ea, eb]
  obtain ⟨a, ha, ea⟩ := h p
  rw [hy, map_smul, ← smul_sub] at ha
  rw [← ht ha, map_sub, map_sub, hm] at ea
  exact sub_left_inj.mp ea

variable {f : S →+* O} {A : SimplexCategory ⥤ CommAlgCat.{0} S} (a : Chart (reduce f A) T)
    {C : CommAlgCat.{0} T}

private theorem read_map {n k : SimplexCategory} (θ : n ⟶ k) (u : a.diagram.obj k ⟶ C)
    (x : A.obj n) : readPoint a u ((A.map θ).hom x) =
      readPoint a (a.diagram.map θ ≫ u) x := by
  let : Algebra S O := f.toAlgebra
  exact congrArg u.hom (Algebra.TensorProduct.map_tmul (AlgHom.id O O) (A.map θ).hom 1 x).symm

private def retractLast (n : ℕ) : ⦋n+1⦌ ⟶ ⦋n+1⦌ := σ (Fin.last n) ≫ initial n

private theorem oldRow (n : ℕ) (k : Fin (n+1)) :
    vertex A ⦋n+1⦌ k.castSucc ≫ A.map (retractLast n) = vertex A ⦋n+1⦌ k.castSucc := by
  have h : const ⦋0⦌ ⦋n+1⦌ k.castSucc ≫ retractLast n = const _ _ k.castSucc := by
    ext i : 3
    exact congrArg Fin.castSucc (Fin.predAbove_last_castSucc (i := k))
  exact (A.map_comp _ _).symm.trans (congrArg A.map h)

private theorem newRow (n : ℕ) :
    vertex A ⦋n+1⦌ (Fin.last _) ≫ A.map (retractLast n) =
      vertex A ⦋n+1⦌ (Fin.last n).castSucc := by
  have h : const ⦋0⦌ ⦋n+1⦌ (Fin.last _) ≫ retractLast n = const _ _ (Fin.last n).castSucc := by
    ext i : 3
    exact congrArg Fin.castSucc (Fin.predAbove_right_last (i := Fin.last n))
  exact (A.map_comp _ _).symm.trans (congrArg A.map h)

private theorem lastBoundary (t : S) (n : ℕ) (x : A.obj ⦋0⦌) (z : A.obj ⦋1⦌)
    (hz : (vertex A ⦋1⦌ 1).hom x - (vertex A ⦋1⦌ 0).hom x = t • z) :
    let v := (vertex A ⦋n+1⦌ (Fin.last _)).hom x
    v - (A.map (retractLast n)).hom v = t • (A.map (mkOfSucc (Fin.last n))).hom z := by
  let b := A.map (mkOfSucc (Fin.last n))
  have h₁ : vertex A ⦋1⦌ 1 ≫ b = vertex A ⦋n+1⦌ (Fin.last _) := (A.map_comp _ _).symm
  have h₀ : vertex A ⦋1⦌ 0 ≫ b = vertex A ⦋n+1⦌ (Fin.last n).castSucc := (A.map_comp _ _).symm
  have h := congrArg b.hom hz
  rw [map_sub, map_smul] at h
  intro v
  exact (congrArg₂ (· - ·) (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h₁.symm) x)
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ((newRow n).trans h₀.symm)) x)).trans h

private theorem degenerate (t : S) (ht : IsSMulRegular (A.obj ⦋1⦌) t)
    (x : A.obj ⦋0⦌) (z : A.obj ⦋1⦌)
    (hz : (vertex A ⦋1⦌ 1).hom x - (vertex A ⦋1⦌ 0).hom x = t • z) :
    (A.map (const ⦋1⦌ ⦋1⦌ 0)).hom z = 0 := by
  let b := A.map (const ⦋1⦌ ⦋1⦌ 0)
  have h : vertex A ⦋1⦌ 1 ≫ b = vertex A ⦋1⦌ 0 ≫ b :=
    (A.map_comp _ _).symm.trans (A.map_comp (const ⦋0⦌ ⦋1⦌ 0) (const ⦋1⦌ ⦋1⦌ 0))
  have e := congrArg b.hom hz
  rw [map_sub, map_smul] at e
  exact ht.right_eq_zero_of_smul (e.symm.trans
    (sub_eq_zero.mpr (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x)))

private theorem rowsAgree (n : ℕ) (u w : a.diagram.obj ⦋n+1⦌ ⟶ C)
    (h : a.diagram.map (initial n) ≫ u = a.diagram.map (initial n) ≫ w)
    (x : A.obj ⦋0⦌)
    (hx : (vertex a.diagram ⦋n+1⦌ (Fin.last _) ≫ u).hom (red f A ⦋0⦌ x) =
      (vertex a.diagram ⦋n+1⦌ (Fin.last _) ≫ w).hom (red f A ⦋0⦌ x))
    (k : Fin (n+2)) :
    readPoint a u ((vertex A ⦋n+1⦌ k).hom x) =
      readPoint a w ((vertex A ⦋n+1⦌ k).hom x) := by
  rw [vertex, read_map, read_map]
  induction k using Fin.lastCases with
  | last => exact hx
  | cast j =>
    have e : a.diagram.map (const ⦋0⦌ ⦋n+1⦌ j.castSucc) =
        vertex a.diagram ⦋n⦌ j ≫ a.diagram.map (initial n) :=
      a.diagram.map_comp (const ⦋0⦌ ⦋n⦌ j) (initial n)
    rw [e, Category.assoc, h, Category.assoc]

private theorem liftsAgree (t : S) (n : ℕ) (ht : IsSMulRegular (A.obj ⦋n+1⦌) t)
    (u w : a.diagram.obj ⦋n+1⦌ ⟶ C)
    (h : a.diagram.map (initial n) ≫ u = a.diagram.map (initial n) ≫ w)
    (x : ι → A.obj ⦋0⦌) (z : ι → A.obj ⦋1⦌)
    (hz : ∀ i, (vertex A ⦋1⦌ 1).hom (x i) - (vertex A ⦋1⦌ 0).hom (x i) = t • z i)
    (he : ∀ i, u.hom (edge a.diagram (fun i => red f A ⦋1⦌ (z i)) (Fin.last n) i) =
      w.hom (edge a.diagram (fun i => red f A ⦋1⦌ (z i)) (Fin.last n) i))
    (l : MvPolynomial (Fin (n+2) × ι) S →+* A.obj ⦋n+1⦌)
    (hC : ∀ c, ∃ b, l (MvPolynomial.C c) = algebraMap S (A.obj ⦋n+1⦌) b)
    (hX : ∀ i, l (MvPolynomial.X i) = (vertex A ⦋n+1⦌ i.1).hom (x i.2))
    (hp : ∀ i, readPoint a u (l (MvPolynomial.X i)) = readPoint a w (l (MvPolynomial.X i)))
    (p : MvPolynomial (Fin (n+2) × ι) S) (y : A.obj ⦋n+1⦌)
    (hy : l p = t • y) : readPoint a u y = readPoint a w y := by
  refine collapsePolynomial t ht _ _ (A.map (retractLast n)).hom ?_ l ?_ hp ?_ p y hy
  · intro b
    rw [read_map, read_map, retractLast, a.diagram.map_comp, Category.assoc, h, Category.assoc]
  · intro c
    obtain ⟨b,hb⟩ := hC c
    rw [hb, AlgHom.commutes]
  · rintro ⟨k,i⟩
    rw [hX]
    induction k using Fin.lastCases with
    | last =>
      refine ⟨_, lastBoundary t n (x i) (z i) (hz i), ?_⟩
      rw [read_map, read_map]
      exact he i
    | cast j =>
      refine ⟨0, ?_, by rw [map_zero, map_zero]⟩
      rw [smul_zero, sub_eq_zero]
      exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (oldRow (A := A) n j)) (x i)).symm

/-- Existence with just the root coordinates fixed at the new vertex. -/
@[expose] def RootLifting (π : O) (d : ℕ → ℕ)
    (Y : SimplexCategory ⥤ CommAlgCat.{0} T)
    (roots : ι → Y.obj ⦋0⦌) (w : ι → Y.obj ⦋1⦌) (n : ℕ) : Prop :=
  ∀ (C : CommAlgCat.{0} T), IsSMulRegular C (algebraMap O T π) →
    ∀ (u : Y.obj ⦋n⦌ ⟶ C) (b : Y.obj ⦋0⦌ ⟶ C) (W : ι → C),
      (∀ i, Divided (algebraMap T C (algebraMap O T π)) d (W i)) →
        ∃ φ : Y.obj ⦋n+1⦌ ⟶ C, Y.map (initial n) ≫ φ = u ∧
          (∀ i, (vertex Y ⦋n+1⦌ (Fin.last _) ≫ φ).hom (roots i) = b.hom (roots i)) ∧
          ∀ i, φ.hom (edge Y w (Fin.last n) i) = W i

end Collapse

section Vertex

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F)) (R : CommAlgCat.{0} (𝓞 H)) (U : Finset R)

local notation "S" => PowerSeries (𝓞 H)
variable (m : ℕ)

local notation "Pₘ" => MvPolynomial (Fin (m+1) × U) (PowerSeries (𝓞 H))
local notation "points" => (fun p : Fin (m+1) × U => Subtype.val (Prod.snd p))
local notation "Kₘ" => RingHom.ker (presentationMap H points)
local notation "Eₘ" => adamsEnvelope M Kₘ
local notation "X₀" => Functor.obj (adamsCosimplicialDiagram M R) U
local notation "ψₘ" => polyFrobenius M v (Fin (m+1) × U)
local notation "t₀" => M.divisionFactor v 1

open SimplexCategory

private theorem simplexObj : (X₀).obj ⦋m⦌ =
    CommAlgCat.of S (factorialCompletion M Kₘ (presentationMap_ker_mem_h points)) :=
  (congrArg (fun W => W.obj ⦋m⦌) (adamsCosimplicialDiagram_obj M R U)).trans
    (adamsCosimplicial_obj M R U ⦋m⦌)

private def simplexMap : Eₘ →ₐ[S] (X₀).obj ⦋m⦌ :=
  (eqToHom (simplexObj M R U m).symm).hom.comp
    (toFactorialCompletion M Kₘ (presentationMap_ker_mem_h points))

private theorem stageTransport {X Y : SimplexCategory ⥤ CommAlgCat.{0} S}
    {A B : CommAlgCat.{0} S} (h : X = Y) (h₀ : Y.obj ⦋0⦌ = A) (h₁ : Y.obj ⦋m⦌ = B)
    (k : Fin (m+1)) :
    eqToHom ((congrArg (fun W => W.obj ⦋0⦌) h).trans h₀).symm ≫ vertex X ⦋m⦌ k ≫
      eqToHom ((congrArg (fun W => W.obj ⦋m⦌) h).trans h₁) =
    eqToHom h₀.symm ≫ vertex Y ⦋m⦌ k ≫ eqToHom h₁ := by
  subst X
  rfl

private theorem row (k : Fin (m+1)) (i : U) (d : ℕ) :
    simplexMap M R U m (algebraMap Pₘ Eₘ (MvPolynomial.X (k,i) ^ d)) =
      (vertex X₀ ⦋m⦌ k).hom (simplexMap M R U 0 (algebraMap (MvPolynomial (Fin 1 × U) S)
        _ (MvPolynomial.X (0,i) ^ d))) := by
  let p : MvPolynomial (Fin 1 × U) S := MvPolynomial.X (0,i) ^ d
  let u := fun p : Fin 1 × U => p.2.val
  let J := RingHom.ker (presentationMap H u)
  let b := toFactorialCompletion M J (presentationMap_ker_mem_h u)
    (algebraMap (MvPolynomial (Fin 1 × U) S) (adamsEnvelope M J) p)
  have h := adamsCosimplicial_map_toFactorialCompletion M R U (const ⦋0⦌ ⦋m⦌ k) p
  simp only [p, map_pow (MvPolynomial.rename _), MvPolynomial.rename_X] at h
  have hh := stageTransport m (adamsCosimplicialDiagram_obj M R U)
    (adamsCosimplicial_obj M R U ⦋0⦌) (adamsCosimplicial_obj M R U ⦋m⦌) k
  let e := eqToHom (simplexObj M R U m)
  apply (ConcreteCategory.bijective_of_isIso e).1
  refine Eq.trans ?_ ((DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hh) b).trans h).symm
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    (eqToHom_trans (simplexObj M R U m).symm (simplexObj M R U m))) _

variable {O T : Type} [CommRing O] [CommRing T] [Algebra O T]

private theorem presentation_onto (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤) :
    Function.Surjective (presentationMap H points) := by
  let u := fun p : Fin 1 × U => p.2.val
  let j := fun p : Fin 1 × U => ((0 : Fin (m+1)), p.2)
  have he : (presentationMap H points).comp (MvPolynomial.rename j).toRingHom =
      presentationMap H u := by
    ext i
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, presentationMap, MvPolynomial.eval₂Hom_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X, presentationMap, MvPolynomial.eval₂Hom_X']
      rfl
  intro y
  obtain ⟨p,hp⟩ := stageSurjective U hU y
  exact ⟨MvPolynomial.rename j p, (DFunLike.congr_fun he p).trans hp⟩

private theorem onto (f : S →+* O) (hf : Function.Surjective f) (ht : f t₀ = 0)
    (hR : Algebra.Smooth (𝓞 H) R) (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤) :
    Function.Surjective ((red f X₀ ⦋m⦌).comp (simplexMap M R U m).toRingHom) := by
  have hn : t₀ ≠ 0 := by
    intro h
    have hs := constant_span M v 0
    rw [zero_add, h, map_zero, Ideal.span_singleton_zero] at hs
    exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hs.symm
  let : Algebra S O := f.toAlgebra
  let i := eqToHom (simplexObj M R U m).symm
  let j := AlgEquiv.ofBijective i.hom (ConcreteCategory.bijective_of_isIso i)
  let k := Algebra.TensorProduct.congr (AlgEquiv.refl : O ≃ₐ[O] O) j
  intro y
  obtain ⟨b, rfl⟩ := k.surjective y
  obtain ⟨a, rfl⟩ := (tensorCompletion M v f hn ht hR points (presentation_onto R U m hU)).2 b
  obtain ⟨x, hx⟩ := Algebra.TensorProduct.includeRight_surjective (↥Eₘ)
    (show Function.Surjective (algebraMap S O) from hf) a
  subst a
  refine ⟨x, ?_⟩
  exact ((congrArg k (Algebra.TensorProduct.map_tmul (AlgHom.id O O)
    (toFactorialCompletion M Kₘ (presentationMap_ker_mem_h points)) 1 x)).trans
    (Algebra.TensorProduct.map_tmul (AlgHom.id O O) i.hom 1 _)).symm

variable (f : PowerSeries (𝓞 H) →+* O)
    (a : Chart (reduce f ((adamsCosimplicialDiagram M R).obj U)) T) {D : CommAlgCat.{0} T}

private def sample (u : a.diagram.obj ⦋m⦌ ⟶ D) : Eₘ →+* D :=
  (readPoint a u).comp (simplexMap M R U m).toRingHom

private theorem sample_scalar (u : a.diagram.obj ⦋m⦌ ⟶ D) (s : S) :
    sample M R U m f a u (algebraMap S Eₘ s) = algebraMap T D (algebraMap O T (f s)) := by
  let : Algebra S O := f.toAlgebra
  have he : red f X₀ ⦋m⦌ (algebraMap S ((X₀).obj ⦋m⦌) s) =
      algebraMap O ((reduce f X₀).obj ⦋m⦌) (f s) :=
    (Algebra.TensorProduct.includeRight : (X₀).obj ⦋m⦌ →ₐ[S] O ⊗[S] (X₀).obj ⦋m⦌).commutes s
  refine (congrArg (readPoint a u) ((simplexMap M R U m).commutes s)).trans ?_
  exact (congrArg u.hom (he.trans ((a.action ⦋m⦌).commutes (f s)).symm)).trans (u.hom.commutes _)

private theorem sample_power (r : U → T)
    (ha : ∀ i, a.base (r i) = red f X₀ ⦋0⦌ (stagePower M R v U i))
    (u : a.diagram.obj ⦋m⦌ ⟶ D) (i : Fin (m+1) × U) :
    sample M R U m f a u (algebraMap Pₘ Eₘ (MvPolynomial.X i ^ v.asIdeal.absNorm)) =
      algebraMap T D (r i.2) := by
  rcases i with ⟨k,i⟩
  let : Algebra S O := f.toAlgebra
  let V := vertex a.diagram ⦋m⦌ k
  refine (congrArg (readPoint a u) (row M R U m k i v.asIdeal.absNorm)).trans ?_
  refine Eq.trans (congrArg u.hom (Algebra.TensorProduct.map_tmul
    (AlgHom.id O O) (vertex X₀ ⦋m⦌ k).hom 1 (stagePower M R v U i)).symm) ?_
  exact (congrArg (V ≫ u).hom ((ha i).symm.trans (a.action_zero _).symm)).trans
    ((V ≫ u).hom.commutes _)

private def stagePolys : Pₘ →+* (X₀).obj ⦋m⦌ :=
  (simplexMap M R U m).toRingHom.comp (algebraMap Pₘ Eₘ)

private theorem simplexTest (hf : Function.Surjective f) (ht : f t₀ = 0)
    (ho : ∀ b : HeightOneSpectrum (𝓞 F), b ≠ v → ∀ j : ℕ, IsUnit (f (M.divisionFactor b (j+1))))
    (hR : Algebra.Smooth (𝓞 H) R) (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤)
    (r : U → T) (ha : ∀ i, a.base (r i) = red f X₀ ⦋0⦌ (stagePower M R v U i))
    (hD : IsSMulRegular D (algebraMap O T (f (PowerSeries.C (c.pi v)))))
    (u w : a.diagram.obj ⦋m⦌ ⟶ D) :
    (∀ y : (X₀).obj ⦋m⦌, Divided (algebraMap T D (algebraMap O T (f (PowerSeries.C (c.pi v)))))
      (qFactorialVal v.asIdeal.absNorm) (readPoint a u y - readPoint a w y)) ∧
    ((∀ i : Fin (m+1) × U, readPoint a u (stagePolys M R U m (MvPolynomial.X i)) =
      readPoint a w (stagePolys M R U m (MvPolynomial.X i))) →
      (∀ (p : Pₘ) (_ : p ∈ Kₘ) (y : (X₀).obj ⦋m⦌),
        stagePolys M R U m (ψₘ p) = t₀ • y →
        readPoint a u y = readPoint a w y) → u = w) := by
  let l := (algebraMap T D).comp (algebraMap O T)
  let f' := l.comp f
  have hπ : IsLeftRegular (f' (PowerSeries.C (c.pi v))) := by
    intro x y h
    apply hD
    dsimp only
    rw [Algebra.smul_def, Algebra.smul_def]
    exact h
  have ht' : f' t₀ = 0 := (congrArg l ht).trans (map_zero _)
  obtain ⟨hd, he⟩ := fractionTest M v Kₘ (sample M R U m f a u) (sample M R U m f a w) f'
    (sample_scalar M R U m f a u) (sample_scalar M R U m f a w) ht'
    (fun b hb j => (ho b hb j).map l) hπ (fun i =>
      (sample_power M v R U m f a r ha u i).trans (sample_power M v R U m f a r ha w i).symm)
  have surj : Function.Surjective (fun z => (red f X₀ ⦋m⦌ (simplexMap M R U m z) :
      a.diagram.obj ⦋m⦌)) := onto M v R U m f hf ht hR hU
  constructor
  · intro y
    obtain ⟨z,hz⟩ := surj (red f X₀ ⦋m⦌ y)
    exact (congrArg₂ (fun x y => Divided (f' (PowerSeries.C (c.pi v)))
      (qFactorialVal v.asIdeal.absNorm) (x - y)) (congrArg u.hom hz) (congrArg w.hom hz)).mp (hd z)
  · intro hroot hrel
    have hu := he hroot (fun p hp y hy => hrel p hp (simplexMap M R U m y)
      ((congrArg (simplexMap M R U m) hy).trans (map_smul _ _ _)))
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨z, rfl⟩ := surj x
    exact hu z

local notation "P₀" => MvPolynomial (Fin 1 × U) (PowerSeries (𝓞 H))
local notation "coord" => (fun p : Fin 1 × U => Subtype.val (Prod.snd p))
local notation "K₀" => RingHom.ker (presentationMap H coord)
local notation "E₀" => adamsEnvelope M K₀
local notation "ψ₀" => polyFrobenius M v (Fin 1 × U)

/-- The degree-zero coordinate before taking the norm power. -/
@[expose] def variableAt (i : U) : (X₀).obj ⦋0⦌ :=
  (eqToHom (diagramObj M R U).symm).hom (toFactorialCompletion M K₀
    (presentationMap_ker_mem_h coord) (algebraMap P₀ E₀ (MvPolynomial.X (0,i))))

/-- The original root variables of a finite vertex, reduced on the first divisor. -/
@[expose] def vertexRoots (f : S →+* O) (i : U) : (reduce f X₀).obj ⦋0⦌ :=
  red f X₀ ⦋0⦌ (variableAt M R U i)

private theorem polynomialLift (f : S →+* O) (ht : f t₀ = 0)
    (G : Algebra.Generators O T U) (χ : R →+* T)
    (hχ : ∀ b, χ (algebraMap (𝓞 H) R b) =
      algebraMap O T (f (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) b))))
    (hG : ∀ i, G.val i = χ i.val) (p : P₀) (hp : p ∈ K₀) :
    ∃ q : MvPolynomial U S, MvPolynomial.aeval G.val (MvPolynomial.map f q) = 0 ∧
      MvPolynomial.aeval (stagePower M R v U) q =
        simplexMap M R U 0 (algebraMap P₀ E₀ (ψ₀ p)) := by
  let e : P₀ →+* MvPolynomial U S :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (M.globalFrobenius v))
      (fun i => MvPolynomial.X i.2)
  have hbase (s : S) : f (M.globalFrobenius v s) =
      f (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) s.constantCoeff)) := by
    have hd : PowerSeries.X ∣ s - PowerSeries.C s.constantCoeff := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
    have hz : f (M.globalFrobenius v PowerSeries.X) = 0 := by
      rw [M.globalFrobenius_X, ← M.X_mul_firstDivisionFactor, map_mul, show f (M.firstDivisionFactor v)
        = 0 from ht, mul_zero]
    have h := map_dvd (f.comp (M.globalFrobenius v)) hd
    rwa [map_sub, RingHom.comp_apply, hz, zero_dvd_iff, sub_eq_zero, RingHom.comp_apply,
      RingHom.comp_apply, M.globalFrobenius_C] at h
  have h₁ : ((MvPolynomial.aeval G.val).toRingHom.comp (MvPolynomial.map f)).comp e =
      χ.comp (presentationMap H coord) := by
    ext i
    · simp only [e, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, presentationMap, hbase, hχ]
    · simp only [e, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, presentationMap, hG]
  have h₂ : (MvPolynomial.aeval (stagePower M R v U)).toRingHom.comp e =
      (simplexMap M R U 0).toRingHom.comp ((algebraMap P₀ E₀).comp ψ₀) := by
    ext i
    · simp only [e, RingHom.comp_apply, polyFrobenius, MvPolynomial.eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      exact ((simplexMap M R U 0).commutes _).symm
    · rcases i with ⟨i,j⟩
      rw [Fin.eq_zero i]
      simp only [e, RingHom.comp_apply, polyFrobenius, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rfl
  exact ⟨e p, (DFunLike.congr_fun h₁ p).trans ((congrArg χ (RingHom.mem_ker.mp hp)).trans
    (map_zero _)), DFunLike.congr_fun h₂ p⟩

/-- Paper: Complete III.4.4.1.1, p. 337. On regular test rings the changes of
the vertex lifts admit all required divisions. Together with the original
root coordinates the lifts distinguish points. -/
theorem vertexTest (hf : Function.Surjective f) (ht : f t₀ = 0)
    (ho : ∀ b : HeightOneSpectrum (𝓞 F), b ≠ v → ∀ j : ℕ, IsUnit (f (M.divisionFactor b (j+1))))
    (hR : Algebra.Smooth (𝓞 H) R) (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤)
    (G : Algebra.Generators O T U) (χ : R →+* T)
    (hχ : ∀ b, χ (algebraMap (𝓞 H) R b) =
      algebraMap O T (f (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v)) b))))
    (hG : ∀ i, G.val i = χ i.val)
    (ha : ∀ i, a.base (G.val i) = red f X₀ ⦋0⦌ (stagePower M R v U i)) :
    VertexTest a G (stagePower M R v U) (f (PowerSeries.C (c.pi v)))
      (qFactorialVal v.asIdeal.absNorm) t₀ (vertexRoots M R U f) := by
  intro D hD u w
  obtain ⟨hd,he⟩ := simplexTest M v R U 0 f a hf ht ho hR hU G.val ha hD u w
  refine ⟨fun _ y _ => hd y, ?_⟩
  intro hroot hrel
  refine he ?_ ?_
  · rintro ⟨k,i⟩
    rw [Fin.eq_zero k]
    exact hroot i
  · intro p hp y hy
    obtain ⟨q, hq, hq'⟩ := polynomialLift M v R U f ht G χ hχ hG p hp
    exact hrel q y ⟨hq, hq'.trans hy⟩

private theorem variableRow (k : Fin (m+1)) (i : U) :
    stagePolys M R U m (MvPolynomial.X (k,i)) =
      (vertex X₀ ⦋m⦌ k).hom (variableAt M R U i) := by
  have h := row M R U m k i 1
  rw [pow_one, pow_one] at h
  exact h

/-- The first division factor acts regularly before reduction, in all degrees. -/
theorem simplexRegular :
    IsSMulRegular ((X₀).obj ⦋m⦌) t₀ :=
  (congrArg (fun X : CommAlgCat S ↦ IsSMulRegular X t₀) (simplexObj M R U m)).mpr
    (LubinTateRegularity.factorialCompletion_divisionFactor_regular M _ _ v 1)

private theorem liftRow (r : U → T)
    (ha : ∀ i, a.base (r i) = red f X₀ ⦋0⦌ (stagePower M R v U i))
    (n : ℕ) (u w : a.diagram.obj ⦋n+1⦌ ⟶ D)
    (h : a.diagram.map (initial n) ≫ u = a.diagram.map (initial n) ≫ w)
    (z : U → (X₀).obj ⦋1⦌)
    (hz : ∀ i, (vertex X₀ ⦋1⦌ 1).hom (stagePower M R v U i) -
      (vertex X₀ ⦋1⦌ 0).hom (stagePower M R v U i) = t₀ • z i)
    (he : ∀ i, u.hom (edge a.diagram (fun i => red f X₀ ⦋1⦌ (z i)) (Fin.last n) i) =
      w.hom (edge a.diagram (fun i => red f X₀ ⦋1⦌ (z i)) (Fin.last n) i))
    (p : MvPolynomial (Fin (n+2) × U) S) (y : (X₀).obj ⦋n+1⦌)
    (hy : stagePolys M R U (n+1) (polyFrobenius M v _ p) = t₀ • y) :
    readPoint a u y = readPoint a w y := by
  refine liftsAgree a t₀ n (simplexRegular M v R U (n+1)) u w h (stagePower M R v U) z hz he
    ((stagePolys M R U (n+1)).comp (polyFrobenius M v _)) ?_ ?_ ?_ p y hy
  · intro b
    refine ⟨M.globalFrobenius v b, ?_⟩
    simp only [RingHom.comp_apply, polyFrobenius, MvPolynomial.eval₂Hom_C]
    exact (simplexMap M R U (n+1)).commutes _
  · rintro ⟨k,i⟩
    simp only [RingHom.comp_apply, polyFrobenius, MvPolynomial.eval₂Hom_X']
    exact row M R U (n+1) k i _
  · intro i
    simp only [RingHom.comp_apply, polyFrobenius, MvPolynomial.eval₂Hom_X']
    exact (sample_power M v R U (n+1) f a r ha u i).trans
      (sample_power M v R U (n+1) f a r ha w i).symm

/-- Paper: Complete III.4.4.1.1, p. 337. Reading an edge against its
degenerate edge gives the divisibilities. Collapsing the last vertex
then proves uniqueness from the roots and the last edge alone. -/
theorem rootExtension (hf : Function.Surjective f) (ht : f t₀ = 0)
    (ho : ∀ b : HeightOneSpectrum (𝓞 F), b ≠ v → ∀ j : ℕ, IsUnit (f (M.divisionFactor b (j+1))))
    (hR : Algebra.Smooth (𝓞 H) R) (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤)
    (r : U → T) (ha : ∀ i, a.base (r i) = red f X₀ ⦋0⦌ (stagePower M R v U i))
    (z : U → (X₀).obj ⦋1⦌)
    (hz : ∀ i, (vertex X₀ ⦋1⦌ 1).hom (stagePower M R v U i) -
      (vertex X₀ ⦋1⦌ 0).hom (stagePower M R v U i) = t₀ • z i)
    (n : ℕ)
    (hl : RootLifting (f (PowerSeries.C (c.pi v))) (qFactorialVal v.asIdeal.absNorm)
      a.diagram (vertexRoots M R U f) (fun i => red f X₀ ⦋1⦌ (z i)) n) :
    RootExtension (f (PowerSeries.C (c.pi v))) (qFactorialVal v.asIdeal.absNorm)
      a.diagram (vertexRoots M R U f) (fun i => red f X₀ ⦋1⦌ (z i)) n := by
  intro D hD
  constructor
  · intro φ i
    let b := a.diagram.map (mkOfSucc (Fin.last n)) ≫ φ
    have hd := (simplexTest M v R U 1 f a hf ht ho hR hU r ha hD b
      (a.diagram.map (const ⦋1⦌ ⦋1⦌ 0) ≫ b)).1 (z i)
    rw [← read_map a (const ⦋1⦌ ⦋1⦌ 0) b,
      degenerate t₀ (simplexRegular M v R U 1) _ _ (hz i), map_zero, sub_zero] at hd
    exact hd
  · intro u b W hW
    obtain ⟨φ, hφ⟩ := hl D hD u b W hW
    refine ⟨φ, hφ, ?_⟩
    intro χ hχ
    have h := hχ.1.trans hφ.1.symm
    refine (simplexTest M v R U (n+1) f a hf ht ho hR hU r ha hD χ φ).2 ?_ ?_
    · rintro ⟨k,i⟩
      rw [variableRow]
      exact rowsAgree a n χ φ h (variableAt M R U i)
        ((hχ.2.1 i).trans (hφ.2.1 i).symm) k
    · intro p _ y hy
      exact liftRow M v R U f a r ha n χ φ h z hz
        (fun i => (hχ.2.2 i).trans (hφ.2.2 i).symm) p y hy

end Vertex
end Masullo.ADIII.HTPresentation
