module

public import Masullo.PartIII.Chapter4.AdamsEnvelopes
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Masullo.PartIII.Chapter4.LubinTateCrystals.Basis_Glue_Imports

/-! Globalization and the triangular basis argument for Complete, Lemma III.4.3.2.1,
pp. 327–329. A scalar leading coefficient can be chosen to be 1 if the ideal of
admissible coefficients meets the complement of every maximal ideal. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals.DividedLine

open NumberField IsDedekindDomain

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

/-- A short definition for instance inference, definitionally equal to the line ideal. -/
@[expose] def diagonal (H : Type) [Field H] [NumberField H] :
    Ideal (MvPolynomial (Fin 2) (PowerSeries (𝓞 H))) :=
  Ideal.span {MvPolynomial.C PowerSeries.X, MvPolynomial.X 1 - MvPolynomial.X 0}

local notation "line" => diagonal H

theorem diagonal_mem : MvPolynomial.C PowerSeries.X ∈ diagonal H :=
  Ideal.subset_span (Set.mem_insert _ _)

private theorem factor_const_ne (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (M.divisionFactor v (j + 1)).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

section Triangular
variable {B E K : Type} [CommRing B] [CommRing E] [Field K]
  (i : B →+* K) (j : B →+* E) (t : E →+* Polynomial K)
  (w : ℕ → E) (b : ℕ → K)

private theorem triangular_injective
    (hi : Function.Injective i) (hj : ∀ a, t (j a) = Polynomial.C (i a))
    (hw : ∀ n, b n * (t (w n)).coeff n = 1)
    (hdeg : ∀ n k, n < k → (t (w n)).coeff k = 0) :
    Function.Injective fun f : ℕ →₀ B ↦ f.sum fun n a ↦ j a * w n := by
  intro f g h
  have h0 : (f - g).sum (fun n a ↦ j a * w n) = 0 := by
    dsimp only at h
    rw [Finsupp.sum_sub_index, h, sub_self]
    intro n x y
    rw [map_sub, sub_mul]
  apply sub_eq_zero.mp
  by_contra hn
  have hs := Finsupp.support_nonempty_iff.mpr hn
  let n := (f - g).support.max' hs
  have hm : n ∈ (f - g).support := Finset.max'_mem _ hs
  have he := congrArg (fun x ↦ (t x).coeff n) h0
  simp only [Finsupp.sum, map_sum, map_mul, hj, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, map_zero, Polynomial.coeff_zero] at he
  rw [Finset.sum_eq_single_of_mem n hm] at he
  · have hne : (t (w n)).coeff n ≠ 0 := right_ne_zero_of_mul_eq_one (hw n)
    exact Finsupp.mem_support_iff.mp hm (hi ((mul_eq_zero.mp he).resolve_right hne |>.trans
      (map_zero i).symm))
  · intro m hm' hmn
    have hlt : m < n := lt_of_le_of_ne (Finset.le_max' _ _ hm') hmn
    rw [hdeg m n hlt, mul_zero]

private theorem triangular_surjective
    (ht : Function.Injective t) (hj : ∀ a, t (j a) = Polynomial.C (i a))
    (hw : ∀ n, b n * (t (w n)).coeff n = 1)
    (hdeg : ∀ n k, n < k → (t (w n)).coeff k = 0)
    (hbound : ∀ z n, (∀ k, n < k → (t z).coeff k = 0) →
      ∃ a, i a = b n * (t z).coeff n) :
    Function.Surjective fun f : ℕ →₀ B ↦ f.sum fun n a ↦ j a * w n := by
  intro z
  suffices ∀ N : ℕ, ∀ y : E, (∀ k, N ≤ k → (t y).coeff k = 0) →
      ∃ f : ℕ →₀ B, (f.sum fun n a ↦ j a * w n) = y from
    this ((t z).natDegree + 1) z fun _ h ↦ Polynomial.coeff_eq_zero_of_natDegree_lt h
  intro N
  induction N with
  | zero =>
    intro y hy
    refine ⟨0, ?_⟩
    rw [Finsupp.sum_zero_index]
    apply ht
    ext k
    rw [map_zero, Polynomial.coeff_zero, hy k (Nat.zero_le _)]
  | succ n ih =>
    intro y hy
    obtain ⟨a, ha⟩ := hbound y n hy
    have hr (k : ℕ) (hk : n ≤ k) : (t (y - j a * w n)).coeff k = 0 := by
      rw [map_sub, map_mul, hj, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases hk.eq_or_lt with rfl | hlt
      · rw [ha, mul_comm (b n), mul_assoc, hw, mul_one, sub_self]
      · rw [hy k hlt, hdeg n k hlt, mul_zero, sub_self]
    obtain ⟨f, hf⟩ := ih _ hr
    refine ⟨f + Finsupp.single n a, ?_⟩
    rw [Finsupp.sum_add_index' (fun _ ↦ by rw [map_zero, zero_mul])
      (fun _ _ _ ↦ by rw [map_add, add_mul]), hf,
      Finsupp.sum_single_index (by rw [map_zero, zero_mul]), sub_add_cancel]

end Triangular

section YPolynomial
open MvPolynomial
private def vars (k : Fin 2) : Option Unit := if k = 0 then some () else none

private theorem vars_inj : Function.Injective vars := by
  intro x y h
  fin_cases x <;> fin_cases y <;> first | rfl | contradiction

variable {A : Type} [CommRing A]

private def poly : MvPolynomial (Fin 2) A →+* Polynomial (MvPolynomial Unit A) :=
  (optionEquivLeft A Unit).toRingEquiv.toRingHom.comp (rename vars).toRingHom

private theorem poly_C (a : A) :
    poly (C a) = Polynomial.C (C a) := by
  exact (congrArg (optionEquivLeft A Unit) (rename_C vars a)).trans
    (optionEquivLeft_C A Unit a)

private theorem poly_base (a : MvPolynomial Unit A) :
    poly (rename (fun _ ↦ 0) a) = Polynomial.C a := by
  suffices poly.comp (rename (fun _ : Unit ↦ (0 : Fin 2))).toRingHom =
      (Polynomial.C : MvPolynomial Unit A →+* _) from RingHom.congr_fun this a
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, poly_C]
  · rintro ⟨⟩
    exact (congrArg poly (rename_X (fun _ : Unit ↦ (0 : Fin 2)) (R := A) ())).trans
      ((congrArg (optionEquivLeft A Unit) (rename_X vars 0)).trans
        (optionEquivLeft_X_some A Unit ()))

private theorem top_coefficient {p : MvPolynomial (Fin 2) A} {n : ℕ}
    (hp : p.IsHomogeneous n) (hl : p.coeff (Finsupp.single 1 n) = 1) :
    (poly p).coeff n = 1 ∧ ∀ k, n < k → (poly p).coeff k = 0 := by
  let q := rename vars p
  have hd := (totalDegree_rename_le vars p).trans hp.totalDegree_le
  have he (k : ℕ) (m : Unit →₀ ℕ) :
      ((poly p).coeff k).coeff m = q.coeff (Finsupp.optionElim k m) := by
    have h := optionEquivLeft_coeff_some_coeff_none A Unit (Finsupp.optionElim k m) q
    rw [Finsupp.optionElim_apply_none, Finsupp.some_optionElim] at h
    exact h
  have hle (k : ℕ) (m : Unit →₀ ℕ) (hm : q.coeff (Finsupp.optionElim k m) ≠ 0) :
      k + m.degree ≤ n := by
    have h := (le_totalDegree (mem_support_iff.mpr hm)).trans hd
    rw [Finsupp.sum_option_index _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.optionElim_apply_none, Finsupp.some_optionElim] at h
    exact h
  constructor
  · apply MvPolynomial.ext
    intro m
    rw [he, coeff_one]
    split
    · subst m
      rw [Finsupp.optionElim_zero]
      have h := coeff_rename_mapDomain vars vars_inj p (Finsupp.single 1 n)
      rw [Finsupp.mapDomain_single, hl] at h
      exact h
    · next hm =>
      by_contra hn
      exact hm ((Finsupp.degree_eq_zero_iff m).mp (Nat.eq_zero_of_le_zero
        (Nat.le_of_add_le_add_left (hle n m hn)))).symm
  · intro k hk
    apply MvPolynomial.ext
    intro m
    rw [he, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra h
    exact hk.not_ge ((Nat.le_add_right k _).trans (hle k m h))

end YPolynomial

local notation "E" => adamsEnvelope M line
local notation "K" => FractionRing P[Unit]
local notation "ιX" => algebraMap P[Unit] K

section YEmbedding
open MvPolynomial
variable (H) in
private def rational :
    P[Fin 2] →+* Polynomial K :=
  (Polynomial.mapRingHom ιX).comp poly

private theorem rational_C (a : S) :
    rational H (C a) = Polynomial.C (ιX (C a)) := by
  exact (congrArg (Polynomial.map ιX) (poly_C a)).trans (Polynomial.map_C ιX)

private theorem units (s : allDenoms M (Fin 2)) : IsUnit (rational H s.val) := by
  refine (iSup_le fun v ↦ ?_ : allDenoms M (Fin 2) ≤
    (IsUnit.submonoid (Polynomial K)).comap (rational H)) s.property
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  let d := M.divisionFactor v (j + 1)
  change IsUnit (rational H (C d))
  rw [rational_C]
  have hd : d ≠ 0 := fun h ↦ factor_const_ne M v j
    ((congrArg PowerSeries.constantCoeff h).trans (map_zero _))
  exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective P[Unit] K)).mpr
    ((map_ne_zero_iff _ (C_injective Unit S)).mpr hd))).map Polynomial.C

private def embed : E →+* Polynomial K :=
  (IsLocalization.lift (units M)).comp (adamsEnvelope M line).val.toRingHom

private theorem embed_poly (p : P[Fin 2]) :
    embed M (algebraMap P[Fin 2] E p) = rational H p := by
  have hv : (algebraMap P[Fin 2] E p).val =
      algebraMap P[Fin 2] (Localization (allDenoms M (Fin 2))) p := by rfl
  rw [embed, RingHom.comp_apply]
  change IsLocalization.lift (units M) ((algebraMap P[Fin 2] E p).val) = _
  rw [hv, IsLocalization.lift_eq]

private theorem embed_inj : Function.Injective (embed M) := by
  have hi : Function.Injective (rational H) :=
    (Polynomial.map_injective ιX (IsFractionRing.injective P[Unit] K)).comp
      ((optionEquivLeft S Unit).injective.comp (rename_injective vars vars_inj))
  let l : Localization (allDenoms M (Fin 2)) →+* Polynomial K :=
    IsLocalization.lift (units M)
  have hl : Function.Injective l := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (allDenoms M (Fin 2)) l).mpr
    intro p q
    refine ⟨congrArg l, fun h ↦ ?_⟩
    simp only [l, IsLocalization.lift_eq] at h
    exact congrArg _ (hi h)
  exact hl.comp Subtype.val_injective

-- Only the leading coefficient needs to have its denominator cleared.
private def bound : Prop :=
  ∀ (z : E) (n : ℕ), (∀ k, n < k → (embed M z).coeff k = 0) →
    ∃ a : P[Unit], ιX a = ιX (C (factorialSeries M n)) * (embed M z).coeff n

private theorem bijective (hbound : bound M)
    (w : ℕ → E) (num : ℕ → P[Fin 2])
    (hclear : ∀ n, algebraMap S E (factorialSeries M n) * w n = algebraMap P[Fin 2] E (num n))
    (hhom : ∀ n, (num n).IsHomogeneous n)
    (hlead : ∀ n, (num n).coeff (Finsupp.single 1 n) = 1) :
    Function.Bijective fun f : ℕ →₀ P[Unit] ↦
      f.sum fun n a ↦ algebraMap P[Fin 2] E (rename (fun _ ↦ 0) a) * w n := by
  let j := (algebraMap P[Fin 2] E).comp (rename (fun _ : Unit ↦ (0 : Fin 2))).toRingHom
  let b := fun n ↦ ιX (C (factorialSeries M n))
  let t := embed M
  have hj (a : P[Unit]) : t (j a) = Polynomial.C (ιX a) := by
    refine (embed_poly M (rename (fun _ ↦ 0) a)).trans ?_
    exact (congrArg (Polynomial.map ιX) (poly_base a)).trans (Polynomial.map_C ιX)
  have hc (n k : ℕ) : b n * (t (w n)).coeff k = ιX ((poly (num n)).coeff k) := by
    have hs (a : S) : t (algebraMap S E a) = Polynomial.C (ιX (C a)) :=
      (embed_poly M (C a)).trans (rational_C a)
    have hp (a : P[Fin 2]) : t (algebraMap P[Fin 2] E a) = Polynomial.map ιX (poly a) :=
      embed_poly M a
    have h := congrArg t (hclear n)
    rw [map_mul, hs, hp] at h
    have he := congrArg (fun p : Polynomial K ↦ p.coeff k) h
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map] at he
    exact he
  have hw (n) : b n * (t (w n)).coeff n = 1 := by
    rw [hc, (top_coefficient (hhom n) (hlead n)).1, map_one]
  have hd (n k) (hk : n < k) : (t (w n)).coeff k = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (left_ne_zero_of_mul_eq_one (hw n))
    rw [hc, (top_coefficient (hhom n) (hlead n)).2 k hk, map_zero]
  exact ⟨triangular_injective ιX j t w b (IsFractionRing.injective _ _) hj hw hd,
    triangular_surjective ιX j t w b (embed_inj M) hj hw hd hbound⟩

end YEmbedding

section LocalConditions
open MvPolynomial
local notation "e" => algebraMap P[Fin 2] E
local notation "Z" => (X 1 - X 0 : P[Fin 2])

-- N r is the index from which order r is required.
private structure Conditions (N : ℕ → ℕ) (n : ℕ) (a : S) (w : E) (p : P[Fin 2]) : Prop where
  clear : e (C (factorialSeries M n)) * w = e p
  hom : p.IsHomogeneous n
  lead : p.coeff (Finsupp.single 1 n) = a
  diag : 0 < n → rename (fun _ : Fin 2 ↦ ()) p = 0
  spec : p.map PowerSeries.constantCoeff =
    C a.constantCoeff * (X 1 - X 0) ^ n
  ord : ∀ r, 2 ≤ n → N r ≤ n → w ∈ orderIdeal M line diagonal_mem r

private def weights (N : ℕ → ℕ) (n : ℕ) : Ideal S where
  carrier := {a | ∃ w p, Conditions M N n a w p}
  zero_mem' := by
    refine ⟨0, 0, ?_, isHomogeneous_zero _ _ _, ?_, ?_, ?_, ?_⟩
    · rw [mul_zero, map_zero]
    · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · exact fun _ ↦ map_zero _
    · rw [map_zero, map_zero, map_zero, zero_mul]
    · exact fun _ _ _ ↦ Ideal.zero_mem _
  add_mem' := by
    rintro a b ⟨x, p, hp⟩ ⟨y, q, hq⟩
    refine ⟨x + y, p + q, ?_, hp.hom.add hq.hom, ?_, ?_, ?_, ?_⟩
    · rw [mul_add, hp.clear, hq.clear, map_add]
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp.lead, hq.lead]
    · intro hn
      rw [map_add, hp.diag hn, hq.diag hn, add_zero]
    · rw [map_add, hp.spec, hq.spec, map_add, map_add, add_mul]
    · exact fun r hn hr ↦ Ideal.add_mem _ (hp.ord r hn hr) (hq.ord r hn hr)
  smul_mem' := by
    rintro a b ⟨w, p, hp⟩
    refine ⟨e (C a) * w, C a * p, ?_, hp.hom.C_mul a, ?_, ?_, ?_, ?_⟩
    · rw [mul_left_comm, hp.clear, map_mul]
    · rw [coeff_C_mul, hp.lead, smul_eq_mul]
    · intro hn
      rw [map_mul, hp.diag hn, mul_zero]
    · rw [smul_eq_mul, map_mul, map_C, hp.spec, map_mul, map_mul, mul_assoc]
    · exact fun r hn hr ↦ Ideal.mul_mem_left _ _ (hp.ord r hn hr)

private theorem ideal_glue {R : Type} [CommRing R] (I : Ideal R)
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ a, a ∉ m ∧ a ∈ I) : (1 : R) ∈ I := by
  rw [← Ideal.eq_top_iff_one]
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hne
  obtain ⟨a, ha, ha'⟩ := h m hm
  exact ha (hle ha')

private theorem at_zero (N : ℕ → ℕ) : Conditions M N 0 1 1 1 := by
  have h : factorialSeries M 0 = 1 := by
    simp only [factorialSeries, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ (0 : ℕ)),
      Finset.prod_empty, finprod_one]
  refine ⟨?_, isHomogeneous_one _ _, ?_, fun hn ↦ (lt_irrefl _ hn).elim, ?_,
    fun _ hn ↦ (by omega)⟩
  · rw [h, map_one, map_one, one_mul]
  · rw [Finsupp.single_zero, coeff_one, ite_eq_left rfl]
  · rw [map_one, map_one, map_one, pow_zero, one_mul]

private theorem at_one (N : ℕ → ℕ) : Conditions M N 1 1 (e Z) Z := by
  have h : factorialSeries M 1 = 1 := by
    rw [factorialSeries]
    have he : (fun v : HeightOneSpectrum (𝓞 F) ↦
        ∏ j ∈ Finset.Icc 1 1, M.divisionFactor v j ^ (1 / v.asIdeal.absNorm ^ j)) =
        fun _ ↦ 1 := by
      funext v
      simp only [Finset.Icc_self, Finset.prod_singleton, pow_one,
        Nat.div_eq_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v), pow_zero]
    rw [he, finprod_one]
  refine ⟨?_, (isHomogeneous_X S _).sub (isHomogeneous_X S _), ?_, ?_, ?_,
    fun _ hn ↦ (by omega)⟩
  · rw [h, map_one, map_one, one_mul]
  · have hne : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single 1 1 := by
      intro he
      have he' := DFunLike.congr_fun he 0
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at he'
      exact one_ne_zero he'
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_X_same, coeff_X, ite_eq_right hne, sub_zero]
  · intro _
    rw [map_sub, rename_X, rename_X, sub_self]
  · rw [map_sub, map_X, map_X, map_one, map_one, one_mul, pow_one]

private def localConditions (N : ℕ → ℕ) : Prop :=
  ∀ n, 2 ≤ n → ∀ m : Ideal S, m.IsMaximal →
    ∃ a, a ∉ m ∧ ∃ w p, Conditions M N n a w p

end LocalConditions

section PrimeReduction
open MvPolynomial
local notation "L" => Localization (allDenoms M (Fin 2))
local notation "A" => algebraMap P[Fin 2] L

-- As in the tensor comparison, at most one place survives over m.
private theorem one_prime (m : Ideal S) (hm : m.IsMaximal) :
    ∃ v, ∀ u, u ≠ v → primeDenoms M u (Fin 2) ≤ m.primeCompl.map C := by
  let J := m.map PowerSeries.constantCoeff
  have hJ : J ≠ ⊤ := by
    intro h
    obtain ⟨f, hf, hf1⟩ := (Ideal.mem_map_iff_of_surjective _
      PowerSeries.constantCoeff_surj).mp ((Ideal.eq_top_iff_one J).mp h)
    have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (hf1.symm ▸ isUnit_one)
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hf hu)
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ (Ideal.comap_ne_top
    (algebraMap (𝓞 F) (𝓞 H)) hJ)
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, NeZero.ne p⟩
  refine ⟨v, fun u huv ↦ Submonoid.closure_le.mpr ?_⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨M.divisionFactor u (j + 1), Ideal.mem_primeCompl_iff.mpr ?_, rfl⟩
  intro hd
  have hc : (M.divisionFactor u (j + 1)).constantCoeff ∈ J :=
    Ideal.mem_map_of_mem PowerSeries.constantCoeff hd
  rw [M.divisionFactor_constantCoeff] at hc
  apply huv
  apply HeightOneSpectrum.ext
  apply u.isMaximal.eq_of_le hp.ne_top
  intro a ha
  apply hle
  let σ := RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u) ^ j)
  have hdvd : c.pi u ∣ algebraMap (𝓞 F) (𝓞 H) a := by
    rw [← Ideal.mem_span_singleton, c.generates]
    exact Ideal.mem_map_of_mem _ ha
  have hσ := map_dvd σ hdvd
  rw [AlgEquiv.commutes] at hσ
  exact J.mem_of_dvd hσ hc

private def image (v : HeightOneSpectrum (𝓞 F)) : Subalgebra P[Fin 2] L :=
  (primeEnvelope M v line).map (includePrimeLoc M v (Fin 2))

private theorem reduce_prime (m : Ideal S) (hm : m.IsMaximal) (z : E) :
    ∃ v, ∃ s : S, s ∉ m ∧ A (C s) * z.val ∈ image M v := by
  obtain ⟨v, hv⟩ := one_prime M m hm
  let B := image M v
  refine ⟨v, ?_⟩
  have h1 : (1 : S) ∉ m := fun h ↦ hm.ne_top ((Ideal.eq_top_iff_one m).mpr h)
  refine Algebra.adjoin_induction
    (p := fun x _ ↦ ∃ s : S, s ∉ m ∧ A (C s) * x ∈ B) ?_ ?_ ?_ ?_ z.property
  · intro x hx
    obtain ⟨u, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    by_cases hu : u = v
    · subst u
      refine ⟨1, h1, ?_⟩
      rw [map_one, map_one, one_mul]
      exact ⟨y, hy, rfl⟩
    obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj (primeDenoms M u (Fin 2)) y
    obtain ⟨s, hs, he⟩ := hv u hu d.property
    refine ⟨s, Ideal.mem_primeCompl_iff.mp hs, ?_⟩
    have h := congrArg (includePrimeLoc M u (Fin 2)) hd
    rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h
    rw [he, mul_comm, h]
    exact B.algebraMap_mem _
  · intro p
    exact ⟨1, h1, B.mul_mem (B.algebraMap_mem _) (B.algebraMap_mem _)⟩
  · rintro x y _ _ ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, hm.isPrime.mul_notMem hs ht, ?_⟩
    rw [map_mul, map_mul, mul_add, mul_assoc, mul_left_comm, mul_assoc]
    exact B.add_mem (B.mul_mem (B.algebraMap_mem _) hx) (B.mul_mem (B.algebraMap_mem _) hy)
  · rintro x y _ _ ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, hm.isPrime.mul_notMem hs ht, ?_⟩
    rw [map_mul, map_mul, mul_mul_mul_comm]
    exact B.mul_mem hx hy

private def clearingIdeal (x : K) : Ideal S where
  carrier := {s | ∃ a : P[Unit], ιX a = ιX (C s) * x}
  zero_mem' := ⟨0, by rw [map_zero, map_zero, map_zero, zero_mul]⟩
  add_mem' := by
    rintro s t ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, map_add, map_add, add_mul]⟩
  smul_mem' := by
    rintro s t ⟨a, ha⟩
    exact ⟨C s * a, by rw [map_mul, ha, smul_eq_mul, map_mul, map_mul, mul_assoc]⟩

private def singlePlaceBound : Prop :=
  ∀ v (z : E), z.val ∈ image M v →
    ∀ n, (∀ k, n < k → (embed M z).coeff k = 0) →
      ∃ a : P[Unit], ιX a = ιX (C (factorialSeries M n)) * (embed M z).coeff n

private theorem global_bound (h : singlePlaceBound M) : bound M := by
  intro z n hn
  let x := ιX (C (factorialSeries M n)) * (embed M z).coeff n
  suffices (1 : S) ∈ clearingIdeal x by
    obtain ⟨a, ha⟩ := this
    rw [map_one, map_one, one_mul] at ha
    exact ⟨a, ha⟩
  apply ideal_glue
  intro m hm
  obtain ⟨v, s, hs, hz⟩ := reduce_prime M m hm z
  let y := algebraMap P[Fin 2] E (C s) * z
  have he (k) : (embed M y).coeff k = ιX (C s) * (embed M z).coeff k := by
    dsimp only [y]
    rw [map_mul, embed_poly, rational_C, Polynomial.coeff_C_mul]
  obtain ⟨a, ha⟩ := h v y hz n (fun k hk ↦ by rw [he, hn k hk, mul_zero])
  rw [he, mul_left_comm] at ha
  exact ⟨s, hs, a, ha⟩

private theorem support_finite (n : ℕ) :
    (Function.mulSupport fun u ↦ denom M u n).Finite := by
  apply (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n :
      {v : HeightOneSpectrum (𝓞 F) | v.asIdeal.absNorm ≤ n}.Finite).subset
  intro u hu
  exact le_of_not_gt fun h ↦ hu (small M u h).1

private theorem remove_place (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    ∃ t : S, factorialSeries M n = denom M v n * t ∧
      ∀ (m : Ideal S) (_hm : m.IsMaximal),
        (∀ u, u ≠ v → primeDenoms M u (Fin 2) ≤ m.primeCompl.map C) → t ∉ m := by
  classical
  let s := insert v (support_finite M n).toFinset
  let f := fun u ↦ denom M u n
  refine ⟨∏ u ∈ s.erase v, f u, ?_, ?_⟩
  · change (∏ᶠ u, f u) = _
    rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := s)
      (fun u hu ↦ Finset.mem_insert_of_mem ((support_finite M n).mem_toFinset.mpr hu))]
    exact (Finset.mul_prod_erase s f (Finset.mem_insert_self _ _)).symm
  intro m hm hv
  change _ ∈ m.primeCompl
  apply Submonoid.prod_mem
  intro u hu
  have h : C (f u) ∈ primeDenoms M u (Fin 2) := by
    dsimp only [f, denom]
    rw [map_prod]
    apply Submonoid.prod_mem
    intro j hj
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
    rw [map_pow]
    apply Submonoid.pow_mem
    exact Submonoid.subset_closure ⟨a, rfl⟩
  obtain ⟨b, hb, he⟩ := hv u (Finset.mem_erase.mp hu).1 h
  rwa [← C_injective _ _ he]

private theorem rational_X : rational H (X 0) = algebraMap P[Unit] (Polynomial K) (X ()) := by
  rw [← rename_X (fun _ : Unit ↦ (0 : Fin 2)) ()]
  exact (congrArg (Polynomial.map ιX) (poly_base (X ()))).trans (Polynomial.map_C ιX)

private theorem rational_Y : rational H (X 1 : P[Fin 2]) = (Polynomial.X : Polynomial K) := by
  have h : poly (X 1 : P[Fin 2]) = Polynomial.X :=
    (congrArg (optionEquivLeft S Unit) (rename_X vars 1)).trans
      (optionEquivLeft_X_none S Unit)
  exact (congrArg (Polynomial.map ιX) h).trans (Polynomial.map_X ιX)

private theorem restrict_bound (v : HeightOneSpectrum (𝓞 F))
    (f : Localization (primeDenoms M v (Fin 2)) →+* Polynomial K)
    (hf : ∀ p, f (algebraMap P[Fin 2] _ p) = rational H p)
    (y : Localization (primeDenoms M v (Fin 2))) (hy : y ∈ primeEnvelope M v line)
    (n : ℕ) (hn : ∀ k, n < k → (f y).coeff k = 0) :
    ∃ a : P[Unit], ιX a = ιX (C (factorialSeries M n)) * (f y).coeff n := by
  have hc (s : S) : f (algebraMap P[Fin 2] _ (C s)) =
      algebraMap P[Unit] (Polynomial K) (C s) := (hf _).trans (rational_C s)
  obtain ⟨a, ha⟩ := prime_bound M v f hc ((hf _).trans rational_X) ((hf _).trans rational_Y)
    y hy n hn
  obtain ⟨t, ht, _⟩ := remove_place M v n
  refine ⟨C t * a, ?_⟩
  rw [map_mul, ha, ht, map_mul, map_mul, mul_assoc, mul_left_comm]

private def restricted (v : HeightOneSpectrum (𝓞 F)) :
    Localization (primeDenoms M v (Fin 2)) →+* Polynomial K :=
  (IsLocalization.lift (units M)).comp (includePrimeLoc M v (Fin 2)).toRingHom

private theorem restricted_poly (v : HeightOneSpectrum (𝓞 F)) (p : P[Fin 2]) :
    restricted M v (algebraMap P[Fin 2] _ p) = rational H p := by
  change IsLocalization.lift (units M) (includePrimeLoc M v (Fin 2) (algebraMap P[Fin 2] _ p)) = _
  rw [AlgHom.commutes, IsLocalization.lift_eq]

private theorem restricted_apply (v : HeightOneSpectrum (𝓞 F))
    (y : Localization (primeDenoms M v (Fin 2))) :
    restricted M v y = IsLocalization.lift (units M) (includePrimeLoc M v (Fin 2) y) := by rfl

private theorem embed_apply (z : E) :
    embed M z = IsLocalization.lift (units M) z.val := by rfl

private theorem single_place : singlePlaceBound M := by
  intro v z hz n hn
  obtain ⟨y, hy, hy'⟩ := Subalgebra.mem_map.mp hz
  have he : restricted M v y = embed M z := by
    rw [restricted_apply, embed_apply, hy']
  rw [← he] at hn ⊢
  exact restrict_bound M v _ (restricted_poly M v) y hy n hn

end PrimeReduction

section Assembly
open MvPolynomial
local notation "e" => algebraMap P[Fin 2] E
local notation "Z" => (X 1 - X 0 : P[Fin 2])

private theorem order_unit (b : S) (hb : b.constantCoeff ≠ 0) (r : ℕ) :
    IsUnit (evalOrderMap M line diagonal_mem r (e (C b))) := by
  let T := TensorProduct (𝓞 H) (P[Fin 2] ⧸ line ^ r) H
  let l : (P[Fin 2] ⧸ line ^ r) →ₐ[𝓞 H] T := Algebra.TensorProduct.includeLeft
  let t : H →ₐ[𝓞 H] T := Algebra.TensorProduct.includeRight
  let f := l.toRingHom.comp (Ideal.Quotient.mk (line ^ r))
  rw [evalOrderMap_algebraMap]
  change IsUnit (f (C b))
  have hu : IsUnit (f (C (PowerSeries.C b.constantCoeff))) := by
    have he : f (C (PowerSeries.C b.constantCoeff)) = t (algebraMap (𝓞 H) H b.constantCoeff) :=
      (l.commutes b.constantCoeff).trans (t.commutes b.constantCoeff).symm
    rw [he]
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr hb)).map t
  obtain ⟨u, he⟩ : PowerSeries.X ∣ b - PowerSeries.C b.constantCoeff :=
    PowerSeries.X_dvd_iff.mpr (by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
  rw [sub_eq_iff_eq_add.mp he, map_add, map_mul, map_add, map_mul, add_comm]
  apply IsNilpotent.isUnit_add_left_of_commute _ hu (Commute.all _ _)
  have hh : f (C PowerSeries.X) ^ r = 0 := by
    rw [← map_pow]
    change l (Ideal.Quotient.mk (line ^ r) (C PowerSeries.X ^ r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow diagonal_mem r), map_zero]
  exact ⟨r, by rw [mul_pow, hh, zero_mul]⟩

private theorem prime_to_global (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (p : P[Fin 2]) (hp : Good M v n p) :
    ∃ w : E, e (C (denom M v n)) * w = e p ∧
      ∀ r, r ≤ depth v n → w ∈ orderIdeal M line diagonal_mem r := by
  obtain ⟨z, hz, he⟩ := hp.rep
  let w : E := ⟨includePrimeLoc M v (Fin 2) z,
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, z, hz, rfl⟩)⟩
  have hw : e (C (denom M v n)) * w = e p := by
    apply Subtype.ext
    have h := congrArg (includePrimeLoc M v (Fin 2)) he
    rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h
    exact h
  refine ⟨w, hw, ?_⟩
  intro r hr
  rw [orderIdeal, RingHom.mem_ker]
  apply (order_unit M _ (cc_ne M v n) r).mul_right_inj.mp
  rw [← map_mul, hw, evalOrderMap_algebraMap, Ideal.Quotient.eq_zero_iff_mem.mpr
    (show p ∈ line ^ r from Ideal.pow_le_pow_right hr hp.ord), map_zero, mul_zero]

private theorem special_lead (n : ℕ) :
    ((X 1 - X 0 : MvPolynomial (Fin 2) (𝓞 H)) ^ n).coeff (Finsupp.single 1 n) = 1 := by
  have hd : (X 0 : MvPolynomial (Fin 2) (𝓞 H)) ∣ (X 1 - X 0) ^ n - X 1 ^ n := by
    apply Dvd.dvd.trans _ (sub_dvd_pow_sub_pow _ _ n)
    rw [sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_refl _)
  obtain ⟨q, hq⟩ := hd
  have h := DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff hq) (Finsupp.single 1 n)
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_X_pow, ite_eq_left rfl, coeff_X_mul',
    ite_eq_right (by rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne (by decide)]; exact not_not.mpr rfl)] at h
  exact sub_eq_zero.mp h

private theorem local_exists : localConditions M (fun r ↦ r ^ r + r) := by
  intro n hn m hm
  obtain ⟨v, hv⟩ := one_prime M m hm
  obtain ⟨t, ht, hm'⟩ := remove_place M v n
  obtain ⟨p, hp⟩ := exists_good M v (by omega : 0 < n)
  obtain ⟨w, hw, ho⟩ := prime_to_global M v n p hp
  have he : p.map PowerSeries.constantCoeff = (X 1 - X 0) ^ n := by
    rw [← specialize_tau p, hp.spec, map_pow, map_sub, map_X, map_X]
  have hlead : (p.coeff (Finsupp.single 1 n)).constantCoeff = 1 := by
    rw [← MvPolynomial.coeff_map, he, special_lead]
  have hu : IsUnit (p.coeff (Finsupp.single 1 n)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hlead.symm ▸ isUnit_one)
  refine ⟨t * p.coeff (Finsupp.single 1 n), hm.isPrime.mul_notMem (hm' m hm hv)
    (fun h ↦ hm.ne_top (Ideal.eq_top_of_isUnit_mem m h hu)), w, C t * p,
    ?_, hp.hom.C_mul _, coeff_C_mul _ _ _, ?_, ?_, ?_⟩
  · rw [ht, map_mul, map_mul, mul_comm (e (C (denom M v n))), mul_assoc, hw, map_mul]
  · intro _
    have h := congrArg (rename (R := S) (fun _ : Fin 2 ↦ ())) hp.diag
    rw [rename_rename, map_zero] at h
    rw [map_mul, show rename (fun _ : Fin 2 ↦ ()) p = 0 from h, mul_zero]
  · rw [map_mul, he, map_C, map_mul, hlead, mul_one]
  · exact fun r _ hr ↦ ho r (depth_limit v n r hr)

/-- Paper: Complete Lemma III.4.3.2.1, pp. 327–329. The line envelope has a
triangular basis with the indicated special fibre and order estimates. -/
theorem assemble :
    ∃ (w : ℕ → E) (p : ℕ → P[Fin 2]),
      (∀ n, algebraMap S E (factorialSeries M n) * w n = e (p n)) ∧
      (∀ n, (p n).IsHomogeneous n) ∧ w 0 = 1 ∧ w 1 = e Z ∧
      (∀ n, (p n).coeff (Finsupp.single 1 n) = 1) ∧
      (∀ n, 0 < n → rename (fun _ : Fin 2 ↦ ()) (p n) = 0) ∧
      (∀ n, (p n).map PowerSeries.constantCoeff = (X 1 - X 0) ^ n) ∧
      (∀ r, ∃ n₀, ∀ n, n₀ ≤ n → w n ∈ orderIdeal M line diagonal_mem r) ∧
      Function.Bijective fun f : ℕ →₀ P[Unit] ↦
        f.sum fun n a ↦ e (rename (fun _ ↦ 0) a) * w n := by
  let N := fun r : ℕ ↦ r ^ r + r
  have hloc : localConditions M N := local_exists M
  have hbound := global_bound M (single_place M)
  have hex (n : ℕ) : ∃ w p, Conditions M N n 1 w p ∧
      (n = 0 → w = 1) ∧ (n = 1 → w = e Z) := by
    by_cases hn : 2 ≤ n
    · have h1 := ideal_glue (weights M N n) (hloc n hn)
      obtain ⟨w, p, hp⟩ := h1
      exact ⟨w, p, hp, by omega, by omega⟩
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact ⟨1, 1, at_zero M N, fun _ ↦ rfl, by omega⟩
    · exact ⟨e Z, Z, at_one M N, by omega, fun _ ↦ rfl⟩
  choose w p hw using hex
  have hclear (n) : algebraMap S E (factorialSeries M n) * w n = e (p n) := (hw n).1.clear
  have hhom (n) := (hw n).1.hom
  have hlead (n) := (hw n).1.lead
  refine ⟨w, p, hclear, hhom, (hw 0).2.1 rfl, (hw 1).2.2 rfl, hlead,
    fun n ↦ (hw n).1.diag, ?_, ?_, bijective M hbound w p hclear hhom hlead⟩
  · intro n
    rw [(hw n).1.spec, map_one, map_one, one_mul]
  · exact fun r ↦ ⟨max 2 (N r), fun n hn ↦ (hw n).1.ord r
      ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)⟩

end Assembly
end Masullo.ADIII.LTCrystals.DividedLine
