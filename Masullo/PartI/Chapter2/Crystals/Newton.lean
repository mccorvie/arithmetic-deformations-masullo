module

public import Masullo.PartI.Chapter2.Crystals.Charts
public import Masullo.PartI.Chapter1.DoubleComplex.PolynomialBlocks
import Masullo.PartI.Chapter2.Crystals.Newton_Imports

/-! The scalars `c_j`, `b_j`, `d_j` and the divided differences `N_ν(X, Y)` of the diagonal
(Complete §I.2.2.2, equations (I.2.2.2.1)–(I.2.2.2.3), pp. 57–58), in the algebras
`B^a_V = qD(P_V(a), J_V(a))` before completion. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

/-! ### The scalars -/

/-- Paper: Complete Equation (I.2.2.2.1), p. 57. The cyclotomic polynomial `t_m = Φ_m(q)`. -/
@[expose] def tm (m : ℕ) : S := Polynomial.cyclotomic m ℤ

open scoped Classical in
/-- Paper: Complete Equation (I.2.2.2.1), p. 57. The prime-power part
`c_j = ∏_p ∏_{a ≥ 1} t_{p^a}^{⌊j / p^a⌋}` of `[j]_q!`. -/
@[expose] def cScalar (j : ℕ) : S :=
  ∏ m ∈ (Finset.Icc 2 j).filter IsPrimePow, tm m ^ (j / m)

open scoped Classical in
/-- Paper: Complete Equation (I.2.2.2.1), p. 57. The remaining part
`b_j = ∏ t_m^{⌊j/m⌋}` over `m ≤ j` with at least two distinct prime divisors. -/
@[expose] def bScalar (j : ℕ) : S :=
  ∏ m ∈ (Finset.Icc 2 j).filter (fun m => ¬ IsPrimePow m), tm m ^ (j / m)

/-- Paper: Complete Equation (I.2.2.2.1), p. 57. The scalar `d_j = [j]_q!`. -/
@[expose] def dScalar (j : ℕ) : S := d j

section

private theorem crysA_qInt_eq (m : ℕ) : qInt (m + 1) = ∏ d ∈ (m + 1).divisors.erase 1, Polynomial.cyclotomic d ℤ := by
  have hpoly := Polynomial.prod_cyclotomic_eq_geom_sum (Nat.succ_pos m) ℤ
  rw [qInt_eq_sum, hpoly]


private theorem crysA_d_eq (n : ℕ) :
    d n = ∏ m ∈ Finset.Icc 2 n, (Polynomial.cyclotomic m ℤ) ^ (n / m) := by
  induction n with
  | zero => simp [d_zero]
  | succ n ih =>
    have hd : d (n+1) = d n * qInt (n+1) := by
      rw [d_eq_prod, d_eq_prod, Finset.prod_range_succ]
    rw [hd, ih, crysA_qInt_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hsplit : ∀ m ∈ Finset.Icc 2 (n+1), (Polynomial.cyclotomic m ℤ) ^ ((n+1) / m) =
        (Polynomial.cyclotomic m ℤ) ^ (n / m) *
          (if m ∣ n + 1 then Polynomial.cyclotomic m ℤ else 1) := by
      intro m hm
      have hm2 : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
      rw [Nat.succ_div]
      split_ifs <;> simp [pow_succ]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1)]
    have h1 : (Polynomial.cyclotomic (n+1) ℤ) ^ (n / (n+1)) = 1 := by
      rw [Nat.div_eq_of_lt (Nat.lt_succ_self n), pow_zero]
    rw [h1, mul_one]
    congr 1
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx1, hdvd, _⟩
      have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
      exact ⟨⟨by omega, Nat.le_of_dvd (Nat.succ_pos n) hdvd⟩, hdvd⟩
    · rintro ⟨⟨hx2, _⟩, hdvd⟩
      exact ⟨by omega, hdvd, Nat.succ_ne_zero n⟩


private theorem crysA_eval_d (n : ℕ) : Polynomial.eval 1 (d n) = (n.factorial : ℤ) := by
  rw [d_eq_prod, Polynomial.eval_prod]
  have : ∀ i ∈ Finset.range n, Polynomial.eval 1 (qInt (i+1)) = ((i+1 : ℕ) : ℤ) := by
    intro i _
    rw [qInt_eq_sum]
    simp
  rw [Finset.prod_congr rfl this]
  rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

end

/-- Paper: Complete Equation (I.2.2.2.1), p. 57. `b_j = d_j / c_j`, i.e. `c_j b_j = d_j`. -/
theorem cScalar_mul_bScalar (j : ℕ) : cScalar j * bScalar j = dScalar j := by
  classical
  unfold cScalar bScalar dScalar
  rw [crysA_d_eq]
  convert Finset.prod_filter_mul_prod_filter_not (Finset.Icc 2 j) IsPrimePow
    (fun m => tm m ^ (j / m)) using 2
  simp only [tm]

/-- Paper: Complete Equation (I.2.2.2.1), p. 57. `b_j(1) = 1`. -/
theorem bScalar_eval_one (j : ℕ) : Polynomial.eval 1 (bScalar j) = 1 := by
  classical
  unfold bScalar
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun m hm => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  rw [Polynomial.eval_pow, tm, Polynomial.eval_one_cyclotomic_of_not_isPrimePow (by omega) hm.2, one_pow]

/-- Paper: Complete Equation (I.2.2.2.1), p. 57. `c_j(1) = j!`. -/
theorem cScalar_eval_one (j : ℕ) : Polynomial.eval 1 (cScalar j) = (j.factorial : ℤ) := by
  have h := congrArg (Polynomial.eval 1) (cScalar_mul_bScalar j)
  rw [Polynomial.eval_mul, bScalar_eval_one, mul_one] at h
  rw [h]
  exact crysA_eval_d j

/-- Paper: Complete Equation (I.2.2.2.1), p. 57. Non-vacuity: `b_6 = Φ_6(q)` (the only
`m ≤ 6` with two distinct prime divisors is `m = 6`), while `c_6` has no factor `Φ_6`. -/
theorem bScalar_six : bScalar 6 = tm 6 := by
  classical
  unfold bScalar
  have : (Finset.Icc 2 6).filter (fun m => ¬ IsPrimePow m) = {6} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h2, h6⟩, hnp⟩
      interval_cases m
      · exact absurd (Nat.prime_two.isPrimePow) hnp
      · exact absurd (Nat.prime_three.isPrimePow) hnp
      · exact absurd (by decide) hnp
      · exact absurd (Nat.prime_five.isPrimePow) hnp
      · rfl
    · rintro rfl
      exact ⟨⟨by omega, le_rfl⟩, by decide⟩
  rw [this]
  simp

/-! ### Multi-indices -/

/-- Exponent vectors `ν ∈ ℕ^V` for a variable set `V = {1, …, n}`. -/
@[expose] def Exps (n : ℕ) : Type := Fin n →₀ ℕ

instance instAddCommMonoidExps (n : ℕ) : AddCommMonoid (Exps n) :=
  inferInstanceAs (AddCommMonoid (Fin n →₀ ℕ))

instance instFunLikeExps (n : ℕ) : FunLike (Exps n) (Fin n) ℕ :=
  inferInstanceAs (FunLike (Fin n →₀ ℕ) (Fin n) ℕ)

/-- The order `|ν| = ∑_i ν_i`. -/
@[expose] def Exps.deg {n : ℕ} (ν : Exps n) : ℕ := ∑ i, ν i

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. `c_ν = ∏_i c_{ν_i}`. -/
@[expose] def Exps.c {n : ℕ} (ν : Exps n) : S := ∏ i, cScalar (ν i)

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. `b_ν = ∏_i b_{ν_i}`. -/
@[expose] def Exps.b {n : ℕ} (ν : Exps n) : S := ∏ i, bScalar (ν i)

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. `d_ν = ∏_i d_{ν_i}`. -/
@[expose] def Exps.d {n : ℕ} (ν : Exps n) : S := ∏ i, dScalar (ν i)

theorem Exps.c_def {n : ℕ} (ν : Exps n) : ν.c = ∏ i, cScalar (ν i) := rfl
theorem Exps.b_def {n : ℕ} (ν : Exps n) : ν.b = ∏ i, bScalar (ν i) := rfl
theorem Exps.d_def {n : ℕ} (ν : Exps n) : ν.d = ∏ i, dScalar (ν i) := rfl
theorem Exps.deg_def {n : ℕ} (ν : Exps n) : ν.deg = ∑ i, ν i := rfl

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. `c_ν b_ν = d_ν`. -/
theorem Exps.c_mul_b {n : ℕ} (ν : Exps n) : ν.c * ν.b = ν.d := by
  simp only [Exps.c, Exps.b, Exps.d, ← Finset.prod_mul_distrib, cScalar_mul_bScalar]

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. Non-vacuity: `c_0 = b_0 = d_0 = 1`. -/
theorem Exps.zero_apply (n : ℕ) (i : Fin n) : (0 : Exps n) i = 0 := rfl

theorem Exps.c_zero (n : ℕ) : (0 : Exps n).c = 1 := by
  simp [Exps.c, Exps.zero_apply, cScalar]

theorem Exps.deg_zero (n : ℕ) : (0 : Exps n).deg = 0 := by
  simp [Exps.deg, Exps.zero_apply]

section

private theorem crysA_localized_coeff {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R']
    [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (p : Nat.Primes) (x : P[e]) :
    g.localized p (algebraMap P[e] (Localization (U.toAmbient.denoms p)) x) =
      algebraMap P[k] (Localization (V.toAmbient.denoms p)) (g.toRingHom x) :=
  IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
    (g.maps_denoms p) x

private theorem crysA_fractionalMap_coeff {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[e]) :
    ToricPresentation.fractionalMap g (algebraMap P[e] (U.toAmbient.Bf U.J) x) =
      algebraMap P[k] (V.toAmbient.Bf V.J) (g.toRingHom x) := by
  obtain ⟨p⟩ : Nonempty Nat.Primes := ⟨⟨2, Nat.prime_two⟩⟩
  rw [← (U.toAmbient.includeFraction U.J p).commutes x,
    ToricPresentation.fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J p).commutes (g.toRingHom x)]
  congr 1
  exact Subtype.ext (crysA_localized_coeff g p x)

end

/-! ### The algebras `B^a_V` and the elements `X_{b,v}` -/

section Blocks

variable {e : ℕ} {Rg : Type} [CommRing Rg] [Algebra S Rg] (U : ToricPresentation e Rg)

/-- Paper: Complete Equation (I.2.1.1.1), p. 54. The algebra `B^a_V = qD(P_V(a), J_V(a))`
(before completion) attached to the presentation `U` of the first position: the primewise
fractional algebra on `a + 1` blocks of variables. -/
@[expose] def BV (a : ℕ) : Type := (ToricPresentation.blocks U a).toAmbient.Bf (ToricPresentation.blocks U a).J

instance instCommRingBV (a : ℕ) : CommRing (BV U a) :=
  inferInstanceAs (CommRing ((ToricPresentation.blocks U a).toAmbient.Bf (ToricPresentation.blocks U a).J))

instance instAlgebraBV (a : ℕ) : Algebra P[(a + 1) * e] (BV U a) :=
  inferInstanceAs (Algebra P[(a + 1) * e]
    ((ToricPresentation.blocks U a).toAmbient.Bf (ToricPresentation.blocks U a).J))

theorem BV_def (a : ℕ) : BV U a = (ToricPresentation.blocks U a).toAmbient.Bf (ToricPresentation.blocks U a).J := rfl

/-- The structure map `S → B^a_V`. -/
@[expose] def scalarB (a : ℕ) : S →+* BV U a :=
  (algebraMap P[(a + 1) * e] (BV U a)).comp (algebraMap S P[(a + 1) * e])

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. The variable `X_{b,v}`: the coordinate `v` in
the position `b` of `B^a_V`. -/
@[expose] def varB (a : ℕ) (b : Fin (a + 1)) (v : Fin e) : BV U a :=
  algebraMap P[(a + 1) * e] (BV U a) (MvPolynomial.X (finProdFinEquiv (b, v)))

/-- The substitution of variable labels that sends the single block of `B^0_V` to the position
`b` of `B^a_V`. -/
@[expose] def posLabels {e : ℕ} (a : ℕ) (b : Fin (a + 1)) : Fin ((0 + 1) * e) → Fin ((a + 1) * e) :=
  fun t => finProdFinEquiv (b, (finProdFinEquiv.symm t).2)

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. The substitution `posLabels` extends to a map of
presentations `(P_V(0), J_V(0)) → (P_V(a), J_V(a))`, as every position evaluates to the same
generators. -/
theorem exists_posMap (a : ℕ) (b : Fin (a + 1)) :
    ∃ g : PresentationMap (U.blocks 0).toAmbient (U.blocks 0).J
        (U.blocks a).toAmbient (U.blocks a).J,
      g.toRingHom = (MvPolynomial.rename (posLabels (e := e) a b) (R := S)).toRingHom := by
  refine ToricPresentation.exists_rename (U := U.blocks 0) (U.blocks a) (posLabels (e := e) a b) ?_
  intro i
  rw [ToricPresentation.blocks_eval, ToricPresentation.blocks_eval]
  simp only [ToricPresentation.blockEval, MvPolynomial.aeval_X, posLabels,
    Equiv.symm_apply_apply]

/-- Paper: Complete §I.2.2.2, p. 57. The ring map `p_b : B^0_V → B^a_V` choosing position `b`. -/
@[expose] def posMap (a : ℕ) (b : Fin (a + 1)) : (BV U 0) →+* (BV U a) :=
  ToricPresentation.fractionalMap (exists_posMap U a b).choose

/-- Paper: Complete §I.2.2.2, p. 57. `p_b` extends the substitution on polynomial variables. -/
theorem posMap_X (a : ℕ) (b : Fin (a + 1)) (v : Fin e) :
    posMap U a b (varB U 0 0 v) = varB U a b v := by
  have hg := (exists_posMap U a b).choose_spec
  have h1 := crysA_fractionalMap_coeff (U := U.blocks 0) (V := U.blocks a)
    (exists_posMap U a b).choose (MvPolynomial.X (finProdFinEquiv (0, v)))
  rw [hg] at h1
  have h2 : (MvPolynomial.rename (posLabels (e := e) a b) (R := S)).toRingHom
      (MvPolynomial.X (finProdFinEquiv (0, v))) = MvPolynomial.X (finProdFinEquiv (b, v)) := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, posLabels,
      Equiv.symm_apply_apply]
  rw [h2] at h1
  exact h1

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. The product `∏_{l<ν_v}(X_{d,v} − q^l X_{c,v})`
over all variables, with the differences taken from position `c` to position `d`. -/
@[expose] def newtonNumeratorAt (a : ℕ) (c d : Fin (a + 1)) (ν : Exps e) : BV U a :=
  ∏ v, ∏ l ∈ Finset.range (ν v),
    (varB U a d v - scalarB U a (Polynomial.X ^ l) * varB U a c v)

section

open Polynomial

private theorem nw329_primitive {A : Type} [CommRing A] [IsDomain A] (f : S →+* A)
    {m : ℕ} [NeZero (m : A)] (he : f (tm m) = 0) :
    IsPrimitiveRoot (f X) m := by
  apply isRoot_cyclotomic_iff.mp
  rw [IsRoot.def, ← map_cyclotomic m (Int.castRingHom A), Polynomial.eval_map,
    eval₂_intCastRingHom_X]
  exact he

private theorem nw329_order {A : Type} [CommRing A] [IsDomain A] (f : S →+* A)
    (hh : f h ≠ 0) {m : ℕ} (hm : IsPrimePow m) (he : f (tm m) = 0) :
    IsPrimitiveRoot (f X) m := by
  obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff m).mp hm
  have hp0 : (p : A) ≠ 0 := by
    intro hz
    let : Fact p.Prime := ⟨hp⟩
    let : CharP A p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
    have hd := _root_.map_dvd f (cyclotomic.dvd_X_pow_sub_one (p ^ k) ℤ)
    rw [map_sub, map_pow, map_one, ← one_pow (p ^ k) (M := A), ← sub_pow_char_pow (f X) 1 k (p := p)] at hd
    rw [tm] at he
    rw [he, zero_dvd_iff] at hd
    apply hh
    rw [h, map_sub, map_one]
    exact eq_zero_of_pow_eq_zero hd
  let : NeZero ((p ^ k : ℕ) : A) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hp0⟩
  exact nw329_primitive f he

private theorem nw329_block {A : Type} [CommRing A] [IsDomain A] {q : A} {m : ℕ}
    (hm : 0 < m) (hq : IsPrimitiveRoot q m) (x y : A) (k : ℕ) :
    ∏ i ∈ Finset.range m, (y - q ^ (m * k + i) * x) = y ^ m - x ^ m := by
  classical
  have hr : (Finset.range m).image (fun i => q ^ i) = nthRootsFinset m (1 : A) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Polynomial.mem_nthRootsFinset hm, ← pow_mul, mul_comm i, pow_mul,
        hq.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injOn hq.injOn_pow, Finset.card_range, hq.card_nthRootsFinset]
  rw [hq.pow_sub_pow_eq_prod_sub_mul y x hm, ← hr, Finset.prod_image hq.injOn_pow]
  simp only [pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]

-- Compute a complete block modulo Φₘ in the polynomial ring over ℤ[q]/(Φₘ).
private theorem nw329_congr {n m : ℕ} (hm : 0 < m) (x y : P[n]) (k : ℕ) :
    MvPolynomial.C (tm m) ∣
      (∏ i ∈ Finset.range m, (y - MvPolynomial.C (X ^ (m * k + i)) * x)) -
        (y ^ m - x ^ m) := by
  let I : Ideal S := Ideal.span {tm m}
  let f := Ideal.Quotient.mk I
  have hf (z : S) : f z = 0 ↔ tm m ∣ z :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  let : I.IsPrime := (Ideal.span_singleton_prime (cyclotomic_ne_zero m ℤ)).mpr
    (cyclotomic.irreducible hm).prime
  let : NeZero (m : S ⧸ I) := ⟨by
    intro hz
    have hd := (hf m).mp (by rw [map_natCast, hz])
    have hd' := natDegree_le_of_dvd hd (Nat.cast_ne_zero.mpr hm.ne')
    rw [tm, natDegree_cyclotomic, natDegree_natCast] at hd'
    exact (Nat.totient_pos.mpr hm).not_ge hd'⟩
  have hq := (nw329_primitive f ((hf _).mpr (dvd_refl _))).map_of_injective
    (MvPolynomial.C_injective (Fin n) (S ⧸ I))
  rw [MvPolynomial.C_dvd_iff_map_hom_eq_zero f _ hf, map_sub, sub_eq_zero]
  simp only [map_prod, map_sub, map_mul, MvPolynomial.map_C, map_pow]
  exact nw329_block hm hq _ _ k

end

section

variable {A : Type} [CommRing A]

-- Distinct prime-power cyclotomics can meet only on q = 1.
private theorem nw329_radical (f : S →+* A) (s : Finset ℕ) (j m : ℕ) (hm : IsPrimePow m)
    (hs : ∀ n ∈ s, IsPrimePow n) (hne : m ∉ s) :
    f h ∈ (Ideal.span {f (tm m) ^ (j / m), ∏ n ∈ s, f (tm n) ^ (j / n)}).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro I ⟨hle, hI⟩
  have hmI := hI.mem_of_pow_mem (j / m) (hle (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨n, hn, hnI⟩ := Ideal.IsPrime.prod_mem_iff.mp
    (hle (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  let g := (Ideal.Quotient.mk I).comp f
  by_contra hh
  have hg : g h ≠ 0 := fun he => hh (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have he := (nw329_order g hg hm (Ideal.Quotient.eq_zero_iff_mem.mpr hmI)).unique
    (nw329_order g hg (hs n hn) (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hI.mem_of_pow_mem _ hnI)))
  exact hne (he.symm ▸ hn)

-- Regularity modulo h lets us remove h-powers from a divisibility witness.
private theorem nw329_cancel {t b x : A} (ht : IsLeftRegular t)
    (hb : IsLeftRegular (Ideal.Quotient.mk (Ideal.span {t}) b)) (k : ℕ)
    (hd : b ∣ t ^ k * x) : b ∣ x := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using hd
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hd
    obtain ⟨y, hy⟩ := hd
    have hy' : t ∣ y := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      apply hb
      dsimp only
      rw [mul_zero, ← map_mul, ← hy, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    obtain ⟨z, rfl⟩ := hy'
    rw [mul_left_comm b t] at hy
    exact ih ⟨z, ht hy⟩

private theorem nw329_combine (f : S →+* A) (ht : IsLeftRegular (f h))
    (hb : ∀ m, IsPrimePow m → IsLeftRegular
      (Ideal.Quotient.mk (Ideal.span {f h}) (f (tm m))))
    (j : ℕ) (x : A) (s : Finset ℕ) (hs : ∀ m ∈ s, IsPrimePow m)
    (hd : ∀ m ∈ s, f (tm m) ^ (j / m) ∣ x) :
    (∏ m ∈ s, f (tm m) ^ (j / m)) ∣ x := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_dvd _
  | @insert m s hm ih =>
    have hs' : ∀ n ∈ s, IsPrimePow n := fun n hn => hs n (Finset.mem_insert_of_mem hn)
    have hmp := hs m (Finset.mem_insert_self _ _)
    obtain ⟨y, hy⟩ := ih hs' fun n hn => hd n (Finset.mem_insert_of_mem hn)
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp (nw329_radical f s j m hmp hs' hm)
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hk
    rw [Finset.prod_insert hm, mul_comm, hy]
    apply mul_dvd_mul_left
    apply nw329_cancel ht (by rw [map_pow]; exact (hb m hmp).pow _) k
    rw [← huv, add_mul, mul_assoc v, ← hy]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right
      (hd m (Finset.mem_insert_self _ _)) _)

end

section

open scoped TensorProduct

private theorem nw329_tf {K A : Type} [CommRing K] [CommRing A]
    (f : K →+* ℚ ⊗[ℤ] A) (hf : Function.Injective f) : IsAddTorsionFree K := by
  refine ⟨fun n hn x y _ hxy => hf ?_⟩
  apply (smul_right_injective (ℚ ⊗[ℤ] A) (Nat.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0))
  simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using congrArg f hxy

private theorem nw329_mod_h {A : Type} [CommRing A] (f : S →+* A)
    (ht : IsAddTorsionFree (A ⧸ Ideal.span {f h})) (m : ℕ) (hm : IsPrimePow m) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {f h}) (f (tm m))) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let : Fact p.Prime := ⟨hp⟩
  have hd : h ∣ tm (p ^ (k + 1)) - (p : S) := by
    have h0 := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := tm (p ^ (k + 1)))
    rw [tm, map_one, Polynomial.eval_one_cyclotomic_prime_pow, map_natCast] at h0
    exact h0
  have he : Ideal.Quotient.mk (Ideal.span {f h}) (f (tm (p ^ (k + 1)))) =
      (p : A ⧸ Ideal.span {f h}) := by
    have hd' := map_dvd f hd
    rw [map_sub, map_natCast] at hd'
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hd'
  rw [he]
  intro x y hxy
  apply eq_of_nsmul_eq_nsmul_of_addCommute hp.ne_zero (AddCommute.all x y)
  simp only [nsmul_eq_mul]
  exact hxy

end

section

open TauCeti

-- Iterate Frobenius on the defining fraction for the diagonal equation.
private theorem nw329_frob {n : ℕ} (L : Ambient P[n]) (tor : L.IsToric)
    (J : Ideal P[n]) (x y : Fin n) (hxy : MvPolynomial.X y - MvPolynomial.X x ∈ J)
    (p : Nat.Primes) (j : ℕ) :
    algebraMap P[n] (L.Ef J p)
        ((L.lambda.adams p.val)^[j] (algebraMap S P[n] (qInt p.val))) ∣
      algebraMap P[n] (L.Ef J p)
        (MvPolynomial.X y ^ (p.val ^ (j+1)) - MvPolynomial.X x ^ (p.val ^ (j+1))) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := L.deltaRing p
  let := L.localizationDelta p
  let A := L.Ef J p
  have hc : DeltaRing.IsDeltaMap p.val (algebraMap P[n] A) :=
    (L.localizationCoeff_isDeltaMap p).codRestrict A.toSubring
      (L.delta_mem_Ef J p) (fun z => A.algebraMap_mem z)
  have hf (z : P[n]) : DeltaRing.frobenius p.val A (algebraMap P[n] A z) =
      algebraMap P[n] A (L.lambda.adams p.val z) := by
    rw [← hc.map_frobenius, L.frobenius_deltaRing]
  let F := L.special.adamsRingHom (n := p.val) p.property.ne_zero
  have hF : ⇑F = L.lambda.adams p.val := L.special.coe_adamsRingHom p.property.ne_zero
  have hX (i : Fin n) : F (MvPolynomial.X i) = MvPolynomial.X i ^ p.val :=
    (congrFun hF _).trans (tor p i)
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply, pow_one, ← hX, ← hX, ← map_sub, hF]
    refine ⟨L.fractionGenerator J p _ hxy 0, Subtype.ext ?_⟩
    let t : L.denoms p := ⟨algebraMap S P[n] (qInt p.val), by
      apply (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
      exact Submonoid.subset_closure ⟨0, rfl⟩⟩
    exact ((congrArg (algebraMap P[n] (Localization (L.denoms p)) t.val * ·)
      (Localization.mk_eq_mk'_apply (L.lambda.adams p.val
        (MvPolynomial.X y - MvPolynomial.X x)) t)).trans (IsLocalization.mk'_spec' _ _ t)).symm
  | succ j ih =>
    have hd := map_dvd (DeltaRing.frobenius p.val A) ih
    rw [hf, hf, ← hF, map_sub, map_pow, map_pow, hX, hX, ← pow_mul, ← pow_mul,
      ← pow_succ' p.val (j + 1)] at hd
    rw [Function.iterate_succ_apply', ← hF]
    exact hd

end

section

private theorem nw329_blocks {A : Type} [CommRing A] (g : ℕ → A) (t : A) (m j : ℕ)
    (hd : ∀ k, t ∣ ∏ i ∈ Finset.range m, g (m * k + i)) :
    t ^ (j / m) ∣ ∏ i ∈ Finset.range j, g i := by
  have hmul (k : ℕ) : t ^ k ∣ ∏ i ∈ Finset.range (m * k), g i := by
    induction k with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ, Finset.prod_range_add]
      exact mul_dvd_mul ih (hd k)
  have he := (Nat.div_add_mod j m).symm
  conv_rhs => rw [he, Finset.prod_range_add]
  exact dvd_mul_of_dvd_left (hmul _) _

variable {n : ℕ} {R : Type} [CommRing R] [Algebra S R] (V : ToricPresentation n R)

local notation "ι" => (algebraMap P[n] (V.toAmbient.Bf V.J))
local notation "σ" => (RingHom.comp ι (algebraMap S P[n]))

private theorem nw329_prime (x y : Fin n)
    (hxy : MvPolynomial.X y - MvPolynomial.X x ∈ V.J)
    (m : ℕ) (hm : IsPrimePow m) :
    σ (tm m) ∣ ι (MvPolynomial.X y ^ m - MvPolynomial.X x ^ m) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let l : Nat.Primes := ⟨p, hp⟩
  have hd := nw329_frob V.toAmbient V.toric V.J x y hxy l k
  rw [V.toAmbient.adams_iterate_qInt l k] at hd
  have he := map_dvd (V.toAmbient.includeFraction V.J l) hd
  rw [AlgHom.commutes, AlgHom.commutes] at he
  exact he

private theorem nw329_coord (x y : Fin n)
    (hxy : MvPolynomial.X y - MvPolynomial.X x ∈ V.J) (j : ℕ) :
    σ (cScalar j) ∣ ∏ i ∈ Finset.range j,
      (ι (MvPolynomial.X y) - σ (Polynomial.X ^ i) * ι (MvPolynomial.X x)) := by
  classical
  have poly : ∃ r : ℕ, Nonempty (MvPolynomial (Fin r) S ≃ₐ[S] P[n]) :=
    ⟨n, ⟨AlgEquiv.refl⟩⟩
  obtain ⟨E⟩ := local_integral_fiber V.toPresentation poly
  obtain ⟨f, hf, _⟩ := local_integral_fiber_embedding V.toPresentation poly
  have ht : IsAddTorsionFree (V.toAmbient.Bf V.J ⧸ Ideal.span {σ h}) := by
    rw [← pow_one (Ideal.span {σ h})]
    exact nw329_tf (f.comp E.toRingHom) (hf.comp E.injective)
  rw [cScalar, map_prod]
  conv_lhs => simp only [map_pow]
  apply nw329_combine σ (local_h_regular_B V.toPresentation poly) (nw329_mod_h σ ht)
    j _ _ (fun _ hm => (Finset.mem_filter.mp hm).2)
  intro m hm
  obtain ⟨hm', hp⟩ := Finset.mem_filter.mp hm
  apply nw329_blocks (m := m)
  intro k
  have hd := map_dvd ι (nw329_congr (by have := (Finset.mem_Icc.mp hm').1; omega : 0 < m)
    (MvPolynomial.X x) (MvPolynomial.X y) k)
  rw [map_sub, map_prod] at hd
  have hp' : ι (MvPolynomial.C (tm m)) ∣ ι (MvPolynomial.X y ^ m - MvPolynomial.X x ^ m) :=
    nw329_prime V x y hxy m hp
  have he := (dvd_sub_left hp').mp hd
  simp only [map_sub, map_mul] at he
  exact he

end

section

private theorem nw329_cancel_coeff {P : Type} [CommRing P] [Algebra S P]
    (L : Ambient P) (J : Ideal P) (z : P) (hd : z ∈ adamsDenoms P) :
    IsLeftRegular (algebraMap P (L.Bf J) z) := by
  have hu := IsLocalization.map_units (Localization (adamsDenoms P))
    (⟨z, hd⟩ : adamsDenoms P)
  intro x y hxy
  apply L.multiplication_injective J
  have he := congrArg (L.multiplication J) hxy
  simp only [map_mul, AlgHom.commutes] at he
  exact hu.mul_right_inj.mp he

private theorem nw329_den {n d : ℕ} (ν : Exps d) :
    algebraMap S P[n] ν.c ∈ adamsDenoms P[n] := by
  classical
  rw [Exps.c_def, map_prod]
  refine Submonoid.prod_mem _ fun i _ => ?_
  rw [cScalar, map_prod]
  refine Submonoid.prod_mem _ fun m hm => ?_
  rw [map_pow]
  exact Submonoid.pow_mem _ (cyclotomic_mem_adamsDenoms P[n]
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) _

private theorem nw329_reg (a : ℕ) (ν : Exps e) : IsLeftRegular (scalarB U a ν.c) := by
  exact nw329_cancel_coeff (U.blocks a).toAmbient (U.blocks a).J _ (nw329_den ν)

end

/-- Paper: Complete Equation (I.2.2.2.2), p. 57, and Lemma I.2.2.2.1, p. 57. The divided
differences `N_ν(X_c, X_d) = c_ν^{-1} ∏ (X_{d,v} − q^l X_{c,v})` exist in `B^a_V` for distinct
positions `c ≠ d` (only prime power denominators occur) and are unique (`c_ν` is a nonzerodivisor
on `B^a_V`). -/
theorem exists_unique_newtonAt (a : ℕ) (c d : Fin (a + 1)) (hcd : c ≠ d) (ν : Exps e) :
    ∃! N : BV U a, scalarB U a ν.c * N = newtonNumeratorAt U a c d ν := by
  -- The divisibility argument works even when the two positions coincide.
  clear hcd
  have hd : scalarB U a ν.c ∣ newtonNumeratorAt U a c d ν := by
    rw [Exps.c_def, map_prod, newtonNumeratorAt]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun v _ => ?_
    refine nw329_coord (U.blocks a) (finProdFinEquiv (c, v)) (finProdFinEquiv (d, v)) ?_ (ν v)
    rw [Presentation.J, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ToricPresentation.blocks_eval, map_sub]
    simp only [ToricPresentation.blockEval, MvPolynomial.aeval_X, Equiv.symm_apply_apply, sub_self]
  obtain ⟨N, hN⟩ := hd
  exact ⟨N, hN.symm, fun _ he => nw329_reg U a ν (he.trans hN)⟩

open scoped Classical in
/-- Paper: Complete Equation (I.2.2.2.2), p. 57. The divided difference `N_ν(X_c, X_d) ∈ B^a_V`
for distinct positions. For equal positions the paper does not define it; the fallback keeps the
printed value `N_0(X, Y) = 1` (equation (I.2.2.2.2)) and is `0` for `ν ≠ 0`. It must not be read
as a diagonal restriction of the divided differences; all basis statements use distinct
positions. -/
@[expose] def newtonAt (a : ℕ) (c d : Fin (a + 1)) (ν : Exps e) : BV U a :=
  if h : c ≠ d then (exists_unique_newtonAt U a c d h ν).exists.choose
  else if ν.deg = 0 then 1 else 0

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. The fallback value of `newtonAt` at equal
positions: `1` for `ν = 0` (`N_0 = 1`) and `0` otherwise. -/
theorem newtonAt_self (a : ℕ) (c : Fin (a + 1)) (ν : Exps e) :
    newtonAt U a c c ν = if ν.deg = 0 then 1 else 0 := by
  simp only [newtonAt, ne_eq, not_true_eq_false, dite_false]

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. Characterizing lemma: `c_ν N_ν` is the
product of the differences. -/
theorem newtonAt_spec (a : ℕ) (c d : Fin (a + 1)) (hcd : c ≠ d) (ν : Exps e) :
    scalarB U a ν.c * newtonAt U a c d ν = newtonNumeratorAt U a c d ν := by
  have h : newtonAt U a c d ν = (exists_unique_newtonAt U a c d hcd ν).exists.choose := by
    simp only [newtonAt, ne_eq, hcd, not_false_eq_true, dite_true]
  rw [h]
  exact (exists_unique_newtonAt U a c d hcd ν).exists.choose_spec

/-- Paper: Complete Equation (I.2.2.2.2), p. 57. The divided difference
`N_ν(X, Y) ∈ B^1_V` of the first diagonal, from position `0` to position `1`. -/
@[expose] def newtonB (ν : Exps e) : BV U 1 := newtonAt U 1 0 1 ν

theorem newtonB_def (ν : Exps e) : newtonB U ν = newtonAt U 1 0 1 ν := rfl

/-- Paper: Complete Lemma I.2.2.2.1, equation (I.2.2.2.3), p. 58. The sum
`∑_ν p₀(f_ν) N_ν` of a finitely supported family of coefficients in `B^0_V`. -/
@[expose] def newtonSum (f : Exps e →₀ (BV U 0)) : BV U 1 :=
  f.sum fun ν x => posMap U 1 0 x * newtonB U ν

theorem newtonSum_def (f : Exps e →₀ (BV U 0)) :
    newtonSum U f = f.sum fun ν x => posMap U 1 0 x * newtonB U ν := rfl

section

open MvPolynomial
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}

-- Above the degree of a product of shifted variables, only its leading monomial
-- can contribute, and only at equality.
private theorem nw329_monic {T : Type} (i : T → Fin n) (b : T → A)
    (s : Finset T) (μ : Fin n →₀ ℕ) (hμ : s.card ≤ μ.degree) :
    (∏ t ∈ s, (X (i t) + C (b t))).coeff μ =
      if (∑ t ∈ s, Finsupp.single (i t) (1 : ℕ)) = μ then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing μ with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, coeff_one]
  | @insert t s ht ih =>
    rw [Finset.card_insert_of_notMem ht] at hμ
    have hz : (∑ u ∈ s, Finsupp.single (i u) (1 : ℕ)) ≠ μ := by
      intro he
      have hd := congrArg Finsupp.degree he
      simp only [map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one] at hd
      omega
    rw [Finset.prod_insert ht, Finset.sum_insert ht, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_C_mul, ih μ (by omega), ite_eq_right hz, mul_zero, add_zero]
    let d := Finsupp.single (i t) (1 : ℕ)
    by_cases hd : d ≤ μ
    · obtain ⟨v, rfl⟩ := exists_add_of_le hd
      rw [map_add, Finsupp.degree_single] at hμ
      rw [coeff_X_mul, ih v (by omega)]
      simp only [d, add_right_inj]
    · have hs : ∀ v, d + v ≠ μ := fun v he => hd (he ▸ le_self_add)
      rw [X, coeff_monomial_mul', ite_eq_right hd, ite_eq_right (hs _)]

private theorem nw329_lead (b : Fin n → ℕ → A) (ν μ : Fin n →₀ ℕ)
    (hle : ν.degree ≤ μ.degree) :
    (∏ i, ∏ j ∈ Finset.range (ν i), (X i + C (b i j))).coeff μ =
      if ν = μ then 1 else 0 := by
  let s := Finset.univ.sigma (fun i => Finset.range (ν i))
  have he := nw329_monic (fun t : Σ _ : Fin n, ℕ => t.1) (fun t => b t.1 t.2)
    s μ (by simpa only [s, Finset.card_sigma, Finset.card_range, ← Finsupp.degree_eq_sum] using hle)
  rw [Finset.prod_sigma, Finset.sum_sigma] at he
  have hs : ∑ i, ∑ _j ∈ Finset.range (ν i), Finsupp.single i (1 : ℕ) = ν := by
    ext k
    simp
  rw [hs] at he
  exact he

-- In a product of r elements of J, at least r - |μ| factors contribute a constant
-- to the coefficient of Z^μ. Each such constant belongs to I.
private theorem nw329_order_coeff (I : Ideal A) (J : Ideal B)
    (ψ : B →+* MvPolynomial (Fin n) A) (hψ : ∀ b ∈ J, constantCoeff (ψ b) ∈ I)
    (r : ℕ) (x : B) (hx : x ∈ J ^ r) (μ : Fin n →₀ ℕ) :
    (ψ x).coeff μ ∈ I ^ (r - μ.degree) := by
  induction r generalizing x μ with
  | zero => rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]; trivial
  | succ r ih =>
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [map_mul, coeff_mul]
      apply Ideal.sum_mem
      rintro ⟨u, v⟩ huv
      have he : u + v = μ := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      subst μ
      rw [map_add]
      by_cases hu : u = 0
      · subst u
        rw [map_zero, zero_add]
        have hm := Ideal.mul_mem_mul (hψ a ha) (ih b hb v)
        rw [← pow_succ'] at hm
        exact Ideal.pow_le_pow_right (by omega) hm
      · have hu' : u.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff _).mp hu
        exact Ideal.pow_le_pow_right (by omega : r + 1 - (u.degree + v.degree) ≤ r - v.degree)
          (Ideal.mul_mem_left _ _ (ih b hb v))
    · rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Ideal.add_mem _ ha hb

end

section

open MvPolynomial
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}

-- Read off a coefficient of maximal total degree, then subtract its whole term.
private theorem nw329_triangular (I : Ideal A) (J : Ideal B)
    (φ : A →+* B) (ψ : B →+* MvPolynomial (Fin n) A)
    (hφ : I ≤ J.comap φ) (hψ : ∀ b ∈ J, constantCoeff (ψ b) ∈ I)
    (hcomp : ∀ a, ψ (φ a) = C a) (N : (Fin n →₀ ℕ) → B)
    (hN : ∀ ν, N ν ∈ J ^ ν.degree)
    (hlead : ∀ ν μ : Fin n →₀ ℕ, ν.degree ≤ μ.degree →
      (ψ (N ν)).coeff μ = if ν = μ then 1 else 0)
    (r : ℕ) (g : (Fin n →₀ ℕ) → A) (s : Finset (Fin n →₀ ℕ)) :
    (∑ ν ∈ s, φ (g ν) * N ν) ∈ J ^ r ↔ ∀ ν ∈ s, g ν ∈ I ^ (r - ν.degree) := by
  have term (ν : Fin n →₀ ℕ) (hν : g ν ∈ I ^ (r - ν.degree)) : φ (g ν) * N ν ∈ J ^ r := by
    have hm := Ideal.mem_map_of_mem φ hν
    rw [Ideal.map_pow] at hm
    have ht := Ideal.mul_mem_mul (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hφ) _ hm)
      (hN ν)
    rw [← pow_add] at ht
    exact Ideal.pow_le_pow_right (by omega) ht
  refine ⟨?_, fun hg => Ideal.sum_mem _ fun ν hν => term ν (hg ν hν)⟩
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs ν hν
    obtain ⟨μ, hμ, hmax⟩ := s.exists_max_image Finsupp.degree ⟨ν, hν⟩
    have hm := nw329_order_coeff I J ψ hψ r _ hs μ
    rw [map_sum, coeff_sum, Finset.sum_eq_single_of_mem μ hμ] at hm
    · rw [map_mul, hcomp, coeff_C_mul, hlead μ μ le_rfl, ite_eq_left rfl, mul_one] at hm
      by_cases he : ν = μ
      · exact he.symm ▸ hm
      apply ih _ (Finset.erase_ssubset hμ) _ ν (Finset.mem_erase.mpr ⟨he, hν⟩)
      rw [Finset.sum_erase_eq_sub hμ]
      exact Ideal.sub_mem _ hs (term μ hm)
    · intro k hk hne
      rw [map_mul, hcomp, coeff_C_mul, hlead k μ (hmax k hk), ite_eq_right hne, mul_zero]

end

section

open scoped TensorProduct
open Masullo.Complete.Globalisation

private theorem nw329_rat {A : Type} [CommRing A] (I : Ideal A) (x : A) :
    Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (Ideal.Quotient.mk I x) = 0 ↔
      ∃ z : ℤ, 0 < z ∧ (z : A) * x ∈ I := by
  let K := A ⧸ I
  let : Algebra K (ℚ ⊗[ℤ] K) := Algebra.TensorProduct.rightAlgebra
  let M := Algebra.algebraMapSubmonoid K (Submonoid.pos ℤ)
  have : IsLocalization M (ℚ ⊗[ℤ] K) := IsLocalization.tensorRight _ _
  refine (IsLocalization.map_eq_zero_iff M (ℚ ⊗[ℤ] K) (Ideal.Quotient.mk I x)).trans ?_
  constructor
  · rintro ⟨⟨_, z, hz, rfl⟩, he⟩
    refine ⟨z, hz, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_intCast]
    exact he
  · rintro ⟨z, hz, he⟩
    refine ⟨⟨_, z, hz, rfl⟩, ?_⟩
    have hm := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [map_mul, map_intCast] at hm
    exact hm

variable {n : ℕ} {R : Type} [CommRing R] [Algebra S R] (V : ToricPresentation n R)
local notation "ι" => (algebraMap P[n] (V.toAmbient.Bf V.J))

private theorem nw329_mem (r : ℕ) (x : P[n]) :
    ι x ∈ V.fractional.F r ↔ ∃ z : ℤ, 0 < z ∧ (z : P[n]) * x ∈ V.a ^ r := by
  cases r with
  | zero => simp [OrderRing.F]; exact ⟨1, one_pos⟩
  | succ k =>
    rw [OrderRing.F, RingHom.mem_ker, V.fractional.tau_coeff ⟨k+1, Nat.succ_pos k⟩]
    exact nw329_rat _ x

private theorem nw329_scale (r : ℕ) (s : P[n]) (hs : s ∈ adamsDenoms P[n])
    (x : V.toAmbient.Bf V.J) :
    ι s * x ∈ V.fractional.F r ↔ x ∈ V.fractional.F r := by
  cases r with
  | zero => simp only [OrderRing.F, Submodule.mem_top]
  | succ k =>
    rw [OrderRing.F, RingHom.mem_ker, RingHom.mem_ker, map_mul, V.fractional.tau_coeff ⟨k+1, Nat.succ_pos k⟩]
    exact (isUnit_toT_adams V (k+1) ⟨s, hs⟩).mul_right_eq_zero

-- One denominator clears the coefficients and all the c_ν on the finite support.
private theorem nw329_clear {d : ℕ} (f : Exps d → V.toAmbient.Bf V.J)
    (s : Finset (Exps d)) :
    ∃ t ∈ adamsDenoms P[n], ∃ g : Exps d → P[n], ∀ ν ∈ s,
      ι t * f ν = ι (algebraMap S P[n] ν.c * g ν) := by
  classical
  choose u hu a ha using fun ν => exists_clear V (f ν)
  let D := fun ν => algebraMap S P[n] (Exps.c ν) * u ν
  refine ⟨∏ ν ∈ s, D ν, Submonoid.prod_mem _ fun ν _ =>
    Submonoid.mul_mem _ (nw329_den ν) (hu ν), fun ν => a ν * ∏ μ ∈ s.erase ν, D μ, ?_⟩
  intro ν hν
  rw [← Finset.mul_prod_erase s D hν]
  simp only [D, map_mul]
  rw [mul_right_comm, mul_assoc _ (ι (u ν)), ha, mul_assoc]

end

section

variable {n m d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (V : ToricPresentation n R) (W : ToricPresentation m R)
local notation "ι" => (algebraMap P[n] (V.toAmbient.Bf V.J))
local notation "κ" => (algebraMap P[m] (W.toAmbient.Bf W.J))

private theorem nw329_poly (φ : P[n] →+* P[m]) (N : Exps d → P[m])
    (r : ℕ) (htri : ∀ (s : Finset (Exps d)) (g : Exps d → P[n]),
      (∑ ν ∈ s, φ (g ν) * N ν) ∈ W.a ^ r ↔ ∀ ν ∈ s, g ν ∈ V.a ^ (r - ν.deg))
    (s : Finset (Exps d)) (g : Exps d → P[n]) :
    κ (∑ ν ∈ s, φ (g ν) * N ν) ∈ W.fractional.F r ↔
      ∀ ν ∈ s, ι (g ν) ∈ V.fractional.F (r - ν.deg) := by
  classical
  constructor
  · intro hs
    obtain ⟨z, hpos, hz⟩ := (nw329_mem W _ _).mp hs
    have he := (htri s (fun ν => (z : P[n]) * g ν)).mp (by
      simpa only [map_mul, map_intCast, Finset.mul_sum, mul_assoc] using hz)
    exact fun ν hν => (nw329_mem V _ _).mpr ⟨z, hpos, he ν hν⟩
  · intro hs
    rw [map_sum]
    apply Ideal.sum_mem
    intro ν hν
    obtain ⟨z, hz, he⟩ := (nw329_mem V _ _).mp (hs ν hν)
    have hm := (htri {ν} (fun μ => (z : P[n]) * g μ)).mpr (by
      intro μ hμ
      rw [Finset.mem_singleton.mp hμ]
      exact he)
    rw [Finset.sum_singleton, map_mul, map_intCast, mul_assoc] at hm
    exact (nw329_mem W _ _).mpr ⟨z, hz, hm⟩

private theorem nw329_filtered (φ : P[n] →+* P[m]) (N : Exps d → P[m])
    (ρ : V.toAmbient.Bf V.J →+* W.toAmbient.Bf W.J)
    (hρ : ∀ x, ρ (ι x) = κ (φ x))
    (hd : ∀ t ∈ adamsDenoms P[n], φ t ∈ adamsDenoms P[m])
    (D : Exps d → W.toAmbient.Bf W.J)
    (hD : ∀ ν, κ (φ (algebraMap S P[n] ν.c)) * D ν = κ (N ν))
    (r : ℕ) (htri : ∀ (s : Finset (Exps d)) (g : Exps d → P[n]),
      (∑ ν ∈ s, φ (g ν) * N ν) ∈ W.a ^ r ↔ ∀ ν ∈ s, g ν ∈ V.a ^ (r - ν.deg))
    (f : Exps d →₀ V.toAmbient.Bf V.J) :
    (f.sum fun ν x => ρ x * D ν) ∈ W.fractional.F r ↔
      ∀ ν, f ν ∈ V.fractional.F (r - ν.deg) := by
  obtain ⟨t, ht, g, hg⟩ := nw329_clear V f f.support
  have he : κ (φ t) * (f.sum fun ν x => ρ x * D ν) =
      κ (∑ ν ∈ f.support, φ (g ν) * N ν) := by
    rw [Finsupp.sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [← hρ, ← mul_assoc, ← map_mul, hg ν hν, hρ, map_mul, map_mul,
      mul_right_comm, hD, mul_comm, map_mul]
  have hs (ν) (hν : ν ∈ f.support) :
      f ν ∈ V.fractional.F (r - ν.deg) ↔ ι (g ν) ∈ V.fractional.F (r - ν.deg) := by
    rw [← nw329_scale V _ t ht, hg ν hν, map_mul, nw329_scale V _ _ (nw329_den ν)]
  rw [← nw329_scale W _ _ (hd t ht), he, nw329_poly V W φ N r htri]
  constructor
  · intro h ν
    by_cases hν : ν ∈ f.support
    · exact (hs ν hν).mpr (h ν hν)
    rw [Finsupp.notMem_support_iff.mp hν]
    exact Ideal.zero_mem _
  · exact fun h ν hν => (hs ν hν).mp (h ν)

end

section

open MvPolynomial ToricPresentation

private theorem nw329_rename {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) :
    (U.blocks a).a ≤ (U.blocks b).a.comap
      (MvPolynomial.rename (blockIndex (e := e) f) (R := S)).toRingHom := by
  let φ := MvPolynomial.rename (blockIndex (e := e) f) (R := S)
  have he : (U.blocks b).ε.comp φ = (U.blocks a).ε := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X]
    exact U.blockIndex_eval f i
  rw [Presentation.a]
  apply sup_le
  · intro x hx
    apply (le_sup_left : (U.blocks b).J ≤ (U.blocks b).a)
    exact (DFunLike.congr_fun he x).trans (RingHom.mem_ker.mp hx)
  · apply Ideal.span_le.mpr
    rintro x (rfl : x = _)
    apply (le_sup_right : Ideal.span {algebraMap S P[(b+1)*e] h} ≤ (U.blocks b).a)
    exact Ideal.mem_span_singleton.mpr (dvd_of_eq (φ.commutes h).symm)

variable (a : ℕ) (c : Fin (a + 1))
local notation "A₀" => P[(a + 1) * e]
local notation "A₁" => P[(a + 1 + 1) * e]
local notation "Z" => MvPolynomial (Fin e) A₀
local notation "φ" => (AlgHom.toRingHom (MvPolynomial.rename (blockIndex (e := e)
  (a := a) (b := a + 1) Fin.castSucc) (R := S)))

-- Substitute Y = X_c + Z and keep all earlier blocks constant in Z.
private def nw329_shift : A₁ →+* Z :=
  eval₂Hom (C.comp C) fun t =>
    let i := (finProdFinEquiv.symm t).2
    Fin.lastCases (motive := fun _ => Z)
      (X i + C (X (finProdFinEquiv (c, i))))
      (fun j => C (X (finProdFinEquiv (j, i)))) (finProdFinEquiv.symm t).1

private theorem nw329_const (x : A₁) (hx : x ∈ (U.blocks (a+1)).a) :
    constantCoeff (nw329_shift a c x) ∈ (U.blocks a).a := by
  let f : Fin (a+1+1) → Fin (a+1) := Fin.lastCases c id
  have he : constantCoeff.comp (nw329_shift (e := e) a c) =
      (MvPolynomial.rename (blockIndex (e := e) f) (R := S)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, nw329_shift, eval₂Hom_C, constantCoeff_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
    · intro i
      obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective i
      refine Fin.lastCases ?_ (fun k => ?_) j <;>
        simp only [RingHom.comp_apply, nw329_shift, eval₂Hom_X', Equiv.symm_apply_apply,
          Fin.lastCases_last, Fin.lastCases_castSucc, map_add, constantCoeff_X, constantCoeff_C,
          zero_add, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, blockIndex, f, id_eq]
  exact (RingHom.congr_fun he x).symm ▸ (nw329_rename U f hx :
    (MvPolynomial.rename (blockIndex (e := e) f) (R := S)).toRingHom x ∈ (U.blocks a).a)

private theorem nw329_comp (x : A₀) : nw329_shift a c (φ x) = C x := by
  have he : (nw329_shift (e := e) a c).comp φ = C := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rename_C, nw329_shift, eval₂Hom_C]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rename_X, nw329_shift, eval₂Hom_X', blockIndex, Equiv.symm_apply_apply,
        Fin.lastCases_castSucc, Prod.mk.eta, Equiv.apply_symm_apply]
  exact RingHom.congr_fun he x

private def nw329_num (ν : Exps e) : A₁ :=
  ∏ i, ∏ l ∈ Finset.range (ν i),
    (X (finProdFinEquiv (Fin.last (a+1), i)) -
      C (Polynomial.X ^ l) * X (finProdFinEquiv (c.castSucc, i)))

private theorem nw329_num_mem (ν : Exps e) :
    nw329_num a c ν ∈ (U.blocks (a+1)).a ^ ν.deg := by
  let J := (U.blocks (a+1)).a
  rw [nw329_num, Exps.deg_def, ← Finset.prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro i _
  rw [← Finset.card_range (ν i), ← Finset.prod_const, Finset.card_range]
  apply Ideal.prod_mem_prod
  intro l _
  let x : A₁ := X (finProdFinEquiv (c.castSucc, i))
  let y : A₁ := X (finProdFinEquiv (Fin.last (a+1), i))
  have hxy : y - x ∈ J := by
    apply (le_sup_left : (U.blocks (a+1)).J ≤ J)
    rw [Presentation.J, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      blocks_eval, map_sub]
    simp only [x, y, blockEval, aeval_X, Equiv.symm_apply_apply, sub_self]
  have hh : (C (Polynomial.X ^ l) - 1 : A₁) ∈ J := by
    apply (le_sup_right : Ideal.span {algebraMap S A₁ h} ≤ J)
    have hd := map_dvd (C : S →+* A₁) (sub_dvd_pow_sub_pow Polynomial.X (1 : S) l)
    rw [one_pow, map_sub _ (Polynomial.X ^ l), map_one] at hd
    exact Ideal.mem_span_singleton.mpr hd
  have he := J.sub_mem hxy (J.mul_mem_right x hh)
  rw [sub_mul, one_mul, sub_sub_sub_cancel_right] at he
  exact he

private theorem nw329_shift_lead (ν μ : Fin e →₀ ℕ) (hle : ν.degree ≤ μ.degree) :
    (nw329_shift a c (nw329_num a c ν)).coeff μ = if ν = μ then 1 else 0 := by
  let x (i : Fin e) : A₀ := X (finProdFinEquiv (c, i))
  have he := nw329_lead (fun i j => x i - C (Polynomial.X ^ j) * x i) ν μ hle
  simp only [nw329_num, map_prod, map_sub, map_mul, nw329_shift, eval₂Hom_X',
    eval₂Hom_C, RingHom.comp_apply, Equiv.symm_apply_apply, Fin.lastCases_last,
    Fin.lastCases_castSucc]
  simp only [map_sub, map_mul, ← add_sub_assoc] at he
  exact he

private theorem nw329_tri (r : ℕ) (s : Finset (Exps e)) (g : Exps e → A₀) :
    (∑ ν ∈ s, φ (g ν) * nw329_num a c ν) ∈ (U.blocks (a+1)).a ^ r ↔
      ∀ ν ∈ s, g ν ∈ (U.blocks a).a ^ (r - ν.deg) := by
  have he (ν : Exps e) : ν.deg = Finsupp.degree (ν : Fin e →₀ ℕ) :=
    (Finsupp.degree_eq_sum _).symm
  simp only [he]
  refine nw329_triangular (U.blocks a).a (U.blocks (a+1)).a φ (nw329_shift a c)
    (nw329_rename U Fin.castSucc) (nw329_const U a c) (nw329_comp a c)
    (fun ν => nw329_num a c ν) ?_ (nw329_shift_lead a c) r g s
  intro ν
  exact (he ν) ▸ nw329_num_mem U a c ν

private theorem nw329_apply
    (p : PresentationMap (U.blocks a).toAmbient (U.blocks a).J
      (U.blocks (a+1)).toAmbient (U.blocks (a+1)).J)
    (hp : p.toRingHom = φ) (r : ℕ) (f : Exps e →₀ BV U a) :
    (f.sum fun ν x => @Mul.mul (BV U (a+1)) _ (ToricPresentation.fractionalMap p x)
      (newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν)) ∈ (U.blocks (a+1)).fractional.F r ↔
      ∀ ν, f ν ∈ (U.blocks a).fractional.F (r - ν.deg) := by
  refine nw329_filtered (U.blocks a) (U.blocks (a+1)) φ (nw329_num a c)
    (ToricPresentation.fractionalMap p) ?_ ?_
    (newtonAt U (a+1) c.castSucc (Fin.last (a+1))) ?_ r (nw329_tri U a c r) f
  · intro x
    rw [← hp]
    exact crysA_fractionalMap_coeff (U := U.blocks a) (V := U.blocks (a+1)) p x
  · intro t ht
    rw [← hp]
    exact p.maps_adamsDenoms ht
  · intro ν
    rw [← hp, p.over]
    have hn := newtonAt_spec U (a+1) c.castSucc (Fin.last (a+1))
      (Fin.castSucc_ne_last c) ν
    simp only [nw329_num, map_prod, map_sub, map_mul]
    exact hn

end

/-! ### Freeness on adding a position

Clear denominators and use the leading monomials to prove independence. For spanning, let
T be the subring of multipliers of the resulting free span. Appending one factor shows that
T contains the new variables. Appending a block of length m shows that T contains
(Y^m − X^m) / Φₘ for every prime power m. Polynomial induction then handles the Frobenius
images of all defining fractions.

To pass to δ-iterates we use that p acts injectively modulo h on the coefficient ring.
Thus if pz and h^k z preserve the span, so does z. Since Φₘ divides a power of h modulo p
for m a power of p, this removes the denominators in the δ-product rule. -/

section

variable {A B : Type} [CommRing A] [CommRing B] {d : ℕ}
    (ρ : A →+* B) (D : Exps d → B)

private def nw342_sum : (Exps d →₀ A) →+ B where
  toFun f := f.sum fun ν x => ρ x * D ν
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => by rw [map_zero, zero_mul])
    (fun _ _ _ => by rw [map_add, add_mul])

private theorem nw342_scale (b : A) (f : Exps d →₀ A) :
    nw342_sum ρ D (b • f) = ρ b * nw342_sum ρ D f := by
  simp only [nw342_sum, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finsupp.sum_smul_index (fun _ => by rw [map_zero, zero_mul]), Finsupp.mul_sum]
  simp only [map_mul, mul_assoc]

open MvPolynomial

private theorem nw342_independent (φ : A →+* B) (ψ : B →+* MvPolynomial (Fin d) A)
    (hcomp : ∀ x, ψ (φ x) = C x) (N : (Fin d →₀ ℕ) → B)
    (hlead : ∀ ν μ : Fin d →₀ ℕ, ν.degree ≤ μ.degree →
      (ψ (N ν)).coeff μ = if ν = μ then 1 else 0)
    (s : Finset (Fin d →₀ ℕ)) (g : (Fin d →₀ ℕ) → A)
    (hz : ∑ ν ∈ s, φ (g ν) * N ν = 0) : ∀ ν ∈ s, g ν = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro ν hν
    obtain ⟨μ, hμ, hmax⟩ := s.exists_max_image Finsupp.degree ⟨ν, hν⟩
    have hm := congrArg (fun z => (ψ z).coeff μ) hz
    rw [map_sum, coeff_sum, Finset.sum_eq_single_of_mem μ hμ, map_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hm
    · rw [map_mul, hcomp, coeff_C_mul, hlead μ μ le_rfl, ite_eq_left rfl, mul_one] at hm
      by_cases he : ν = μ
      · exact he.symm ▸ hm
      apply ih _ (Finset.erase_ssubset hμ) _ ν (Finset.mem_erase.mpr ⟨he, hν⟩)
      rw [Finset.sum_erase_eq_sub hμ, hz, hm, map_zero, zero_mul, sub_zero]
    · intro k hk hne
      rw [map_mul, hcomp, coeff_C_mul, hlead k μ (hmax k hk), ite_eq_right hne, mul_zero]

end

section

variable {n m d : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (V : ToricPresentation n R) (W : ToricPresentation m R)
local notation "ι" => (algebraMap P[n] (V.toAmbient.Bf V.J))
local notation "κ" => (algebraMap P[m] (W.toAmbient.Bf W.J))

private theorem nw342_inj (φ : P[n] →+* P[m]) (N : Exps d → P[m])
    (hi : ∀ (s : Finset (Exps d)) (g : Exps d → P[n]),
      (∑ ν ∈ s, φ (g ν) * N ν) = 0 → ∀ ν ∈ s, g ν = 0)
    (ρ : V.toAmbient.Bf V.J →+* W.toAmbient.Bf W.J)
    (hρ : ∀ x, ρ (ι x) = κ (φ x))
    (D : Exps d → W.toAmbient.Bf W.J)
    (hD : ∀ ν, κ (φ (algebraMap S P[n] ν.c)) * D ν = κ (N ν)) :
    Function.Injective (nw342_sum ρ D) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨t, ht, g, hg⟩ := nw329_clear V f f.support
  have he : κ (φ t) * (f.sum fun ν x => ρ x * D ν) =
      κ (∑ ν ∈ f.support, φ (g ν) * N ν) := by
    rw [Finsupp.sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [← hρ, ← mul_assoc, ← map_mul, hg ν hν, hρ, map_mul, map_mul,
      mul_right_comm, hD, mul_comm, map_mul]
  have hz : ∑ ν ∈ f.support, φ (g ν) * N ν = 0 := by
    apply W.toAmbient.algebraMap_adams_injective
    rw [← (W.toAmbient.multiplication W.J).commutes, ← he]
    have hf' : (f.sum fun ν x => ρ x * D ν) = 0 := hf
    rw [hf', mul_zero, map_zero, map_zero]
  ext ν
  rw [Finsupp.zero_apply]
  by_cases hν : ν ∈ f.support
  · apply nw329_cancel_coeff V.toAmbient V.J _ ht
    dsimp only
    rw [hg ν hν, hi _ _ hz ν hν, mul_zero, map_zero, mul_zero]
  exact Finsupp.notMem_support_iff.mp hν

end


section

variable {A B : Type} [CommRing A] [CommRing B] {d : ℕ}
    (ρ : A →+* B) (D : Exps d → B)

-- The ring of elements whose multiplication preserves the proposed span.
private def nw342_stab (M : AddSubgroup B) : Subring B where
  carrier := {x | ∀ y ∈ M, x * y ∈ M}
  one_mem' y hy := by rw [one_mul]; exact hy
  mul_mem' hx hz y hy := by rw [mul_assoc]; exact hx _ (hz y hy)
  zero_mem' y _ := by rw [zero_mul]; exact M.zero_mem
  add_mem' hx hz y hy := by rw [add_mul]; exact M.add_mem (hx y hy) (hz y hy)
  neg_mem' hx y hy := by rw [neg_mul]; exact M.neg_mem (hx y hy)

local notation "M" => (AddMonoidHom.range (nw342_sum ρ D))
local notation "T" => (nw342_stab M)

private theorem nw342_base (a : A) : ρ a ∈ T := by
  rintro _ ⟨f, rfl⟩
  exact ⟨a • f, nw342_scale ρ D a f⟩

private theorem nw342_term (a : A) (ν : Exps d) : ρ a * D ν ∈ M := by
  refine ⟨Finsupp.single ν a, ?_⟩
  simp only [nw342_sum, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finsupp.sum_single_index (by rw [map_zero, zero_mul])]

private theorem nw342_stable (x : B) (hx : ∀ ν, x * D ν ∈ M) : x ∈ T := by
  rintro _ ⟨f, rfl⟩
  simp only [nw342_sum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum, Finset.mul_sum]
  apply AddSubgroup.sum_mem
  intro ν _
  rw [mul_left_comm]
  exact nw342_base ρ D (f ν) _ (hx ν)

-- The free span is saturated for simultaneous multiplication by p and h.
private theorem nw342_saturate (hi : Function.Injective (nw342_sum ρ D))
    (t : A) (ht : IsLeftRegular t) (ht' : IsLeftRegular (ρ t))
    (p : ℕ) (hp : IsLeftRegular (p : A ⧸ Ideal.span {t}))
    (z : B) (hz : (p : B) * z ∈ M) (hz' : ρ t * z ∈ M) : z ∈ M := by
  obtain ⟨f, hf⟩ := hz
  obtain ⟨g, hg⟩ := hz'
  have he : t • f = (p : A) • g := by
    apply hi
    rw [nw342_scale, nw342_scale, map_natCast, hf, hg, mul_left_comm]
  have hd (ν : Exps d) : t ∣ g ν := by
    have hν := DFunLike.congr_fun he ν
    simp only [Finsupp.smul_apply, smul_eq_mul] at hν
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    apply hp
    dsimp only
    rw [mul_zero, ← map_natCast (Ideal.Quotient.mk _), ← map_mul, ← hν,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  choose u hu using hd
  have hs (ν) (hν : u ν ≠ 0) : ν ∈ g.support := by
    rw [Finsupp.mem_support_iff, hu]
    exact fun hzero => hν (ht (hzero.trans (mul_zero _).symm))
  let k := Finsupp.onFinset g.support u hs
  have hk : t • k = g := by
    ext ν
    exact (hu ν).symm
  refine ⟨k, ht' ?_⟩
  dsimp only
  rw [← nw342_scale, hk, hg]

private theorem nw342_sat_pow (hi : Function.Injective (nw342_sum ρ D))
    (t : A) (ht : IsLeftRegular t) (ht' : IsLeftRegular (ρ t))
    (p : ℕ) (hp : IsLeftRegular (p : A ⧸ Ideal.span {t}))
    (z : B) (hz : (p : B) * z ∈ T) (k : ℕ) (hk : ρ t ^ k * z ∈ T) : z ∈ T := by
  induction k with
  | zero => rwa [pow_zero, one_mul] at hk
  | succ k ih =>
    apply ih
    intro y hy
    apply nw342_saturate ρ D hi t ht ht' p hp
    · rw [← mul_assoc, mul_left_comm, mul_assoc]
      exact (Subring.pow_mem T (nw342_base ρ D t) k) _ (hz y hy)
    · rw [← mul_assoc, ← mul_assoc, ← pow_succ']
      exact hk y hy

end

section

open TauCeti DeltaRing

variable {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] [DeltaRing p A]
    (C T : Subring A)

local notation "F" => (frobenius p A)

-- Denominators removable from the subring T in the presence of a factor p.
private def nw342_good (p : ℕ) [Fact p.Prime] [DeltaRing p A] (C T : Subring A) :
    Submonoid A where
  carrier := {d | ∀ i : ℕ, (frobenius p A ^ i) d ∈ C ⊓ T ∧
    ∀ z : A, (p : A) * z ∈ T → (frobenius p A ^ i) d * z ∈ T → z ∈ T}
  one_mem' i := by rw [map_one]; exact ⟨(C ⊓ T : Subring A).one_mem, fun z _ hz => (one_mul z) ▸ hz⟩
  mul_mem' {a b} ha hb i := by
    rw [map_mul]
    refine ⟨(C ⊓ T : Subring A).mul_mem (ha i).1 (hb i).1, fun z hpz hz => ?_⟩
    apply (hb i).2 _ hpz
    apply (ha i).2
    · rw [mul_left_comm]
      exact T.mul_mem (hb i).1.2 hpz
    · rwa [← mul_assoc]

private theorem nw342_shift_good {d : A} (hd : d ∈ nw342_good p C T) :
    F d ∈ nw342_good p C T := by
  intro i
  have h := hd (i + 1)
  rw [RingHom.coe_pow, Function.iterate_succ_apply, ← RingHom.coe_pow] at h
  exact h

private theorem nw342_delta (hC : C ≤ T) (hδ : ∀ x ∈ C, delta p x ∈ C)
    (hF : ∀ x ∈ C, ∀ i : ℕ, (F ^ i) x ∈ C)
    (y : A) (hy : ∀ i : ℕ, (F ^ i) y ∈ T)
    (d : A) (hd : d ∈ nw342_good p C T) (hdy : d * y ∈ C) :
    (∀ i : ℕ, (F ^ i) (delta p y) ∈ T) ∧
      ∃ t ∈ nw342_good p C T, t * delta p y ∈ C := by
  have hd0 : d ∈ C := (hd 0).1.1
  have he : F d * delta p y = delta p (d * y) - y ^ p * delta p d := by
    rw [delta_mul, frobenius_apply]
    ring
  constructor
  · intro i
    apply (nw342_shift_good C T hd i).2
    · rw [← map_natCast (F ^ i), ← map_mul, ← frobenius_sub_pow, map_sub, map_pow]
      apply T.sub_mem _ (T.pow_mem (hy i) _)
      have hs := hy (i + 1)
      rw [RingHom.coe_pow, Function.iterate_succ_apply, ← RingHom.coe_pow] at hs
      exact hs
    · rw [← map_mul, he, map_sub, map_mul, map_pow]
      exact T.sub_mem (hC (hF _ (hδ _ hdy) i))
        (T.mul_mem (T.pow_mem (hy i) _) (hC (hF _ (hδ _ hd0) i)))
  · refine ⟨d ^ p * F d, mul_mem (pow_mem hd _) (nw342_shift_good C T hd), ?_⟩
    rw [mul_assoc, he, mul_sub, ← mul_assoc _ (y ^ p), ← mul_pow]
    exact C.sub_mem (C.mul_mem (C.pow_mem hd0 _) (hδ _ hdy))
      (C.mul_mem (C.pow_mem hdy _) (hδ _ hd0))

end

section

open TauCeti DeltaRing

variable {n : ℕ} {R : Type} [CommRing R] [Algebra S R] (V : ToricPresentation n R)
    (p : Nat.Primes)

private theorem nw342_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
attribute [local instance] nw342_fact
local notation "E" => (V.toAmbient.Ef V.J p)
local notation "ι" => (algebraMap P[n] E)
local notation "κ" => (algebraMap P[n] (V.toAmbient.Bf V.J))
local notation "σ" => (RingHom.comp κ (algebraMap S P[n]))
local notation "F" => (frobenius p.val E)

private def nw342_phi : P[n] →+* P[n] :=
  V.toAmbient.special.adamsRingHom (n := p.val) p.property.ne_zero

private theorem nw342_phi_eq : ⇑(nw342_phi V p) = V.toAmbient.lambda.adams p.val :=
  V.toAmbient.special.coe_adamsRingHom p.property.ne_zero

private theorem nw342_fcoeff (i : ℕ) (x : P[n]) :
    (F ^ i) (ι x) = ι ((nw342_phi V p ^ i) x) := by
  let := V.toAmbient.deltaRing p
  let := V.toAmbient.localizationDelta p
  have hc : IsDeltaMap p.val ι :=
    (V.toAmbient.localizationCoeff_isDeltaMap p).codRestrict (E).toSubring
      (V.toAmbient.delta_mem_Ef V.J p) (fun z => (E).algebraMap_mem z)
  rw [RingHom.coe_pow, RingHom.coe_pow, nw342_phi_eq]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, ← hc.map_frobenius, V.toAmbient.frobenius_deltaRing,
      Function.iterate_succ_apply' (V.toAmbient.lambda.adams _)]

private theorem nw342_fden (i : ℕ) :
    (F ^ i) (ι (algebraMap S P[n] (qInt p.val))) =
      ι (algebraMap S P[n] (tm (p.val ^ (i+1)))) := by
  rw [nw342_fcoeff, RingHom.coe_pow, nw342_phi_eq, V.toAmbient.adams_iterate_qInt]
  rfl

private theorem nw342_fraction (x : P[n]) (hx : x ∈ V.J) :
    ι (algebraMap S P[n] (qInt p.val)) * V.toAmbient.fractionGenerator V.J p x hx 0 =
      ι (nw342_phi V p x) := by
  let t : V.toAmbient.denoms p := ⟨algebraMap S P[n] (qInt p.val), by
    apply (le_sup_right : Submonoid.closure _ ≤ V.toAmbient.denoms p)
    exact Submonoid.subset_closure ⟨0, rfl⟩⟩
  rw [nw342_phi_eq]
  exact Subtype.ext ((congrArg (algebraMap P[n] (Localization (V.toAmbient.denoms p)) t.val * ·)
    (Localization.mk_eq_mk'_apply (V.toAmbient.lambda.adams p.val x) t)).trans
      (IsLocalization.mk'_spec' _ _ t))

private theorem nw342_power (x : P[n]) (hx : x ∈ V.J) (i : ℕ) :
    σ (tm (p.val ^ (i+1))) *
      V.toAmbient.includeFraction V.J p ((F ^ i) (V.toAmbient.fractionGenerator V.J p x hx 0)) =
      κ ((nw342_phi V p ^ (i+1)) x) := by
  have he := congrArg (F ^ i) (nw342_fraction V p x hx)
  rw [map_mul, nw342_fden, nw342_fcoeff, RingHom.coe_pow (nw342_phi V p),
    ← Function.iterate_succ_apply] at he
  have he' := congrArg (V.toAmbient.includeFraction V.J p) he
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at he'
  rw [RingHom.coe_pow (nw342_phi V p)]
  exact he'

-- Modulo p, a p-power cyclotomic divides a power of h.
private theorem nw342_pair (i : ℕ) :
    ∃ a b : S, a * p.val + b * tm (p.val ^ (i+1)) = h ^ (p.val ^ (i+1)) := by
  let I : Ideal S := Ideal.span {(p.val : S), tm (p.val ^ (i+1))}
  let f := Ideal.Quotient.mk I
  have hp : (p.val : S ⧸ I) = 0 := by
    rw [← map_natCast f, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert _ _)
  apply Ideal.mem_span_pair.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  rcases subsingleton_or_nontrivial (S ⧸ I) with ht | ht
  · exact Subsingleton.elim _ _
  let : CharP (S ⧸ I) p.val := (CharP.charP_iff_prime_eq_zero p.property).mpr hp
  have hd := map_dvd f (Polynomial.cyclotomic.dvd_X_pow_sub_one (p.val ^ (i+1)) ℤ)
  have ht : f (Polynomial.cyclotomic (p.val ^ (i+1)) ℤ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _
      (Set.mem_singleton _)))
  rw [ht, zero_dvd_iff, map_sub, map_pow, map_one] at hd
  rw [map_pow, h, map_sub, map_one, sub_pow_char_pow, one_pow]
  exact hd

variable (T : Subring (V.toAmbient.Bf V.J))

local notation "jE" => (V.toAmbient.includeFraction V.J p)

private theorem nw342_den_good (hc : ∀ x, κ x ∈ T)
    (hs : ∀ z, (p.val : V.toAmbient.Bf V.J) * z ∈ T → ∀ k : ℕ, σ h ^ k * z ∈ T → z ∈ T) :
    ι (algebraMap S P[n] (qInt p.val)) ∈
      nw342_good p.val (RingHom.range ι) (T.comap (jE).toRingHom) := by
  intro i
  rw [nw342_fden]
  refine ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · apply Subring.mem_comap.mpr
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact hc _
  intro z hp ht
  simp only [Subring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
    map_natCast, AlgHom.commutes] at hp ht ⊢
  apply hs _ hp (p.val ^ (i+1))
  obtain ⟨a, b, hab⟩ := nw342_pair p i
  rw [← map_pow, ← hab, map_add, map_mul, map_mul, map_natCast, add_mul, mul_assoc,
    mul_assoc]
  exact T.add_mem (T.mul_mem (hc _) hp) (T.mul_mem (hc _) ht)

private theorem nw342_factor (hc : ∀ x, κ x ∈ T)
    (hs : ∀ z, (p.val : V.toAmbient.Bf V.J) * z ∈ T → ∀ k : ℕ, σ h ^ k * z ∈ T → z ∈ T)
    (x : P[n]) (hx : x ∈ V.J)
    (hw : ∀ i : ℕ, ∃ w ∈ T, σ (tm (p.val ^ (i+1))) * w = κ ((nw342_phi V p ^ (i+1)) x))
    (j : ℕ) : jE (V.toAmbient.fractionGenerator V.J p x hx j) ∈ T := by
  let := V.toAmbient.deltaRing p
  let := V.toAmbient.localizationDelta p
  let C := RingHom.range ι
  let T' := T.comap (jE).toRingHom
  let y := V.toAmbient.fractionGenerator V.J p x hx
  have hcδ : IsDeltaMap p.val ι :=
    (V.toAmbient.localizationCoeff_isDeltaMap p).codRestrict (E).toSubring
      (V.toAmbient.delta_mem_Ef V.J p) (fun z => (E).algebraMap_mem z)
  have hC : C ≤ T' := by
    rintro _ ⟨a, rfl⟩
    rw [Subring.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    exact hc _
  have hδ : ∀ a ∈ C, delta p.val a ∈ C := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, hcδ.map_delta a⟩
  have hF : ∀ a ∈ C, ∀ i : ℕ, (F ^ i) a ∈ C := by
    rintro _ ⟨a, rfl⟩ i
    exact ⟨_, (nw342_fcoeff V p i a).symm⟩
  have hy : (∀ i : ℕ, (F ^ i) (y j) ∈ T') ∧
      ∃ d ∈ nw342_good p.val C T', d * y j ∈ C := by
    induction j with
    | zero =>
      refine ⟨fun i => ?_, _, nw342_den_good V p T hc hs, _, (nw342_fraction V p x hx).symm⟩
      obtain ⟨w, hw', he⟩ := hw i
      have hr := nw329_cancel_coeff V.toAmbient V.J _
        (cyclotomic_mem_adamsDenoms P[n] (Nat.one_lt_pow (Nat.succ_ne_zero i) p.property.one_lt))
      have he' := hr ((nw342_power V p x hx i).trans he.symm)
      exact (Subring.mem_comap).mpr (he'.symm ▸ hw')
    | succ j ih =>
      obtain ⟨hj, d, hd, hdy⟩ := ih
      have he : y (j+1) = delta p.val (y j) :=
        Subtype.ext ((Function.iterate_succ_apply' _ _ _).trans
          (coe_delta_subring (E).toSubring (V.toAmbient.delta_mem_Ef V.J p) (y j)).symm)
      rw [he]
      exact nw342_delta C T' hC hδ hF _ hj d hd hdy
  exact hy.1 0

private theorem nw342_generate (hc : ∀ x, κ x ∈ T)
    (hs : ∀ (p : Nat.Primes) z, (p.val : V.toAmbient.Bf V.J) * z ∈ T →
      ∀ k : ℕ, σ h ^ k * z ∈ T → z ∈ T)
    (hw : ∀ (p : Nat.Primes) (x : P[n]), x ∈ V.J → ∀ i : ℕ,
      ∃ w ∈ T, σ (tm (p.val ^ (i+1))) * w = κ ((nw342_phi V p ^ (i+1)) x))
    (z : V.toAmbient.Bf V.J) : z ∈ T := by
  let μ := V.toAmbient.multiplication V.J
  have hz : μ z ∈ V.toAmbient.primePowerAlgebra V.J := by
    rw [← Ambient.range_multiplication]
    exact ⟨z, rfl⟩
  rw [Ambient.primePowerAlgebra_def] at hz
  have hm : μ z ∈ T.map μ.toRingHom := by
    refine Algebra.adjoin_induction (p := fun b _ => b ∈ T.map μ.toRingHom) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨l, x, hx, i, rfl⟩
      exact ⟨_, nw342_factor V l T hc (hs l) x hx (hw l x hx) i,
        V.toAmbient.multiplication_fractionGenerator V.J l x hx i⟩
    · exact fun a => ⟨_, hc a, μ.commutes a⟩
    · exact fun _ _ _ _ => (T.map μ.toRingHom).add_mem
    · exact fun _ _ _ _ => (T.map μ.toRingHom).mul_mem
  obtain ⟨b, hb, h⟩ := hm
  have he : b = z := V.toAmbient.multiplication_injective V.J h
  exact he ▸ hb

end

section

open scoped Classical

private theorem nw342_c_le (j m : ℕ) :
    cScalar j ∣ ∏ l ∈ (Finset.Icc 2 (j+m)).filter IsPrimePow, tm l ^ (j / l) := by
  classical
  rw [cScalar]
  apply Finset.prod_dvd_prod_of_subset
  intro l hl
  simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
  exact ⟨⟨hl.1.1, by omega⟩, hl.2⟩

private theorem nw342_c_mono (j m : ℕ) : cScalar j ∣ cScalar (j+m) := by
  refine (nw342_c_le j m).trans ?_
  rw [cScalar]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ _ =>
    pow_dvd_pow _ (Nat.div_le_div_right (Nat.le_add_right j m))

private theorem nw342_c_block (j m : ℕ) (hm : IsPrimePow m) :
    cScalar j * tm m ∣ cScalar (j+m) := by
  classical
  let s := (Finset.Icc 2 (j+m)).filter IsPrimePow
  have hin : m ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hm.one_lt, Nat.le_add_left _ _⟩, hm⟩
  refine (mul_dvd_mul (nw342_c_le j m) (dvd_refl (tm m))).trans ?_
  rw [← Finset.prod_ite_eq_of_mem s m tm hin, ← Finset.prod_mul_distrib, cScalar]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun l _ => ?_
  by_cases he : m = l
  · subst l
    rw [ite_eq_left rfl, ← pow_succ, Nat.add_div_right _ (by have := hm.one_lt; omega)]
  rw [ite_eq_right he, mul_one]
  exact pow_dvd_pow _ (Nat.div_le_div_right (Nat.le_add_right j m))

variable {A B : Type} [CommRing A] [CommRing B] {d : ℕ}
    (ρ : A →+* B) (D : Exps d → B) (s : S →+* B) (g : Fin d → ℕ → B)

-- Extending one index by m appends exactly the next m factors.
private theorem nw342_append (ν : Exps d) (i : Fin d) (m : ℕ) (t : S)
    (ht : cScalar (ν i) * t ∣ cScalar (ν i + m)) :
    ∃ μ : Exps d, ν.c * t ∣ μ.c ∧
      (∏ v, ∏ l ∈ Finset.range (μ v), g v l) =
        (∏ v, ∏ l ∈ Finset.range (ν v), g v l) *
          ∏ l ∈ Finset.range m, g i (ν i + l) := by
  let f (v : Fin d) := if v = i then ν i + m else ν v
  let μ : Exps d := Finsupp.equivFunOnFinite.symm f
  have he (v : Fin d) : μ v = f v :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) v
  have hi : μ i = ν i + m := (he i).trans (ite_eq_left rfl)
  have hj (v) (hv : v ≠ i) : μ v = ν v := (he v).trans (ite_eq_right hv)
  refine ⟨μ, ?_, ?_⟩
  · rw [Exps.c_def, Exps.c_def, ← Fintype.prod_ite_eq i (fun _ => t),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun v _ => ?_
    by_cases hv : i = v
    · subst v
      rw [ite_eq_left rfl, hi]
      exact ht
    rw [ite_eq_right hv, mul_one]
    exact dvd_of_eq (congrArg cScalar (hj v (Ne.symm hv)).symm)
  · rw [← Fintype.prod_ite_eq i (fun _ => ∏ l ∈ Finset.range m, g i (ν i + l)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : i = v
    · subst v
      rw [ite_eq_left rfl]
      exact (congrArg (fun k => ∏ l ∈ Finset.range k, g i l) hi).trans
        (Finset.prod_range_add _ _ _)
    rw [ite_eq_right hv, mul_one]
    exact congrArg (fun k => ∏ l ∈ Finset.range k, g v l) (hj v (Ne.symm hv))

private theorem nw342_move (hs : ∀ a, ∃ b, ρ b = s a)
    (hr : ∀ ν : Exps d, IsLeftRegular (s ν.c))
    (hd : ∀ ν : Exps d, s ν.c * D ν = ∏ v, ∏ l ∈ Finset.range (ν v), g v l)
    (ν : Exps d) (i : Fin d) (m : ℕ) (t : S) (ht : cScalar (ν i) * t ∣ cScalar (ν i + m))
    (hreg : IsLeftRegular (s t)) (z : B)
    (hz : s t * z = ∏ l ∈ Finset.range m, g i (ν i + l)) :
    z * D ν ∈ (nw342_sum ρ D).range := by
  obtain ⟨μ, ⟨u, hu⟩, he⟩ := nw342_append g ν i m t ht
  obtain ⟨b, hb⟩ := hs u
  have heq : z * D ν = ρ b * D μ := by
    apply (hr ν).mul hreg
    dsimp only
    rw [hb, mul_comm z, mul_mul_mul_comm, hd, hz, ← he, ← hd, hu,
      map_mul, map_mul, mul_assoc]
  rw [heq]
  exact nw342_term ρ D b μ

end

section

open MvPolynomial

-- A block starting at j gives the same congruence as the first block, by replacing X by q^j X.
private theorem nw342_congr {n m : ℕ} (hm : 0 < m) (x y : P[n]) (j : ℕ) :
    C (tm m) ∣ (∏ l ∈ Finset.range m, (y - C (Polynomial.X ^ (j + l)) * x)) -
      (y ^ m - x ^ m) := by
  have he := nw329_congr hm (C (Polynomial.X ^ j) * x) y 0
  simp only [mul_zero, zero_add, ← mul_assoc, ← map_mul, ← pow_add, add_comm _ j] at he
  have hd : tm m ∣ (Polynomial.X ^ j) ^ m - 1 := by
    rw [← pow_mul, mul_comm j, pow_mul, ← one_pow j (M := S)]
    exact (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ).trans (sub_dvd_pow_sub_pow _ _ j)
  have hb := dvd_mul_of_dvd_left (map_dvd (C : S →+* P[n]) hd) (x ^ m)
  rw [map_sub, map_one, sub_mul, one_mul, map_pow, ← mul_pow] at hb
  have hsub := dvd_sub he hb
  rw [sub_sub, sub_add_sub_cancel] at hsub
  exact hsub

variable {A B : Type} [CommRing A] [CommRing B] {d n : ℕ}
    (ρ : A →+* B) (D : Exps d → B) (κ : P[n] →+* B) (x y : Fin d → P[n])

local notation "σ" => (RingHom.comp κ (C : S →+* P[n]))
local notation "g" => (fun (v : Fin d) (l : ℕ) => κ (y v - C (Polynomial.X ^ l) * x v))
local notation "T" => (nw342_stab (AddMonoidHom.range (nw342_sum ρ D)))

private theorem nw342_variable (hs : ∀ a, ∃ b, ρ b = σ a)
    (hr : ∀ ν : Exps d, IsLeftRegular (σ ν.c))
    (hd : ∀ ν : Exps d, σ ν.c * D ν = ∏ v, ∏ l ∈ Finset.range (ν v), g v l)
    (i : Fin d) (hx : κ (x i) ∈ T) : κ (y i) ∈ T := by
  apply nw342_stable
  intro ν
  have ht : cScalar (ν i) * 1 ∣ cScalar (ν i + 1) := by
    rw [mul_one]
    exact nw342_c_mono _ _
  have hm := nw342_move ρ D σ g hs hr hd ν i 1 1 ht
    (by rw [map_one]; exact isUnit_one.isRegular.left) (g i (ν i))
    (by rw [map_one, one_mul, Finset.prod_range_one, add_zero])
  obtain ⟨b, hb⟩ := hs (Polynomial.X ^ ν i)
  have hD := nw342_term ρ D 1 ν
  rw [map_one, one_mul] at hD
  have hz := (nw342_sum ρ D).range.add_mem hm (nw342_base ρ D b _ (hx _ hD))
  dsimp only at hz
  rw [hb, RingHom.comp_apply, map_sub, map_mul, sub_mul, mul_assoc, sub_add_cancel] at hz
  exact hz

private theorem nw342_divided (hs : ∀ a, ∃ b, ρ b = σ a)
    (hr : ∀ ν : Exps d, IsLeftRegular (σ ν.c))
    (hd : ∀ ν : Exps d, σ ν.c * D ν = ∏ v, ∏ l ∈ Finset.range (ν v), g v l)
    (hc : ∀ a, κ a ∈ T) (i : Fin d) (m : ℕ) (hm : IsPrimePow m)
    (ht : IsLeftRegular (σ (tm m))) (w : B) (hw : σ (tm m) * w = κ (y i ^ m - x i ^ m)) :
    w ∈ T := by
  apply nw342_stable
  intro ν
  obtain ⟨a, ha⟩ := nw342_congr (by have := hm.one_lt; omega : 0 < m) (x i) (y i) (ν i)
  have he : σ (tm m) * (w + κ a) = ∏ l ∈ Finset.range m, g i (ν i + l) := by
    rw [mul_add, hw, RingHom.comp_apply, ← map_mul, ← ha, ← map_add, add_sub_cancel,
      map_prod]
  have hz := nw342_move ρ D σ g hs hr hd ν i m _ (nw342_c_block _ _ hm) ht _ he
  have hD := nw342_term ρ D 1 ν
  rw [map_one, one_mul] at hD
  have hu := (nw342_sum ρ D).range.sub_mem hz (hc a _ hD)
  rw [add_mul, add_sub_cancel_right] at hu
  exact hu

end

section

open MvPolynomial

variable {n m : ℕ} {R B : Type} [CommRing R] [Algebra S R] [CommRing B]
    (V : ToricPresentation n R) (W : ToricPresentation m R)

-- Lift a polynomial to the earlier positions, keeping the error divisible by t
-- with quotient in the multiplier ring.
private theorem nw342_lift (φ : P[n] →+* P[m]) (hφ : ∀ s, φ (C s) = C s)
    (f : P[m] →+* B) (T : Subring B) (hf : ∀ x, f x ∈ T) (t : B)
    (hv : ∀ i : Fin m, ∃ a : P[n], V.ε a = W.ε (X i) ∧
      ∃ w ∈ T, f (X i) = f (φ a) + t * w) (x : P[m]) :
    ∃ a : P[n], V.ε a = W.ε x ∧ ∃ w ∈ T, f x = f (φ a) + t * w := by
  induction x using MvPolynomial.induction_on with
  | C s =>
    refine ⟨C s, (V.ε.commutes s).trans (W.ε.commutes s).symm, 0, T.zero_mem, ?_⟩
    rw [hφ, mul_zero, add_zero]
  | add x y hx hy =>
    obtain ⟨a, ha, u, hu, hxu⟩ := hx
    obtain ⟨b, hb, v, hv, hyv⟩ := hy
    refine ⟨a + b, by rw [map_add, ha, hb, map_add], u + v, T.add_mem hu hv, ?_⟩
    rw [map_add, hxu, hyv, map_add, map_add, mul_add, add_add_add_comm]
  | mul_X x i hx =>
    obtain ⟨a, ha, u, hu, hxu⟩ := hx
    obtain ⟨b, hb, v, hv, hyv⟩ := hv i
    refine ⟨a * b, by rw [map_mul, ha, hb, map_mul], u * f (X i) + f (φ a) * v,
      T.add_mem (T.mul_mem hu (hf _)) (T.mul_mem (hf _) hv), ?_⟩
    rw [map_mul, hxu, hyv, map_mul, map_mul]
    ring

private theorem nw342_phi_X (p : Nat.Primes) (j : ℕ) (i : Fin m) :
    (nw342_phi W p ^ j) (X i) = X i ^ (p.val ^ j) := by
  rw [RingHom.coe_pow, nw342_phi_eq]
  induction j with
  | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← nw342_phi_eq, map_pow, nw342_phi_eq,
      W.toric p i, ← pow_mul, ← pow_succ']

variable (q : PresentationMap V.toAmbient V.J W.toAmbient W.J)
    (ρ : V.toAmbient.Bf V.J →+* W.toAmbient.Bf W.J)
local notation "ι" => (algebraMap P[n] (V.toAmbient.Bf V.J))
local notation "κ" => (algebraMap P[m] (W.toAmbient.Bf W.J))
local notation "σ" => (RingHom.comp κ (algebraMap S P[m]))

private theorem nw342_equation (hρ : ∀ x, ρ (ι x) = κ (q.toRingHom x))
    (T : Subring (W.toAmbient.Bf W.J)) (hT : ∀ b, ρ b ∈ T) (hc : ∀ b, κ b ∈ T)
    (p : Nat.Primes) (j : ℕ)
    (hv : ∀ i : Fin m, ∃ a : P[n], V.ε a = W.ε (X i) ∧
      ∃ w ∈ T, κ ((nw342_phi W p ^ (j+1)) (X i)) =
        κ ((nw342_phi W p ^ (j+1)) (q.toRingHom a)) + σ (tm (p.val ^ (j+1))) * w)
    (x : P[m]) (hx : x ∈ W.J) :
    ∃ w ∈ T, σ (tm (p.val ^ (j+1))) * w = κ ((nw342_phi W p ^ (j+1)) x) := by
  obtain ⟨a, ha, w, hw, he⟩ := nw342_lift V W q.toRingHom q.over
    (RingHom.comp κ (nw342_phi W p ^ (j+1))) T (fun _ => hc _) (σ (tm (p.val ^ (j+1)))) hv x
  have ha' : a ∈ V.J := RingHom.mem_ker.mpr (ha.trans (RingHom.mem_ker.mp hx))
  have hf : Function.Semiconj q.toRingHom (V.toAmbient.lambda.adams p.val)
      (W.toAmbient.lambda.adams p.val) := q.toPreLambdaHom.map_adams p.val
  have hq : q.toRingHom ((nw342_phi V p ^ (j+1)) a) = (nw342_phi W p ^ (j+1)) (q.toRingHom a) := by
    rw [RingHom.coe_pow, RingHom.coe_pow, nw342_phi_eq, nw342_phi_eq]
    exact hf.iterate_right _ _
  have hm := congrArg ρ (nw342_power V p a ha' j)
  rw [map_mul, RingHom.comp_apply, hρ, q.over, hρ, hq] at hm
  obtain ⟨u, hu⟩ : ∃ u, σ (tm (p.val ^ (j+1))) * ρ u =
      κ ((nw342_phi W p ^ (j+1)) (q.toRingHom a)) := ⟨_, hm⟩
  refine ⟨_, T.add_mem (hT u) hw, ?_⟩
  rw [mul_add, hu]
  exact he.symm

variable {d : ℕ} (D : Exps d → W.toAmbient.Bf W.J) (x y : Fin d → Fin m)

local notation "T" => (nw342_stab (AddMonoidHom.range (nw342_sum ρ D)))
local notation "g" => (fun (v : Fin d) (l : ℕ) =>
  κ (X (y v) - C (Polynomial.X ^ l) * X (x v)))

private theorem nw342_sat (hρ : ∀ x, ρ (ι x) = κ (q.toRingHom x))
    (hi : Function.Injective (nw342_sum ρ D)) (p : Nat.Primes) (z : W.toAmbient.Bf W.J)
    (hz : (p.val : W.toAmbient.Bf W.J) * z ∈ T) (k : ℕ) (hk : σ h ^ k * z ∈ T) : z ∈ T := by
  let t := ι (algebraMap S P[n] h)
  have he : ρ t = σ h := (hρ _).trans (congrArg κ (q.over h))
  have poly : ∃ r : ℕ, Nonempty (MvPolynomial (Fin r) S ≃ₐ[S] P[n]) :=
    ⟨n, ⟨AlgEquiv.refl⟩⟩
  obtain ⟨E⟩ := local_integral_fiber V.toPresentation poly
  obtain ⟨f, hf, _⟩ := local_integral_fiber_embedding V.toPresentation poly
  have ht : IsAddTorsionFree (V.toAmbient.Bf V.J ⧸ Ideal.span {t}) := by
    rw [← pow_one (Ideal.span {t})]
    exact nw329_tf (f.comp E.toRingHom) (hf.comp E.injective)
  refine nw342_sat_pow ρ D hi t (local_h_regular_B V.toPresentation poly) ?_
    p.val ?_ z hz k (by rwa [he])
  · rw [he]
    exact local_h_regular_B W.toPresentation ⟨m, ⟨AlgEquiv.refl⟩⟩
  · intro a b hab
    apply eq_of_nsmul_eq_nsmul_of_addCommute p.property.ne_zero (AddCommute.all a b)
    simp only [nsmul_eq_mul]
    exact hab

private theorem nw342_coords (hs : ∀ a, ∃ b, ρ b = σ a)
    (hr : ∀ ν : Exps d, IsLeftRegular (σ ν.c))
    (hd : ∀ ν : Exps d, σ ν.c * D ν = ∏ v, ∏ l ∈ Finset.range (ν v), g v l)
    (hc : ∀ b, κ b ∈ T) (v : Fin d) (hv : W.ε (X (y v)) = W.ε (X (x v)))
    (p : Nat.Primes) (j : ℕ) :
    ∃ w ∈ T, κ ((nw342_phi W p ^ (j+1)) (X (y v))) =
      κ ((nw342_phi W p ^ (j+1)) (X (x v))) + σ (tm (p.val ^ (j+1))) * w := by
  have hm : IsPrimePow (p.val ^ (j+1)) :=
    (isPrimePow_nat_iff _).mpr ⟨p.val, j+1, p.property, Nat.succ_pos _, rfl⟩
  have hxy : X (y v) - X (x v) ∈ W.J := by
    apply RingHom.mem_ker.mpr
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, hv, sub_self]
  obtain ⟨w, hw⟩ := nw329_prime W _ _ hxy _ hm
  have ht : IsLeftRegular (σ (tm (p.val ^ (j+1)))) :=
    nw329_cancel_coeff W.toAmbient W.J _ (cyclotomic_mem_adamsDenoms P[m] hm.one_lt)
  refine ⟨w, nw342_divided ρ D κ (fun i => X (x i)) (fun i => X (y i))
    hs hr hd hc v _ hm ht w hw.symm, ?_⟩
  rw [nw342_phi_X, nw342_phi_X, ← hw, map_sub, add_sub_cancel]

private theorem nw342_surj (hρ : ∀ x, ρ (ι x) = κ (q.toRingHom x))
    (hi : Function.Injective (nw342_sum ρ D))
    (hr : ∀ ν : Exps d, IsLeftRegular (σ ν.c))
    (hd : ∀ ν : Exps d, σ ν.c * D ν = ∏ v, ∏ l ∈ Finset.range (ν v), g v l)
    (hx : ∀ v, ∃ a : P[n], q.toRingHom a = X (x v))
    (hv : ∀ i : Fin m, ∃ a : P[n], V.ε a = W.ε (X i) ∧
      (q.toRingHom a = X i ∨ ∃ v, y v = i ∧ q.toRingHom a = X (x v)))
    (hxy : ∀ v, W.ε (X (y v)) = W.ε (X (x v))) :
    Function.Surjective (nw342_sum ρ D) := by
  have hs (a : S) : ∃ b, ρ b = σ a := ⟨_, (hρ _).trans (congrArg κ (q.over a))⟩
  have ho (a) : κ (q.toRingHom a) ∈ T := by
    rw [← hρ]
    exact nw342_base _ _ _
  have hX (i) : κ (X i) ∈ T := by
    obtain ⟨a, _, he | ⟨v, rfl, _⟩⟩ := hv i
    · rw [← he]; exact ho _
    obtain ⟨b, hb⟩ := hx v
    apply nw342_variable ρ D κ (fun i => X (x i)) (fun i => X (y i)) hs hr hd v
    rw [← hb]
    exact ho _
  have hc (b) : κ b ∈ T := by
    induction b using MvPolynomial.induction_on with
    | C s => exact (congrArg κ (q.over s)) ▸ ho (algebraMap S P[n] s)
    | add a b ha hb => rw [map_add]; exact Subring.add_mem T ha hb
    | mul_X a i ha => rw [map_mul]; exact Subring.mul_mem T ha (hX i)
  have hw (p : Nat.Primes) (b) (hb : b ∈ W.J) (j : ℕ) :
      ∃ w ∈ T, σ (tm (p.val ^ (j+1))) * w = κ ((nw342_phi W p ^ (j+1)) b) := by
    apply nw342_equation V W q ρ hρ T (nw342_base ρ D) hc p j _ b hb
    intro i
    obtain ⟨a, ha, he⟩ := hv i
    refine ⟨a, ha, ?_⟩
    rcases he with he | ⟨v, rfl, he⟩
    · exact ⟨0, Subring.zero_mem T, by rw [he, mul_zero, add_zero]⟩
    rw [he]
    exact nw342_coords V W ρ D x y hs hr hd hc v (hxy v) p j
  intro z
  have hz := nw342_generate W T hc (nw342_sat V W q ρ D hρ hi) hw z
  have h0 := nw342_term ρ D 1 0
  have he := hd 0
  simp only [Exps.c_zero, map_one, one_mul, Exps.zero_apply, Finset.range_zero,
    Finset.prod_empty, Finset.prod_const_one] at he
  rw [map_one, one_mul, he] at h0
  exact (mul_one z) ▸ hz 1 h0

end

section

open MvPolynomial ToricPresentation

variable (a : ℕ) (c : Fin (a + 1))
local notation "φ" => (AlgHom.toRingHom (MvPolynomial.rename (blockIndex (e := e)
  (a := a) (b := a + 1) Fin.castSucc) (R := S)))
local notation "D" => (newtonAt U (a+1) c.castSucc (Fin.last (a+1)))

private theorem nw342_block_inj
    (q : PresentationMap (U.blocks a).toAmbient (U.blocks a).J
      (U.blocks (a+1)).toAmbient (U.blocks (a+1)).J)
    (hq : q.toRingHom = φ) :
    Function.Injective (nw342_sum (ToricPresentation.fractionalMap q) D) := by
  refine nw342_inj (U.blocks a) (U.blocks (a+1)) φ (nw329_num a c) ?_
    (ToricPresentation.fractionalMap q) ?_ D ?_
  · exact nw342_independent φ (nw329_shift a c) (nw329_comp a c)
      (fun ν => nw329_num a c ν) (nw329_shift_lead a c)
  · intro x
    rw [← hq]
    exact crysA_fractionalMap_coeff (U := U.blocks a) (V := U.blocks (a+1)) q x
  · intro ν
    rw [← hq, q.over]
    simp only [nw329_num, map_prod, map_sub, map_mul]
    exact newtonAt_spec U (a+1) c.castSucc (Fin.last (a+1)) (Fin.castSucc_ne_last c) ν

private theorem nw342_blocks
    (q : PresentationMap (U.blocks a).toAmbient (U.blocks a).J
      (U.blocks (a+1)).toAmbient (U.blocks (a+1)).J)
    (hq : q.toRingHom = φ) :
    Function.Bijective (nw342_sum (ToricPresentation.fractionalMap q) D) := by
  have hi := nw342_block_inj U a c q hq
  have hX (j : Fin (a+1)) (v : Fin e) :
      q.toRingHom (X (finProdFinEquiv (j, v))) = X (finProdFinEquiv (j.castSucc, v)) := by
    simp only [hq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, blockIndex,
      Equiv.symm_apply_apply]
  have he (j : Fin (a+1)) (k : Fin (a+1+1)) (v : Fin e) :
      (U.blocks a).ε (X (finProdFinEquiv (j, v))) =
        (U.blocks (a+1)).ε (X (finProdFinEquiv (k, v))) := by
    simp only [blocks_eval, blockEval, aeval_X, Equiv.symm_apply_apply]
  refine ⟨hi, nw342_surj (U.blocks a) (U.blocks (a+1)) q (ToricPresentation.fractionalMap q)
    D (fun i => finProdFinEquiv (c.castSucc, i))
    (fun i => finProdFinEquiv (Fin.last (a+1), i))
    (crysA_fractionalMap_coeff (U := U.blocks a) (V := U.blocks (a+1)) q) hi
    (nw329_reg U (a+1)) ?_ ?_ ?_ ?_⟩
  · intro ν
    simp only [map_sub, map_mul]
    exact newtonAt_spec U (a+1) c.castSucc (Fin.last (a+1)) (Fin.castSucc_ne_last c) ν
  · exact fun v => ⟨_, hX c v⟩
  · intro i
    obtain ⟨⟨k, v⟩, rfl⟩ := finProdFinEquiv.surjective i
    refine Fin.lastCases ?_ (fun j => ?_) k
    · exact ⟨_, he c _ v, Or.inr ⟨v, rfl, hX c v⟩⟩
    · exact ⟨_, he j _ v, Or.inl (hX j v)⟩
  · exact fun v => (he c _ v).symm.trans (he c _ v)

end

/-- Paper: Complete Lemma I.2.2.2.1, equation (I.2.2.2.3), p. 58. The elements
`N_ν(X, Y)` form a basis of the divided diagonal `B^1_V` over `B^0_V` (through the first
position): `B^1_V = ⊕_ν B^0_V N_ν`. -/
theorem newton_basis : Function.Bijective (newtonSum U) := by
  refine nw342_blocks U 0 0 (exists_posMap U 1 0).choose ?_
  rw [(exists_posMap U 1 0).choose_spec]
  have he : posLabels (e := e) 1 0 =
      ToricPresentation.blockIndex (a := 0) (b := 1) Fin.castSucc := by
    funext i
    have hz : (finProdFinEquiv.symm i).1 = (0 : Fin (0+1)) := by omega
    rw [posLabels, ToricPresentation.blockIndex, hz]
    rfl
  rw [he]

/-- Paper: Complete Lemma I.2.2.2.1, equation (I.2.2.2.3), p. 58. The filtration:
`F^r B^1_V = ⊕_ν F^{r−|ν|} B^0_V N_ν`, where `F^i B^0_V = B^0_V` for `i ≤ 0`
(natural subtraction and `F^0 = ⊤`). -/
theorem newton_filtration (r : ℕ) (f : Exps e →₀ (BV U 0)) :
    newtonSum U f ∈ (U.blocks 1).fractional.F r ↔
      ∀ ν, f ν ∈ (U.blocks 0).fractional.F (r - ν.deg) := by
  refine nw329_apply U 0 0 (exists_posMap U 1 0).choose ?_ r f
  rw [(exists_posMap U 1 0).choose_spec]
  have he : posLabels (e := e) 1 0 =
      ToricPresentation.blockIndex (a := 0) (b := 1) Fin.castSucc := by
    funext i
    have hz : (finProdFinEquiv.symm i).1 = (0 : Fin (0+1)) := by omega
    rw [posLabels, ToricPresentation.blockIndex, hz]
    rfl
  rw [he]

/-- The substitution of variable labels that includes the first `a + 1` positions into
the first `a + 1` of `a + 2` positions. -/
@[expose] def initLabels {e : ℕ} (a : ℕ) : Fin ((a + 1) * e) → Fin ((a + 1 + 1) * e) :=
  fun t => finProdFinEquiv ((finProdFinEquiv.symm t).1.castSucc, (finProdFinEquiv.symm t).2)

/-- Paper: Complete Lemma I.2.2.2.1, p. 58. The inclusion of the first `a + 1` positions extends
to a map of presentations. -/
theorem exists_initMap (a : ℕ) :
    ∃ g : PresentationMap (U.blocks a).toAmbient (U.blocks a).J
        (U.blocks (a + 1)).toAmbient (U.blocks (a + 1)).J,
      g.toRingHom = (MvPolynomial.rename (initLabels (e := e) a) (R := S)).toRingHom := by
  refine ToricPresentation.exists_rename (U := U.blocks a) (U.blocks (a + 1))
    (initLabels (e := e) a) ?_
  intro i
  rw [ToricPresentation.blocks_eval, ToricPresentation.blocks_eval]
  simp only [ToricPresentation.blockEval, MvPolynomial.aeval_X, initLabels,
    Equiv.symm_apply_apply]

/-- Paper: Complete Lemma I.2.2.2.1, p. 58. The ring map `B^a_V → B^{a+1}_V` including the first
`a + 1` positions. -/
@[expose] def initMap (a : ℕ) : BV U a →+* BV U (a + 1) :=
  ToricPresentation.fractionalMap (exists_initMap U a).choose

/-- Paper: Complete Lemma I.2.2.2.1, p. 58. "The same formulas hold on adding a position to any
simplex. We can take the differences from any one of the preceding positions": `B^{a+1}_V` is
free over `B^a_V` (through the first `a + 1` positions) on the `N_ν(X_c, X_{a+1})`, for any
preceding position `c`. -/
theorem newton_basis_last (a : ℕ) (c : Fin (a + 1)) :
    Function.Bijective (fun f : Exps e →₀ BV U a =>
      f.sum fun ν x => initMap U a x * newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν) := by
  exact nw342_blocks U a c (exists_initMap U a).choose (exists_initMap U a).choose_spec

/-- Paper: Complete Lemma I.2.2.2.1, p. 58. The filtration formula for an added last position,
with the differences taken from any preceding position `c`. -/
theorem newton_filtration_last (a : ℕ) (c : Fin (a + 1)) (r : ℕ) (f : Exps e →₀ BV U a) :
    (f.sum fun ν x => initMap U a x * newtonAt U (a + 1) c.castSucc (Fin.last (a + 1)) ν) ∈
      (U.blocks (a + 1)).fractional.F r ↔
      ∀ ν, f ν ∈ (U.blocks a).fractional.F (r - ν.deg) := by
  exact nw329_apply U a c (exists_initMap U a).choose (exists_initMap U a).choose_spec r f

end Blocks

end Masullo.Complete.Crystals
