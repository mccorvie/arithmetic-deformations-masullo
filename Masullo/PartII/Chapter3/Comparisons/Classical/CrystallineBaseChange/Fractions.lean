module

public import Masullo.PartII.Chapter1.Adams.Fractions
public import TauCeti.RingTheory.DeltaRing.Basic
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob
import Masullo.PartII.Chapter3.PrimewiseComparison.Toric
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Pow

/-! Complete II.3.8.2.5, p. 208. Maps out of the completed Adams envelope.
The fractions map to every p-complete δ-ring without p-torsion on which
the Frobenius image of the residue ideal is divisible by p. No finite list
of equations is needed. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineChange

open TauCeti DeltaRing

universe u v t
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (N : Normalization G)
    {P : Type v} [CommRing P] [Algebra A P] (L : LambdaAlgebra G P) (K : Ideal P)
    (p : Nat.Primes) [Fact p.val.Prime]
    {T : Type t} [CommRing T] [DeltaRing p.val T]

local notation "Lp(" l ")" => Localization (Normalization.primeDenoms N P l)
local notation "La" => Localization (Normalization.allDenoms N P)
local notation "F" => Normalization.fractions N L K
local notation "pT" => Ideal.span {(p.val : T)}

section Denominators

variable (f : P →+* T)

theorem frob_adams (hf : ∀ x, f (canonicalDelta L.lambda p x) = delta p.val (f x)) (x : P) :
    f (L.lambda.adams p.val x) = DeltaRing.frobenius p.val T (f x) := by
  rw [adams_eq_pow_add_delta L.lambda L.special, map_add, map_pow, map_mul, map_natCast, hf,
    frobenius_apply]

theorem adams_base (n : ℕ) (a : A) :
    L.lambda.adams n (algebraMap A P a) = algebraMap A P (G.lambda.adams n a) := by
  simp only [PreLambdaStructure.adams_eq_aeval_lambdaAdamsPoly]
  rw [← RingHom.toIntAlgHom_coe, MvPolynomial.comp_aeval_apply]
  simp only [RingHom.toIntAlgHom_coe, L.map_lambda]

private theorem frob_phi (hf : ∀ x, f (canonicalDelta L.lambda p x) = delta p.val (f x)) (a : A) :
    f (algebraMap A P (G.phi p a)) = DeltaRing.frobenius p.val T (f (algebraMap A P a)) := by
  rw [← frob_adams L p f hf, adams_base, GlobalPrism.phi, G.special.coe_adamsRingHom]

/-- Every p-denominator is a unit multiple of p on a crystalline target. -/
private theorem denom_associated (hf : ∀ x, f (canonicalDelta L.lambda p x) = delta p.val (f x))
    (hd : ∃ v : T, IsUnit v ∧ f (algebraMap A P (N.d p)) = p.val * v) (j : ℕ) :
    ∃ v : T, IsUnit v ∧ f (algebraMap A P (N.denom p j)) = p.val * v := by
  induction j with
  | zero => exact hd
  | succ j ih =>
    obtain ⟨v, hv, h⟩ := ih
    refine ⟨DeltaRing.frobenius p.val T v, hv.map _, ?_⟩
    rw [Normalization.denom, Function.iterate_succ_apply', frob_phi L p f hf]
    change DeltaRing.frobenius p.val T (f (algebraMap A P (N.denom p j))) = _
    rw [h, map_mul, map_natCast]

private theorem denom_mod (l : Nat.Primes) (j : ℕ) : N.denom l j - (l.val : A) ∈ G.I := by
  rw [Normalization.denom]
  induction j with
  | zero => exact Ideal.Quotient.eq.mp ((N.residue l).trans (map_natCast _ _).symm)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := Ideal.map_le_iff_le_comap.mp (N.adams_I l.val l.property.ne_zero) ih
    rw [Ideal.mem_comap] at h
    change G.phi l ((G.phi l)^[k] (N.d l) - (l.val : A)) ∈ G.I at h
    rwa [map_sub, map_natCast] at h

variable [IsAdicComplete (Ideal.span {(p.val : T)}) T]

/-- The denominators away from p are units on a target where I is
topologically nilpotent for the p-adic topology. -/
private theorem denom_unit (n : ℕ) (hI : (G.I.map (algebraMap A P)).map f ^ n ≤ pT)
    (l : Nat.Primes) (hl : l ≠ p) (j : ℕ) : IsUnit (f (algebraMap A P (N.denom l j))) := by
  have hj : (G.I.map (algebraMap A P)).map f ≤ Ring.jacobson T := by
    have h : pT ≤ Ring.jacobson T :=
      IsAdicComplete.le_jacobson _
    intro x hx
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
    intro m hm
    have : m.IsMaximal := hm
    exact this.isPrime.mem_of_pow_mem n
      (Ring.jacobson_le_of_isMaximal m (h (hI (Ideal.pow_mem_pow hx n))))
  have hu : IsUnit (l.val : T) := primeToUnit (p := p.val) l.val
    ((Nat.coprime_primes p.property l.property).mpr fun h => hl (Subtype.ext h.symm))
  have hm := hj (Ideal.mem_map_of_mem f (Ideal.mem_map_of_mem (algebraMap A P) (denom_mod N l j)))
  rw [map_sub, map_natCast, map_sub, map_natCast] at hm
  by_contra h
  obtain ⟨m, hm', hx⟩ := exists_max_ideal_of_mem_nonunits h
  have := m.sub_mem hx (Ring.jacobson_le_of_isMaximal m hm)
  rw [sub_sub_cancel] at this
  exact hm'.ne_top (Ideal.eq_top_of_isUnit_mem _ this hu)

end Denominators

section Lift

variable [IsAdicComplete (Ideal.span {(p.val : T)}) T]

local notation "Q" => Localization.Away (p.val : T)
local notation "i" => algebraMap T (Localization.Away (p.val : T))

private theorem away_injective
    (hr : IsLeftRegular (p.val : T)) : Function.Injective (i) := by
  apply IsLocalization.injective (M := Submonoid.powers (p.val : T))
  exact Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp
    (isLeftRegular_iff_isRegular.mp hr))

private theorem away_unit : IsUnit (p.val : Q) := by
  rw [← map_natCast (i)]
  exact IsLocalization.Away.algebraMap_isUnit _

omit [Fact p.val.Prime] [DeltaRing p.val T] [IsAdicComplete pT T] in
private theorem denoms_le (U : Submonoid P) (hz : ∀ k : ℤ, k ≠ 0 → (k : P) ∈ U)
    (h : ∀ l j, algebraMap A P (N.denom l j) ∈ U) : N.allDenoms P ≤ U := by
  rw [Normalization.allDenoms, Submonoid.map_le_iff_le_comap, Normalization.denoms]
  refine sup_le ?_ (Submonoid.closure_le.mpr ?_)
  · rintro _ ⟨k, hk, rfl⟩
    change algebraMap A P (Int.castRingHom A k) ∈ U
    rw [eq_intCast, map_intCast]
    exact hz k (nonZeroDivisors.ne_zero hk)
  · rintro _ ⟨⟨l, j⟩, rfl⟩
    exact h l j

/-- All denominators are regular on the target and units after inverting p. -/
private theorem denoms_unit
    (f : P →+* T) (hf : ∀ x, f (canonicalDelta L.lambda p x) = delta p.val (f x))
    (hd : ∃ v : T, IsUnit v ∧ f (algebraMap A P (N.d p)) = p.val * v) (n : ℕ)
    (hI : (G.I.map (algebraMap A P)).map f ^ n ≤ Ideal.span {(p.val : T)}) (s : N.allDenoms P) : IsUnit ((i) (f s.val)) := by
  have hp := away_unit p (T := T)
  have h := denoms_le N ((IsUnit.submonoid Q).comap ((i).comp f).toMonoidHom) ?_ ?_
  · exact h s.property
  · intro k hk
    change IsUnit ((i) (f (k : P)))
    rw [map_intCast, map_intCast]
    have hu : IsUnit ((k.natAbs : ℕ) : Q) := by
      obtain ⟨e, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hk) p.val
        p.property.ne_one
      rw [he, Nat.cast_mul, Nat.cast_pow]
      refine (hp.pow e).mul ?_
      have := (primeToUnit (R := T) (p := p.val) m ((Nat.Prime.coprime_iff_not_dvd p.property).mpr hm)).map (i)
      rwa [map_natCast] at this
    rcases Int.natAbs_eq k with h | h
    · rw [h, Int.cast_natCast]; exact hu
    · rw [h, Int.cast_neg, Int.cast_natCast]; exact hu.neg
  · intro l j
    change IsUnit ((i) (f (algebraMap A P (N.denom l j))))
    by_cases hl : l = p
    · subst hl
      obtain ⟨v, hv, h⟩ := denom_associated N L l f hf hd j
      rw [h, map_mul, map_natCast]
      exact hp.mul (hv.map _)
    · exact (denom_unit N p f n hI l hl j).map _

private theorem local_frob_alg (x : P) :
    letI := N.localizedDelta L p
    DeltaRing.frobenius p.val Lp(p) (algebraMap P _ x) = algebraMap P _ (L.lambda.adams p.val x) := by
  let := N.localizedDelta L p
  rw [frobenius_apply]
  exact ((N.existsUnique_localizedDelta L p).exists.choose_spec x).symm

/-- The fractions with denominators d_ℓ map to T. This uses only the
divisibility of φ_p on the given ideal, not regularity of its equations. -/
theorem fractions_lift
    (hr : IsLeftRegular (p.val : T)) (f : P →+* T)
    (hf : ∀ x, f (canonicalDelta L.lambda p x) = delta p.val (f x))
    (hd : ∃ v : T, IsUnit v ∧ f (algebraMap A P (N.d p)) = p.val * v) (n : ℕ)
    (hI : (G.I.map (algebraMap A P)).map f ^ n ≤ Ideal.span {(p.val : T)})
    (hK : ∀ x ∈ K, (p.val : T) ∣ f (L.lambda.adams p.val x)) : ∃ g : F →+* T, g.comp (algebraMap P F) = f := by
  let l : La →+* Q := IsLocalization.lift (M := N.allDenoms P) (g := (i).comp f)
    (fun s => denoms_unit N L p f hf hd n hI s)
  have hl (x : P) : l (algebraMap P La x) = (i) (f x) := IsLocalization.lift_eq _ _
  have hinc (q : Nat.Primes) (x : P) : N.includeLocalization q (algebraMap P Lp(q) x) =
      algebraMap P La x := IsLocalization.map_eq (g := RingHom.id P) (N.primeDenoms_le q) x
  have hi := away_injective p hr
  let S : Subalgebra P La :=
    { (i).range.comap l with algebraMap_mem' := fun x => ⟨f x, (hl x).symm⟩ }
  have hS : F ≤ S := by
    rw [Normalization.fractions]
    refine Algebra.adjoin_le ?_
    rintro _ hy
    obtain ⟨q, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    let k := l.comp (N.includeLocalization (P := P) q)
    have hk (x : P) : k (algebraMap P Lp(q) x) = (i) (f x) := (congrArg l (hinc q x)).trans (hl x)
    change k z ∈ (i).range
    by_cases hq : p = q
    · subst hq
      let := N.localizedDelta L p
      -- extend Frobenius to the ring with p inverted
      let φ : Q →+* Q := IsLocalization.map Q (M := Submonoid.powers (p.val : T))
        (T := Submonoid.powers (p.val : T)) (DeltaRing.frobenius p.val T)
        (Submonoid.powers_le.mpr (by
          rw [Submonoid.mem_comap, map_natCast]; exact Submonoid.mem_powers _))
      have hφ (x : T) : φ ((i) x) = (i) (DeltaRing.frobenius p.val T x) := IsLocalization.map_eq _ x
      have hc : φ.comp k = k.comp (DeltaRing.frobenius p.val Lp(p)) := by
        apply IsLocalization.ringHom_ext (N.primeDenoms P p)
        apply RingHom.ext
        intro x
        simp only [RingHom.comp_apply]
        rw [hk, hφ, local_frob_alg, hk, frob_adams L p f hf]
      let S' : Subalgebra P Lp(p) :=
        { (i).range.comap k with algebraMap_mem' := fun x => ⟨f x, (hk x).symm⟩ }
      have hmem : N.primeFractions L K p ≤ S' := by
        rw [Normalization.primeFractions]
        refine sInf_le ⟨fun x hx => ?_, fun y hy => ?_⟩
        · obtain ⟨v, hv, h⟩ := hd
          obtain ⟨c, hc'⟩ := hK x hx
          obtain ⟨v', hv'⟩ := hv.exists_right_inv
          refine ⟨v' * c, ?_⟩
          have he : algebraMap P Lp(p) (algebraMap A P (N.d p)) * N.fraction L p x =
              algebraMap P Lp(p) (L.lambda.adams p.val x) := by
            rw [Normalization.fraction, Localization.mk_eq_mk']
            exact IsLocalization.mk'_spec' Lp(p) _ _
          have he' := congrArg k he
          rw [map_mul, hk, hk, h, hc', map_mul, map_mul, map_natCast, mul_assoc] at he'
          have he'' := (away_unit p (T := T)).mul_left_cancel he'
          have hvi : (i) v' * (i) v = 1 := by rw [← map_mul, mul_comm, hv', map_one]
          rw [map_mul, ← he'', ← mul_assoc, hvi, one_mul]
        · obtain ⟨x, hx⟩ := hy
          refine ⟨delta p.val x, ?_⟩
          apply (away_unit p (T := T)).mul_left_cancel
          have h1 := RingHom.congr_fun hc y
          simp only [RingHom.comp_apply] at h1
          rw [← hx, hφ, frobenius_apply, frobenius_apply, map_add, map_add, map_mul, map_mul,
            map_pow, map_pow, map_natCast, map_natCast, ← hx] at h1
          exact add_left_cancel h1
      exact hmem hz
    · have hu (s : N.primeDenoms P q) : IsUnit (f s.val) := by
        have : N.primeDenoms P q ≤ (IsUnit.submonoid T).comap f.toMonoidHom := by
          rw [Normalization.primeDenoms]
          refine sup_le (Submonoid.powers_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
          · change IsUnit (f (q.val : P))
            rw [map_natCast]
            exact primeToUnit (p := p.val) q.val
              ((Nat.coprime_primes p.property q.property).mpr fun h => hq (Subtype.ext h))
          · rintro _ ⟨j, rfl⟩
            exact denom_unit N p f n hI q (Ne.symm hq) j
        exact this s.property
      let m : Lp(q) →+* T := IsLocalization.lift (M := N.primeDenoms P q) hu
      have hm : k = (i).comp m := by
        apply IsLocalization.ringHom_ext (N.primeDenoms P q)
        apply RingHom.ext
        intro x
        simp only [RingHom.comp_apply]
        rw [hk]
        exact congrArg (i) (IsLocalization.lift_eq hu x).symm
      rw [hm]
      exact ⟨m z, rfl⟩
  let e := RingEquiv.ofBijective (i).rangeRestrict
    ⟨fun x y h => hi (congrArg Subtype.val h), (i).rangeRestrict_surjective⟩
  let g₀ : F →+* (i).range := (l.comp (F).val.toRingHom).codRestrict _ (fun z => hS z.property)
  refine ⟨e.symm.toRingHom.comp g₀, RingHom.ext fun x => ?_⟩
  change e.symm (g₀ (algebraMap P F x)) = f x
  rw [RingEquiv.symm_apply_eq]
  exact Subtype.ext (hl x)

omit [Fact p.val.Prime] [DeltaRing p.val T] [IsAdicComplete (Ideal.span {(p.val : T)}) T] in
/-- Maps out of the fractions agree if they agree on polynomials and the
denominators act regularly on the target. -/
private theorem fractions_ext {g h : F →+* T}
    (he : g.comp (algebraMap P F) = h.comp (algebraMap P F))
    (hu : ∀ s : N.allDenoms P, IsLeftRegular (h (algebraMap P F s.val))) : g = h := by
  ext x
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj (N.allDenoms P) (x : La)
  have hx : x * algebraMap P F s.val = algebraMap P F b := Subtype.ext hb
  apply hu s
  change h (algebraMap P F s.val) * g x = h (algebraMap P F s.val) * h x
  have h1 := congrArg g hx
  have h2 := congrArg h hx
  rw [map_mul, show g (algebraMap P F s.val) = h (algebraMap P F s.val) from
    RingHom.congr_fun he s.val, show g (algebraMap P F b) = h (algebraMap P F b) from
    RingHom.congr_fun he b] at h1
  rw [map_mul] at h2
  rw [mul_comm, h1, mul_comm, h2]

local notation "E" => Normalization.envelope N L K
local notation "Hp" => Ideal.map (algebraMap P E)
  (Ideal.map (algebraMap A P) (Ideal.span {(p.val : A)} ⊔ G.I))
local notation "Ep" => AdicCompletion Hp E

omit [Fact p.val.Prime] [DeltaRing p.val T] in
/-- The sum of (p) and a topologically nilpotent ideal defines the same
complete topology. -/
theorem joint_complete {I : Ideal T} (n : ℕ) (h : I ^ n ≤ Ideal.span {(p.val : T)}) :
    IsAdicComplete (Ideal.span {(p.val : T)} ⊔ I) T := by
  let J := Ideal.span {(p.val : T)}
  let q := Ideal.Quotient.mk J
  apply IsAdicComplete.of_pow_le_of_pow_le (I := J) (k := n) (l := 1)
  · have hm : ((J ⊔ I) ^ n).map q ≤ ⊥ := by
      rw [Ideal.map_pow, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, ← Ideal.map_pow]
      exact (Ideal.map_mono h).trans (Ideal.map_quotient_self J).le
    exact fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp
      (Ideal.mem_bot.mp (hm (Ideal.mem_map_of_mem q hx)))
  · rw [pow_one]
    exact le_sup_left

/-- Maps out of the completed envelope which agree on polynomials and have
the coefficients of f are equal. The polynomial values can differ from f. -/
theorem envelope_ext
    (hr : IsLeftRegular (p.val : T)) (f : P →+* T)
    (hf : ∀ x, f (canonicalDelta L.lambda p x) = delta p.val (f x))
    (hd : ∃ v : T, IsUnit v ∧ f (algebraMap A P (N.d p)) = p.val * v) (n : ℕ)
    (hI : (G.I.map (algebraMap A P)).map f ^ n ≤ Ideal.span {(p.val : T)}) (hfg : G.I.FG) {g h : Ep →+* T}
    (hb : ∀ a : A, h (algebraMap E Ep (algebraMap P E (algebraMap A P a))) = f (algebraMap A P a))
    (he : ∀ x : P, g (algebraMap E Ep (algebraMap P E x)) = h (algebraMap E Ep (algebraMap P E x))) :
    g = h := by
  let I' := (G.I.map (algebraMap A P)).map f
  let J := Ideal.span {(p.val : T)} ⊔ I'
  have hJ : IsAdicComplete J T := joint_complete p n hI
  let IF := N.fractionIdeal L K
  have hIF : IF.FG := Ideal.FG.map (Ideal.FG.map hfg _) _
  have hH : (Hp).FG := Ideal.FG.map (Ideal.FG.map ((Submodule.fg_span_singleton _).sup hfg) _) _
  let i₁ : F →+* E := algebraMap F (AdicCompletion IF F)
  have hi₁ (x : P) : i₁ (algebraMap P F x) = algebraMap P E x :=
    (RingHom.congr_fun (IsScalarTower.algebraMap_eq P F (AdicCompletion IF F)) x).symm
  have hI' (k : P →+* T) (hk : ∀ a, k (algebraMap A P a) = f (algebraMap A P a)) :
      (G.I.map (algebraMap A P)).map k = I' := by
    have e : k.comp (algebraMap A P) = f.comp (algebraMap A P) := RingHom.ext hk
    rw [Ideal.map_map, e, ← Ideal.map_map]
  have cont₁ (k : F →+* T) (hk : ∀ a, k (algebraMap P F (algebraMap A P a)) = f (algebraMap A P a)) :
      IF.map k ≤ J := by
    change (Ideal.map _ _).map k ≤ J
    rw [Ideal.map_map, hI' _ hk]
    exact le_sup_right
  have cont₂ (k : E →+* T) (hk : ∀ a, k (algebraMap P E (algebraMap A P a)) = f (algebraMap A P a)) :
      (Hp).map k ≤ J := by
    rw [Ideal.map_map, Ideal.map_sup, Ideal.map_sup, hI' _ hk, Ideal.map_span, Set.image_singleton,
      map_natCast, Ideal.map_span, Set.image_singleton, map_natCast]
  have hb' (a : A) : g (algebraMap E Ep (algebraMap P E (algebraMap A P a))) = f (algebraMap A P a) :=
    (he _).trans (hb a)
  have hE : g.comp (algebraMap E Ep) = h.comp (algebraMap E Ep) := by
    apply AdicCompletion.ringHom_ext (I := IF) (J := J) hIF
    · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le
        (cont₁ ((g.comp (algebraMap E Ep)).comp i₁) fun a =>
          (congrArg (g.comp (algebraMap E Ep)) (hi₁ _)).trans (hb' a)))
    · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le
        (cont₁ ((h.comp (algebraMap E Ep)).comp i₁) fun a =>
          (congrArg (h.comp (algebraMap E Ep)) (hi₁ _)).trans (hb a)))
    · change (g.comp (algebraMap E Ep)).comp i₁ = (h.comp (algebraMap E Ep)).comp i₁
      refine fractions_ext N L K (RingHom.ext fun x => ?_) fun s => ?_
      · exact (congrArg (g.comp (algebraMap E Ep)) (hi₁ x)).trans ((he x).trans
          (congrArg (h.comp (algebraMap E Ep)) (hi₁ x)).symm)
      · obtain ⟨d, hd', hs⟩ := s.property
        have hv : ((h.comp (algebraMap E Ep)).comp i₁) (algebraMap P F s.val) = f s.val := by
          refine (congrArg (h.comp (algebraMap E Ep)) (hi₁ s.val)).trans ?_
          rw [← hs]
          exact hb d
        rw [hv]
        intro x y hxy
        apply away_injective p hr
        apply (denoms_unit N L p f hf hd n hI s).mul_left_cancel
        rw [← map_mul, ← map_mul]
        exact congrArg (i) hxy
  apply AdicCompletion.ringHom_ext (J := J) hH
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le (cont₂ (g.comp (algebraMap E Ep)) hb'))
  · exact Ideal.map_le_iff_le_comap.mp ((Ideal.map_map _ _).trans_le (cont₂ (h.comp (algebraMap E Ep)) hb))
  · exact hE

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The joint completion of
the Adams envelope maps uniquely to every p-complete, p-torsion-free
δ-ring on which I is topologically nilpotent, d_p is associated to p, and
the Frobenius image of K is divisible by p. -/
theorem envelope_lift_existsUnique
    (hr : IsLeftRegular (p.val : T)) (f : P →+* T)
    (hf : ∀ x, f (canonicalDelta L.lambda p x) = delta p.val (f x))
    (hd : ∃ v : T, IsUnit v ∧ f (algebraMap A P (N.d p)) = p.val * v) (n : ℕ)
    (hI : (G.I.map (algebraMap A P)).map f ^ n ≤ Ideal.span {(p.val : T)})
    (hK : ∀ x ∈ K, (p.val : T) ∣ f (L.lambda.adams p.val x)) (hfg : G.I.FG) :
    ∃! g : Ep →+* T, g.comp ((algebraMap E Ep).comp (algebraMap P E)) = f := by
  let I' := (G.I.map (algebraMap A P)).map f
  let J := Ideal.span {(p.val : T)} ⊔ I'
  have hJ : IsAdicComplete J T := joint_complete p n hI
  let IF := N.fractionIdeal L K
  have hIF : IF.FG := Ideal.FG.map (Ideal.FG.map hfg _) _
  have hH : (Hp).FG := Ideal.FG.map (Ideal.FG.map ((Submodule.fg_span_singleton _).sup hfg) _) _
  have cont₁ (k : F →+* T) (hk : k.comp (algebraMap P F) = f) : IF.map k ≤ J := by
    change (Ideal.map _ _).map k ≤ J
    rw [Ideal.map_map, hk]
    exact le_sup_right
  have cont₂ (k : E →+* T) (hk : k.comp (algebraMap P E) = f) : (Hp).map k ≤ J := by
    rw [Ideal.map_map, hk, Ideal.map_sup, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      map_natCast, Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨g, hg⟩ := fractions_lift N L K p hr f hf hd n hI hK
  let i₁ : F →+* E := algebraMap F (AdicCompletion IF F)
  have hi₁ : i₁.comp (algebraMap P F) = algebraMap P E :=
    (IsScalarTower.algebraMap_eq P F (AdicCompletion IF F)).symm
  let g₁ : E →+* T := AdicCompletion.liftOfComplete g (cont₁ g hg)
  have hg₁ : g₁.comp i₁ = g := RingHom.ext (AdicCompletion.liftOfComplete_algebraMap g _)
  have hgP : g₁.comp (algebraMap P E) = f := by rw [← hi₁, ← RingHom.comp_assoc, hg₁, hg]
  let g₂ : Ep →+* T := AdicCompletion.liftOfComplete g₁ (cont₂ g₁ hgP)
  have hg₂ : g₂.comp (algebraMap E Ep) = g₁ :=
    RingHom.ext (AdicCompletion.liftOfComplete_algebraMap g₁ _)
  refine ⟨g₂, by change g₂.comp _ = f; rw [← RingHom.comp_assoc, hg₂, hgP], fun h hh => ?_⟩
  have h₂ (x : P) : g₂ (algebraMap E Ep (algebraMap P E x)) = f x :=
    (RingHom.congr_fun hg₂ _).trans (RingHom.congr_fun hgP x)
  exact envelope_ext N L K p hr f hf hd n hI hfg (fun a => h₂ _)
    (fun x => (RingHom.congr_fun hh x).trans (h₂ x).symm)

end Lift

end Masullo.ADIV.PrimeComparison.CrystallineChange
