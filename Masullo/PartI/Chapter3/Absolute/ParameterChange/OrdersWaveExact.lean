module

public import Masullo.PartI.Chapter1.Completion.FactorialCompletionLimit
public import Masullo.PartI.Chapter1.Completion.FactorialCompletionSpecial
public import Masullo.AppendixA.CanonicalFunctor.GraphOperations

/-! The substitutions in Complete Lemma I.3.5.2.1 on the fractional tensor product,
its finite mixed quotients, and the finite quotients of its factorial completion. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.Parameter

open CategoryTheory
open scoped nonZeroDivisors
local notation "S" => Polynomial ℤ
local notation "P[" ι "]" => MvPolynomial ι S
local notation "P₀[" ι "]" => MvPolynomial ι ℤ
local notation "const" => MvPolynomial.map (Polynomial.C : ℤ →+* S)

universe u v
variable {ι κ : Type u} {R R' : Type v} [CommRing R] [Algebra S R]
  [CommRing R'] [Algebra S R']
variable (U : Presentation P[ι] R) (V : Presentation P[κ] R')

local notation "B(" U ")" => Ambient.Bf (Presentation.toAmbient U) (Presentation.J U)
local notation "iB(" t "," U ")" => algebraMap (MvPolynomial t S) (B(U))
local notation "c(" t "," U ")" => RingHom.comp (iB(t,U)) (MvPolynomial.C (R := S))
local notation "I(" U "," r "," m ")" => Presentation.factorialG U r ⊔ Ideal.span {parameter (B(U)) ^ (m : ℕ)}
local notation "Q(" U "," r "," m ")" => (B(U) ⧸ I(U,r,m))

/-- Paper: Complete Lemma I.3.5.2.1, p. 99. The scalar denominators of clause (ii).
For negative b, the Laurent q-integer differs from the positive geometric sum by
a sign and a power of q, which are already units after inverting q. -/
@[expose] def substitutionDenominators (b : ℤ) : Submonoid S :=
  Submonoid.closure
    ({Polynomial.X, Polynomial.C b} ∪
      Set.range (fun j : ℕ => (qInt b.natAbs).comp (Polynomial.X ^ (j + 1))))

/-- The polynomial generators of the denominator monoid impose precisely
invertibility of b and of the printed Laurent q-integers once q is a unit. -/
theorem substitutionDenominators_iff {T : Type*} [CommRing T] (b : ℤ)
    (f : S →+* T) (q : Tˣ) (hq : (q : T) = f Polynomial.X) :
    (∀ s : substitutionDenominators b, IsUnit (f s)) ↔
      IsUnit (b : T) ∧ ∀ j : ℕ+, IsUnit (Masullo.ADI.Scholze.qIntOp b (q ^ (j : ℕ))) := by
  let qIntOp := @Masullo.ADI.Scholze.qIntOp T _
  have heval (n j : ℕ) :
      f ((qInt n).comp (Polynomial.X ^ j)) = ∑ i ∈ Finset.range n, (((q ^ j) ^ i : Tˣ) : T) := by
    rw [qInt_eq_sum, Polynomial.sum_comp, map_sum]
    simp only [Polynomial.pow_comp, Polynomial.X_comp, map_pow, Units.val_pow_eq_pow_val, hq]
  have hassoc (j : ℕ) :
      IsUnit (f ((qInt b.natAbs).comp (Polynomial.X ^ j))) ↔ IsUnit (qIntOp b (q ^ j)) := by
    rw [heval]
    cases b with
    | ofNat n =>
      simp only [Int.natAbs_natCast, qIntOp, Masullo.ADI.Scholze.qIntOp, Int.ofNat_eq_natCast,
        Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    | negSucc n =>
      let u := q ^ j
      have hn : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      have hneg : qIntOp (Int.negSucc n) u =
          -((u ^ (-(n + 1 : ℕ) : ℤ) : Tˣ) : T) * ∑ i ∈ Finset.range (n + 1), ((u ^ i : Tˣ) : T) := by
        change Masullo.ADI.Scholze.qIntOp (-((n + 1 : ℕ) : ℤ)) u = _
        rw [Masullo.ADI.Scholze.qIntOp, ite_eq_right hn, neg_neg, Int.toNat_natCast, neg_mul, Finset.mul_sum]
        congr 1
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [← Units.val_mul, ← zpow_natCast u i, ← zpow_add]
        congr 2
        omega
      change IsUnit (∑ i ∈ Finset.range (n + 1), ((u ^ i : Tˣ) : T)) ↔ IsUnit (qIntOp (Int.negSucc n) u)
      rw [hneg]
      exact ⟨fun hs => (Units.isUnit _).neg.mul hs, isUnit_of_mul_isUnit_right⟩
  have hC : f (Polynomial.C b) = b := eq_intCast (f.comp Polynomial.C) b
  constructor
  · intro hu
    refine ⟨hC ▸ hu ⟨_, Submonoid.subset_closure (Or.inl (by simp))⟩, fun j => ?_⟩
    have hj : (j : ℕ) - 1 + 1 = j := Nat.sub_add_cancel j.property
    apply (hassoc _).mp
    exact hu ⟨_, Submonoid.subset_closure (Or.inr ⟨(j : ℕ) - 1, by
      change (qInt b.natAbs).comp (Polynomial.X ^ ((j : ℕ) - 1 + 1)) =
        (qInt b.natAbs).comp (Polynomial.X ^ (j : ℕ))
      rw [hj]⟩)⟩
  · rintro ⟨hu, hJ⟩ ⟨s, hs⟩
    change IsUnit (f s)
    induction hs using Submonoid.closure_induction with
    | one => rw [map_one]; exact isUnit_one
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
    | mem x hx =>
      rcases hx with hx | ⟨n, rfl⟩
      · rcases hx with hx | hx
        · rw [Set.mem_singleton_iff.mp hx, ← hq]; exact q.isUnit
        · rwa [Set.mem_singleton_iff.mp hx, hC]
      · exact (hassoc (n + 1)).mpr (hJ ⟨n + 1, Nat.succ_pos n⟩)

local notation "N(" t "," U "," b ")" => Submonoid.map (c(t,U)) (substitutionDenominators b)
local notation "L(" t "," U "," b ")" => Localization (N(t,U,b))
local notation "loc(" t "," U "," b ")" => algebraMap (B(U)) (L(t,U,b))

/-- The factorial system used here has the rational order ideals Gᵣ on the
uncompleted tensor product. Its limit is the printed D_H(P,J). -/
theorem factorialGSystem_eq_envelopeGSystem : U.factorialGSystem = U.envelopeGSystem := by
  unfold Presentation.factorialGSystem Presentation.envelopeGSystem
  congr 1
  funext n
  cases n with
  | zero => exact U.envelopeG_zero.symm
  | succ n =>
    have hτ := U.envelopeTau_unique (n + 1) (U.factorialOrderProjection ⟨n + 1, n.succ_pos⟩)
      (U.factorialOrderProjection_coeff ⟨n + 1, n.succ_pos⟩)
    simp only [Presentation.factorialG, Presentation.envelopeG, Presentation.envelopeF, hτ]
    rfl

section Localization

private theorem sw344_13_domain_B : IsDomain (B(U)) := by
  have hD : adamsDenoms P[ι] ≤ nonZeroDivisors P[ι] := by
    rw [adamsDenoms_def, Submonoid.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (MvPolynomial.C_ne_zero.mpr
      (Polynomial.cyclotomic.monic i ℤ).ne_zero)
  let := IsLocalization.isDomain_localization hD
  exact (U.toAmbient.multiplication_injective U.J).isDomain (U.toAmbient.multiplication U.J)

private theorem sw344_13_injective_coeff : Function.Injective (iB(ι,U)) := by
  intro x y hxy
  apply U.toAmbient.algebraMap_adams_injective
  rw [← (U.toAmbient.multiplication U.J).commutes x, ← (U.toAmbient.multiplication U.J).commutes y, hxy]

private theorem sw344_13_cyclotomic_at_one (i : ℕ) (hi : 1 < i) :
    (Polynomial.cyclotomic i ℤ).eval 1 ≠ 0 := by
  rcases Nat.lt_or_ge 2 i with h2 | h2
  · exact (Polynomial.cyclotomic_pos h2 (1 : ℤ)).ne'
  · obtain rfl : i = 2 := le_antisymm h2 hi
    rw [Polynomial.cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    decide

private theorem sw344_13_denominator_value (f : P[ι] →+* ℚ)
    (hq : f (MvPolynomial.C Polynomial.X) = 1) (d : adamsDenoms P[ι]) : f d ≠ 0 := by
  have hs : f.comp MvPolynomial.C = (Int.castRingHom ℚ).comp (Polynomial.evalRingHom 1) :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) (hq.trans (by simp))
  obtain ⟨s, hs'⟩ := d
  change f s ≠ 0
  rw [adamsDenoms_def] at hs'
  induction hs' using Submonoid.closure_induction with
  | one => rw [map_one]; exact one_ne_zero
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_ne_zero hx hy
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact (RingHom.congr_fun hs (Polynomial.cyclotomic i ℤ)).trans_ne
      (Int.cast_ne_zero.mpr (sw344_13_cyclotomic_at_one i hi))

private theorem sw344_13_eval_denominators (b : ℤ) (hb : b ≠ 0) (s : substitutionDenominators b) :
    s.val.eval 1 ≠ 0 := by
  obtain ⟨a, ha⟩ := s
  change a.eval (1 : ℤ) ≠ 0
  induction ha using Submonoid.closure_induction with
  | one => rw [Polynomial.eval_one]; exact one_ne_zero
  | mul a c _ _ ha hc => rw [Polynomial.eval_mul]; exact mul_ne_zero ha hc
  | mem a ha =>
    rcases ha with ha | ⟨j, rfl⟩
    · rcases ha with ha | ha
      · simpa only [Set.mem_singleton_iff.mp ha, Polynomial.eval_X] using (one_ne_zero : (1 : ℤ) ≠ 0)
      · simpa only [Set.mem_singleton_iff.mp ha, Polynomial.eval_C] using hb
    · rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow, qInt_eq_sum]
      change Polynomial.evalRingHom (1 : ℤ) (∑ i ∈ Finset.range b.natAbs, Polynomial.X ^ i) ≠ 0
      simp only [map_sum, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hb)

private theorem sw344_13_regular_denominators (b : ℤ) (hb : b ≠ 0) :
    N(ι,U,b) ≤ nonZeroDivisors (B(U)) := by
  let := sw344_13_domain_B U
  rintro _ ⟨s, hs, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  rw [← map_zero (iB(ι,U)), RingHom.comp_apply]
  apply (sw344_13_injective_coeff U).ne
  apply MvPolynomial.C_ne_zero.mpr
  exact fun hz => (sw344_13_eval_denominators b hb ⟨s, hs⟩) (by change s.eval 1 = 0; rw [hz, Polynomial.eval_zero])


private theorem sw344_13_localized_at_one (b : ℤ) (hb : b ≠ 0) :
    ∃ e : L(ι,U,b) →+* ℚ, e (loc(ι,U,b) (c(ι,U) Polynomial.X)) = 1 := by
  let evalQ := (Int.castRingHom ℚ).comp (Polynomial.evalRingHom (1 : ℤ))
  let evalP : P[ι] →+* ℚ := MvPolynomial.eval₂Hom evalQ (fun _ => 0)
  have hc (s : S) : evalP (MvPolynomial.C s) = evalQ s := MvPolynomial.eval₂Hom_C _ _ _
  have hq : evalP (MvPolynomial.C Polynomial.X) = 1 := by
    rw [hc]
    exact (congrArg (Int.castRingHom ℚ) (Polynomial.eval_X : Polynomial.eval (1 : ℤ) Polynomial.X = 1)).trans
      (map_one _)
  let eA : Localization (adamsDenoms P[ι]) →+* ℚ :=
    IsLocalization.lift (g := evalP) (fun d => (sw344_13_denominator_value evalP hq d).isUnit)
  let eB : B(U) →+* ℚ := eA.comp (U.toAmbient.multiplication U.J).toRingHom
  have hB (s : S) : eB (c(ι,U) s) = evalQ s := by
    change eA (U.toAmbient.multiplication U.J (iB(ι,U) (MvPolynomial.C s))) = evalQ s
    rw [AlgHom.commutes, IsLocalization.lift_eq]
    exact hc s
  have hN (x : N(ι,U,b)) : IsUnit (eB x) := by
    obtain ⟨_, s, hs, rfl⟩ := x
    rw [hB]
    exact (Int.cast_ne_zero.mpr (sw344_13_eval_denominators b hb ⟨s, hs⟩) : evalQ s ≠ 0).isUnit
  refine ⟨IsLocalization.lift hN, ?_⟩
  rw [IsLocalization.lift_eq, hB]
  exact (hc Polynomial.X).symm.trans hq

private theorem sw344_13_localized_ext (b b' : ℤ) (hb' : b' ≠ 0)
    (f k : L(ι,U,b) →+* L(κ,V,b'))
    (htest : ∃ e : L(κ,V,b') →+* ℚ, e (f (loc(ι,U,b) (c(ι,U) Polynomial.X))) = 1)
    (he : (f.comp (loc(ι,U,b))).comp (iB(ι,U)) = (k.comp (loc(ι,U,b))).comp (iB(ι,U))) :
    f = k := by
  let := sw344_13_domain_B V
  let := IsLocalization.isDomain_localization (sw344_13_regular_denominators V b' hb')
  apply IsLocalization.ringHom_ext (N(ι,U,b))
  apply RingHom.ext
  intro x
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (adamsDenoms P[ι]) (U.toAmbient.multiplication U.J x)
  have hclear : iB(ι,U) d * x = iB(ι,U) a := by
    apply U.toAmbient.multiplication_injective U.J
    rw [map_mul, AlgHom.commutes, AlgHom.commutes, mul_comm]
    exact hd
  let F := f.comp (loc(ι,U,b))
  let K := k.comp (loc(ι,U,b))
  have hreg : F (iB(ι,U) d) ≠ 0 := by
    obtain ⟨e, hq⟩ := htest
    intro hz
    apply sw344_13_denominator_value ((e.comp F).comp (iB(ι,U))) hq d
    change e (F (iB(ι,U) d)) = 0
    rw [hz, map_zero]
  apply mul_left_cancel₀ hreg
  change F (iB(ι,U) d) * F x = F (iB(ι,U) d) * K x
  rw [show F (iB(ι,U) d) = K (iB(ι,U) d) from RingHom.congr_fun he d]
  have h1 := congrArg F hclear
  have h2 := congrArg K hclear
  rw [map_mul] at h1 h2
  rw [show F (iB(ι,U) d) = K (iB(ι,U) d) from RingHom.congr_fun he d,
    show F (iB(ι,U) a) = K (iB(ι,U) a) from RingHom.congr_fun he a] at h1
  exact h1.trans h2.symm

end Localization

section ExactFractions
namespace ExactChange

open TauCeti CategoryTheory.Limits

-- Work over the precise scalar localization. For checking identities involving δ
-- we embed each localized factor into the ring with all scalars nonzero at one inverted.
private def largeScalars : Submonoid S :=
  (nonZeroDivisors ℤ).comap (Polynomial.evalRingHom 1)

section
variable (b : ℤ)
local notation "c" => algebraMap S P[ι]
local notation "M" => Submonoid.map c (substitutionDenominators b)
local notation "LP" => Localization M
local notation "j" => algebraMap P[ι] LP
local notation "large" => Submonoid.map c largeScalars

private theorem regular_large : large ≤ nonZeroDivisors P[ι] := by
  rintro _ ⟨s, hs, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  apply MvPolynomial.C_ne_zero.mpr
  have hs' : s.eval 1 ≠ 0 := nonZeroDivisors.ne_zero (show s.eval 1 ∈ nonZeroDivisors ℤ from hs)
  exact fun he => hs' (he ▸ Polynomial.eval_zero)

private theorem unit_q : IsUnit (j (c Polynomial.X)) :=
  IsLocalization.map_units LP
    (⟨_, Polynomial.X, Submonoid.subset_closure (Or.inl (by simp)), rfl⟩ : M)

private theorem zstep {T : Type*} [CommRing T] (u : Tˣ) (b : ℤ)
    (hu : IsUnit (∑ k ∈ Finset.range b.natAbs, (u : T) ^ k)) :
    ∃ v : Tˣ, ((u ^ b : Tˣ) : T) - 1 = ((u : T) - 1) * (v : T) := by
  cases b with
  | ofNat n =>
    refine ⟨hu.unit, ?_⟩
    rw [hu.unit_spec, mul_comm]
    simpa only [Int.ofNat_eq_natCast, Int.natAbs_natCast, zpow_natCast, Units.val_pow_eq_pow_val] using
      (geom_sum_mul (u : T) n).symm
  | negSucc n =>
    refine ⟨-(hu.unit * (u ^ (n + 1))⁻¹), ?_⟩
    rw [Units.val_neg, Units.val_mul, hu.unit_spec, zpow_negSucc]
    have he := geom_sum_mul (u : T) (n+1)
    have hx := Units.mul_inv (u ^ (n+1))
    rw [Units.val_pow_eq_pow_val] at hx
    change _ = _ * -((∑ k ∈ Finset.range (n+1), (u : T) ^ k) * _)
    linear_combination (↑((u ^ (n+1))⁻¹) : T) * he + hx

private def subst : P[ι] →+* LP :=
  MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom (Int.castRingHom LP)
    (((unit_q b).unit ^ b : LPˣ) : LP)) (fun i => j (MvPolynomial.X i))

private theorem subst_X (i : ι) :
    subst b (MvPolynomial.X i) = j (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' (Polynomial.eval₂RingHom (Int.castRingHom LP)
    (((unit_q b).unit ^ b : LPˣ) : LP)) (fun k : ι => j (MvPolynomial.X k)) i

private theorem subst_q :
    subst b (c Polynomial.X) = (((unit_q b).unit ^ b : LPˣ) : LP) :=
  (MvPolynomial.eval₂Hom_C _ _ Polynomial.X).trans (Polynomial.eval₂_X _ _)

-- The signed geometric sum gives a unit multiplier for h, both on the
-- polynomial localization and on the localized tensor product.
private theorem parameter_unit {T : Type*} [CommRing T] (f g : S →+* T)
    (q : Tˣ) (hq : (q : T) = f Polynomial.X) (hg : g Polynomial.X = ↑(q ^ b))
    (hd : ∀ s : substitutionDenominators b, IsUnit (f s)) :
    ∃ u : Tˣ, g h = f h * u := by
  have hs : qInt b.natAbs ∈ substitutionDenominators b := by
    apply Submonoid.subset_closure
    exact Or.inr ⟨0, by simp only [zero_add, pow_one, Polynomial.comp_X]⟩
  have hsum : IsUnit (∑ k ∈ Finset.range b.natAbs, (q : T) ^ k) := by
    have hu : IsUnit (f (qInt b.natAbs)) := hd ⟨_, hs⟩
    simpa only [qInt_eq_sum, map_sum, map_pow, hq] using hu
  rw [h, map_sub, map_one, map_sub, map_one, hg, ← hq]
  exact zstep q b hsum

private theorem subst_h :
    ∃ v : LPˣ, subst b (c h) = j (c h) * v :=
  parameter_unit b ((j).comp c) ((subst b).comp c) (unit_q b).unit rfl (subst_q b)
    (fun s => IsLocalization.map_units LP (⟨_, s, s.property, rfl⟩ : M))

private theorem subst_qInt (p : Nat.Primes) :
    ∃ v : LPˣ, subst b (c (qInt p.val)) = j (c (qInt p.val)) * v := by
  let q := (unit_q b (ι := ι)).unit
  have hu := ((substitutionDenominators_iff b ((j).comp c) q rfl).mp (fun x =>
    IsLocalization.map_units LP (⟨_, x, x.property, rfl⟩ : M))).2
  have hv : IsUnit (Masullo.ADI.Scholze.qIntOp b q) := by
    simpa only [PNat.val_ofNat, pow_one] using hu (1 : ℕ+)
  have hw : IsUnit (Masullo.ADI.Scholze.qIntOp b (q ^ p.val)) := hu ⟨p.val, p.property.pos⟩
  have he := Masullo.ADI.Scholze.paramUnit_identity q b (p.val : ℤ)
  rw [zpow_natCast] at he
  have hsum (f : P[ι] →+* LP) (v : LPˣ) (hv : (v : LP) = f (c Polynomial.X)) :
      f (c (qInt p.val)) = Masullo.ADI.Scholze.qIntOp (p.val : ℤ) v := by
    rw [qInt_eq_sum, map_sum, map_sum, Masullo.ADI.Scholze.qIntOp]
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, map_pow, Units.val_pow_eq_pow_val, hv]
  refine ⟨hw.unit * hv.unit⁻¹, ?_⟩
  rw [hsum (subst b) (q ^ b) (subst_q b).symm, hsum j q rfl, Units.val_mul,
    hw.unit_spec, ← mul_assoc, mul_comm _ (Masullo.ADI.Scholze.qIntOp b _), ← he, mul_assoc]
  rw [show Masullo.ADI.Scholze.qIntOp b q * (↑hv.unit⁻¹ : LP) = 1 from Units.mul_inv hv.unit, mul_one]

private theorem toric_ext {T : Type*} [CommRing T] {f g : P[ι] →+* T}
    (hq : f (c Polynomial.X) = g (c Polynomial.X))
    (hx : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  apply MvPolynomial.ringHom_ext' _ hx
  exact Polynomial.ringHom_ext' (RingHom.ext_int _ _) hq

private theorem subst_sub (x : P[ι]) :
    j (c h) ∣ subst b x - j x := by
  let π := Ideal.Quotient.mk (Ideal.span {j (c h)})
  have hz : π (j (c h)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have he : π.comp (subst b) = π.comp j := by
    apply toric_ext
    · have hX : c Polynomial.X = c h + 1 := by
        rw [show h = Polynomial.X - 1 from rfl, map_sub, map_one, sub_add_cancel]
      obtain ⟨v, hv⟩ := subst_h b (ι := ι)
      rw [hX]
      simp only [RingHom.comp_apply, map_add, map_one, hv, map_mul, hz, zero_mul]
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, subst_X]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (RingHom.congr_fun he x))

variable (L : Ambient P[ι]) (p : Nat.Primes)
local notation "φ" => L.special.adamsRingHom p.property.ne_zero

private theorem adams (x : P[ι]) : φ x = L.lambda.adams p.val x :=
  congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x

private theorem adams_q : φ (c Polynomial.X) = c Polynomial.X ^ p.val :=
  (adams L p _).trans (L.adams_q _ p.property.ne_zero)

private theorem adams_scalar (s : S) :
    φ (c s) = c (s.comp (Polynomial.X ^ p.val)) := by
  have he : (φ).comp c = (c).comp (Polynomial.compRingHom (Polynomial.X ^ p.val)) := by
    apply Polynomial.ringHom_ext' (RingHom.ext_int _ _)
    simp only [RingHom.comp_apply, Polynomial.coe_compRingHom_apply, Polynomial.X_comp,
      adams_q, map_pow]
  exact RingHom.congr_fun he s

private theorem stable (x : P[ι]) (hx : x ∈ M) : φ x ∈ M := by
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨_, ?_, (adams_scalar L p s).symm⟩
  induction hs using Submonoid.closure_induction with
  | one => rw [Polynomial.one_comp]; exact one_mem _
  | mul a d _ _ ha hd => rw [Polynomial.mul_comp]; exact mul_mem ha hd
  | mem a ha =>
    rcases ha with ha | ⟨i, rfl⟩
    · rcases ha with ha | ha
      · rw [Set.mem_singleton_iff.mp ha, Polynomial.X_comp]
        exact pow_mem (Submonoid.subset_closure (Or.inl (by simp))) _
      · rw [Set.mem_singleton_iff.mp ha, Polynomial.C_comp]
        exact Submonoid.subset_closure (Or.inl (by simp))
    · rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
      refine Submonoid.subset_closure (Or.inr ⟨p.val * (i + 1) - 1, ?_⟩)
      dsimp only
      rw [Nat.sub_add_cancel (show 1 ≤ p.val * (i+1) from Nat.mul_pos p.property.pos (Nat.succ_pos i))]

private theorem stable_large (x : P[ι]) (hx : x ∈ large) : φ x ∈ large := by
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨_, ?_, (adams_scalar L p s).symm⟩
  change (s.comp (Polynomial.X ^ p.val)).eval 1 ∈ nonZeroDivisors ℤ
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
  exact hs

private theorem denoms_le : L.denoms p ≤ large := by
  rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
  constructor
  · rintro _ ⟨n, hn, rfl⟩
    have hn' := nonZeroDivisors.ne_zero hn
    refine ⟨Polynomial.C n, ?_, ?_⟩
    · apply mem_nonZeroDivisors_of_ne_zero
      exact (Polynomial.eval_C : (Polynomial.C n).eval 1 = n).trans_ne hn'
    · rw [eq_intCast Polynomial.C, map_intCast]
      rfl
  · rintro _ ⟨n, rfl⟩
    induction n with
    | zero =>
      refine ⟨qInt p.val, ?_, rfl⟩
      apply mem_nonZeroDivisors_of_ne_zero
      change Polynomial.eval 1 (qInt p.val) ≠ 0
      simp only [qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
      exact Nat.cast_ne_zero.mpr p.property.ne_zero
    | succ n ih =>
      dsimp only
      rw [Function.iterate_succ_apply', ← adams L p]
      exact stable_large L p _ ih

private theorem small_le (hb : b ≠ 0) : M ≤ large := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, mem_nonZeroDivisors_of_ne_zero (sw344_13_eval_denominators b hb ⟨s, hs⟩), rfl⟩

local notation "W" => Localization large
local notation "iP" => algebraMap P[ι] W
local notation "Q" => Localization (L.denoms p)
local notation "iQ" => algebraMap P[ι] Q

private theorem adams_comm (ht : ∀ (p : Nat.Primes) (i : ι),
    L.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (l : LP →+* W) (hl : ∀ x, l (j x) = iP x)
    (F : W →+* W) (hF : ∀ x, F (iP x) = iP (φ x)) :
    (l.comp (subst b)).comp φ = F.comp (l.comp (subst b)) := by
  apply toric_ext
  · simp only [RingHom.comp_apply, adams_q, map_pow, subst_q]
    let u := (unit_q b (ι := ι)).unit
    have he : Units.map F.toMonoidHom (Units.map l.toMonoidHom u) =
        (Units.map l.toMonoidHom u) ^ p.val := by
      apply Units.ext
      change F (l (j (c Polynomial.X))) = (l (j (c Polynomial.X))) ^ p.val
      rw [hl, hF, adams_q, map_pow]
    change ((Units.map l.toMonoidHom (u ^ b) : Wˣ) : W) ^ p.val =
      ↑(Units.map F.toMonoidHom (Units.map l.toMonoidHom (u ^ b)))
    rw [map_zpow, map_zpow, he, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, mul_comm]
  · intro k
    simp only [RingHom.comp_apply, adams, ht p, map_pow, subst_X, hl, hF]

private theorem extend_Q (t : P[ι] →+* W) (F : W →+* W)
    (hF : t.comp φ = F.comp t) (ht : IsUnit (t (c (qInt p.val)))) :
    ∃ f : Q →+* W, (∀ x, f (iQ x) = t x) ∧
      ∀ x, F (f x) = f (L.localizationFrobenius p x) := by
  have hu : L.denoms p ≤ (IsUnit.submonoid W).comap t := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨n, hn, rfl⟩
      change IsUnit (t (n : P[ι]))
      rw [map_intCast, ← map_intCast iP]
      exact IsLocalization.map_units W (⟨_, denoms_le L p
        ((le_sup_left : _ ≤ L.denoms p) ⟨n, hn, rfl⟩)⟩ : large)
    · rintro _ ⟨n, rfl⟩
      change IsUnit (t ((L.lambda.adams p.val)^[n] (c (qInt p.val))))
      induction n with
      | zero => exact ht
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← adams L p, ← RingHom.comp_apply, hF]
        exact ih.map F
  let f : Q →+* W := IsLocalization.lift (g := t) (fun x : L.denoms p => hu x.property)
  have hf (x : P[ι]) : f (iQ x) = t x := IsLocalization.lift_eq _ _
  have hcomm : F.comp f = f.comp (L.localizationFrobenius p) := by
    apply IsLocalization.ringHom_ext (L.denoms p)
    apply RingHom.ext
    intro x
    have hφ : L.localizationFrobenius p (iQ x) = iQ (φ x) := by
      have : Fact p.val.Prime := ⟨p.property⟩
      let := L.deltaRing p
      exact (IsLocalization.map_eq («M» := L.denoms p) (T := L.denoms p)
        («S» := Q) («Q» := Q) (g := DeltaRing.frobenius p.val P[ι])
        (fun {_} hx => L.denoms_stable p _ hx) x).trans
        (congrArg iQ ((L.frobenius_deltaRing p x).trans (adams L p x).symm))
    simp only [RingHom.comp_apply, hφ, hf]
    exact (RingHom.congr_fun hF x).symm
  exact ⟨f, hf, RingHom.congr_fun hcomm⟩
end

section Range
variable {D E T : Type*} [CommRing D] [CommRing E] [CommRing T]

private theorem in_range_of_mul (f : E →+* T) {x : T} {s : E}
    (hs : IsUnit s) (hx : f s * x ∈ f.range) : x ∈ f.range := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨↑hs.unit⁻¹ * a, ?_⟩
  rw [map_mul, ha, ← mul_assoc, ← map_mul]
  change f ((↑hs.unit⁻¹ : E) * hs.unit) * x = x
  rw [Units.inv_mul, map_one, one_mul]

-- The quotient rule for δ, after clearing a scalar denominator in the factor.
private theorem range_delta (p : ℕ) (M : Submonoid D) [Algebra D E] [IsLocalization M E]
    (f : E →+* T) (F : T →+* T) (hp : IsUnit (p : T))
    (hd : ∀ y : D, ∃ z : D, F (f (algebraMap D E y)) =
      f (algebraMap D E y) ^ p + p * f (algebraMap D E z))
    (hu : ∀ s : M, ∃ v : E, IsUnit v ∧ F (f (algebraMap D E s)) = f v)
    {x dx : T} (he : F x = x ^ p + p * dx) (hx : x ∈ f.range) : dx ∈ f.range := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalization.surj M a
  change a * algebraMap D E s = algebraMap D E y at hs
  obtain ⟨z, hz⟩ := hd y
  obtain ⟨w, hw⟩ := hd s
  obtain ⟨v, hv, hfv⟩ := hu s
  rw [← hs, map_mul, ha, map_mul, he, mul_pow] at hz
  apply in_range_of_mul f hv
  refine ⟨algebraMap D E z - a ^ p * algebraMap D E w, ?_⟩
  rw [map_sub, map_mul, map_pow, ha, ← hfv]
  apply hp.mul_right_inj.mp
  linear_combination -hz + x ^ p * hw

private theorem factor_range (f : E →+* T) (hf : Function.Injective f)
    (g : D →+* T) (hg : ∀ x, g x ∈ f.range) : ∃ k : D →+* E, ∀ x, f (k x) = g x := by
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hf)
  exact ⟨e.symm.toRingHom.comp (g.codRestrict f.range hg),
    fun x => congrArg Subtype.val (e.apply_symm_apply ⟨g x, hg x⟩)⟩
end Range

section Fractions
variable (b : ℤ) (L : Ambient P[ι]) (J : Ideal P[ι]) (p : Nat.Primes)
local notation "c" => algebraMap S P[ι]
local notation "M" => Submonoid.map c (substitutionDenominators b)
local notation "LP" => Localization M
local notation "large" => Submonoid.map c largeScalars
local notation "j" => algebraMap P[ι] LP
local notation "W" => Localization large
local notation "iP" => algebraMap P[ι] W
local notation "Q" => Localization (L.denoms p)
local notation "iQ" => algebraMap P[ι] Q
local notation "E" => L.Ef J p
local notation "mE" => Submonoid.map (algebraMap P[ι] E) M
local notation "LE" => Localization mE
local notation "jE" => algebraMap E LE
local notation "φ" => L.special.adamsRingHom p.property.ne_zero

private theorem frac_eq (x : P[ι]) :
    iQ (c (qInt p.val)) * L.fraction p x = iQ (φ x) := by
  rw [adams, Ambient.fraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec' Q _ _

private theorem delta_eq (F : W →+* W) (f : Q →+* W)
    (hf : ∀ x, F (f x) = f (L.localizationFrobenius p x)) (x : Q) :
    F (f x) = (f x) ^ p.val + p.val * f ((L.localizationDelta p).delta x) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let := L.localizationDelta p
  have hφ : L.localizationFrobenius p = DeltaRing.frobenius p.val Q :=
    (DeltaRing.frobenius_ofFrobeniusLift _ _ _).symm
  rw [hf, hφ, DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast]

private theorem iter_range (F : W →+* W) (hF : ∀ x, F (iP x) = iP (φ x))
    (f g : Q →+* W) (hf : ∀ x, F (f x) = f (L.localizationFrobenius p x))
    (hg : ∀ x, F (g x) = g (L.localizationFrobenius p x))
    (u : LE →+* W) (hu : ∀ y : E, u (jE y) = f y)
    (huP : ∀ x, u (jE (algebraMap P[ι] E x)) = iP x) (x : P[ι])
    (h0 : g (L.fraction p x) ∈ u.range) (n : ℕ) :
    g (L.fractionIterate p x n) ∈ u.range := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Ambient.fractionIterate, Function.iterate_succ_apply']
    have hp : IsUnit (p.val : W) := by
      rw [← map_natCast iP]
      exact IsLocalization.map_units W (⟨_, denoms_le L p
        ((le_sup_left : _ ≤ L.denoms p) ⟨(p.val : ℤ), mem_nonZeroDivisors_of_ne_zero
          (Int.natCast_ne_zero.mpr p.property.ne_zero), Int.cast_natCast _⟩)⟩ : large)
    refine range_delta p.val mE u F hp ?_ ?_ (delta_eq L p F g hg _) ih
    · intro y
      refine ⟨⟨_, L.delta_mem_Ef J p y y.property⟩, ?_⟩
      rw [hu, hu]
      exact delta_eq L p F f hf y
    · rintro ⟨_, s, hs, rfl⟩
      refine ⟨jE (algebraMap P[ι] E (φ s)),
        IsLocalization.map_units LE (⟨_, _, stable b L p s hs, rfl⟩ : mE), ?_⟩
      change F (u (jE (algebraMap P[ι] E s))) = _
      rw [huP, hF, huP]

-- For x in J the difference between its substitution and x is divisible
-- by h. Adjoining h to J leaves the fractional algebra unchanged.
private theorem first_range
    (F : W →+* W) (hF : ∀ x, F (iP x) = iP (φ x))
    (l : LP →+* W) (hl : ∀ x, l (j x) = iP x)
    (hcomm : (l.comp (subst b)).comp φ = F.comp (l.comp (subst b)))
    (f g : Q →+* W) (hf : ∀ x, f (iQ x) = iP x) (hg : ∀ x, g (iQ x) = l (subst b x))
    (u : LE →+* W) (hu : ∀ y : E, u (jE y) = f y)
    (k : LP →+* LE) (hk : ∀ x, u (k x) = l x)
    (x : P[ι]) (hx : x ∈ J) : g (L.fraction p x) ∈ u.range := by
  obtain ⟨v, hv⟩ := subst_qInt b (ι := ι) p
  obtain ⟨y, hy⟩ := subst_sub b x
  let r : LP →+* LP := IsLocalization.map («M» := M) (T := M) LP φ (fun {_} => stable b L p _)
  have hr : F.comp l = l.comp r := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro z
    have he : r (j z) = j (φ z) :=
      IsLocalization.map_eq («M» := M) (T := M) (g := φ) (fun {_} => stable b L p _) z
    simp only [RingHom.comp_apply, hl, he, hF]
  have he : F (l (subst b x)) = iP (φ x) + iP (φ (c h)) * l (r y) := by
    rw [sub_eq_iff_eq_add'.mp hy, map_add, map_mul, hl, hl, map_add, map_mul, hF, hF]
    exact congrArg (fun t => iP (φ x) + iP (φ (c h)) * t) (RingHom.congr_fun hr y)
  have hx' : f (L.fraction p x) ∈ u.range :=
    ⟨jE (L.fractionGenerator J p x hx 0), hu _⟩
  have hh' : f (L.fraction p (c h)) ∈ u.range := by
    have hh : L.fraction p (c h) ∈ E := by
      rw [← fractional_add_h L J p]
      exact Algebra.subset_adjoin ⟨_, Ideal.mem_sup_right (Ideal.mem_span_singleton_self _), 0, rfl⟩
    exact ⟨jE ⟨_, hh⟩, hu _⟩
  apply in_range_of_mul u (v.isUnit.map k)
  rw [hk]
  have hunit : IsUnit (iP (c (qInt p.val))) :=
    IsLocalization.map_units W (⟨_, denoms_le L p ((le_sup_right : _ ≤ L.denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩))⟩ : large)
  have heq : l v * g (L.fraction p x) =
      f (L.fraction p x) + f (L.fraction p (c h)) * l (r y) := by
    apply hunit.mul_right_inj.mp
    have h1 := congrArg g (frac_eq L p x)
    have h2 := congrArg f (frac_eq L p x)
    have h3 := congrArg f (frac_eq L p (c h))
    rw [map_mul, hg, hv, map_mul, hl, hg,
      show l (subst b (φ x)) = F (l (subst b x)) from RingHom.congr_fun hcomm x, he] at h1
    simp only [map_mul, hf] at h2 h3
    rw [← mul_assoc, h1, mul_add, ← mul_assoc, h2, h3]
  rw [heq]
  exact u.range.add_mem hx' (u.range.mul_mem hh' ⟨_, hk _⟩)

private theorem loc_inj {D T : Type*} [CommRing D] [CommRing T] {N : Submonoid D}
    (f : Localization N →+* T) (hf : Function.Injective (f.comp (algebraMap D _))) :
    Function.Injective f := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq N f).mpr
  intro x y
  exact ⟨congrArg f, fun hxy => congrArg _ (hf hxy)⟩

-- The prime factor embeds into the common comparison ring after localization.
private theorem embed_factor (hb : b ≠ 0) (f : Q →+* W) (hf : ∀ x, f (iQ x) = iP x) :
    ∃ u : LE →+* W, Function.Injective u ∧ ∀ y : E, u (jE y) = f y := by
  let fE := f.comp (E).val.toRingHom
  have hunit : ∀ s : mE, IsUnit (fE s) := by
    rintro ⟨_, x, hx, rfl⟩
    change IsUnit (f (iQ x))
    rw [hf]
    exact IsLocalization.map_units W (⟨_, small_le b hb hx⟩ : large)
  let u : LE →+* W := IsLocalization.lift hunit
  have hu (y : E) : u (jE y) = f y := IsLocalization.lift_eq _ _
  have hfi : Function.Injective f := loc_inj f (by
    rw [show f.comp iQ = iP from RingHom.ext hf]
    exact IsLocalization.injective W (regular_large))
  have hui : Function.Injective u := loc_inj u (by
    rw [show u.comp jE = fE from RingHom.ext hu]
    exact hfi.comp (fun _ _ h => Subtype.ext h))
  exact ⟨u, hui, hu⟩

/-- Substitution on one prime's actual algebra, with scalar denominators cleared. -/
private theorem exists_E (ht : ∀ (p : Nat.Primes) (i : ι),
    L.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val) (hb : b ≠ 0)
    (k : LP →+* LE) (hk : ∀ x, k (j x) = jE (algebraMap P[ι] E x)) :
    ∃ v : E →+* LE, ∀ x, v (algebraMap P[ι] E x) = k (subst b x) := by
  let F := IsLocalization.map («M» := large) («S» := W) (T := large)
    W φ (fun {_} => stable_large L p _)
  have hF (x) : F (iP x) = iP (φ x) :=
    IsLocalization.map_eq («M» := large) (T := large) (g := φ) (fun {_} => stable_large L p _) x
  let l : LP →+* W := IsLocalization.lift (g := iP)
    (fun s : M => IsLocalization.map_units W (⟨_, small_le b hb s.property⟩ : large))
  have hl (x) : l (j x) = iP x := IsLocalization.lift_eq _ _
  have hcomm := adams_comm b L p ht l hl F hF
  have hq : IsUnit (iP (c (qInt p.val))) :=
    IsLocalization.map_units W (⟨_, denoms_le L p ((le_sup_right : _ ≤ L.denoms p)
      (Submonoid.subset_closure ⟨0, rfl⟩))⟩ : large)
  obtain ⟨f, hf, hf'⟩ := extend_Q L p iP F (RingHom.ext fun x => (hF x).symm) hq
  have hq' : IsUnit ((l.comp (subst b)) (c (qInt p.val))) := by
    obtain ⟨v, hv⟩ := subst_qInt b (ι := ι) p
    rw [RingHom.comp_apply, hv, map_mul, hl]
    exact hq.mul (v.isUnit.map l)
  obtain ⟨g, hg, hg'⟩ := extend_Q L p _ F hcomm hq'
  obtain ⟨u, hui, hu⟩ := embed_factor b L J p hb f hf
  have huP (x) : u (jE (algebraMap P[ι] E x)) = iP x := (hu _).trans (hf x)
  have hul : u.comp k = l := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, hk, huP, hl]
  have hr (x : E) : g x ∈ u.range := by
    refine Algebra.adjoin_induction (p := fun z _ => g z ∈ u.range) ?_ ?_ ?_ ?_ x.property
    · rintro _ ⟨y, hy, n, rfl⟩
      exact iter_range b L J p F hF f g hf' hg' u hu huP y
        (first_range b L J p F hF l hl hcomm f g hf hg u hu k
          (RingHom.congr_fun hul) y hy) n
    · intro a
      exact ⟨k (subst b a), (RingHom.congr_fun hul _).trans (hg a).symm⟩
    · intro y z _ _ hy hz
      rw [map_add]
      exact u.range.add_mem hy hz
    · intro y z _ _ hy hz
      rw [map_mul]
      exact u.range.mul_mem hy hz
  obtain ⟨v, hv⟩ := factor_range u hui (g.comp (E).val.toRingHom) hr
  exact ⟨v, fun x => hui ((hv _).trans ((hg x).trans (RingHom.congr_fun hul _).symm))⟩
end Fractions

section Tensor
variable (b : ℤ) (L : Ambient P[ι]) (J : Ideal P[ι])
local notation "c" => algebraMap S P[ι]
local notation "M" => Submonoid.map c (substitutionDenominators b)
local notation "LP" => Localization M
local notation "j" => algebraMap P[ι] LP
local notation "B" => L.Bf J
local notation "iB" => algebraMap P[ι] B
local notation "mB" => Submonoid.map (RingHom.comp iB (MvPolynomial.C (R := S)))
  (substitutionDenominators b)
local notation "LB" => Localization mB
local notation "jB" => algebraMap B LB

-- The factor maps agree on the polynomial ring. Use this common map
-- as the algebra structure on the target of the coproduct.
private theorem exists_B (ht : ∀ (p : Nat.Primes) (i : ι),
    L.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val) (hb : b ≠ 0)
    (k : LP →+* LB) (hk : ∀ x, k (j x) = jB (iB x)) :
    ∃ v : B →+* LB, ∀ x, v (iB x) = k (subst b x) := by
  have hfactor (p : Nat.Primes) :
      ∃ v : L.Ef J p →+* LB, ∀ x, v (algebraMap P[ι] _ x) = k (subst b x) := by
    let D := L.Ef J p
    let N := (M).map (algebraMap P[ι] D)
    let T := Localization N
    let r : LP →+* T := IsLocalization.map («M» := M) (T := N) T (algebraMap P[ι] D)
      (fun x hx => ⟨x, hx, rfl⟩)
    have hr (x) : r (j x) = algebraMap D T (algebraMap P[ι] D x) :=
      IsLocalization.map_eq («M» := M) (T := N) (g := algebraMap P[ι] D)
        (fun x hx => ⟨x, hx, rfl⟩) x
    obtain ⟨v, hv⟩ := exists_E b L J p ht hb r hr
    let i := L.includeFraction J p
    have hle : N ≤ (mB).comap i.toRingHom := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (i.commutes (c x)).symm⟩
    let w : T →+* LB := IsLocalization.map LB i.toRingHom hle
    have hw (x : D) : w (algebraMap D T x) = jB (i x) :=
      IsLocalization.map_eq («M» := N) (T := mB) hle x
    have hw' : w.comp r = k := by
      apply IsLocalization.ringHom_ext M
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply, hr, hw, hk]
      exact congrArg jB (i.commutes x)
    exact ⟨w.comp v, fun x => (congrArg w (hv x)).trans (RingHom.congr_fun hw' _)⟩
  choose v hv using hfactor
  let : Algebra P[ι] LB := (k.comp (subst b)).toAlgebra
  let f (p : Nat.Primes) : L.Ef J p →ₐ[P[ι]] LB := { v p with commutes' := hv p }
  let w := Sigma.desc (f := fun p => CommAlgCat.of P[ι] (L.Ef J p))
    (fun p => CommAlgCat.ofHom (f p))
  exact ⟨w.hom.toRingHom, w.hom.commutes⟩

end Tensor

end ExactChange
end ExactFractions

section ExactOrder
namespace ExactChange
open scoped TensorProduct
open Masullo.ADI.Scholze (qIntOp paramUnit_identity)

-- Applying the Laurent identity with exponent −1 handles inverse powers
-- without enlarging the set of denominators.
private theorem signed_units {T : Type*} [CommRing T] (b : ℤ) (hb : b ≠ 0)
    (q : Tˣ) (hu : ∀ i : ℕ+, IsUnit (qIntOp b (q ^ (i : ℕ)))) (i : ℕ+) :
    IsUnit (qIntOp b ((q ^ b) ^ (i : ℕ))) := by
  have hneg (w : Tˣ) : IsUnit (qIntOp (-1) w) := by
    have he : qIntOp (-1) w = -((w⁻¹ : Tˣ) : T) := by
      simp [qIntOp]
    rw [he]
    exact w⁻¹.isUnit.neg
  have hinv (w : Tˣ) (hw : IsUnit (qIntOp b w)) : IsUnit (qIntOp b w⁻¹) := by
    have he := paramUnit_identity w (-1) b
    rw [zpow_neg_one] at he
    exact isUnit_of_mul_isUnit_left (he.symm ▸ (hneg (w ^ b)).mul hw :
      IsUnit (qIntOp b w⁻¹ * qIntOp (-1) w))
  cases b with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ← pow_mul]
    exact hu ⟨_, Nat.mul_pos (Nat.pos_of_ne_zero (by intro h; subst n; exact hb rfl)) i.pos⟩
  | negSucc n =>
    rw [zpow_negSucc, inv_pow, ← pow_mul]
    exact hinv _ (hu ⟨_, Nat.mul_pos (Nat.succ_pos n) i.pos⟩)

private theorem extend_tensor (b : ℤ) (hb : b ≠ 0)
    (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val) :
    ∃ s : L(ι,U,b) →+* L(ι,U,b),
      (∀ i, s (loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i))) = loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i))) ∧
      (∃ q : (L(ι,U,b))ˣ, (q : L(ι,U,b)) = loc(ι,U,b) (c(ι,U) Polynomial.X) ∧
        s (loc(ι,U,b) (c(ι,U) Polynomial.X)) = ↑(q ^ b)) ∧
      ∀ x, loc(ι,U,b) (parameter (B(U))) ∣ s (loc(ι,U,b) (iB(ι,U) x)) - loc(ι,U,b) (iB(ι,U) x) := by
  let M := (substitutionDenominators b).map (algebraMap S P[ι])
  let j := algebraMap P[ι] (Localization M)
  have hm : M ≤ (N(ι,U,b)).comap (iB(ι,U)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  let k : Localization M →+* L(ι,U,b) := IsLocalization.map (L(ι,U,b)) (iB(ι,U)) hm
  have hk (x) : k (j x) = loc(ι,U,b) (iB(ι,U) x) := IsLocalization.map_eq
    (M := M) (T := N(ι,U,b)) hm x
  obtain ⟨v, hv⟩ := exists_B b U.toAmbient U.J ht hb k hk
  let q := Units.map k.toMonoidHom (unit_q b (ι := ι)).unit
  have hq : (q : L(ι,U,b)) = loc(ι,U,b) (c(ι,U) Polynomial.X) := hk _
  have hq' : v (c(ι,U) Polynomial.X) = ↑(q ^ b) := by
    refine (hv (algebraMap S P[ι] Polynomial.X)).trans ?_
    rw [subst_q]
    exact congrArg (fun z : (L(ι,U,b))ˣ => (z : L(ι,U,b)))
      (map_zpow (Units.map k.toMonoidHom) (unit_q b (ι := ι)).unit b)
  have hu := (substitutionDenominators_iff b ((loc(ι,U,b)).comp (c(ι,U))) q hq).mp
    (fun s => IsLocalization.map_units (L(ι,U,b)) (⟨_, s, s.property, rfl⟩ : N(ι,U,b)))
  have hu' := (substitutionDenominators_iff b (v.comp (c(ι,U))) (q ^ b) hq'.symm).mpr
    ⟨hu.1, signed_units b hb q hu.2⟩
  have hd : ∀ d : N(ι,U,b), IsUnit (v d) := by
    rintro ⟨_, x, hx, rfl⟩
    exact hu' ⟨x, hx⟩
  let s : L(ι,U,b) →+* L(ι,U,b) := IsLocalization.lift hd
  have hl (x : B(U)) : s (loc(ι,U,b) x) = v x := IsLocalization.lift_eq hd x
  refine ⟨s, fun i => ?_, ⟨q, hq, (hl _).trans hq'⟩, fun x => ?_⟩
  · exact ((hl _).trans (hv (MvPolynomial.X i))).trans
      ((congrArg k (subst_X b i)).trans (hk _))
  · obtain ⟨t, ht'⟩ := subst_sub b x
    have hh : k (j (algebraMap S P[ι] h)) = loc(ι,U,b) (parameter (B(U))) :=
      hk (algebraMap S P[ι] h)
    refine ⟨k t, ?_⟩
    rw [hl, hv, ← hk x, ← map_sub, ht', map_mul, hh]

section
variable {T : Type*} [CommRing T]

private theorem scalar_unit (f : S →+* T) (hf : IsNilpotent (f h)) (s : S)
    (hs : IsUnit ((Polynomial.eval 1 s : ℤ) : T)) : IsUnit (f s) := by
  obtain ⟨a, ha⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := s)
  rw [Polynomial.C_1, ← show h = Polynomial.X - 1 from rfl, eq_intCast Polynomial.C] at ha
  have he : f s = ((Polynomial.eval 1 s : ℤ) : T) + f h * f a := by
    have := congrArg f ha
    rw [map_sub, map_intCast, map_mul] at this
    exact sub_eq_iff_eq_add'.mp this
  rw [he]
  obtain ⟨n, hn⟩ := hf
  exact IsNilpotent.isUnit_add_left_of_commute ⟨n, by rw [mul_pow, hn, zero_mul]⟩ hs
    (Commute.all _ _)

private theorem loc_kernel {D : Type*} [CommRing D] {N : Submonoid D} (g : D →+* T)
    (l : Localization N →+* T) (hl : ∀ x, l (algebraMap D (Localization N) x) = g x)
    (x : Localization N) (hx : l x = 0) : x ∈ (RingHom.ker g).map (algebraMap D _) := by
  obtain ⟨⟨y,s⟩, hy⟩ := IsLocalization.surj N x
  have h : g y = 0 := by
    rw [← hl, ← show x * algebraMap D _ s = algebraMap D _ y from hy, map_mul, hx, zero_mul]
  exact (IsLocalization.mem_map_algebraMap_iff N _).mpr ⟨⟨⟨y,h⟩,s⟩,hy⟩

private theorem rational_unit [Algebra ℚ T] (n : ℤ) (hn : n ≠ 0) : IsUnit (n : T) := by
  rw [← map_intCast (algebraMap ℚ T)]
  exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)).map _
end

private theorem rational_ext {T : Type*} [CommRing T] [Algebra ℚ T] (f g : B(U) →+* T)
    (he : ∀ x, f (iB(ι,U) x) = g (iB(ι,U) x)) (hg : IsNilpotent (g (parameter (B(U))))) :
    f = g := by
  have hu (d : P[ι]) (hd : d ∈ adamsDenoms P[ι]) : IsUnit (g (iB(ι,U) d)) := by
    rw [adamsDenoms_def] at hd
    induction hd using Submonoid.closure_induction with
    | one => rw [map_one, map_one]; exact isUnit_one
    | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact hx.mul hy
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact scalar_unit (g.comp (c(ι,U))) hg _ (rational_unit _ (sw344_13_cyclotomic_at_one i hi))
  apply RingHom.ext
  intro x
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (adamsDenoms P[ι]) (U.toAmbient.multiplication U.J x)
  have hclear : iB(ι,U) d * x = iB(ι,U) a := by
    apply U.toAmbient.multiplication_injective U.J
    rw [map_mul, AlgHom.commutes, AlgHom.commutes, mul_comm]
    exact hd
  apply (hu d d.property).mul_left_cancel
  rw [← map_mul g, ← he, ← map_mul, hclear, he]

private theorem rational_lift (b : ℤ) (hb : b ≠ 0) {T : Type*} [CommRing T] [Algebra ℚ T]
    (g : B(U) →+* T) (hg : IsNilpotent (g (parameter (B(U))))) :
    ∃ l : L(ι,U,b) →+* T, ∀ x, l (loc(ι,U,b) x) = g x := by
  have hs (s : N(ι,U,b)) : IsUnit (g s) := by
    obtain ⟨_, s, hs, rfl⟩ := s
    exact scalar_unit (g.comp (c(ι,U))) hg s (rational_unit _ (sw344_13_eval_denominators b hb ⟨s, hs⟩))
  exact ⟨IsLocalization.lift hs, IsLocalization.lift_eq _⟩

local notation "c" => algebraMap S P[ι]

private theorem order_lift (n : ℕ) (f : P[ι] →+* U.T n)
    (hf : ∀ x, U.toT n (c h) ∣ f x - U.toT n x) :
    ∃ t : U.T n →+* U.T n, ∀ x, t (U.toT n x) = f x := by
  have hh : c h ∈ U.a := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hle : U.a.map f ≤ U.a.map (U.toT n) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨y, hy⟩ := hf x
    rw [Ideal.mem_comap, sub_eq_iff_eq_add.mp hy]
    exact
      (Ideal.add_mem _ (Ideal.mul_mem_right y _ (Ideal.mem_map_of_mem _ hh))
        (Ideal.mem_map_of_mem _ hx))
  have hzero : U.a ^ n ≤ RingHom.ker (U.toT n) := by
    intro x hx
    let i : (P[ι] ⧸ U.a ^ n) →+* U.T n := Algebra.TensorProduct.includeRight.toRingHom
    exact (congrArg i (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero i)
  have hf₀ : U.a ^ n ≤ RingHom.ker f := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
    apply bot_unique
    refine (Ideal.pow_right_mono hle n).trans ?_
    rw [← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker _).mpr hzero]
  let g := Ideal.Quotient.lift _ f (fun _ hx => hf₀ hx)
  refine ⟨(AlgHom.liftEquiv ℤ ℚ _ _ g.toIntAlgHom).toRingHom, fun x => ?_⟩
  change AlgHom.liftEquiv ℤ ℚ _ _ g.toIntAlgHom ((1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk _ x) = _
  rw [AlgHom.liftEquiv_tmul, one_smul]
  rfl

-- Extend substitution to each rational truncation and pull its kernel
-- back through the localization by clearing scalar denominators.
private theorem preserve_F (b : ℤ) (hb : b ≠ 0) (s : L(ι,U,b) →+* L(ι,U,b))
    (hcon : ∀ x, loc(ι,U,b) (parameter (B(U))) ∣
      s (loc(ι,U,b) (iB(ι,U) x)) - loc(ι,U,b) (iB(ι,U) x)) (n : ℕ) :
    (U.envelopeF n).map (loc(ι,U,b)) ≤ ((U.envelopeF n).map (loc(ι,U,b))).comap s := by
  let g := U.envelopeTau n
  let v := s.comp (loc(ι,U,b))
  have hg (x) : g (iB(ι,U) x) = U.toT n x := U.envelopeTau_algebraMap n x
  have hh : IsNilpotent (g (parameter (B(U)))) := by
    refine ⟨n, ?_⟩
    change g (iB(ι,U) (c h)) ^ n = 0
    rw [hg, ← map_pow]
    let i : (P[ι] ⧸ U.a ^ n) →+* U.T n := Algebra.TensorProduct.includeRight.toRingHom
    have hx : c h ^ n ∈ U.a ^ n :=
      Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) _
    exact (congrArg i (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero i)
  obtain ⟨l, hl⟩ := rational_lift U b hb g hh
  have hcong (x) : U.toT n (c h) ∣ (l.comp (v.comp (iB(ι,U)))) x - U.toT n x := by
    rw [← hg, ← hg, ← hl, ← hl, RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    exact map_dvd l (hcon x)
  obtain ⟨t, ht⟩ := order_lift U n _ hcong
  have he : l.comp v = t.comp g := by
    apply rational_ext U
    · intro x
      exact ((congrArg t (hg x)).trans (ht x)).symm
    · exact hh.map t
  apply Ideal.map_le_iff_le_comap.mpr
  intro z hz
  have hz' : g z = 0 := hz
  exact loc_kernel (N := N(ι,U,b)) g l hl (v z)
    (by rw [← RingHom.comp_apply, he, RingHom.comp_apply, hz', map_zero])

end ExactChange
end ExactOrder

section SubstitutionExistence

private theorem sw344_13_localized_order (hU : U.IsEnvelopePresentation)
    (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0) :
    ∃ s : L(ι,U,b) →+* L(ι,U,b),
      (∀ i, s (loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i))) = loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i))) ∧
      (∃ q : (L(ι,U,b))ˣ, (q : L(ι,U,b)) = loc(ι,U,b) (c(ι,U) Polynomial.X) ∧
        s (loc(ι,U,b) (c(ι,U) Polynomial.X)) = ↑(q ^ b)) ∧
      ∀ r : ℕ, (U.envelopeF r).map (loc(ι,U,b)) ≤
        ((U.envelopeF r).map (loc(ι,U,b))).comap s := by
  -- Adjoining h leaves the fraction algebras unchanged, so congruence
  -- modulo h suffices even without the presentation and constancy assumptions.
  obtain ⟨s, hx, hq, hcon⟩ := ExactChange.extend_tensor U b hb ht
  exact ⟨s, hx, hq, ExactChange.preserve_F U b hb s hcon⟩

private theorem sw344_13_factorial_dvd (b : ℤ) (s : L(ι,U,b) →+* L(ι,U,b))
    (q : (L(ι,U,b))ˣ) (hq : (q : L(ι,U,b)) = loc(ι,U,b) (c(ι,U) Polynomial.X))
    (hqs : s (loc(ι,U,b) (c(ι,U) Polynomial.X)) = ↑(q ^ b)) (r : ℕ) :
    loc(ι,U,b) (c(ι,U) (d r)) ∣ s (loc(ι,U,b) (c(ι,U) (d r))) := by
  let F := (loc(ι,U,b)).comp (c(ι,U))
  let F' := s.comp F
  have hunit : ∀ j : ℕ+, IsUnit (Masullo.ADI.Scholze.qIntOp b (q ^ (j : ℕ))) :=
    ((substitutionDenominators_iff b F q hq).mp (fun x =>
      IsLocalization.map_units (L(ι,U,b)) (⟨c(ι,U) x, ⟨x, x.property, rfl⟩⟩ : N(ι,U,b)))).2
  have hsum (f : S →+* L(ι,U,b)) (v : (L(ι,U,b))ˣ) (hv : (v : L(ι,U,b)) = f Polynomial.X)
      (n : ℕ) : f (qInt n) = Masullo.ADI.Scholze.qIntOp (n : ℤ) v := by
    rw [qInt_eq_sum, map_sum, Masullo.ADI.Scholze.qIntOp]
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, map_pow, Units.val_pow_eq_pow_val, hv]
  change F (d r) ∣ F' (d r)
  rw [d_eq_prod, map_prod, map_prod]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  have he := Masullo.ADI.Scholze.paramUnit_identity q b ((i + 1 : ℕ) : ℤ)
  rw [zpow_natCast, ← hsum F q hq, ← hsum F' (q ^ b) hqs.symm] at he
  have hu : IsUnit (Masullo.ADI.Scholze.qIntOp b q) := by
    simpa only [PNat.val_ofNat, pow_one] using hunit (1 : ℕ+)
  let u := hu.unit
  refine ⟨↑u⁻¹ * Masullo.ADI.Scholze.qIntOp b (q ^ (i + 1)), ?_⟩
  apply hu.mul_left_cancel
  have hprod : Masullo.ADI.Scholze.qIntOp b q * (↑u⁻¹ : L(ι,U,b)) = 1 := Units.mul_inv u
  calc
    _ = F' (qInt (i + 1)) * Masullo.ADI.Scholze.qIntOp b q := mul_comm _ _
    _ = F (qInt (i + 1)) * Masullo.ADI.Scholze.qIntOp b (q ^ (i + 1)) := he.trans (mul_comm _ _)
    _ = _ := by rw [mul_left_comm, ← mul_assoc (Masullo.ADI.Scholze.qIntOp b q), hprod, one_mul]

private theorem sw344_13_toric_ext {T : Type*} [CommRing T] {f g : P[ι] →+* T}
    (hq : f (MvPolynomial.C Polynomial.X) = g (MvPolynomial.C Polynomial.X))
    (hx : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  apply MvPolynomial.ringHom_ext' _ hx
  exact Polynomial.ringHom_ext' (RingHom.ext_int _ _) hq

end SubstitutionExistence

/-- Paper: Complete Lemma I.3.5.2.1, p. 99, clause (ii), first sentence.
The exact scalar localization of B admits a unique substitution fixing the variables
and sending q to the indicated signed power. It preserves every localized Gᵣ. -/
theorem existsUnique_localizedSubstitution (hU : U.IsEnvelopePresentation) (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0) :
    ∃! s : L(ι,U,b) →+* L(ι,U,b),
      (∀ i, s (loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i))) = loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i))) ∧
      (∃ q : (L(ι,U,b))ˣ, (q : L(ι,U,b)) = loc(ι,U,b) (c(ι,U) Polynomial.X) ∧
        s (loc(ι,U,b) (c(ι,U) Polynomial.X)) = ↑(q ^ b)) ∧
      ∀ r : ℕ, (U.factorialG r).map (loc(ι,U,b)) ≤ ((U.factorialG r).map (loc(ι,U,b))).comap s := by
  obtain ⟨s, hs⟩ := sw344_13_localized_order U hU ht J₀ hJ b hb
  refine ⟨s, ⟨hs.1, hs.2.1, ?_⟩, fun f hf => ?_⟩
  · intro r
    have hG : U.factorialG r = Ideal.span {c(ι,U) (d r)} * U.envelopeF r := by
      have he := congrArg (fun F : Masullo.System (B(U)) => F.level r)
        (factorialGSystem_eq_envelopeGSystem U)
      change U.factorialG r = U.envelopeG r at he
      rw [he]
      ext x
      exact (U.mem_envelopeG_iff r x).trans Ideal.mem_span_singleton_mul.symm
    obtain ⟨q, hq, hqs⟩ := hs.2.1
    rw [hG]
    apply Ideal.map_le_iff_le_comap.mp
    simp only [Ideal.map_mul]
    apply Ideal.mul_mono
    · rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        Ideal.span_singleton_le_span_singleton]
      exact sw344_13_factorial_dvd U b s q hq hqs r
    · exact Ideal.map_le_iff_le_comap.mpr (hs.2.2 r)
  · obtain ⟨q, hq, hqs⟩ := hs.2.1
    obtain ⟨q', hq', hqf⟩ := hf.2.1
    have hqq : q' = q := Units.ext (hq'.trans hq.symm)
    apply sw344_13_localized_ext U U b b hb f s
    · obtain ⟨e, he⟩ := sw344_13_localized_at_one U b hb
      refine ⟨e, ?_⟩
      have hq₁ : Units.map e.toMonoidHom q' = 1 :=
        Units.ext (show e (q' : L(ι,U,b)) = 1 by rw [hq', he])
      rw [hqf]
      change ((Units.map e.toMonoidHom (q' ^ b) : ℚˣ) : ℚ) = 1
      rw [map_zpow, hq₁, one_zpow, Units.val_one]
    · apply sw344_13_toric_ext
      · exact hqf.trans ((congrArg (fun t : (L(ι,U,b))ˣ => ((t ^ b : (L(ι,U,b))ˣ) : L(ι,U,b))) hqq).trans hqs.symm)
      · intro i
        exact (hf.1 i).trans (hs.1 i).symm

/-- Paper: Complete Lemma I.3.5.2.1, p. 99, clause (ii). The localized substitution. -/
def localizedSubstitution (hU : U.IsEnvelopePresentation) (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0) :
    L(ι,U,b) →+* L(ι,U,b) :=
  (existsUnique_localizedSubstitution U hU ht J₀ hJ b hb).exists.choose

theorem localizedSubstitution_X (hU : U.IsEnvelopePresentation) (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0) (i : ι) :
    localizedSubstitution U hU ht J₀ hJ b hb (loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i))) =
      loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i)) :=
  (existsUnique_localizedSubstitution U hU ht J₀ hJ b hb).exists.choose_spec.1 i

theorem localizedSubstitution_q (hU : U.IsEnvelopePresentation) (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0) :
    ∃ q : (L(ι,U,b))ˣ, (q : L(ι,U,b)) = loc(ι,U,b) (c(ι,U) Polynomial.X) ∧
      localizedSubstitution U hU ht J₀ hJ b hb (loc(ι,U,b) (c(ι,U) Polynomial.X)) = ↑(q ^ b) :=
  (existsUnique_localizedSubstitution U hU ht J₀ hJ b hb).exists.choose_spec.2.1

theorem localizedSubstitution_preserves (hU : U.IsEnvelopePresentation) (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0) (r : ℕ) :
    (U.factorialG r).map (loc(ι,U,b)) ≤
      ((U.factorialG r).map (loc(ι,U,b))).comap (localizedSubstitution U hU ht J₀ hJ b hb) :=
  (existsUnique_localizedSubstitution U hU ht J₀ hJ b hb).exists.choose_spec.2.2 r

section QuotientAutomorphisms

private theorem sw344_13_bijective_of_nilpotent {T : Type*} [CommRing T]
    (f : T →+* T) (t : T) (m : ℕ) (hn : t ^ m = 0)
    (u : Tˣ) (hu : f t = t * u) (hmod : ∀ x, t ∣ f x - x) :
    Function.Bijective f := by
  have hpow (n : ℕ) : f (t ^ n) = t ^ n * (u : T) ^ n := by
    rw [map_pow, hu, mul_pow]
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    suffices H : ∀ n : ℕ, t ^ n ∣ x by
      obtain ⟨z, hz⟩ := H m
      rwa [hn, zero_mul] at hz
    intro n
    induction n with
    | zero => rw [pow_zero]; exact one_dvd x
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      have he : t ^ n * f y = 0 := by
        apply ((u ^ n).isUnit).mul_left_cancel
        calc
          _ = f x := by rw [hy, map_mul f, hpow]; simp only [Units.val_pow_eq_pow_val]; ring
          _ = _ := by rw [hx, mul_zero]
      obtain ⟨z, hz⟩ := hmod y
      exact ⟨-z, by rw [hy, pow_succ]; linear_combination he - t ^ n * hz⟩
  · intro x
    suffices H : ∀ n : ℕ, ∃ y, t ^ n ∣ x - f y by
      obtain ⟨y, z, hz⟩ := H m
      rw [hn, zero_mul, sub_eq_zero] at hz
      exact ⟨y, hz.symm⟩
    intro n
    induction n with
    | zero => exact ⟨0, by rw [pow_zero]; exact one_dvd _⟩
    | succ n ih =>
      obtain ⟨y, z, hz⟩ := ih
      let v : T := ↑((u ^ n)⁻¹) * z
      have hv : (u : T) ^ n * v = z := by
        change (u : T) ^ n * (↑((u ^ n)⁻¹) * z) = z
        rw [← mul_assoc, ← Units.val_pow_eq_pow_val, Units.mul_inv, one_mul]
      obtain ⟨w, hw⟩ := hmod v
      refine ⟨y + t ^ n * v, (-(u : T) ^ n * w), ?_⟩
      rw [map_add, map_mul, hpow, pow_succ]
      linear_combination hz - t ^ n * (u : T) ^ n * hw - t ^ n * hv

section ExactFiber
namespace ExactChange
open scoped TensorProduct

-- Both kinds of presentation have the same integral special fibre, and it
-- embeds in the rational polynomial ring at q = 1.
private theorem fiber (hU : U.IsEnvelopePresentation) :
    Nonempty (trunc (B(U)) 1 ≃ₐ[P[ι]] U.C) ∧
      ∃ f : U.C →+* ℚ ⊗[ℤ] trunc (CommAlgCat.of P[ι] P[ι]) 1, Function.Injective f := by
  rcases hU with ⟨V, rfl⟩ | poly
  · obtain ⟨e⟩ := integral_fiber V
    obtain ⟨f, hf, _⟩ := integral_fiber_embedding V
    exact ⟨⟨(AlgEquiv.ofBijective _ (fractional_trunc V 0)).symm.trans e⟩, f, hf⟩
  · obtain ⟨f, hf, _⟩ := local_integral_fiber_embedding U poly
    exact ⟨local_integral_fiber U poly, f, hf⟩

private theorem fiber_map (hU : U.IsEnvelopePresentation) :
    ∃ ρ : B(U) →+* U.C, Function.Surjective ρ ∧
      RingHom.ker ρ = Ideal.span {parameter (B(U))} ∧
      ∀ x, ρ (iB(ι,U) x) = algebraMap P[ι] U.C x := by
  obtain ⟨e⟩ := (fiber U hU).1
  refine ⟨e.toRingHom.comp (reduction (B(U)) 1), e.surjective.comp Ideal.Quotient.mk_surjective,
    ?_, fun x => e.commutes x⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply]
  change e (reduction (B(U)) 1 x) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff]
  exact (Ideal.Quotient.eq_zero_iff_mem (I := level (parameter (B(U))) 1)).trans
    (by rw [level, pow_one])

private theorem factorial_at_one {T : Type*} [CommRing T] (f : S →+* T)
    (hf : f h = 0) (n : ℕ) : f (d n) = (n.factorial : T) := by
  rw [h, map_sub, map_one, sub_eq_zero] at hf
  rw [d_eq_prod, map_prod, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [qInt_eq_sum, map_sum, map_pow, hf, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_one]

private theorem equation_power (hU : U.IsEnvelopePresentation) (x : P[ι]) (hx : x ∈ U.J)
    (n : ℕ) : ∃ y : B(U), parameter (B(U)) ∣
      iB(ι,U) x ^ n - c(ι,U) (d n) * y := by
  obtain ⟨ρ, hsurj, hker, hc⟩ := fiber_map U hU
  have hh : ρ (parameter (B(U))) = 0 :=
    RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton_self _)
  have hd : ρ (c(ι,U) (d n)) = (n.factorial : U.C) :=
    factorial_at_one (ρ.comp (c(ι,U))) hh n
  have hxC : algebraMap P[ι] U.C x ∈ U.specialEnvelope.object.ideal :=
    U.specialEnvelope.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
  let δ := U.specialEnvelope.object.dividedPowers
  obtain ⟨y, hy⟩ := hsurj (δ.dpow n (algebraMap P[ι] U.C x))
  refine ⟨y, Ideal.mem_span_singleton.mp ?_⟩
  rw [← hker, RingHom.mem_ker, map_sub, map_mul, map_pow, hd, hy, hc, sub_eq_zero]
  exact (δ.factorial_mul_dpow_eq_pow (n := n) hxC).symm

private theorem equation_order (x : P[ι]) (hx : x ∈ U.J) (n : ℕ) :
    c(ι,U) (d n) * iB(ι,U) x ^ n ∈ U.factorialG n := by
  have he := congrArg (fun F : Masullo.System (B(U)) => F.level n)
    (factorialGSystem_eq_envelopeGSystem U)
  change U.factorialG n = U.envelopeG n at he
  rw [he, U.mem_envelopeG_iff]
  refine ⟨_, ?_, rfl⟩
  rw [U.mem_envelopeF_iff, ← map_pow, U.envelopeTau_algebraMap]
  let i : (P[ι] ⧸ U.a ^ n) →+* U.T n := Algebra.TensorProduct.includeRight.toRingHom
  have hm : x ^ n ∈ U.a ^ n := Ideal.pow_mem_pow (Ideal.mem_sup_left hx) _
  exact (congrArg i (Ideal.Quotient.eq_zero_iff_mem.mpr hm)).trans (map_zero i)

-- The first r powers supply the factorial modulo h, and the next r supply Fʳ.
private theorem equation_nilpotent (hU : U.IsEnvelopePresentation) (x : P[ι]) (hx : x ∈ U.J)
    (r m : ℕ+) : IsNilpotent (Ideal.Quotient.mk (I(U,r,m)) (iB(ι,U) x)) := by
  let mk := Ideal.Quotient.mk (I(U,r,m))
  let z := iB(ι,U) x
  let a := c(ι,U) (d r)
  have hz : mk (a * z ^ (r : ℕ)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (equation_order U x hx r))
  have hh : mk (parameter (B(U))) ^ (m : ℕ) = 0 := (map_pow mk _ _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  obtain ⟨y, hy⟩ := equation_power U hU x hx r
  obtain ⟨w, hw⟩ := map_dvd mk hy
  have he : mk z ^ ((r : ℕ) + (r : ℕ)) = mk (parameter (B(U))) * (w * mk z ^ (r : ℕ)) := by
    rw [map_mul, map_pow] at hz
    rw [map_sub, map_pow, map_mul] at hw
    rw [pow_add, ← mul_assoc, ← hw, sub_mul, mul_right_comm (mk a), hz, zero_mul, sub_zero]
  refine ⟨((r : ℕ) + (r : ℕ)) * (m : ℕ), ?_⟩
  rw [pow_mul, he, mul_pow, hh, zero_mul]

private theorem mixed_unit (hU : U.IsEnvelopePresentation) (J₀ : Ideal P₀[ι])
    (hJ : J₀.map const = U.J) (b : ℤ) (hu : IsUnit (b : P₀[ι] ⧸ J₀)) (r m : ℕ+) :
    IsUnit (b : Q(U,r,m)) := by
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx : (b : P₀[ι]) * x - 1 ∈ J₀ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, map_intCast, ha, sub_self]
  have hj : const ((b : P₀[ι]) * x - 1) ∈ U.J := hJ ▸ Ideal.mem_map_of_mem const hx
  have hn := equation_nilpotent U hU _ hj r m
  simp only [map_sub, map_mul, map_intCast, map_one] at hn
  have hunit := hn.isUnit_add_one
  rw [sub_add_cancel] at hunit
  exact isUnit_of_mul_isUnit_left hunit

private theorem denominator_unit {T : Type*} [CommRing T] (b : ℤ) (hu : IsUnit (b : T))
    (f : S →+* T) (hf : IsNilpotent (f h)) (s : substitutionDenominators b) : IsUnit (f s) := by
  apply scalar_unit f hf
  obtain ⟨a, ha⟩ := s
  change IsUnit ((a.eval 1 : ℤ) : T)
  induction ha using Submonoid.closure_induction with
  | one => rw [Polynomial.eval_one, Int.cast_one]; exact isUnit_one
  | mul x y _ _ hx hy => rw [Polynomial.eval_mul, Int.cast_mul]; exact hx.mul hy
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · rcases hx with hx | hx
      · rw [Set.mem_singleton_iff.mp hx, Polynomial.eval_X, Int.cast_one]; exact isUnit_one
      · rwa [Set.mem_singleton_iff.mp hx, Polynomial.eval_C]
    · rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, one_pow]
      simp only [qInt_eq_sum, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, Finset.sum_const, Finset.card_range, nsmul_one, Int.natCast_natAbs]
      rcases le_total 0 b with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Int.cast_neg]
        exact hu.neg

private theorem parameter_image (b : ℤ) (s : L(ι,U,b) →+* L(ι,U,b))
    (q : (L(ι,U,b))ˣ) (hq : (q : L(ι,U,b)) = loc(ι,U,b) (c(ι,U) Polynomial.X))
    (hqs : s (loc(ι,U,b) (c(ι,U) Polynomial.X)) = ↑(q ^ b)) :
    ∃ u : (L(ι,U,b))ˣ, s (loc(ι,U,b) (parameter (B(U)))) = loc(ι,U,b) (parameter (B(U))) * u :=
  parameter_unit b ((loc(ι,U,b)).comp (c(ι,U))) ((s.comp (loc(ι,U,b))).comp (c(ι,U))) q hq hqs
    (fun t => IsLocalization.map_units (L(ι,U,b)) (⟨_, t, t.property, rfl⟩ : N(ι,U,b)))

-- Compare the two maps in the rational embedding before reducing by Gᵣ.
private theorem fiber_congruence (hU : U.IsEnvelopePresentation) (b : ℤ) (hb : b ≠ 0)
    (s : L(ι,U,b) →+* L(ι,U,b))
    (hx : ∀ i, s (loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i))) = loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i)))
    (u : (L(ι,U,b))ˣ) (hu : s (loc(ι,U,b) (parameter (B(U)))) = loc(ι,U,b) (parameter (B(U))) * u)
    (z : B(U)) : loc(ι,U,b) (parameter (B(U))) ∣ s (loc(ι,U,b) z) - loc(ι,U,b) z := by
  obtain ⟨ρ, _, hρ, _⟩ := fiber_map U hU
  obtain ⟨i, hi⟩ := (fiber U hU).2
  let g := i.comp ρ
  have hker : RingHom.ker g = Ideal.span {parameter (B(U))} := by
    rw [← hρ]
    ext y
    rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ hi]
  have hg : g (parameter (B(U))) = 0 :=
    RingHom.mem_ker.mp (hker.symm ▸ Ideal.mem_span_singleton_self _)
  have hn : IsNilpotent (g (parameter (B(U)))) := ⟨1, by rw [pow_one, hg]⟩
  obtain ⟨l, hl⟩ := rational_lift U b hb g hn
  let v := s.comp (loc(ι,U,b))
  have he : l.comp v = g := by
    suffices hc : (l.comp v).comp (iB(ι,U)) = g.comp (iB(ι,U)) from
      rational_ext U _ _ (RingHom.congr_fun hc) hn
    apply sw344_13_toric_ext
    · have hX : iB(ι,U) (MvPolynomial.C Polynomial.X) = parameter (B(U)) + 1 := by
        change c(ι,U) Polynomial.X = c(ι,U) h + 1
        rw [h, map_sub, map_one, sub_add_cancel]
      simp only [RingHom.comp_apply, v, hX, map_add, map_one, hu, map_mul, hl, hg, zero_mul]
    · intro j
      simp only [RingHom.comp_apply, v, hx, hl]
  have hz := loc_kernel (N := N(ι,U,b)) g l hl (v z - loc(ι,U,b) z)
    (by rw [map_sub, hl, ← RingHom.comp_apply, he, sub_self])
  rwa [hker, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hz

end ExactChange
end ExactFiber

private theorem sw344_13_quotient_input (hU : U.IsEnvelopePresentation)
    (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0)
    (hu : IsUnit (b : P₀[ι] ⧸ J₀)) (r m : ℕ+) :
    let mk := Ideal.Quotient.mk (I(U,r,m))
    let s := localizedSubstitution U hU ht J₀ hJ b hb
    let t := mk (parameter (B(U)))
    ∃ l : L(ι,U,b) →+* Q(U,r,m),
      l.comp (loc(ι,U,b)) = mk ∧
      (∃ u : Q(U,r,m)ˣ, l (s (loc(ι,U,b) (parameter (B(U))))) = t * u) ∧
      ∀ x, t ∣ l (s (loc(ι,U,b) x)) - mk x := by
  intro mk s t
  have hunit := ExactChange.mixed_unit U hU J₀ hJ b hu r m
  have hn : IsNilpotent (mk (parameter (B(U)))) := by
    refine ⟨(m : ℕ), ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hd : ∀ d : N(ι,U,b), IsUnit (mk d) := by
    rintro ⟨_, x, hx, rfl⟩
    exact ExactChange.denominator_unit b hunit (mk.comp (c(ι,U))) hn ⟨x, hx⟩
  let l : L(ι,U,b) →+* Q(U,r,m) := IsLocalization.lift hd
  have hl (x) : l (loc(ι,U,b) x) = mk x := IsLocalization.lift_eq hd x
  obtain ⟨q, hq, hqs⟩ := localizedSubstitution_q U hU ht J₀ hJ b hb
  obtain ⟨u, htu⟩ := ExactChange.parameter_image U b s q hq hqs
  refine ⟨l, RingHom.ext hl, ⟨Units.map l.toMonoidHom u, ?_⟩, fun x => ?_⟩
  · rw [htu, map_mul, hl]
    rfl
  · have hcon := ExactChange.fiber_congruence U hU b hb s
      (localizedSubstitution_X U hU ht J₀ hJ b hb) u htu x
    have H := map_dvd l hcon
    rw [map_sub, hl, hl] at H
    exact H

end QuotientAutomorphisms

/-- Paper: Complete Lemma I.3.5.2.1, p. 99, clause (ii), second sentence.
If b is invertible on P⁰/J⁰, the localized substitution induces an automorphism
on the original mixed quotient, characterized by its localization square. -/
theorem existsUnique_quotientSubstitution (hU : U.IsEnvelopePresentation) (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0)
    (hu : IsUnit (b : P₀[ι] ⧸ J₀)) (r m : ℕ+) :
    ∃! e : Q(U,r,m) ≃+* Q(U,r,m),
      ∃ l : L(ι,U,b) →+* Q(U,r,m),
        l.comp (loc(ι,U,b)) = Ideal.Quotient.mk (I(U,r,m)) ∧
        e.toRingHom.comp (Ideal.Quotient.mk (I(U,r,m))) =
          (l.comp (localizedSubstitution U hU ht J₀ hJ b hb)).comp (loc(ι,U,b)) := by
  let mk := Ideal.Quotient.mk (I(U,r,m))
  let s := localizedSubstitution U hU ht J₀ hJ b hb
  let t := mk (parameter (B(U)))
  obtain ⟨l, hl, ⟨u, htu⟩, hmod⟩ := sw344_13_quotient_input U hU ht J₀ hJ b hb hu r m
  have hn : t ^ (m : ℕ) = 0 := (map_pow mk _ _).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  let v := (l.comp s).comp (loc(ι,U,b))
  have hg : (U.factorialG r).map (loc(ι,U,b)) ≤ RingHom.ker l := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact (RingHom.congr_fun hl x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left hx))
  have hv : I(U,r,m) ≤ RingHom.ker v := by
    refine sup_le (fun x hx => hg (localizedSubstitution_preserves U hU ht J₀ hJ b hb r
      (Ideal.mem_map_of_mem _ hx))) ?_
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
    change (l (s (loc(ι,U,b) (parameter (B(U)))))) ^ (m : ℕ) = 0
    rw [htu, mul_pow, hn, zero_mul]
  let f := Ideal.Quotient.lift _ v fun _ hx => RingHom.mem_ker.mp (hv hx)
  have hf : f.comp mk = v := RingHom.ext fun _ => rfl
  have hft : f t = t * u := htu
  have hfm (x : Q(U,r,m)) : t ∣ f x - x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hmod y
  let e := RingEquiv.ofBijective f (sw344_13_bijective_of_nilpotent f t m hn u hft hfm)
  refine ⟨e, ⟨l, hl, hf⟩, fun e' ⟨l', hl', he'⟩ => ?_⟩
  have he : e.toRingHom.comp mk = v := hf
  have hl₁ : l' = l := IsLocalization.ringHom_ext (N(ι,U,b)) (hl'.trans hl.symm)
  rw [hl₁] at he'
  apply RingEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact RingHom.congr_fun (he'.trans he.symm) y

/-- Paper: Complete Lemma I.3.5.2.1, p. 99, clause (ii). The automorphism of the original mixed
quotient induced by the localized substitution. -/
def quotientSubstitution (hU : U.IsEnvelopePresentation) (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0)
    (hu : IsUnit (b : P₀[ι] ⧸ J₀)) (r m : ℕ+) : Q(U,r,m) ≃+* Q(U,r,m) :=
  (existsUnique_quotientSubstitution U hU ht J₀ hJ b hb hu r m).exists.choose

theorem quotientSubstitution_comp_mk (hU : U.IsEnvelopePresentation) (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0)
    (hu : IsUnit (b : P₀[ι] ⧸ J₀)) (r m : ℕ+) :
    ∃ l : L(ι,U,b) →+* Q(U,r,m),
      l.comp (loc(ι,U,b)) = Ideal.Quotient.mk (I(U,r,m)) ∧
      (quotientSubstitution U hU ht J₀ hJ b hb hu r m).toRingHom.comp
        (Ideal.Quotient.mk (I(U,r,m))) =
          (l.comp (localizedSubstitution U hU ht J₀ hJ b hb)).comp (loc(ι,U,b)) :=
  (existsUnique_quotientSubstitution U hU ht J₀ hJ b hb hu r m).exists.choose_spec

/-- Paper: Complete Lemma I.3.5.2.1, p. 99, clause (ii), compatibility.
The substitutions commute with the quotient maps in both r and m. -/
theorem quotientSubstitution_factor (hU : U.IsEnvelopePresentation) (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (hJ : J₀.map const = U.J) (b : ℤ) (hb : b ≠ 0)
    (hu : IsUnit (b : P₀[ι] ⧸ J₀)) {r r' m m' : ℕ+} (hr : r ≤ r') (hm : m ≤ m') :
    let f : Q(U,r',m') →+* Q(U,r,m) := Ideal.Quotient.factor
      (sup_le_sup (U.factorialGSystem.anti (show (r : ℕ) ≤ r' from hr))
        (Ideal.span_singleton_le_span_singleton.mpr
          (pow_dvd_pow _ (show (m : ℕ) ≤ m' from hm))))
    f.comp (quotientSubstitution U hU ht J₀ hJ b hb hu r' m').toRingHom =
      (quotientSubstitution U hU ht J₀ hJ b hb hu r m).toRingHom.comp f := by
  dsimp only
  obtain ⟨l, hl, he⟩ := quotientSubstitution_comp_mk U hU ht J₀ hJ b hb hu r m
  obtain ⟨l', hl', he'⟩ := quotientSubstitution_comp_mk U hU ht J₀ hJ b hb hu r' m'
  let f : Q(U,r',m') →+* Q(U,r,m) := Ideal.Quotient.factor
    (sup_le_sup (U.factorialGSystem.anti (show (r : ℕ) ≤ r' from hr))
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (show (m : ℕ) ≤ m' from hm))))
  have hcomp : f.comp l' = l := by
    apply IsLocalization.ringHom_ext (N(ι,U,b))
    rw [RingHom.comp_assoc, hl', hl]
    exact RingHom.ext fun _ => rfl
  change f.comp _ = RingHom.comp _ f
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy := RingHom.congr_fun he y
  have hy' := RingHom.congr_fun he' y
  simp only [RingHom.comp_apply] at hy hy' ⊢
  rw [hy', show f (Ideal.Quotient.mk (I(U,r',m')) y) = Ideal.Quotient.mk (I(U,r,m)) y
      from Ideal.Quotient.factor_mk _ _, hy]
  exact RingHom.congr_fun hcomp _


section Relabelling

variable (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)

private theorem sw344_13_G_map (r : ℕ) :
    U.factorialG r ≤ (V.factorialG r).comap g.tensorMap := by
  cases r with
  | zero => exact le_of_eq Ideal.comap_top.symm
  | succ n =>
    let r : ℕ+ := ⟨n + 1, n.succ_pos⟩
    let j : P[ι] ⧸ U.a ^ (r : ℕ) →+* P[κ] ⧸ V.a ^ (r : ℕ) :=
      Ideal.quotientMap _ g.toRingHom (Ideal.map_le_iff_le_comap.mp (by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr g.carries) _))
    let k : U.T r →+* V.T r := (rationalMap j).toRingHom
    have hk : (V.factorialOrderProjection r).comp g.tensorMap =
        k.comp (U.factorialOrderProjection r) := by
      apply RingHom.ext
      intro x
      change (IsLocalization.lift _ : Localization (adamsDenoms P[κ]) →+* V.T r)
          (V.toAmbient.multiplication V.J (g.tensorMap x)) =
        k ((IsLocalization.lift _ : Localization (adamsDenoms P[ι]) →+* U.T r)
          (U.toAmbient.multiplication U.J x))
      rw [g.multiplication_natural]
      suffices H : (IsLocalization.lift _ : Localization (adamsDenoms P[κ]) →+* V.T r).comp
          g.adamsMap = k.comp (IsLocalization.lift _ : Localization (adamsDenoms P[ι]) →+* U.T r) by
        exact RingHom.congr_fun H _
      apply IsLocalization.ringHom_ext (adamsDenoms P[ι])
      apply RingHom.ext
      intro y
      simp only [RingHom.comp_apply, g.adamsMap_algebraMap, IsLocalization.lift_eq]
      symm
      exact Algebra.TensorProduct.map_tmul _ _ _ _
    intro x hx
    rw [Presentation.factorialG, Submodule.mem_smul_pointwise_iff_exists] at hx
    rw [Ideal.mem_comap, Presentation.factorialG, Submodule.mem_smul_pointwise_iff_exists]
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨g.tensorMap y, RingHom.mem_ker.mpr ?_, ?_⟩
    · have hy' := RingHom.congr_fun hk y
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mem_ker.mp hy, map_zero] at hy'
      exact hy'
    · simp only [smul_eq_mul, map_mul, g.tensorMap_scalar]

private theorem sw344_13_mixed_map (r m : ℕ+) :
    I(U,r,m) ≤ (I(V,r,m)).comap g.tensorMap := by
  apply sup_le ((sw344_13_G_map U V g r).trans (Ideal.comap_mono le_sup_left))
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow,
    show g.tensorMap (parameter (B(U))) = parameter (B(V)) from g.tensorMap_scalar h]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

private theorem sw344_13_localized_map_denoms (b : ℤ) :
    N(ι,U,b) ≤ (N(κ,V,b)).comap g.tensorMap := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ht, (g.tensorMap_scalar t).symm⟩

private theorem sw344_13_localized_naturality
    (a : ι → κ) (ha : g.toRingHom = (MvPolynomial.rename (R := S) a).toRingHom)
    (b : ℤ) (hb : b ≠ 0) (s : L(ι,U,b) →+* L(ι,U,b)) (s' : L(κ,V,b) →+* L(κ,V,b))
    (hx : ∀ i, s (loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i))) = loc(ι,U,b) (iB(ι,U) (MvPolynomial.X i)))
    (hx' : ∀ i, s' (loc(κ,V,b) (iB(κ,V) (MvPolynomial.X i))) = loc(κ,V,b) (iB(κ,V) (MvPolynomial.X i)))
    (q : (L(ι,U,b))ˣ) (hq : (q : L(ι,U,b)) = loc(ι,U,b) (c(ι,U) Polynomial.X))
    (hqₛ : s (loc(ι,U,b) (c(ι,U) Polynomial.X)) = ↑(q ^ b))
    (q' : (L(κ,V,b))ˣ) (hq' : (q' : L(κ,V,b)) = loc(κ,V,b) (c(κ,V) Polynomial.X))
    (hqₛ' : s' (loc(κ,V,b) (c(κ,V) Polynomial.X)) = ↑(q' ^ b)) :
    let G : L(ι,U,b) →+* L(κ,V,b) :=
      IsLocalization.map _ g.tensorMap (sw344_13_localized_map_denoms U V g b)
    G.comp s = s'.comp G := by
  intro G
  have hG (x : B(U)) : G (loc(ι,U,b) x) = loc(κ,V,b) (g.tensorMap x) :=
    IsLocalization.map_eq (M := N(ι,U,b)) (T := N(κ,V,b))
      (sw344_13_localized_map_denoms U V g b) x
  have hGq : G (loc(ι,U,b) (c(ι,U) Polynomial.X)) = loc(κ,V,b) (c(κ,V) Polynomial.X) := by
    rw [hG]
    exact congrArg (loc(κ,V,b)) (g.tensorMap_scalar Polynomial.X)
  have hqq : Units.map G.toMonoidHom q = q' := Units.ext ((congrArg G hq).trans (hGq.trans hq'.symm))
  have hqs : G (s (loc(ι,U,b) (c(ι,U) Polynomial.X))) = ↑(q' ^ b) := by
    rw [hqₛ]
    change ((Units.map G.toMonoidHom (q ^ b) : (L(κ,V,b))ˣ) : L(κ,V,b)) = ↑(q' ^ b)
    rw [map_zpow, hqq]
  apply sw344_13_localized_ext U V b b hb
  · obtain ⟨e, he⟩ := sw344_13_localized_at_one V b hb
    refine ⟨e, ?_⟩
    have hunit : Units.map e.toMonoidHom q' = 1 :=
      Units.ext (show e (q' : L(κ,V,b)) = 1 by rw [hq', he])
    rw [RingHom.comp_apply, hqs]
    change ((Units.map e.toMonoidHom (q' ^ b) : ℚˣ) : ℚ) = 1
    rw [map_zpow, hunit, one_zpow, Units.val_one]
  · apply sw344_13_toric_ext
    · simp only [RingHom.comp_apply]
      exact hqs.trans ((congrArg s' hGq).trans hqₛ').symm
    · intro i
      have hX : g.toRingHom (MvPolynomial.X i) = MvPolynomial.X (a i) := by
        rw [ha]
        exact MvPolynomial.rename_X _ _
      simp only [RingHom.comp_apply]
      rw [hx, hG, g.tensorMap_algebraMap, hX, hx']

private theorem sw344_13_target_unit (J₀ : Ideal P₀[ι]) (J₀' : Ideal P₀[κ])
    (hJ : J₀.map const = U.J) (hJ' : J₀'.map const = V.J)
    (a : ι → κ) (ha : g.toRingHom = (MvPolynomial.rename (R := S) a).toRingHom)
    (b : ℤ) (hu : IsUnit (b : P₀[ι] ⧸ J₀)) : IsUnit (b : P₀[κ] ⧸ J₀') := by
  let ev : P[κ] →+* P₀[κ] := MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ))
  let ren := (MvPolynomial.rename (R := ℤ) a).toRingHom
  have hren : ev.comp (g.toRingHom.comp const) = ren := by
    apply MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
    intro i
    simp only [RingHom.comp_apply, MvPolynomial.map_X, ha,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X, ev, ren]
  have hconst : ev.comp const = RingHom.id P₀[κ] := by
    apply MvPolynomial.ringHom_ext' (RingHom.ext_int _ _)
    intro i
    simp only [RingHom.comp_apply, MvPolynomial.map_X, ev, RingHom.id_apply]
  have hle : V.a ≤ J₀'.comap ev := by
    rw [Presentation.a, ← hJ', sup_le_iff]
    constructor
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, hconst, Ideal.map_id]
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      have hzero : ev (algebraMap S P[κ] h) = 0 := by
        change MvPolynomial.map (Polynomial.evalRingHom (1 : ℤ)) (MvPolynomial.C h) = 0
        rw [MvPolynomial.map_C, h, map_sub, map_one, show (Polynomial.evalRingHom (1 : ℤ)) Polynomial.X = 1
          from Polynomial.eval_X, sub_self, map_zero]
      rw [hzero]
      exact J₀'.zero_mem
  have hrenJ : J₀ ≤ J₀'.comap ren := by
    intro x hx
    have hy : const x ∈ U.J := hJ ▸ Ideal.mem_map_of_mem const hx
    change ren x ∈ J₀'
    rw [← RingHom.congr_fun hren x]
    exact hle (g.carries (Ideal.mem_sup_left hy))
  let f := Ideal.quotientMap J₀' ren hrenJ
  exact (map_intCast f b) ▸ hu.map f

/-- Paper: Complete Lemma I.3.5.2.1, p. 99, clause (ii), naturality.
Relabelling variables of a constant presentation commutes with the automorphism
of every original mixed quotient. -/
theorem quotientSubstitution_natural (hU : U.IsEnvelopePresentation) (hV : V.IsEnvelopePresentation)
    (ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (ht' : ∀ (p : Nat.Primes) (i : κ),
      V.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (J₀' : Ideal P₀[κ]) (hJ : J₀.map const = U.J) (hJ' : J₀'.map const = V.J)
    (a : ι → κ) (ha : g.toRingHom = (MvPolynomial.rename (R := S) a).toRingHom)
    (b : ℤ) (hb : b ≠ 0) (hu : IsUnit (b : P₀[ι] ⧸ J₀)) (r m : ℕ+) :
    let hu' : IsUnit (b : P₀[κ] ⧸ J₀') := by exact sw344_13_target_unit U V g J₀ J₀' hJ hJ' a ha b hu
    let f := Ideal.quotientMap (I(V,r,m)) g.tensorMap (by exact sw344_13_mixed_map U V g r m)
    f.comp (quotientSubstitution U hU ht J₀ hJ b hb hu r m).toRingHom =
      (quotientSubstitution V hV ht' J₀' hJ' b hb hu' r m).toRingHom.comp f := by
  intro hu' f
  let s := localizedSubstitution U hU ht J₀ hJ b hb
  let s' := localizedSubstitution V hV ht' J₀' hJ' b hb
  let G : L(ι,U,b) →+* L(κ,V,b) :=
    IsLocalization.map _ g.tensorMap (sw344_13_localized_map_denoms U V g b)
  have hG (x : B(U)) : G (loc(ι,U,b) x) = loc(κ,V,b) (g.tensorMap x) :=
    IsLocalization.map_eq (M := N(ι,U,b)) (T := N(κ,V,b))
      (sw344_13_localized_map_denoms U V g b) x
  obtain ⟨q, hq, hqs⟩ := localizedSubstitution_q U hU ht J₀ hJ b hb
  obtain ⟨q', hq', hqs'⟩ := localizedSubstitution_q V hV ht' J₀' hJ' b hb
  have hcomm : G.comp s = s'.comp G :=
    sw344_13_localized_naturality U V g a ha b hb s s'
      (localizedSubstitution_X U hU ht J₀ hJ b hb)
      (localizedSubstitution_X V hV ht' J₀' hJ' b hb) q hq hqs q' hq' hqs'
  obtain ⟨l, hl, hs⟩ := quotientSubstitution_comp_mk U hU ht J₀ hJ b hb hu r m
  obtain ⟨l', hl', hs'⟩ := quotientSubstitution_comp_mk V hV ht' J₀' hJ' b hb hu' r m
  have hcomp : f.comp l = l'.comp G := by
    apply IsLocalization.ringHom_ext (N(ι,U,b))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply]
    have hlx := RingHom.congr_fun hl x
    have hlx' := RingHom.congr_fun hl' (g.tensorMap x)
    simp only [RingHom.comp_apply] at hlx hlx'
    rw [hG, hlx, hlx']
    exact Ideal.quotientMap_mk
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [RingHom.comp_apply]
  change f (quotientSubstitution U hU ht J₀ hJ b hb hu r m (Ideal.Quotient.mk _ y)) =
    quotientSubstitution V hV ht' J₀' hJ' b hb hu' r m (Ideal.Quotient.mk _ (g.tensorMap y))
  have hsy := RingHom.congr_fun hs y
  have hsy' := RingHom.congr_fun hs' (g.tensorMap y)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hsy hsy'
  rw [hsy, hsy']
  change f (l (s (loc(ι,U,b) y))) = l' (s' (loc(κ,V,b) (g.tensorMap y)))
  have hc := RingHom.congr_fun hcomp (s (loc(ι,U,b) y))
  have hc' := RingHom.congr_fun hcomm (loc(ι,U,b) y)
  exact hc.trans (congrArg l' (hc'.trans (congrArg s' (hG y))))

local notation "D(" U ")" => Presentation.factorialHabiroEnvelope U
local notation "pI(" U "," p ")" =>
  Ideal.span {((@Coe.coe Nat.Primes ℕ Nat.Primes.coeNat p : ℕ) : D(U)), Presentation.toFactorialHabiroEnvelope U (parameter (B(U)))}
local notation "pQ(" U "," p "," n ")" => (D(U) ⧸ pI(U,p) ^ (n : ℕ))
local notation "pι(" U "," p "," n ")" =>
  RingHom.comp (Ideal.Quotient.mk (pI(U,p) ^ (n : ℕ)))
    (RingHom.comp (Presentation.toFactorialHabiroEnvelope U)
      (AlgHom.toRingHom (Ambient.includeFraction (Presentation.toAmbient U) (Presentation.J U) p)))
local notation "E(" U "," p ")" => Ambient.Ef (Presentation.toAmbient U) (Presentation.J U) p

private theorem sw344_13_frobenius_on_factor (p : Nat.Primes) (x : E(U,p)) :
    U.toAmbient.localizationFrobenius p x ∈ E(U,p) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let := U.toAmbient.localizationDelta p
  rw [← show TauCeti.DeltaRing.frobenius p.val (Localization (U.toAmbient.denoms p)) =
      U.toAmbient.localizationFrobenius p from TauCeti.DeltaRing.frobenius_ofFrobeniusLift _ _ _,
    TauCeti.DeltaRing.frobenius_apply]
  exact (E(U,p)).add_mem ((E(U,p)).pow_mem x.property _)
    ((E(U,p)).mul_mem ((E(U,p)).natCast_mem _) (U.toAmbient.delta_mem_Ef U.J p _ x.property))

section CyclotomicQuotient

local notation "tₚ(" p ")" => Polynomial.cyclotomic (p : ℕ) ℤ
local notation "iD(" U ")" => Presentation.toFactorialHabiroEnvelope U
local notation "iE(" U "," p ")" => (Ambient.includeFraction (Presentation.toAmbient U) (Presentation.J U) p)
local notation "tD(" U "," p "," n ")" =>
  Ideal.span {iD(U) (Presentation.factorialScalar U (tₚ(p) ^ (n : ℕ)))}

private theorem owe352_factorial_equations (hU : U.IsEnvelopePresentation) :
    U.HasFactorialEquations := by
  rcases hU with ⟨W, rfl⟩ | hpoly
  · exact .regular W
  · exact .locallyRegular U hpoly

private theorem owe352_cyclotomic_mem {A : Type*} [CommRing A] (f : S →+* A) (p : Nat.Primes) :
    f (tₚ(p)) ∈ Ideal.span {(p.val : A), f h} := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have he : (tₚ(p)).eval 1 = (p.val : ℤ) := Polynomial.eval_one_cyclotomic_prime
  obtain ⟨a, ha⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := tₚ(p))
  rw [he, Polynomial.C_1, ← show h = Polynomial.X - 1 from rfl,
    eq_intCast Polynomial.C, Int.cast_natCast] at ha
  have hf := congrArg f ha
  rw [map_sub, map_natCast, map_mul] at hf
  rw [sub_eq_iff_eq_add'.mp hf]
  exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem owe352_cyclotomic_quotient (hU : U.IsEnvelopePresentation)
    (p : Nat.Primes) (n : ℕ+) :
    ∃ e : scalarTrunc (P := P[ι]) E(U,p) (tₚ(p)) n ≃+* (D(U) ⧸ tD(U,p,n)),
      ∀ x : E(U,p), e (scalarReduction E(U,p) (tₚ(p)) n x) =
        Ideal.Quotient.mk (tD(U,p,n)) (iD(U) (iE(U,p) x)) := by
  have h₁ : Function.Bijective (U.toAmbient.factorTrunc U.J p (tₚ(p)) n) := by
    have hb := U.toAmbient.factorTrunc_bijective U.J p (a := 1) le_rfl n.pos
    have hp : p.val ^ 1 = (p : ℕ) := pow_one _
    rw [hp] at hb
    exact hb
  let e₁ := RingEquiv.ofBijective _ h₁
  have hI : level (c(ι,U) (tₚ(p))) (n : ℕ) =
      Ideal.span {U.factorialScalar (tₚ(p) ^ (n : ℕ))} := by
    rw [level, Ideal.span_singleton_pow, Presentation.factorialScalar, map_pow, map_pow]
    rfl
  let e₂ : scalarTrunc (P := P[ι]) (B(U)) (tₚ(p)) n ≃+*
      (B(U) ⧸ Ideal.span {U.factorialScalar (tₚ(p) ^ (n : ℕ))}) :=
    Ideal.quotEquivOfEq hI
  let e₃ := RingEquiv.ofBijective _ (U.factorialScalarReduction_cyclotomic_bijective
    (owe352_factorial_equations U hU) p.property.one_lt n.pos)
  refine ⟨e₁.trans (e₂.trans e₃), fun x => ?_⟩
  change e₃ (e₂ (e₁ (scalarReduction E(U,p) (tₚ(p)) n x))) = _
  have he₁ : e₁ (scalarReduction E(U,p) (tₚ(p)) n x) =
      scalarReduction (B(U)) (tₚ(p)) n (iE(U,p) x) :=
    scalarTruncMap_reduction (P := P[ι]) (P' := P[ι]) (iE(U,p)).toRingHom
      (tₚ(p)) ((iE(U,p)).commutes (algebraMap S P[ι] (tₚ(p)))) n x
  rw [he₁]
  change U.factorialScalarReduction _ (Ideal.quotEquivOfEq hI (Ideal.Quotient.mk _ (iE(U,p) x))) = _
  rw [Ideal.quotEquivOfEq_mk, Presentation.factorialScalarReduction, Ideal.quotientMap_mk]

/-- The inclusion of the p-factor surjects onto the quotient of the factorial
Habiro envelope by each positive power of (p,h). -/
theorem factorialQuotient_includeFraction_surjective (hU : U.IsEnvelopePresentation)
    (p : Nat.Primes) (n : ℕ+) : Function.Surjective (pι(U,p,n)) := by
  obtain ⟨e, he⟩ := owe352_cyclotomic_quotient U hU p n
  have hle : tD(U,p,n) ≤ pI(U,p) ^ (n : ℕ) := by
    rw [Ideal.span_singleton_le_iff_mem, Presentation.factorialScalar, map_pow, map_pow, map_pow]
    exact Ideal.pow_mem_pow (owe352_cyclotomic_mem ((iD(U)).comp (c(ι,U))) p) n
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.factor_surjective hle y
  obtain ⟨x, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := scalarReduction_surjective E(U,p) _ _ x
  refine ⟨x, ?_⟩
  rw [he, Ideal.Quotient.factor_mk]
  rfl

private theorem owe352_frobenius_preserves {A : Type*} [CommRing A] (p : Nat.Primes)
    [Fact p.val.Prime] [TauCeti.DeltaRing p.val A] (K : Ideal A) (hp : (p.val : A) ∈ K) :
    K.map (TauCeti.DeltaRing.frobenius p.val A) ≤ K := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  rw [Ideal.mem_comap, TauCeti.DeltaRing.frobenius_apply]
  exact K.add_mem (K.pow_mem_of_mem hx p.val p.property.pos) (K.mul_mem_right _ hp)

private theorem owe352_complete_factor_lift (hU : U.IsEnvelopePresentation)
    (p : Nat.Primes) (n : ℕ+) {T : Type*} [CommRing T] (f : E(U,p) →+* T)
    (hf : level (algebraMap P[ι] E(U,p) (MvPolynomial.C (tₚ(p)))) n ≤ RingHom.ker f) :
    ∃ k : D(U) →+* T, ∀ x : E(U,p), k (iD(U) (iE(U,p) x)) = f x := by
  let g : scalarTrunc (P := P[ι]) E(U,p) (tₚ(p)) n →+* T :=
    Ideal.Quotient.lift _ f (fun _ hx => RingHom.mem_ker.mp (hf hx))
  obtain ⟨e, he⟩ := owe352_cyclotomic_quotient U hU p n
  refine ⟨g.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk (tD(U,p,n)))), fun x => ?_⟩
  change g (e.symm (Ideal.Quotient.mk _ (iD(U) (iE(U,p) x)))) = f x
  rw [← he, RingEquiv.symm_apply_apply]
  exact Ideal.Quotient.lift_mk _ _ _

private theorem sw344_13_factorialFrobenius_exists (hU : U.IsEnvelopePresentation)
    (p : Nat.Primes) (n : ℕ+) :
    ∃ F : pQ(U,p,n) →+* pQ(U,p,n),
      ∀ x : E(U,p), F (pι(U,p,n) x) =
        pι(U,p,n) ⟨U.toAmbient.localizationFrobenius p x, sw344_13_frobenius_on_factor U p x⟩ := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let φ := TauCeti.DeltaRing.frobenius p.val E(U,p)
  let j := (iD(U)).comp (iE(U,p)).toRingHom
  let σ : S →+* E(U,p) := (algebraMap P[ι] E(U,p)).comp MvPolynomial.C
  let K : Ideal E(U,p) := Ideal.span {(p.val : E(U,p)), σ h}
  have hjh : j (σ h) = iD(U) (parameter (B(U))) :=
    congrArg (iD(U)) ((iE(U,p)).commutes (algebraMap S P[ι] h))
  have hK : K.map j = pI(U,p) := by
    simp only [K, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, hjh]
  have hφ : (K ^ (n : ℕ)).map φ ≤ K ^ (n : ℕ) := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono
      (owe352_frobenius_preserves p K (Ideal.subset_span (Set.mem_insert _ _))) _
  let f := (pι(U,p,n)).comp φ
  have hf : K ^ (n : ℕ) ≤ RingHom.ker f := by
    intro x hx
    have hφx := hφ (Ideal.mem_map_of_mem φ hx)
    change Ideal.Quotient.mk _ (j (φ x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hK, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem j hφx
  have ht : level (σ (tₚ(p))) n ≤ K ^ (n : ℕ) := by
    apply Ideal.pow_right_mono
    exact (Ideal.span_singleton_le_iff_mem _).mpr (owe352_cyclotomic_mem σ p)
  obtain ⟨k, hk⟩ := owe352_complete_factor_lift U hU p n f (ht.trans hf)
  have hk₀ : pI(U,p) ^ (n : ℕ) ≤ RingHom.ker k := by
    have heq : pI(U,p) ^ (n : ℕ) = (K ^ (n : ℕ)).map j := by rw [Ideal.map_pow, hK]
    refine heq.le.trans (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    change k (j x) = 0
    rw [show k (j x) = f x from hk x]
    exact hf hx
  refine ⟨Ideal.Quotient.lift _ k (fun _ hx => RingHom.mem_ker.mp (hk₀ hx)), fun x => ?_⟩
  change k (j x) = pι(U,p,n) _
  rw [show k (j x) = f x from hk x]
  change pι(U,p,n) (φ x) = pι(U,p,n) _
  apply congrArg (pι(U,p,n))
  apply Subtype.ext
  let := U.toAmbient.localizationDelta p
  have hδ : TauCeti.DeltaRing.IsDeltaMap p.val (E(U,p)).val.toRingHom :=
    TauCeti.DeltaRing.isDeltaMap_subtype_subring
      (E(U,p)).toSubring (U.toAmbient.delta_mem_Ef U.J p)
  exact (hδ.map_frobenius x).trans
    (RingHom.congr_fun (TauCeti.DeltaRing.frobenius_ofFrobeniusLift _ _ _) x.val)

end CyclotomicQuotient

/-- Paper: Complete Lemma I.3.5.2.1, p. 99, clause (i). The finite Frobenius on the G-completion
is characterized by its restriction to the p-factor. -/
theorem existsUnique_factorialFrobeniusMod (hU : U.IsEnvelopePresentation)
    (p : Nat.Primes) (n : ℕ+) :
    ∃! F : pQ(U,p,n) →+* pQ(U,p,n),
      ∀ x : E(U,p), F (pι(U,p,n) x) =
        pι(U,p,n) ⟨U.toAmbient.localizationFrobenius p x, by exact sw344_13_frobenius_on_factor U p x⟩ := by
  obtain ⟨F, hF⟩ := sw344_13_factorialFrobenius_exists U hU p n
  refine ⟨F, hF, fun F' hF' => ?_⟩
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := factorialQuotient_includeFraction_surjective U hU p n x
  exact (hF' y).trans (hF y).symm

/-- Paper: Complete Lemma I.3.5.2.1, p. 99, clause (i). The toric Frobenius on the quotient of the
factorial completion by (p,h)ⁿ. -/
def factorialFrobeniusMod (hU : U.IsEnvelopePresentation) (p : Nat.Primes) (n : ℕ+) :
    pQ(U,p,n) →+* pQ(U,p,n) :=
  (existsUnique_factorialFrobeniusMod U hU p n).exists.choose

theorem factorialFrobeniusMod_include (hU : U.IsEnvelopePresentation)
    (p : Nat.Primes) (n : ℕ+) (x : E(U,p)) :
    factorialFrobeniusMod U hU p n (pι(U,p,n) x) =
      pι(U,p,n) ⟨U.toAmbient.localizationFrobenius p x, by exact sw344_13_frobenius_on_factor U p x⟩ :=
  (existsUnique_factorialFrobeniusMod U hU p n).exists.choose_spec x

private theorem sw344_13_prime_map (p : Nat.Primes) (n : ℕ+) :
    pI(U,p) ^ (n : ℕ) ≤
      (pI(V,p) ^ (n : ℕ)).comap (Presentation.factorialHabiroEnvelopeMap g) := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow]
  apply Ideal.pow_right_mono
  have hh : Presentation.factorialHabiroEnvelopeMap g (U.toFactorialHabiroEnvelope (parameter (B(U)))) =
      V.toFactorialHabiroEnvelope (parameter (B(V))) := by
    change (U.factorialGSystem.map V.factorialGSystem g.tensorMap id monotone_id _)
        (U.factorialGSystem.of (parameter (B(U)))) = V.factorialGSystem.of (parameter (B(V)))
    rw [Masullo.System.map_of]
    exact congrArg V.factorialGSystem.of (g.tensorMap_scalar h)
  simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, hh, le_refl]

private theorem sw344_13_localization_frobenius_coeff {P : Type u} [CommRing P] [Algebra S P]
    (L : Ambient P) (p : Nat.Primes) (x : P) :
    L.localizationFrobenius p (algebraMap P _ x) =
      algebraMap P _ (L.lambda.adams p.val x) := by
  let := L.deltaRing p
  rw [Ambient.localizationFrobenius]
  exact (IsLocalization.map_eq (M := L.denoms p) (T := L.denoms p)
    (fun {_} hx => L.denoms_stable p _ hx) x).trans
      (congrArg (algebraMap P _) (L.frobenius_deltaRing p x))

private theorem sw344_13_factor_frobenius_map (p : Nat.Primes) :
    (g.localized p).comp (U.toAmbient.localizationFrobenius p) =
      (V.toAmbient.localizationFrobenius p).comp (g.localized p) := by
  have hg (x : P[ι]) : g.localized p (algebraMap P[ι] _ x) =
      algebraMap P[κ] _ (g.toRingHom x) := IsLocalization.map_eq (g.maps_denoms p) x
  apply IsLocalization.ringHom_ext (U.toAmbient.denoms p)
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, sw344_13_localization_frobenius_coeff, hg]
  exact congrArg (algebraMap P[κ] (Localization (V.toAmbient.denoms p)))
    (g.toPreLambdaHom.map_adams p.val x)

/-- Paper: Complete Lemma I.3.5.2.1, p. 99, clause (i), naturality.
Relabelling variables commutes with the toric Frobenius on each quotient of the
factorial completion by a positive power of (p,h). -/
theorem factorialFrobeniusMod_natural (hU : U.IsEnvelopePresentation) (hV : V.IsEnvelopePresentation)
    (_ht : ∀ (p : Nat.Primes) (i : ι),
      U.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (_ht' : ∀ (p : Nat.Primes) (i : κ),
      V.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val)
    (J₀ : Ideal P₀[ι]) (J₀' : Ideal P₀[κ]) (_hJ : J₀.map const = U.J) (_hJ' : J₀'.map const = V.J)
    (a : ι → κ) (_ha : g.toRingHom = (MvPolynomial.rename (R := S) a).toRingHom)
    (p : Nat.Primes) (n : ℕ+) :
    let f := Ideal.quotientMap (pI(V,p) ^ (n : ℕ))
      (Presentation.factorialHabiroEnvelopeMap g) (by exact sw344_13_prime_map U V g p n)
    f.comp (factorialFrobeniusMod U hU p n) = (factorialFrobeniusMod V hV p n).comp f := by
  intro f
  have hmap (x : E(U,p)) : f (pι(U,p,n) x) = pι(V,p,n) (g.factorMap p x) := by
    change f (Ideal.Quotient.mk _ (U.toFactorialHabiroEnvelope (U.toAmbient.includeFraction U.J p x))) =
      Ideal.Quotient.mk _ (V.toFactorialHabiroEnvelope
        (V.toAmbient.includeFraction V.J p (g.factorMap p x)))
    rw [Ideal.quotientMap_mk]
    apply congrArg (Ideal.Quotient.mk _)
    change (U.factorialGSystem.map V.factorialGSystem g.tensorMap id monotone_id _)
        (U.factorialGSystem.of (U.toAmbient.includeFraction U.J p x)) =
      V.factorialGSystem.of (V.toAmbient.includeFraction V.J p (g.factorMap p x))
    rw [Masullo.System.map_of, g.tensorMap_includeFraction]
  apply RingHom.ext
  intro y
  obtain ⟨x, rfl⟩ := factorialQuotient_includeFraction_surjective U hU p n y
  change f (factorialFrobeniusMod U hU p n (pι(U,p,n) x)) =
    factorialFrobeniusMod V hV p n (f (pι(U,p,n) x))
  rw [factorialFrobeniusMod_include U hU p n x, hmap, hmap,
    factorialFrobeniusMod_include V hV p n (g.factorMap p x)]
  apply congrArg (pι(V,p,n))
  apply Subtype.ext
  exact (g.factorMap_val _ _).trans
    ((RingHom.congr_fun (sw344_13_factor_frobenius_map U V g p) x).trans
      (congrArg (V.toAmbient.localizationFrobenius p) (g.factorMap_val p x).symm))

end Relabelling

/-- Paper: Complete Lemma I.3.5.2.1, p. 99. The constant toric plane augmented
at the origin has a nonzero equation ideal and admits the signed exponent −1.
In the exact localization its q-coordinate has square different from one. -/
theorem substitution_witness :
    ∃ (W : Setup P[Fin 2] S) (J₀ : Ideal P₀[Fin 2]),
      (∀ (p : Nat.Primes) (i : Fin 2),
        W.toAmbient.lambda.adams p.val (MvPolynomial.X i) = MvPolynomial.X i ^ p.val) ∧
      J₀.map const = W.toPresentation.J ∧ MvPolynomial.X 0 ∈ J₀ ∧
      IsUnit ((-1 : ℤ) : P₀[Fin 2] ⧸ J₀) ∧
      loc(Fin 2,W.toPresentation,-1) (c(Fin 2,W.toPresentation) Polynomial.X) ^ 2 ≠ 1 := by
  classical
  obtain ⟨W, ht, -, hzero, -, -⟩ := jackson_plane_setup
  let J₀ : Ideal P₀[Fin 2] := Ideal.span (Set.range MvPolynomial.X)
  have hJ : J₀.map const = W.toPresentation.J := by
    change (Ideal.span (Set.range MvPolynomial.X)).map const = W.toPresentation.J
    rw [Ideal.map_span, ← Set.range_comp]
    have hX : (const : P₀[Fin 2] →+* P[Fin 2]) ∘ MvPolynomial.X = MvPolynomial.X :=
      funext (MvPolynomial.map_X _)
    rw [hX]
    change Ideal.span (Set.range MvPolynomial.X) = RingHom.ker W.ε.toRingHom
    have hε : W.ε = MvPolynomial.aeval (fun _ : Fin 2 => (0 : S)) :=
      MvPolynomial.algHom_ext fun i => (show W.ε (MvPolynomial.X i) = 0 from hzero i).trans
        (MvPolynomial.aeval_X (fun _ : Fin 2 => (0 : S)) i).symm
    rw [hε, ← Set.image_univ, MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
    simp only [Set.compl_univ, Set.mem_empty_iff_false, ite_false, AlgHom.toRingHom_eq_coe]
    let a₀ : P[Fin 2] →ₐ[S] S := MvPolynomial.aeval (fun _ : Fin 2 => (0 : S))
    have hA : MvPolynomial.aeval (fun _ : Fin 2 => (0 : P[Fin 2])) =
        (Algebra.ofId S P[Fin 2]).comp a₀ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, a₀, map_zero]
    ext x
    simp only [RingHom.mem_ker, AlgHom.coe_toRingHom, hA, AlgHom.comp_apply, Algebra.ofId_apply]
    exact map_eq_zero_iff _ (MvPolynomial.C_injective (Fin 2) S)
  refine ⟨W, J₀, ht, hJ, Ideal.subset_span ⟨0, rfl⟩, ?_, ?_⟩
  · simpa only [Int.cast_neg, Int.cast_one] using (isUnit_one (M := P₀[Fin 2] ⧸ J₀)).neg
  · intro he
    have hl := IsLocalization.injective (L(Fin 2,W.toPresentation,-1))
      (sw344_13_regular_denominators W.toPresentation (-1) (by decide))
    have heB := hl (by rwa [map_pow, map_one] :
      loc(Fin 2,W.toPresentation,-1) (c(Fin 2,W.toPresentation) Polynomial.X ^ 2) =
        loc(Fin 2,W.toPresentation,-1) 1)
    have hc : c(Fin 2,W.toPresentation) Polynomial.X ^ 2 =
        c(Fin 2,W.toPresentation) 1 := heB.trans (map_one _).symm
    have hP := (sw344_13_injective_coeff W.toPresentation)
      (show iB(Fin 2,W.toPresentation) (MvPolynomial.C (Polynomial.X ^ 2)) =
        iB(Fin 2,W.toPresentation) (MvPolynomial.C 1) from (map_pow (c(Fin 2,W.toPresentation)) _ _).trans hc)
    have hs := MvPolynomial.C_injective (Fin 2) S hP
    have he0 := congrArg (Polynomial.eval (0 : ℤ)) hs
    simp only [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by decide : 2 ≠ 0),
      Polynomial.eval_one, zero_ne_one] at he0

end Masullo.ADII.Scholze.Parameter
