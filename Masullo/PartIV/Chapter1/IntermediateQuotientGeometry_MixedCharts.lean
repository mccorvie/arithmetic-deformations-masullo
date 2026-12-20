module

public import Masullo.PartIV.Chapter1.LocalCompletionQuotients
public import Masullo.PartIV.Chapter1.LocalChartTorsion
import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry_MixedCharts_Imports

/-! The mixed annular charts of Complete §IV.1.4.2 and §IV.1.8.2. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalChart TauCeti TauCeti.ValuationSpectrum Filter Topology

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H

section LaurentUniqueness

variable {v : ChartPlace H} {D' : CoeffField v} {B' : LocalChart.Band} {A : LaurentChart D' B'}

private theorem exists_monomial (Z : LaurentChart D' B') (j : exponents v.p) (b : D'.L)
    (hb : ∀ N hN, B' = .integral N hN → Valued.v b ≤ 1) :
    ∃ f, ∀ i, Z.coeff f i = if i = j then b else 0 := by
  classical
  let a (i : exponents v.p) : D'.L := if i = j then b else 0
  have hc (r : ℚ) : Converges D' r a := fun c ↦ (Set.finite_singleton j).subset
    (fun i hi ↦ by
      by_contra hij
      exact hi.1 (ite_eq_right hij))
  have ha : Expands D' a B' := by
    cases B' with
    | integral N hN =>
      refine ⟨fun i ↦ ?_, hc N⟩
      dsimp only [a]
      split
      · exact hb N hN rfl
      · simp only [map_zero, zero_le_one]
    | mixed l r hl hlr => exact ⟨hc l, hc r⟩
  obtain ⟨f, hf, _⟩ := Z.existsUnique_of_expands a ha
  exact ⟨f, congrFun hf⟩

private theorem monomial_mul_coeff {f : A.test.carrier} {j : exponents v.p} {b : D'.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (g : A.test.carrier) (i : exponents v.p) :
    A.coeff (f * g) i = b * A.coeff g (i - j) := by
  classical
  have hsum := A.convolution f g i
  have hs (k : exponents v.p) (hk : k ≠ j) : A.coeff f k * A.coeff g (i - k) = 0 := by
    rw [hf, ite_eq_right hk, zero_mul]
  rw [hsum.unique (hasSum_single j hs), hf j, ite_eq_left rfl]

private theorem monomial_mul {f g : A.test.carrier} {j k : exponents v.p} {b c : D'.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0)
    (hg : ∀ i, A.coeff g i = if i = k then c else 0) (i : exponents v.p) :
    A.coeff (f * g) i = if i = j + k then b * c else 0 := by
  rw [monomial_mul_coeff hf, hg]
  simp only [sub_eq_iff_eq_add, add_comm k j, mul_ite, mul_zero]

private theorem monomial_pow {f : A.test.carrier} {j : exponents v.p} {b : D'.L}
    (hf : ∀ i, A.coeff f i = if i = j then b else 0) (n : ℕ) :
    ∀ i : exponents v.p, A.coeff (f ^ n) i = if i = n • j then b ^ n else 0 := by
  induction n with
  | zero =>
    intro i
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [pow_zero, zero_nsmul, hi] using A.one i
  | succ n ih =>
    intro i
    simp only [pow_succ, monomial_mul ih hf, succ_nsmul]

private theorem clearIndex (j : exponents v.p) :
    ∃ d k l : ℕ, j + k • rootIndex v.p d = l • rootIndex v.p d := by
  obtain ⟨d,m,hm⟩ := (mem_exponents v.prime _).mp j.property
  have he : m + (↑(-m).toNat : ℤ) = (m.toNat : ℤ) := by omega
  have hp : (v.p : ℚ) ≠ 0 := by exact_mod_cast v.prime.ne_zero
  refine ⟨d,(-m).toNat,m.toNat,Subtype.ext ?_⟩
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, nsmul_eq_mul, rootIndex]
  rw [(eq_div_iff (pow_ne_zero d hp)).mpr hm, div_eq_mul_inv, ← add_mul]
  exact congrArg (· * ((v.p : ℚ)^d)⁻¹) (by exact_mod_cast he)

end LaurentUniqueness

private theorem generic_coefficients (W : IntegralLocalTest M D.w.w) (h : IsUnit (W.toV D.w.π)) :
    ∃ f : K →+* W.test.carrier, Continuous f ∧
      (∀ b ∈ (generic D).plus, f b ∈ W.test.plus) ∧ f.comp (generic D).ι = W.toV := by
  obtain ⟨⟨U, f, hf, hb, hc⟩, he⟩ := (generic_iff W).mpr h
  change U = W at he
  subst U
  exact ⟨f, hf, hb, hc⟩

private theorem generic_coeff_ext {U W : X M (generic D)} (f : U.test ⟶ W.test)
    (h : f.toRingHom.comp U.toV = W.toV) : f.toRingHom.comp U.coeff = W.coeff := by
  let φ : K →+* W.test.carrier := f.toRingHom.comp U.coeff
  let ψ : K →+* W.test.carrier := W.coeff
  have he : φ = ψ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors V)
    change (f.toRingHom.comp U.coeff).comp (generic D).ι = W.coeff.comp (generic D).ι
    rw [RingHom.comp_assoc, U.comm, W.comm, h]
  exact he

private def trivialArrow_integralHom {B : Base D} {U W : X M B} (f : Arrow ⟨B, ⊥⟩ U W) :
    IntegralLocalTest.Hom U.toIntegralLocalTest W.toIntegralLocalTest := by
  have ha := Subgroup.mem_bot.mp f.allowed
  have hp : U.pt.map f.φ = W.pt := by
    have he : (translate D f.a W.toIntegralLocalTest).pt = W.pt := by
      rw [ha]
      exact eq_of_heq (integral_point_heq (AtlasTools.translate_identity W.toIntegralLocalTest))
    exact f.point.trans he
  have hc : f.φ.toRingHom.comp U.toV = W.toV := by
    rw [← U.comm, ← RingHom.comp_assoc, f.coeff]
    exact W.comm
  exact ⟨⟨f.φ, hp⟩, hc⟩

/-- An arrow with trivial scalar preserves each of the division parameters. -/
theorem trivialArrow_map_root (T : TowerParameter D.w M) {B : Base D} {U W : X M B}
    (f : Arrow ⟨B, ⊥⟩ U W) (d : ℕ) :
    f.φ.toRingHom (T.root U.toIntegralLocalTest d) = T.root W.toIntegralLocalTest d :=
  map_parameter_root T (trivialArrow_integralHom f) d

section LaurentPolynomials

open Polynomial

variable (T : TowerParameter D.w M) {B : Base D} (U : X M B)

private theorem root_pow_add (d k : ℕ) :
    T.root U.toIntegralLocalTest (d + k) ^ (D.w.p ^ k) = T.root U.toIntegralLocalTest d := by
  induction k with
  | zero => rw [add_zero, pow_zero, pow_one]
  | succ k ih => rw [← add_assoc, pow_succ', pow_mul, T.root_pow, ih]

private theorem change_stage (x : U.test.carrier) {d e n : ℕ} (hde : d ≤ e)
    (P : B.R[X]) (h : x * T.root U.toIntegralLocalTest d ^ n =
      P.eval₂ U.coeff (T.root U.toIntegralLocalTest d)) :
    ∃ m : ℕ, ∃ Q : B.R[X], x * T.root U.toIntegralLocalTest e ^ m =
      Q.eval₂ U.coeff (T.root U.toIntegralLocalTest e) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  refine ⟨D.w.p ^ k * n, P.comp (Polynomial.X ^ (D.w.p ^ k)), ?_⟩
  rw [pow_mul, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, root_pow_add, h]

private theorem common_stage (x y : U.test.carrier)
    (hx : ∃ d n : ℕ, ∃ P : B.R[X], x * T.root U.toIntegralLocalTest d ^ n =
      P.eval₂ U.coeff (T.root U.toIntegralLocalTest d))
    (hy : ∃ d n : ℕ, ∃ P : B.R[X], y * T.root U.toIntegralLocalTest d ^ n =
      P.eval₂ U.coeff (T.root U.toIntegralLocalTest d)) :
    ∃ d n m : ℕ, ∃ P Q : B.R[X],
      x * T.root U.toIntegralLocalTest d ^ n = P.eval₂ U.coeff (T.root U.toIntegralLocalTest d) ∧
      y * T.root U.toIntegralLocalTest d ^ m = Q.eval₂ U.coeff (T.root U.toIntegralLocalTest d) := by
  obtain ⟨d,n,P,hP⟩ := hx
  obtain ⟨e,m,Q,hQ⟩ := hy
  obtain ⟨n',P',hP'⟩ := change_stage T U x (le_max_left d e) P hP
  obtain ⟨m',Q',hQ'⟩ := change_stage T U y (le_max_right d e) Q hQ
  exact ⟨max d e,n',m',P',Q',hP',hQ'⟩

/-- The Laurent polynomials in the compatible division parameters, with
coefficients in the base. Each polynomial has a finite common denominator. -/
def laurentPolynomials : Subring U.test.carrier where
  carrier := { x | ∃ d n : ℕ, ∃ P : B.R[X], x * T.root U.toIntegralLocalTest d ^ n =
    P.eval₂ U.coeff (T.root U.toIntegralLocalTest d) }
  zero_mem' := ⟨0,0,0,by rw [zero_mul, Polynomial.eval₂_zero]⟩
  one_mem' := ⟨0,0,1,by rw [pow_zero, one_mul, Polynomial.eval₂_one]⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨d,n,m,P,Q,hP,hQ⟩ := common_stage T U x y hx hy
    refine ⟨d,n+m,P * Polynomial.X ^ m + Q * Polynomial.X ^ n, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X_pow, ← hP, ← hQ, add_mul, pow_add]
    congr 1
    · rw [mul_assoc]
    · rw [mul_assoc, mul_comm (T.root U.toIntegralLocalTest d ^ m)]
  mul_mem' := by
    intro x y hx hy
    obtain ⟨d,n,m,P,Q,hP,hQ⟩ := common_stage T U x y hx hy
    refine ⟨d,n+m,P*Q, ?_⟩
    rw [Polynomial.eval₂_mul, ← hP, ← hQ, pow_add, mul_mul_mul_comm]
  neg_mem' := by
    rintro x ⟨d,n,P,hP⟩
    exact ⟨d,n,-P,by rw [Polynomial.eval₂_neg, neg_mul, hP]⟩

/-- Characterization of the finite Laurent polynomial subring. -/
theorem mem_laurentPolynomials (x : U.test.carrier) : x ∈ laurentPolynomials T U ↔
    ∃ d n : ℕ, ∃ P : B.R[X], x * T.root U.toIntegralLocalTest d ^ n =
      P.eval₂ U.coeff (T.root U.toIntegralLocalTest d) := Iff.rfl

private theorem coeff_mem_laurent (b : B.R) : U.coeff b ∈ laurentPolynomials T U :=
  (mem_laurentPolynomials T U _).mpr ⟨0,0,Polynomial.C b,by rw [pow_zero, mul_one, Polynomial.eval₂_C]⟩

end LaurentPolynomials

section MixedArithmetic

variable (T : TowerParameter D.w M) {l r : ℚ} {hl : 0 < l} {hr : l < r}
  {Z : LaurentChart (baseField D.w) (.mixed l r hl hr)} (x : ChartPoint T Z)

private theorem root_isUnit (W : IntegralLocalTest M D.w.w) (d : ℕ) : IsUnit (T.root W d) := by
  induction d with
  | zero => exact (T.punctured W).isUnit
  | succ d ih => rw [← T.root_pow W d] at ih; exact (isUnit_pow_iff D.w.prime.ne_zero).mp ih

private theorem agree_integral_mono {W : IntegralLocalTest M D.w.w}
    (f g : IntegralLocalTest.Hom x.testOverV W)
    (j : exponents D.w.p) (b : V) (y : Z.test.carrier)
    (hy : ∀ i, Z.coeff y i = if i = j then b.val else 0) :
    f.hom.toRingHom y = g.hom.toRingHom y := by
  obtain ⟨d,k,l,he⟩ := clearIndex j
  let t : Z.test.carrier := T.root x.testOverV d
  have ht (i) : Z.coeff t i = if i = rootIndex D.w.p d then 1 else 0 := by
    simpa only [Subtype.val_inj] using! x.roots d i
  have hb (i) : Z.coeff (x.toV b) i = if i = 0 then b.val else 0 := by
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [hi] using! x.constants b i
  have h : y * t ^ k = x.toV b * t ^ l := Z.ext fun i ↦ by
    rw [monomial_mul hy (monomial_pow ht k), monomial_mul hb (monomial_pow ht l),
      he, zero_add, one_pow, one_pow]
  have hf (u : IntegralLocalTest.Hom x.testOverV W) :
      u.hom.toRingHom y * T.root W d ^ k = W.toV b * T.root W d ^ l := by
    let φ : Z.test.carrier →+* W.test.carrier := u.hom.toRingHom
    have hh := congrArg φ h
    rw [map_mul, map_mul, map_pow, map_pow, show φ t = _ from map_parameter_root T u d,
      show φ (x.toV b) = W.toV b from RingHom.congr_fun u.comm_toV b] at hh
    exact hh
  exact ((root_isUnit T W d).pow k).mul_left_inj.mp ((hf f).trans (hf g).symm)

private theorem agree_mixed_mono (U : X M (generic D))
    (f g : IntegralLocalTest.Hom x.testOverV U.toIntegralLocalTest)
    (j : exponents D.w.p) (b : K) (y : Z.test.carrier)
    (hy : ∀ i, Z.coeff y i = if i = j then b else 0) :
    f.hom.toRingHom y = g.hom.toRingHom y := by
  by_cases hb : Valued.v b ≤ 1
  · exact agree_integral_mono T x f g j ⟨b, hb⟩ y hy
  · have hb0 : b ≠ 0 := fun h ↦ hb (by rw [h, map_zero]; exact zero_le_one)
    let u : V := ⟨b⁻¹, by
      show Valued.v b⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hb)⟩
    have huc (i) : Z.coeff (x.toV u) i = if i = 0 then b⁻¹ else 0 := by
      have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      simpa only [hi] using! x.constants u i
    have hmono : ∀ i, Z.coeff (y * x.toV u) i = if i = j then (1 : K) else 0 := by
      intro i
      rw [monomial_mul hy huc, add_zero]
      let b' : (baseField D.w).L := b
      exact congrArg (fun c : (baseField D.w).L ↦ if i = j then c else 0)
        (show b' * b'⁻¹ = 1 from mul_inv_cancel₀ (show b' ≠ 0 from hb0))
    have h := agree_integral_mono T x f g j (1 : V) _ hmono
    have hU : IsUnit (U.toV u) := by
      rw [← RingHom.congr_fun U.comm u]
      exact ((inv_ne_zero hb0).isUnit.map U.coeff)
    let φ : Z.test.carrier →+* U.test.carrier := f.hom.toRingHom
    let ψ : Z.test.carrier →+* U.test.carrier := g.hom.toRingHom
    have he : φ (y * x.toV u) = ψ (y * x.toV u) := h
    rw [map_mul, map_mul, show φ (x.toV u) = U.toV u from RingHom.congr_fun f.comm_toV u,
      show ψ (x.toV u) = U.toV u from RingHom.congr_fun g.comm_toV u] at he
    exact hU.mul_left_inj.mp he

private theorem arithmetic_unique (coeff : K →+* Z.test.carrier) (hcont : Continuous coeff)
    (hbound : ∀ b ∈ (generic D).plus, coeff b ∈ Z.test.plus)
    (hcomm : coeff.comp (generic D).ι = x.toV)
    (U : X M (generic D)) :
    let C : X M (generic D) := ⟨x.testOverV, coeff, hcont, hbound, hcomm⟩
    Subsingleton (Arrow ⟨generic D, ⊥⟩ C U) := by
  classical
  let C : X M (generic D) := ⟨x.testOverV, coeff, hcont, hbound, hcomm⟩
  refine ⟨fun (f g : Arrow ⟨generic D, ⊥⟩ C U) ↦ ?_⟩
  let f' : IntegralLocalTest.Hom x.testOverV U.toIntegralLocalTest := trivialArrow_integralHom f
  let g' : IntegralLocalTest.Hom x.testOverV U.toIntegralLocalTest := trivialArrow_integralHom g
  have he : f'.hom.toRingHom = g'.hom.toRingHom := by
    apply RingHom.ext
    intro a
    refine Set.EqOn.closure ?_ f'.hom.continuous_toRingHom g'.hom.continuous_toRingHom (Z.dense a)
    intro y hy
    have hfin : (Function.support (Z.coeff y)).Finite := hy
    choose z hz using fun i ↦ exists_monomial Z i (Z.coeff y i) (fun _ _ h ↦ by cases h)
    let S := hfin.toFinset
    have hsum : y = ∑ i ∈ S, z i := Z.ext fun i ↦ by
      simp only [map_sum, Finset.sum_apply, hz, Finset.sum_ite_eq, S, Set.Finite.mem_toFinset,
        Function.mem_support]
      split
      · rfl
      · rename_i h
        exact not_not.mp h
    let φ : Z.test.carrier →+* U.test.carrier := f'.hom.toRingHom
    let ψ : Z.test.carrier →+* U.test.carrier := g'.hom.toRingHom
    rw [hsum]
    refine (map_sum φ z S).trans (Eq.trans ?_ (map_sum ψ z S).symm)
    exact Finset.sum_congr rfl fun i _ ↦ agree_mixed_mono T x U f' g' i _ _ (hz i)
  have hφ : f.φ.toRingHom = g.φ.toRingHom := he
  have ha : f.a = g.a := (Subgroup.mem_bot.mp f.allowed).trans (Subgroup.mem_bot.mp g.allowed).symm
  have hfg := UniformTateTest.Hom.ext hφ
  cases f
  cases g
  cases ha
  cases hfg
  rfl

private theorem integral_monomial_mem (f : K →+* Z.test.carrier) (hf : Continuous f)
    (hb : ∀ b ∈ (generic D).plus, f b ∈ Z.test.plus)
    (hcomm : f.comp (generic D).ι = x.toV)
    (j : exponents D.w.p) (b : V) (y : Z.test.carrier)
    (hy : ∀ i, Z.coeff y i = if i = j then b.val else 0) :
    y ∈ laurentPolynomials T (⟨x.testOverV, f, hf, hb, hcomm⟩ : X M (generic D)) := by
  obtain ⟨d,k,l,he⟩ := clearIndex j
  let t : Z.test.carrier := T.root x.testOverV d
  have ht (i) : Z.coeff t i = if i = rootIndex D.w.p d then 1 else 0 := by
    simpa only [Subtype.val_inj] using! x.roots d i
  have hbc (i) : Z.coeff (x.toV b) i = if i = 0 then b.val else 0 := by
    have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    simpa only [hi] using! x.constants b i
  have h : y * t ^ k = x.toV b * t ^ l := Z.ext fun i ↦ by
    rw [monomial_mul hy (monomial_pow ht k), monomial_mul hbc (monomial_pow ht l),
      he, zero_add, one_pow, one_pow]
  let C : X M (generic D) := ⟨x.testOverV, f, hf, hb, hcomm⟩
  refine (mem_laurentPolynomials T C y).mpr ⟨d,k,Polynomial.C b.val * Polynomial.X ^ l, ?_⟩
  change y * t ^ k = (Polynomial.C (b.val : K) * Polynomial.X ^ l).eval₂ f t
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  exact h.trans (congrArg (· * t ^ l) (RingHom.congr_fun hcomm b).symm)

private theorem arithmetic_dense (f : K →+* Z.test.carrier) (hf : Continuous f)
    (hb : ∀ b ∈ (generic D).plus, f b ∈ Z.test.plus)
    (hcomm : f.comp (generic D).ι = x.toV) :
    let C : X M (generic D) := ⟨x.testOverV, f, hf, hb, hcomm⟩
    Dense (laurentPolynomials T C : Set C.test.carrier) := by
  classical
  let C : X M (generic D) := ⟨x.testOverV, f, hf, hb, hcomm⟩
  let P := laurentPolynomials T C
  have hmono (j : exponents D.w.p) (b : K) (y : Z.test.carrier)
      (hy : ∀ i, Z.coeff y i = if i = j then b else 0) : y ∈ P := by
    by_cases h : Valued.v b ≤ 1
    · exact integral_monomial_mem T x f hf hb hcomm j ⟨b,h⟩ y hy
    · have hb0 : b ≠ 0 := fun e ↦ h (by rw [e,map_zero]; exact zero_le_one)
      let u : V := ⟨b⁻¹, by
        show Valued.v b⁻¹ ≤ 1
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_not_ge h)⟩
      have huc (i) : Z.coeff (x.toV u) i = if i = 0 then b⁻¹ else 0 := by
        have hi : i.val = 0 ↔ i = 0 := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        simpa only [hi] using! x.constants u i
      have hprod : ∀ i, Z.coeff (y * x.toV u) i = if i = j then (1 : K) else 0 := by
        intro i
        rw [monomial_mul hy huc, add_zero]
        let b' : (baseField D.w).L := b
        exact congrArg (fun c : (baseField D.w).L ↦ if i = j then c else 0)
          (show b' * b'⁻¹ = 1 from mul_inv_cancel₀ (show b' ≠ 0 from hb0))
      have hm : y * x.toV u ∈ P := integral_monomial_mem T x f hf hb hcomm j 1 _ hprod
      have he : y * x.toV u * f b = y := by
        rw [mul_assoc, ← RingHom.congr_fun hcomm u]
        change y * (f b⁻¹ * f b) = y
        rw [← map_mul, inv_mul_cancel₀ hb0, map_one, mul_one]
      exact he ▸ P.mul_mem hm (coeff_mem_laurent T C b)
  refine (Z.dense.mono ?_)
  intro y hy
  have hfin : (Function.support (Z.coeff y)).Finite := hy
  choose z hz using fun i ↦ exists_monomial Z i (Z.coeff y i) (fun _ _ e ↦ by cases e)
  let s := hfin.toFinset
  have hsum : y = ∑ i ∈ s, z i := Z.ext fun i ↦ by
    simp only [map_sum, Finset.sum_apply, hz, Finset.sum_ite_eq, s, Set.Finite.mem_toFinset,
      Function.mem_support]
    split
    · rfl
    · rename_i h
      exact not_not.mp h
  rw [hsum]
  exact P.sum_mem fun i _ ↦ hmono i _ _ (hz i)

/-- Paper: Complete IV.1.8.2, p. 398, using IV.1.4.2. The arithmetic mixed
annulus is a domain representing the rational bounds with unique arrows. -/
theorem arithmetic_chart_represents (T : TowerParameter D.w M) (l r : ℚ) (hl : 0 < l) (hr : l < r) :
    ∃ C : X M (generic D), IsDomain C.test.carrier ∧
      Dense (laurentPolynomials T C : Set C.test.carrier) ∧
      (∀ U : X M (generic D), Factors T U.toIntegralLocalTest (.mixed l r hl hr) ↔
        Nonempty (Arrow ⟨generic D, ⊥⟩ C U)) ∧
      ∀ U : X M (generic D), Subsingleton (Arrow ⟨generic D, ⊥⟩ C U) := by
  obtain ⟨A⟩ := laurentChart_nonempty (baseField D.w) (.mixed l r hl hr)
  obtain ⟨x⟩ := chartPoint_nonempty T A
  let id : IntegralLocalTest.Hom x.testOverV x.testOverV :=
    ⟨⟨𝟙 x.testOverV.test, PuncturedTowerPoint.map_id _⟩, RingHom.id_comp _⟩
  have hF := (x.factor_iff _).mpr ⟨id⟩
  obtain ⟨coeff, hcont, hbound, hcomm⟩ := generic_coefficients x.testOverV hF.1
  let C : X M (generic D) := ⟨x.testOverV, coeff, hcont, hbound, hcomm⟩
  refine ⟨C, A.domain, arithmetic_dense T x coeff hcont hbound hcomm, fun U ↦ ?_, fun U ↦ arithmetic_unique T x coeff hcont hbound hcomm U⟩
  constructor
  · intro h
    obtain ⟨f⟩ := (x.factor_iff U.toIntegralLocalTest).mp h
    exact ⟨⟨1, Subgroup.one_mem _, f.hom, generic_coeff_ext (U := C) f.hom f.comm_toV,
      f.map_pt.trans (eq_of_heq (integral_point_heq (AtlasTools.translate_identity U.toIntegralLocalTest).symm))⟩⟩
  · rintro ⟨f⟩
    exact (x.factor_iff U.toIntegralLocalTest).mpr ⟨trivialArrow_integralHom f⟩

end MixedArithmetic


section GeometricCharts

open Algebra.TensorProduct TensorProduct Huber
open scoped TensorProduct

private def arithmeticTest (A : ClosureData D) (U : X M (geometric A)) : X M (generic D) where
  toIntegralLocalTest := U.toIntegralLocalTest
  coeff := U.coeff.comp A.inc
  cont := U.cont.comp A.topology.continuous
  bounded b hb := U.bounded _ ((A.bounded b).mpr hb)
  comm := by
    let φ : A.C →+* U.test.carrier := U.coeff
    let i : V →+* K := (generic D).ι
    change (φ.comp A.inc).comp i = U.toV
    exact (RingHom.comp_assoc _ _ _).trans U.comm

private def arithmeticArrow (A : ClosureData D) {U W : X M (geometric A)}
    (f : Arrow ⟨geometric A, ⊥⟩ U W) : Arrow ⟨generic D, ⊥⟩ (arithmeticTest A U) (arithmeticTest A W) :=
  ⟨f.a, f.allowed, f.φ, by
    let φ : A.C →+* U.test.carrier := U.coeff
    let ψ : A.C →+* W.test.carrier := W.coeff
    change f.φ.toRingHom.comp (φ.comp A.inc) = ψ.comp A.inc
    exact (RingHom.comp_assoc _ _ _).symm.trans (congrArg (fun g ↦ g.comp A.inc) f.coeff), f.point⟩

variable (A : ClosureData D) (C₀ : X M (generic D))

-- A tensor product is used for the algebraic coefficient extension, with the
-- completion topology determined by the bounded extensions to uniform tests.
local instance chartCoeffAlgebra : Algebra K C₀.test.carrier := C₀.coeff.toAlgebra
local instance geometricCoeffAlgebra : Algebra K A.C := A.inc.toAlgebra

local notation "S" => C₀.test.carrier ⊗[K] A.C
local notation "ι₁" => (includeLeftRingHom : C₀.test.carrier →+* S)
local notation "ι₂" => AlgHom.toRingHom (includeRight : A.C →ₐ[K] S)

private def coefficientTensorMap (U : X M (geometric A))
    (f : Arrow ⟨generic D, ⊥⟩ C₀ (arithmeticTest A U)) : S →+* U.test.carrier := by
  let _ : Algebra K U.test.carrier := (U.coeff.comp A.inc).toAlgebra
  let F : C₀.test.carrier →ₐ[K] U.test.carrier :=
    { f.φ.toRingHom with commutes' := fun b ↦ RingHom.congr_fun f.coeff b }
  let G : A.C →ₐ[K] U.test.carrier := { U.coeff with commutes' := fun _ ↦ rfl }
  exact (Algebra.TensorProduct.lift F G fun _ _ ↦ Commute.all _ _).toRingHom

private theorem coefficientTensorMap_left (U : X M (geometric A))
    (f : Arrow ⟨generic D, ⊥⟩ C₀ (arithmeticTest A U)) :
    (coefficientTensorMap A C₀ U f).comp ι₁ = f.φ.toRingHom := by
  apply RingHom.ext
  intro b
  simp only [coefficientTensorMap, RingHom.comp_apply, includeLeftRingHom_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

private theorem coefficientTensorMap_right (U : X M (geometric A))
    (f : Arrow ⟨generic D, ⊥⟩ C₀ (arithmeticTest A U)) :
    (coefficientTensorMap A C₀ U f).comp ι₂ = U.coeff := by
  apply RingHom.ext
  intro b
  simp only [coefficientTensorMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private def boundedTensor : Subring S :=
  ⨅ (U : X M (geometric A)) (f : Arrow ⟨generic D, ⊥⟩ C₀ (arithmeticTest A U)),
    U.test.plus.comap (coefficientTensorMap A C₀ U f)

private theorem mem_boundedTensor (b : S) : b ∈ boundedTensor A C₀ ↔
    ∀ (U : X M (geometric A)) (f : Arrow ⟨generic D, ⊥⟩ C₀ (arithmeticTest A U)),
      coefficientTensorMap A C₀ U f b ∈ U.test.plus := by
  simp only [boundedTensor, Subring.mem_iInf, Subring.mem_comap]

private theorem boundedTensor_left (a : C₀.test.carrier) (ha : a ∈ C₀.test.plus) :
    ι₁ a ∈ boundedTensor A C₀ := by
  refine (mem_boundedTensor A C₀ _).mpr fun U f ↦ ?_
  rw [← RingHom.comp_apply, coefficientTensorMap_left]
  exact f.φ.map_mem_plus a ha

private theorem boundedTensor_right (b : A.C) (hb : b ∈ (geometric A).plus) :
    ι₂ b ∈ boundedTensor A C₀ := by
  refine (mem_boundedTensor A C₀ _).mpr fun U f ↦ ?_
  rw [← RingHom.comp_apply, coefficientTensorMap_right]
  exact U.bounded b hb

private theorem boundedTensor_integralClosed (b : S) (hb : IsIntegral (boundedTensor A C₀) b) :
    b ∈ boundedTensor A C₀ := by
  refine (mem_boundedTensor A C₀ b).mpr fun U f ↦ ?_
  let φ := coefficientTensorMap A C₀ U f
  let φplus := φ.restrict (boundedTensor A C₀) U.test.plus
    fun a ha ↦ (mem_boundedTensor A C₀ a).mp ha U f
  exact U.test.isIntegrallyClosed_plus _ (IsIntegral.map_of_comp_eq φplus φ rfl hb)

private theorem base_tensor_comp : (ι₁).comp (C₀.coeff : K →+* C₀.test.carrier) = (ι₂).comp A.inc :=
  includeLeftRingHom_comp_algebraMap (R := K) (A := C₀.test.carrier) (B := A.C)

private theorem tensor_completion_exists :
    ∃ (Z : UniformTateTest (𝓞 H)) (ρ : S →+* Z.carrier),
      DenseRange ρ ∧ ρ.comp ((ι₁).comp C₀.test.algebraMapB) = Z.algebraMapB ∧
      Continuous (ρ.comp ι₁) ∧ Continuous (ρ.comp ι₂) ∧
      (∀ a ∈ C₀.test.plus, ρ (ι₁ a) ∈ Z.plus) ∧
      (∀ b ∈ (geometric A).plus, ρ (ι₂ b) ∈ Z.plus) ∧
      ∀ (U : X M (geometric A)) (f : Arrow ⟨generic D, ⊥⟩ C₀ (arithmeticTest A U)),
        ∃ g : Z ⟶ U.test, g.toRingHom.comp ρ = coefficientTensorMap A C₀ U f := by
  let P := boundedTensor A C₀
  have hπ : (D.w.π : K) ≠ 0 := Valued.v.ne_zero_iff.mp (D.w.uniformizer ▸ WithZero.exp_ne_zero)
  let u : Kˣ := Units.mk0 D.w.π hπ
  let u₁ := u.map C₀.coeff.toMonoidHom
  let u₂ := u.map A.inc.toMonoidHom
  let q := u₁.map (ι₁).toMonoidHom
  have hq₂ : u₂.map (ι₂).toMonoidHom = q := Units.ext (RingHom.congr_fun (base_tensor_comp A C₀) (u : K)).symm
  have hnil : IsTopologicallyNilpotent (u : K) :=
    Valued.tendsto_zero_pow_of_le_exp_neg_one D.w.uniformizer.le
  have hnil₁ : IsTopologicallyNilpotent (u₁ : C₀.test.carrier) := hnil.map C₀.cont
  have hnil₂ : IsTopologicallyNilpotent (u₂ : A.C) := hnil.map A.topology.continuous
  have hu₁ : (u₁ : C₀.test.carrier) ∈ C₀.test.plus := C₀.test.mem_plus_of_isTopologicallyNilpotent hnil₁
  have hq : (q : S) ∈ P := boundedTensor_left A C₀ _ hu₁
  have hP₁ : C₀.test.plus.map ι₁ ≤ P := Subring.map_le_iff_le_comap.mpr (boundedTensor_left A C₀)
  have hP₂ : (geometric A).plus.map ι₂ ≤ P := Subring.map_le_iff_le_comap.mpr (boundedTensor_right A C₀)
  let P₂ : Subring A.C := (geometric A).plus
  have hC₂ : IsOpen (P₂ : Set A.C) := normedFieldPlus_isOpen A.C
  have hc (a : S) : ∃ n : ℕ, (q : S) ^ n * a ∈ P := by
    obtain ⟨n, hn⟩ := tensor_cofinal C₀.test.plus P₂ u hu₁ (fun b ↦ by
      obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hnil₁
        (C₀.test.isOpen_plus.mem_nhds C₀.test.plus.zero_mem) b
      exact ⟨n, by rwa [mul_comm] at hn⟩) (fun b ↦ by
      obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hnil₂
        (hC₂.mem_nhds P₂.zero_mem) b
      exact ⟨n, by rwa [mul_comm] at hn⟩) a
    exact ⟨n, sup_le hP₁ hP₂ hn⟩
  let bMap := (ι₁).comp C₀.test.algebraMapB
  obtain ⟨Z, ρ, hρ, hdense, hplus, hcont, hext, _⟩ := principal_uniform_completion P q hq hc
    (boundedTensor_integralClosed A C₀) bMap (fun b ↦ boundedTensor_left A C₀ _ (C₀.test.map_mem_plus b))
  refine ⟨Z, ρ, hdense, hρ, hcont C₀.test.plus ι₁ u₁ C₀.test.isOpen_plus rfl (boundedTensor_left A C₀),
    hcont P₂ ι₂ u₂ hC₂ hq₂ (boundedTensor_right A C₀),
    fun a ha ↦ hplus _ (boundedTensor_left A C₀ a ha),
    fun a ha ↦ hplus _ (boundedTensor_right A C₀ a ha), ?_⟩
  intro U f
  let φ := coefficientTensorMap A C₀ U f
  have hφq : φ (q : S) = U.coeff (A.inc (u : K)) := by
    change φ (ι₁ (C₀.coeff (u : K))) = _
    rw [← RingHom.comp_apply, coefficientTensorMap_left]
    exact RingHom.congr_fun f.coeff _
  have hn : IsTopologicallyNilpotent (φ (q : S)) := hφq.symm ▸ hnil₂.map U.cont
  have hφplus (a : S) (ha : a ∈ P) : φ a ∈ U.test.plus :=
    (mem_boundedTensor A C₀ a).mp ha U f
  have hcoeff : φ.comp bMap = U.test.algebraMapB := by
    rw [← RingHom.comp_assoc, coefficientTensorMap_left]
    exact f.φ.commutes
  exact hext U.test φ hn hφplus hcoeff

/-- Paper: Complete IV.1.8.2, p. 398. The mixed annular chart over the
completed algebraic closure represents the rational bounds, with unique maps. -/
theorem geometric_chart_represents (T : TowerParameter D.w M) (l r : ℚ) (hl : 0 < l) (hr : l < r) :
    ∃ C : X M (geometric A),
      Dense (laurentPolynomials T C : Set C.test.carrier) ∧
      (∀ U : X M (geometric A), Factors T U.toIntegralLocalTest (.mixed l r hl hr) ↔
        Nonempty (Arrow ⟨geometric A, ⊥⟩ C U)) ∧
      ∀ U : X M (geometric A), Subsingleton (Arrow ⟨geometric A, ⊥⟩ C U) := by
  obtain ⟨C₀, _, hd, hRep, hUnique⟩ := arithmetic_chart_represents T l r hl hr
  let _ : Algebra K C₀.test.carrier := C₀.coeff.toAlgebra
  let _ : Algebra K A.C := A.inc.toAlgebra
  let jLeft : C₀.test.carrier →+* (C₀.test.carrier ⊗[K] A.C) := includeLeftRingHom
  let jRight : A.C →+* (C₀.test.carrier ⊗[K] A.C) := includeRight.toRingHom
  obtain ⟨Z, ρ, hdense, hρ, hc₁, hc₂, hp₁, hp₂, hext⟩ := tensor_completion_exists A C₀
  let j : C₀.test ⟶ Z := ⟨ρ.comp jLeft, hc₁, hp₁, (RingHom.comp_assoc _ _ _).trans hρ⟩
  let W₀ := pullTest C₀ Z j
  let C : X M (geometric A) :=
    { toIntegralLocalTest := W₀.toIntegralLocalTest
      coeff := ρ.comp jRight
      cont := hc₂
      bounded := hp₂
      comm := by
        let i : V →+* K := (generic D).ι
        apply RingHom.ext
        intro v
        change ρ (jRight (A.inc (i v))) = ρ (jLeft (C₀.toV v))
        have h := RingHom.congr_fun (base_tensor_comp A C₀) (i v)
        exact congrArg ρ (h.symm.trans (congrArg jLeft (RingHom.congr_fun C₀.comm v))) }
  let j₀ : Arrow ⟨generic D, ⊥⟩ C₀ (arithmeticTest A C) :=
    ⟨1, Subgroup.one_mem _, j, by
      change (ρ.comp jLeft).comp C₀.coeff = (ρ.comp jRight).comp A.inc
      exact (RingHom.comp_assoc _ _ _).trans ((congrArg ρ.comp (base_tensor_comp A C₀)).trans
        (RingHom.comp_assoc _ _ _).symm),
      eq_of_heq (integral_point_heq (AtlasTools.translate_identity C.toIntegralLocalTest).symm)⟩
  have hDense : Dense (laurentPolynomials T C : Set C.test.carrier) := by
    let P := laurentPolynomials T C
    let Pc := P.topologicalClosure
    let ψ : C₀.test.carrier →+* C.test.carrier := j.toRingHom
    let inc : (generic D).R →+* (geometric A).R := A.inc
    have hj (x : C₀.test.carrier) (hx : x ∈ laurentPolynomials T C₀) : ψ x ∈ P := by
      obtain ⟨d,n,Q,hQ⟩ := (mem_laurentPolynomials T C₀ x).mp hx
      refine (mem_laurentPolynomials T C (ψ x)).mpr ⟨d,n,Q.map inc, ?_⟩
      have hRoot : ψ (T.root C₀.toIntegralLocalTest d) = T.root C.toIntegralLocalTest d :=
        map_parameter_root T (trivialArrow_integralHom j₀) d
      have hCoeff : ψ.comp C₀.coeff = C.coeff.comp inc := j₀.coeff
      have he := congrArg ψ hQ
      rw [map_mul, map_pow, hRoot, Polynomial.hom_eval₂, hRoot, hCoeff] at he
      rw [Polynomial.eval₂_map]
      exact he
    have hleft (x : C₀.test.carrier) : j.toRingHom x ∈ Pc := by
      exact ((P.isClosed_topologicalClosure.preimage j.continuous_toRingHom).closure_subset_iff.mpr
        (fun y hy ↦ P.le_topologicalClosure (hj y hy))) (hd x)
    have hright (b : A.C) : ρ (jRight b) ∈ Pc := P.le_topologicalClosure (coeff_mem_laurent T C b)
    have ht (z : C₀.test.carrier ⊗[K] A.C) : ρ z ∈ Pc := by
      induction z using TensorProduct.inductionOn with
      | tmul x b =>
        have he : (x ⊗ₜ[K] b) = jLeft x * jRight b := by
          change x ⊗ₜ[K] b = (x ⊗ₜ[K] 1) * (1 ⊗ₜ[K] b)
          rw [tmul_mul_tmul, mul_one, one_mul]
        rw [he, map_mul]
        exact Pc.mul_mem (hleft x) (hright b)
      | add x y hx hy => rw [map_add]; exact Pc.add_mem hx hy
    intro x
    let ρ' : (C₀.test.carrier ⊗[K] A.C) →+* C.test.carrier := ρ
    have hD : DenseRange ρ' := hdense
    have hsub : Set.range ρ' ⊆ (Pc : Set C.test.carrier) := by
      rintro _ ⟨z,rfl⟩
      exact ht z
    exact (P.isClosed_topologicalClosure.closure_subset_iff.mpr hsub) (hD x)
  refine ⟨C, hDense, fun U ↦ ?_, fun U ↦ ⟨fun f g ↦ ?_⟩⟩
  · constructor
    · intro hU
      obtain ⟨f₀⟩ := (hRep (arithmeticTest A U)).mp hU
      obtain ⟨f, hf⟩ := hext U f₀
      have hleft : j ≫ f = f₀.φ := by
        apply UniformTateTest.Hom.ext
        change f.toRingHom.comp (ρ.comp jLeft) = _
        rw [← RingHom.comp_assoc, hf, coefficientTensorMap_left]
      have hright : f.toRingHom.comp C.coeff = U.coeff := by
        change f.toRingHom.comp (ρ.comp jRight) = _
        rw [← RingHom.comp_assoc, hf, coefficientTensorMap_right]
      have hp₀ : (C₀.pt.map j).map f = C₀.pt.map f₀.φ :=
        (PuncturedTowerPoint.map_comp j f C₀.pt).symm.trans
          (congrArg (fun k : C₀.test ⟶ U.test ↦ C₀.pt.map k) hleft)
      have hp : C.pt.map f = U.pt := hp₀.trans (trivialArrow_integralHom f₀).map_pt
      exact ⟨⟨1, Subgroup.one_mem _, f, hright, hp.trans
        (eq_of_heq (integral_point_heq (AtlasTools.translate_identity U.toIntegralLocalTest).symm))⟩⟩
    · rintro ⟨f⟩
      obtain ⟨g, _, _⟩ := (arrow_laws (Q := ⟨generic D, ⊥⟩) C₀).2 j₀ (arithmeticArrow A f)
      exact (hRep (arithmeticTest A U)).mpr ⟨g⟩
  · obtain ⟨f', _, hf'⟩ := (arrow_laws (Q := ⟨generic D, ⊥⟩) C₀).2 j₀ (arithmeticArrow A f)
    obtain ⟨g', _, hg'⟩ := (arrow_laws (Q := ⟨generic D, ⊥⟩) C₀).2 j₀ (arithmeticArrow A g)
    have hfg : f' = g' := @Subsingleton.elim _ (hUnique _) _ _
    have hleft : j ≫ f.φ = j ≫ g.φ := hf'.symm.trans ((congrArg Arrow.φ hfg).trans hg')
    have hright := f.coeff.trans g.coeff.symm
    have hComp : f.φ.toRingHom.comp ρ = g.φ.toRingHom.comp ρ := by
      apply Algebra.TensorProduct.ringHom_ext
      · exact (RingHom.comp_assoc _ _ _).trans ((congrArg UniformTateTest.Hom.toRingHom hleft).trans
          (RingHom.comp_assoc _ _ _).symm)
      · have he : f.φ.toRingHom.comp (ρ.comp jRight) = g.φ.toRingHom.comp (ρ.comp jRight) := hright
        exact (RingHom.comp_assoc _ _ _).trans (he.trans (RingHom.comp_assoc _ _ _).symm)
    have hφ : f.φ = g.φ := UniformTateTest.Hom.ext (RingHom.coe_inj (hdense.equalizer
      f.φ.continuous_toRingHom g.φ.continuous_toRingHom (congrArg DFunLike.coe hComp)))
    have ha : f.a = g.a := (Subgroup.mem_bot.mp f.allowed).trans (Subgroup.mem_bot.mp g.allowed).symm
    cases f
    cases g
    cases ha
    cases hφ
    rfl

end GeometricCharts

end Masullo.PartIV.Chapter1.IntermediateQuotient.AtlasTools
