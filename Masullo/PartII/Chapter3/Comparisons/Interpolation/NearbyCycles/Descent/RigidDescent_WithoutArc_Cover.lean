module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent_WithoutArc_Isogeny
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Arc
public import TauCeti.RingTheory.RingHom.VCover
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeCover
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Covers of products of valuation rings of rank one

Paper: Complete Theorem II.3.8.4.1, p. 211. Every ring has a valuation cover by a product of
valuation rings. Up to a `p`-isogeny one may replace the factors by valuation rings of rank one
in which `p` is a nonzero nonunit. Over a product of such rings a cover at `p` is a valuation
cover, because products of extensions of valuation rings are faithfully flat.
-/

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.WithoutArc
universe u

section Products
variable {ι : Type u} (A B : ι → Type u) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, ValuationRing (A i)] [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)]

/-- Among finitely many elements of a valuation ring, one divides all the others. -/
private theorem exists_dvd {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V] {l : ℕ}
    (f : Fin (l + 1) → V) : ∃ j, ∀ i, f j ∣ f i := by
  induction l with
  | zero => exact ⟨0, fun i ↦ by rw [Fin.fin_one_eq_zero i]⟩
  | succ l ih =>
    obtain ⟨j, hj⟩ := ih (fun i ↦ f i.succ)
    rcases ValuationRing.dvd_total (f 0) (f j.succ) with h | h
    · exact ⟨0, Fin.cases dvd_rfl fun i ↦ h.trans (hj i)⟩
    · exact ⟨j.succ, Fin.cases h hj⟩

/-- In a single factor every relation is a consequence of relations in the base, with
coefficients indexed by the relation itself. -/
private theorem relation {V W : Type*} [CommRing V] [IsDomain V] [ValuationRing V] [CommRing W]
    [IsDomain W] (g : V →+* W) (hg : Function.Injective g) {l : ℕ} (f : Fin l → V)
    (x : Fin l → W) (h : ∑ i, g (f i) * x i = 0) :
    ∃ a : Fin l → Fin l → V, (∀ i, x i = ∑ j, g (a i j) * x j) ∧ ∀ j, ∑ i, f i * a i j = 0 := by
  classical
  cases l with
  | zero => exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ l =>
    obtain ⟨r, hr⟩ := exists_dvd f
    choose c hc using hr
    by_cases h0 : f r = 0
    · refine ⟨fun i j ↦ if i = j then 1 else 0, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [apply_ite g, map_one, map_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hc i, h0, zero_mul, zero_mul]
    · have hs : ∑ j, g (c j) * x j = 0 := by
        refine (mul_eq_zero.mp ?_).resolve_left ((map_ne_zero_iff g hg).mpr h0)
        rw [Finset.mul_sum, ← h]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← map_mul, ← hc]
      have hcr : f r * c r = f r := (hc r).symm
      refine ⟨fun i j ↦ (if i = j then 1 else 0) - (if i = r then c j else 0),
        fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [map_sub, apply_ite g, map_one, map_zero, sub_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        by_cases hi : i = r
        · simp only [hi, ite_true, hs, sub_zero]
        · simp only [hi, ite_false, Finset.sum_const_zero, sub_zero]
      · simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [← hc j, sub_self]

/-- Each element of an extended ideal is divisible by an element of the ideal. -/
private theorem dvd_ideal (g : ∀ i, A i →+* B i) (m : Ideal (∀ i, A i))
    {y : ∀ i, B i} (hy : letI := (RingHom.pi fun i ↦ (g i).comp (Pi.evalRingHom A i)).toAlgebra
      y ∈ m • (⊤ : Submodule (∀ i, A i) (∀ i, B i))) :
    ∃ a ∈ m, ∀ i, g i (a i) ∣ y i := by
  classical
  let := (RingHom.pi fun i ↦ (g i).comp (Pi.evalRingHom A i)).toAlgebra
  refine Submodule.smul_induction_on hy (fun a ha y _ ↦ ⟨a, ha, fun i ↦ ⟨y i, rfl⟩⟩) ?_
  rintro y z ⟨a, ha, hy⟩ ⟨b, hb, hz⟩
  let c : ∀ i, A i := fun i ↦ if a i ∣ b i then 1 else 0
  let d : ∀ i, A i := fun i ↦ if a i ∣ b i then 0 else 1
  refine ⟨c * a + d * b, m.add_mem (m.mul_mem_left _ ha) (m.mul_mem_left _ hb), fun i ↦ ?_⟩
  have e : (c * a + d * b) i = if a i ∣ b i then a i else b i := by
    change c i * a i + d i * b i = _
    by_cases h : a i ∣ b i
    · simp only [c, d, h, ite_true, one_mul, zero_mul, add_zero]
    · simp only [c, d, h, ite_false, one_mul, zero_mul, zero_add]
  rw [e]
  by_cases h : a i ∣ b i
  · rw [ite_eq_left h]
    exact dvd_add (hy i) ((map_dvd (g i) h).trans (hz i))
  · rw [ite_eq_right h]
    exact dvd_add ((map_dvd (g i) ((ValuationRing.dvd_total _ _).resolve_left h)).trans (hy i))
      (hz i)

/-- A product of injective local maps out of valuation domains is a valuation cover. -/
public theorem product_isVCover (g : ∀ i, A i →+* B i) (hg : ∀ i, Function.Injective (g i))
    (hl : ∀ i, IsLocalHom (g i)) :
    (RingHom.pi fun i ↦ (g i).comp (Pi.evalRingHom A i)).IsVCover := by
  let G : (∀ i, A i) →+* ∀ i, B i := RingHom.pi fun i ↦ (g i).comp (Pi.evalRingHom A i)
  refine RingHom.IsVCover.of_faithfullyFlat (f := G) ?_
  let := G.toAlgebra
  have flat : Module.Flat (∀ i, A i) (∀ i, B i) := by
    refine Module.Flat.iff_forall_isTrivialRelation.mpr fun {l f x} h ↦ ?_
    have h' (i : ι) : ∑ t, g i (f t i) * x t i = 0 := by
      have e := congrFun h i
      rw [Finset.sum_apply] at e
      exact e
    choose a ha hb using fun i ↦ relation (g i) (hg i) (fun t ↦ f t i) (fun t ↦ x t i) (h' i)
    refine ⟨l, fun s t i ↦ a i s t, x, fun s ↦ funext fun i ↦ ?_, fun t ↦ funext fun i ↦ ?_⟩
    · rw [Finset.sum_apply]
      exact ha i s
    · rw [Finset.sum_apply]
      exact hb i t
  refine ⟨fun m hm h ↦ hm.ne_top ?_⟩
  obtain ⟨a, ha, hd⟩ := dvd_ideal A B g m (y := 1)
    ((Submodule.eq_top_iff'.mp h) 1)
  refine Ideal.eq_top_of_isUnit_mem m ha (Pi.isUnit_iff.mpr fun i ↦ ?_)
  exact (hl i).map_nonunit _ (isUnit_of_dvd_one (hd i))

end Products

section Rank
variable (p : ℕ) (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]

/-- In a valuation domain where `p` is a nonzero nonunit, passing to the valuation ring of rank
one defined by `p` is a `p`-isogeny. -/
private theorem rank_one (hp : (p : V) ≠ 0) (hu : ¬ IsUnit (p : V)) :
    ∃ (O : Type u) (_ : CommRing O) (_ : IsDomain O) (_ : ValuationRing O)
      (_ : Ring.KrullDimLE 1 O) (f : V →+* O), (p : O) ≠ 0 ∧ ¬ IsUnit (p : O) ∧
      (∀ (n : ℕ) (x : V), (p : O) ^ n ∣ f x → (p : V) ^ n ∣ p * x) ∧
      ∀ y : O, ∃ x : V, f x = p * y := by
  let P : Ideal V := (Ideal.span {(p : V)}).radical
  have hP : P.IsPrime := by
    refine (Ideal.radical_isRadical _).isPrime_of_ne_top fun h ↦ hu ?_
    exact Ideal.span_singleton_eq_top.mp (Ideal.radical_eq_top.mp h)
  have hpP : (p : V) ∈ P := Ideal.le_radical (Ideal.mem_span_singleton_self _)
  let L := Localization.AtPrime P
  let j : V →+* L := algebraMap V L
  have hj : Function.Injective j := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  have : IsDomain L := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have : ValuationRing L := TauCeti.ValuationRing.of_isLocalization P.primeCompl L
  have hp0 : (p : L) ≠ 0 := by
    rw [← map_natCast j]
    exact (map_ne_zero_iff j hj).mpr hp
  have hpu : ¬ IsUnit (p : L) := by
    rw [← map_natCast j]
    exact fun h ↦ (IsLocalization.AtPrime.isUnit_to_map_iff L P _).mp h hpP
  have fraction (y : L) : ∃ s ∉ P, ∃ a : V, y * j s = j a := by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj P.primeCompl y
    exact ⟨s, s.property, a, h⟩
  have bounded (y : L) : ∃ a : V, j a = p * y := by
    obtain ⟨s, hs, a, ha⟩ := fraction y
    obtain ⟨t, ht⟩ := TauCeti.PreValuationRing.dvd_of_mem_of_notMem hpP hs
    refine ⟨t * a, ?_⟩
    rw [map_mul, ← ha, ← map_natCast j, ht, map_mul]
    ring
  have nil (y : L) (hy : ¬ IsUnit y) : ∃ n : ℕ, (p : L) ∣ y ^ n := by
    obtain ⟨s, hs, a, ha⟩ := fraction y
    have us : IsUnit (j s) := (IsLocalization.AtPrime.isUnit_to_map_iff L P _).mpr hs
    have haP : a ∈ P := by
      by_contra h
      refine hy (isUnit_of_mul_isUnit_left (y := j s) ?_)
      rw [ha]
      exact (IsLocalization.AtPrime.isUnit_to_map_iff L P _).mpr h
    obtain ⟨n, hn⟩ := haP
    refine ⟨n, ((us.pow n).dvd_mul_right).mp ?_⟩
    rw [← mul_pow, ha, ← map_pow, ← map_natCast j]
    exact map_dvd j (Ideal.mem_span_singleton.mp hn)
  let q : Ideal L := ⨅ n : ℕ, Ideal.span {(p : L) ^ n}
  have mem_q (y : L) : y ∈ q ↔ ∀ n : ℕ, (p : L) ^ n ∣ y := by
    simp only [q, Ideal.mem_iInf, Ideal.mem_span_singleton]
  have strict (n : ℕ) : ¬ (p : L) ^ (n + 1) ∣ (p : L) ^ n := by
    rintro ⟨c, hc⟩
    refine hpu (IsUnit.of_mul_eq_one c (mul_left_cancel₀ (pow_ne_zero n hp0) ?_))
    rw [mul_one, ← mul_assoc, ← pow_succ, ← hc]
  have divides {y : L} (hy : y ∉ q) : ∃ n : ℕ, y ∣ (p : L) ^ n := by
    rw [mem_q, not_forall] at hy
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, (ValuationRing.dvd_total _ _).resolve_right hn⟩
  have hq : q.IsPrime := by
    refine ⟨fun h ↦ strict 0 ?_, fun {x y} h ↦ ?_⟩
    · rw [pow_zero]
      exact (mem_q 1).mp (h ▸ Submodule.mem_top) _
    · by_contra hn
      rw [not_or] at hn
      obtain ⟨n, hx⟩ := divides hn.1
      obtain ⟨m, hy⟩ := divides hn.2
      refine strict (n + m) (((mem_q _).mp h _).trans ?_)
      rw [pow_add]
      exact mul_dvd_mul hx hy
  let k := Ideal.Quotient.mk q
  have hk : Function.Surjective k := Ideal.Quotient.mk_surjective
  have lift_dvd (n : ℕ) {y : L} (h : (p : L ⧸ q) ^ n ∣ k y) : (p : L) ^ n ∣ y := by
    obtain ⟨z, hz⟩ := h
    obtain ⟨z, rfl⟩ := hk z
    have h1 : y - p ^ n * z ∈ q := by
      refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
      rw [map_sub, map_mul, map_pow, map_natCast]
      exact sub_eq_zero.mpr hz
    exact (dvd_sub_left (dvd_mul_right _ _)).mp ((mem_q _).mp h1 n)
  have hO : IsDomain (L ⧸ q) := Ideal.Quotient.isDomain q
  have hV : ValuationRing (L ⧸ q) := inferInstance
  have hdim : Ring.KrullDimLE 1 (L ⧸ q) := by
    refine Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr fun I hI hIp ↦ ?_
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨z, rfl⟩ := hk z
    obtain ⟨n, hn⟩ := divides fun h ↦ hz0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have hpI : (p : L ⧸ q) ∈ I := by
      refine hIp.mem_of_pow_mem n (I.mem_of_dvd ?_ hz)
      rw [← map_natCast k, ← map_pow]
      exact map_dvd k hn
    have e : I = IsLocalRing.maximalIdeal (L ⧸ q) := by
      refine le_antisymm (IsLocalRing.le_maximalIdeal hIp.ne_top) fun y hy ↦ ?_
      obtain ⟨y, rfl⟩ := hk y
      obtain ⟨n, hn⟩ := nil y fun h ↦ hy (h.map k)
      refine hIp.mem_of_pow_mem n (I.mem_of_dvd ?_ hpI)
      rw [← map_natCast k, ← map_pow]
      exact map_dvd k hn
    rw [e]
    exact IsLocalRing.maximalIdeal.isMaximal _
  refine ⟨L ⧸ q, inferInstance, hO, hV, hdim, k.comp j, fun h ↦ strict 1 ?_, fun h ↦ strict 0 ?_,
    fun n x h ↦ ?_, fun y ↦ ?_⟩
  · refine lift_dvd (1 + 1) ?_
    rw [pow_one, map_natCast, h]
    exact dvd_zero _
  · refine lift_dvd (0 + 1) ?_
    rw [zero_add, pow_one]
    exact h.dvd
  · obtain ⟨y, hy⟩ := lift_dvd n h
    obtain ⟨a, ha⟩ := bounded y
    refine ⟨a, hj ?_⟩
    rw [map_mul, map_mul, map_pow, map_natCast, ha, hy]
    ring
  · obtain ⟨y, rfl⟩ := hk y
    obtain ⟨a, ha⟩ := bounded y
    refine ⟨a, ?_⟩
    change k (j a) = _
    rw [ha, map_mul, map_natCast]

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Let `f` be a cover at `p` and let `R` be an algebra
over its source. There is a valuation cover of `R` and a `p`-isogeny out of the covering ring
such that `f` becomes a valuation cover over the target of the isogeny. The last assertion is
expressed by a refinement which is a valuation cover. -/
public theorem exists_refinement {B C R : Type u} [CommRing B] [CommRing C] [CommRing R]
    (f : B →+* C) (hf : IsArcAt p f) (h : B →+* R) :
    ∃ (S T W : Type u) (_ : CommRing S) (_ : CommRing T) (_ : CommRing W) (a : R →+* S)
      (b : S →+* T) (w : T →+* W) (ψ : C →+* W), a.IsVCover ∧ Isogeny p b ∧ w.IsVCover ∧
      ψ.comp f = w.comp (b.comp (a.comp h)) := by
  classical
  obtain ⟨ι, A, _, _, _, _, a, ha⟩ := ValuativeCover.exists_cover R
  let J := {i : ι // (p : A i) ≠ 0 ∧ ¬ IsUnit (p : A i)}
  choose O c₁ c₂ c₃ c₄ e h0 h1 h2 h3 using fun i : J ↦ rank_one p (A i) i.property.1 i.property.2
  let b : (∀ i, A i) →+* ∀ i, O i := RingHom.pi fun i ↦ (e i).comp (Pi.evalRingHom A i)
  choose W d₁ d₂ d₃ d₄ g ψ hg hl hw using fun i : J ↦
    hf (O i) (h0 i) (h1 i) ((Pi.evalRingHom O i).comp (b.comp (a.comp h)))
  refine ⟨∀ i, A i, ∀ i, O i, ∀ i, W i, inferInstance, inferInstance, inferInstance, a, b,
    RingHom.pi fun i ↦ (g i).comp (Pi.evalRingHom O i), RingHom.pi ψ, ha,
    ⟨⟨1, fun n x hx ↦ ?_⟩, fun y ↦ ?_⟩, product_isVCover O W g hg hl,
    RingHom.ext fun x ↦ funext fun i ↦ RingHom.congr_fun (hw i) x⟩
  · obtain ⟨z, hz⟩ := hx
    have key (i : ι) : (p : A i) ^ n ∣ p * x i := by
      by_cases h4 : (p : A i) = 0
      · rw [h4, zero_mul]
        exact dvd_zero _
      by_cases h5 : IsUnit (p : A i)
      · exact (h5.pow n).dvd
      · exact h2 ⟨i, h4, h5⟩ n (x i) ⟨z ⟨i, h4, h5⟩, congrFun hz ⟨i, h4, h5⟩⟩
    choose t ht using key
    refine ⟨t, funext fun i ↦ ?_⟩
    rw [pow_one]
    exact ht i
  · choose x hx using fun i : J ↦ h3 i (y i)
    refine ⟨fun i ↦ if hi : (p : A i) ≠ 0 ∧ ¬ IsUnit (p : A i) then x ⟨i, hi⟩ else 0,
      funext fun i ↦ ?_⟩
    refine (congrArg (e i) (dite_eq_left i.property)).trans (hx i)

end Rank

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.WithoutArc
