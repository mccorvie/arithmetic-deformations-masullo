module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.Ideal
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.PairDilation
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChTest_Imports

/-!
# Residue isomorphisms for the primewise mixed envelopes

Complete, Lemmas I.3.5.6.2 and I.3.5.7.3, pp. 110, 113. For the site of
[Ch, Definition 1.1.1] the completed point must identify the entire residue
ring. We keep the mixed rings and replace their ideals by the kernels of
ordinary augmentation. The same specialization argument controls Frobenius
modulo the prism ideal and maps to arbitrary tests with bijective point.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete

open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open TauCeti MixedTest TaylorCrystal
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "pI(" p "," B ")" => Ideal.span {((p : ℕ) : B)}
local notation "Rp(" p "," R ")" => AdicCompletion (pI(Subtype.val p, R)) R
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "ph(" p "," A "," q ")" => Ideal.span {((p : ℕ) : A), q - 1}

local instance instPrimeFactChTest (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R]
  {d e k : ℕ} {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The framed lift has residue
ring Rₚ, with inverse to the point given by the constant coefficient. -/
theorem Lift.point_bijective (a : Lift p F) : Function.Bijective a.T.point := by
  constructor
  · intro r s hrs
    rw [a.residue, a.residue, Ideal.Quotient.eq, a.ideal, Ideal.mem_span_singleton,
      ← map_sub] at hrs
    have h := map_dvd a.chart.symm hrs
    rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, PowerSeries.X_dvd_iff,
      map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, sub_eq_zero] at h
    exact h
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f, rfl⟩ := a.chart.surjective x
    refine ⟨PowerSeries.constantCoeff f, ?_⟩
    rw [a.residue, Ideal.Quotient.eq, a.ideal, Ideal.mem_span_singleton, ← map_sub]
    apply map_dvd
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]

section Closed

variable {A L : Type} [CommRing A] [CommRing L] {l : ℕ}

private theorem special_map_le (l : ℕ) {q : A} {f : A →+* L} (hq : f q = 1) :
    ph(l,A,q) ≤ (pI(l,L)).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_pair, map_natCast, map_sub,
    hq, map_one, sub_self, Ideal.span_pair_zero]

private theorem special_closed [IsHausdorff (pI(l,L)) L] {q : A} {f : A →+* L}
    (hq : f q = 1) :
    (⨅ n : ℕ, RingHom.ker f ⊔ ph(l,A,q) ^ n) = RingHom.ker f := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun _ => le_sup_left)
  rw [RingHom.mem_ker]
  apply IsHausdorff.haus (I := pI(l,L)) inferInstance
  intro n
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hx n)
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, map_add,
    RingHom.mem_ker.mp ha, zero_add]
  exact Ideal.map_mem_pow_of_le_comap f (special_map_le l hq) hb

private theorem point_kernel {J : Ideal A} {i : L →+* A ⧸ J} (hi : Function.Bijective i) :
    ∃ f : A →+* L, RingHom.ker f = J := by
  let e := RingEquiv.ofBijective i hi
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk J), ?_⟩
  rw [RingHom.ker_comp_of_injective _ e.symm.injective]
  exact Ideal.mk_ker

private theorem special_q {J : Ideal A} {f : A →+* L} (hj : J ≤ RingHom.ker f)
    {q : A} (hq : q - 1 ∈ J) : f q = 1 := by
  have h := RingHom.mem_ker.mp (hj hq)
  rwa [map_sub, map_one, sub_eq_zero] at h

end Closed

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. On a test with bijective point,
the ideal is closed for the (p,h)-adic topology since the residue is p-adically
separated and h vanishes there. -/
theorem Test.ideal_closed_of_bijective (T : Test p R) (hT : Function.Bijective T.point) :
    (⨅ n : ℕ, T.pair.ideal ⊔ Ideal.span {(p.val : B(T)), qElt p B(T) - 1} ^ n) =
      T.pair.ideal := by
  have := complete_p p.val R
  obtain ⟨f, hf⟩ := point_kernel hT
  have hh : qElt p B(T) - 1 ∈ T.pair.ideal := by
    have hmem := T.pair.base_mem
    rw [hElt, h, map_sub, map_one, map_sub, map_one] at hmem
    exact hmem
  rw [← hf]
  exact special_closed (special_q hf.ge hh)

section Specialization

open DeltaRing

variable {l : ℕ} [Fact l.Prime] {U : PDTest l} {L : Type} [CommRing L]

-- Compare the full Frobenius orbits as in MixedTest.bounded_ext. At q = 1
-- each denominator becomes p, so injectivity of multiplication suffices.
private def agreement (U : PDTest l) (f g : U.B →+* L) : Subring U.B where
  carrier := {x | ∀ n : ℕ, f ((DeltaRing.frobenius l U.B ^ n) x) =
    g ((DeltaRing.frobenius l U.B ^ n) x)}
  zero_mem' := fun n => by rw [map_zero, map_zero, map_zero]
  one_mem' := fun n => by rw [map_one, map_one, map_one]
  add_mem' := fun hx hy n => by rw [map_add, map_add, map_add, hx n, hy n]
  mul_mem' := fun hx hy n => by rw [map_mul, map_mul, map_mul, hx n, hy n]
  neg_mem' := fun hx n => by rw [map_neg, map_neg, map_neg, hx n]

private theorem iterate_q {f : U.B →+* L} (hf : f U.q = 1) (n : ℕ) :
    f ((DeltaRing.frobenius l U.B ^ n) U.q) = 1 := by
  induction n with
  | zero => rw [pow_zero]; exact hf
  | succ n ih =>
    rw [pow_succ, RingHom.mul_def, RingHom.comp_apply,
      frobenius_apply_of_delta_eq_zero U.toric, map_pow, map_pow, ih, one_pow]

private theorem agree_delta (hp : IsLeftRegular (l : L)) (f g : U.B →+* L)
    (x : U.B) (hx : x ∈ agreement U f g) : delta l x ∈ agreement U f g := by
  intro n
  have he := hx (n + 1)
  rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, DeltaRing.frobenius_apply,
    map_add, map_add, map_add, map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    map_natCast, map_natCast, map_natCast, hx n, add_right_inj] at he
  exact hp he

private theorem agree_gamma (hp : IsLeftRegular (l : L)) {f g : U.B →+* L}
    (hf : f U.q = 1) (hg : g U.q = 1) (x : U.B) (hx : x ∈ agreement U f g) (hj : x ∈ U.J) :
    QCrys.gamma l U.q x ∈ agreement U f g := by
  intro n
  have he := hx (n + 1)
  rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, ← QCrys.pAnalog_mul_gamma (U.pre hj),
    map_mul, map_mul, map_mul, map_add, map_add, map_add,
    QCrys.map_qInteger, QCrys.map_qInteger, QCrys.map_qInteger,
    iterate_q hf, iterate_q hg, QCrys.qInteger_one_left, agree_delta hp f g x hx n] at he
  exact add_right_cancel (hp he)

private theorem agree_ambient {D : Type} [CommRing D] [DeltaRing l D]
    {f g : U.B →+* L} {j : D →+* U.B} (hj : IsDeltaMap l j)
    (he : f.comp j = g.comp j) (x : D) : j x ∈ agreement U f g := by
  intro n
  induction n generalizing x with
  | zero => rw [pow_zero]; exact RingHom.congr_fun he x
  | succ n ih =>
    rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, ← hj.map_frobenius]
    exact ih _

variable [IsHausdorff (pI(l,L)) L]

private theorem agree_closed {f g : U.B →+* L} (hf : f U.q = 1) (hg : g U.q = 1)
    (x : U.B) (hx : ∀ n : ℕ, ∃ y ∈ agreement U f g, x - y ∈ ph(l,U.B,U.q) ^ n) :
    x ∈ agreement U f g := by
  intro k
  let φ := DeltaRing.frobenius l U.B ^ k
  apply (IsHausdorff.eq_iff_smodEq (I := pI(l,L))).mpr
  intro n
  obtain ⟨y, hy, hxy⟩ := hx n
  have h₁ := Ideal.map_mem_pow_of_le_comap (f.comp φ) (special_map_le l (iterate_q hf k)) hxy
  have h₂ := Ideal.map_mem_pow_of_le_comap (g.comp φ) (special_map_le l (iterate_q hg k)) hxy
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have h := Ideal.sub_mem _ h₁ h₂
  simp only [map_sub, RingHom.comp_apply, φ, hy k, sub_sub_sub_cancel_right] at h
  exact h

private theorem agree_lift {f g : U.B →+* L} (hf : f U.q = 1) (hg : g U.q = 1)
    (a : Ah(R) →+* U.B) (ha : a (algebraMap S Ah(R) Polynomial.X) = U.q)
    (hc : ∀ x, a (constIncl R x) ∈ agreement U f g) (x : Ah(R)) :
    a x ∈ agreement U f g := by
  intro n
  let φ := DeltaRing.frobenius l U.B ^ n
  refine RingHom.congr_fun (MixedTest.lift_ext (a := (f.comp φ).comp a)
    (b := (g.comp φ).comp a) (pI(l,L)) ?_ ?_ (fun r => hc r n)) x
  · rw [RingHom.comp_apply, ha, show (f.comp φ) U.q = 1 from iterate_q hf n, sub_self]
    exact Ideal.zero_mem _
  · simp only [RingHom.comp_apply, ha]
    exact (iterate_q hf n).trans (iterate_q hg n).symm

private theorem pair_ext (A : MixedTest F G l)
    (hp : IsLeftRegular (l : L)) {f g : A.test.B →+* L} (hf : f A.test.q = 1)
    (hg : g A.test.q = 1)
    (hl : ∀ x, f (A.left (constIncl R x)) = g (A.left (constIncl R x)))
    (hr : ∀ x, f (A.right (constIncl R x)) = g (A.right (constIncl R x))) : f = g := by
  obtain ⟨δ, _, _, hd⟩ := A.ambient_delta
  have he : f.comp A.ambient = g.comp A.ambient := by
    apply joint_ext l
    · intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, A.ambient_first, hl]
    · intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, A.ambient_second, hr]
  have h := A.generated (agreement A.test f g)
    (agree_lift hf hg A.left A.endpoints.first (fun x => by
      rw [← A.ambient_first]; exact agree_ambient hd he _))
    (agree_lift hf hg A.right A.endpoints.second (fun x => by
      rw [← A.ambient_second]; exact agree_ambient hd he _))
    (agree_delta hp f g) (agree_gamma hp hf hg) (agree_closed hf hg)
  refine RingHom.ext fun x => ?_
  have hx := h x 0
  rw [pow_zero] at hx
  exact hx

local notation "D(" l "," P ")" =>
  AdicCompletion (ph(l, Polynomial P, Polynomial.X)) (Polynomial P)

private theorem formal_special_ext {P : Type} [CommRing P] {f g : D(l,P) →+* L}
    (hf : f (formalQ l P) = 1) (hg : g (formalQ l P) = 1)
    (hc : f.comp (coeff l P) = g.comp (coeff l P)) : f = g := by
  have hm (u : D(l,P) →+* L) (hu : u (formalQ l P) = 1) :
      (ph(l, Polynomial P, Polynomial.X)).map (algebraMap (Polynomial P) D(l,P)) ≤
        (pI(l,L)).comap u := by
    rw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one]
    exact special_map_le l hu
  exact AdicCompletion.ringHom_ext (Submodule.fg_span ((Set.finite_singleton _).insert _))
    (hm f hf) (hm g hg) (Polynomial.ringHom_ext (RingHom.congr_fun hc) (hf.trans hg.symm))

private theorem triple_ext (E : MixedTriple F G H l) (hp : IsLeftRegular (l : L)) {f g : E.test.B →+* L}
    (hf : f E.test.q = 1) (hg : g E.test.q = 1)
    (hl : ∀ x, f (E.left (constIncl R x)) = g (E.left (constIncl R x)))
    (hm : ∀ x, f (E.middle (constIncl R x)) = g (E.middle (constIncl R x)))
    (hr : ∀ x, f (E.right (constIncl R x)) = g (E.right (constIncl R x))) : f = g := by
  obtain ⟨δ, δ', j, _, _, _, _, _, hj, he, _⟩ := E.formal_envelope
  have hj' : f.comp j = g.comp j := by
    apply formal_special_ext
    · rw [RingHom.comp_apply, hj.parameter, hf]
    · rw [RingHom.comp_apply, hj.parameter, hg]
    rw [RingHom.comp_assoc, RingHom.comp_assoc, he]
    have hc := MixedTriple.onConstants_spec E.test E.left E.middle E.right
    apply MixedTriple.joint_ext l
    · intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, (hc x).1, hl]
    · intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, (hc x).2.1, hm]
    · intro x
      rw [RingHom.comp_apply, RingHom.comp_apply, (hc x).2.2, hr]
  have h := hj.generated (agreement E.test f g) (agree_ambient hj.delta hj')
    (agree_delta hp f g) (agree_gamma hp hf hg) (agree_closed hf hg)
  refine RingHom.ext fun x => ?_
  have hx := h x 0
  rw [pow_zero] at hx
  exact hx

end Specialization

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. At h = 0 the two restrictions
determine an integral map from the mixed pair to Rₚ. -/
theorem mixedTest_aug_unique (A : MixedTest F G p.val) (ψ₁ ψ₂ : A.test.B →+* Rp(p,R))
    (h₁ : ψ₁ A.test.q = 1) (h₂ : ψ₂ A.test.q = 1)
    (hl : ψ₁.comp A.left = ψ₂.comp A.left) (hr : ψ₁.comp A.right = ψ₂.comp A.right) :
    ψ₁ = ψ₂ := by
  have := complete_p p.val R
  exact pair_ext A (regular_p p.val (frame_regular F p.val)).left h₁ h₂
    (fun _ => RingHom.congr_fun hl _) (fun _ => RingHom.congr_fun hr _)

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Uniqueness on the mixed triple
at h = 0, with all three endpoint maps prescribed. -/
theorem mixedTriple_aug_unique (E : MixedTriple F G H p.val) (ψ₁ ψ₂ : E.test.B →+* Rp(p,R))
    (h₁ : ψ₁ E.test.q = 1) (h₂ : ψ₂ E.test.q = 1)
    (hl : ψ₁.comp E.left = ψ₂.comp E.left) (hm : ψ₁.comp E.middle = ψ₂.comp E.middle)
    (hr : ψ₁.comp E.right = ψ₂.comp E.right) : ψ₁ = ψ₂ := by
  have := complete_p p.val R
  exact triple_ext E (regular_p p.val (frame_regular F p.val)).left h₁ h₂
    (fun _ => RingHom.congr_fun hl _) (fun _ => RingHom.congr_fun hm _)
    (fun _ => RingHom.congr_fun hr _)

section Factorization

-- A specialization killing the original ideal identifies all the legs.
-- Consequently it suffices to compare just the first copy of R.
private def Determined {l : ℕ} [Fact l.Prime] (U : PDTest l) (i : R →+* U.B) : Prop :=
  ∀ {L : Type} [CommRing L] [IsHausdorff (pI(l,L)) L], IsLeftRegular (l : L) →
    ∀ f g : U.B →+* L, U.J ≤ RingHom.ker f → U.J ≤ RingHom.ker g →
      (∀ x, f (i x) = g (i x)) → f = g

private theorem agree_next {A L : Type} [CommRing A] [CommRing L]
    {J : Ideal A} {f g : A →+* L} (hf : J ≤ RingHom.ker f) (hg : J ≤ RingHom.ker g)
    {x y : A} (h : x - y ∈ J) (he : f x = g x) : f y = g y := by
  have h₁ := RingHom.mem_ker.mp (hf h)
  have h₂ := RingHom.mem_ker.mp (hg h)
  rw [map_sub, sub_eq_zero] at h₁ h₂
  exact h₁.symm.trans (he.trans h₂)

private theorem pair_determined (A : MixedTest F G p.val) :
    Determined A.test (A.left.comp (constIncl R)) := by
  intro L _ _ hp f g hf hg h
  exact pair_ext A hp (special_q hf A.test.base) (special_q hg A.test.base) h
    (fun x => agree_next hf hg (A.endpoints.agree _) (h x))

private theorem triple_determined (E : MixedTriple F G H p.val) :
    Determined E.test (E.left.comp (constIncl R)) := by
  intro L _ _ hp f g hf hg h
  have hm (x) := agree_next hf hg (E.ab.agree (constIncl R x)) (h x)
  exact triple_ext E hp (special_q hf E.test.base) (special_q hg E.test.base) h hm
    (fun x => agree_next hf hg (E.bc.agree _) (hm x))

variable {U : PDTest p.val} {i : R →+* U.B} {g : U.B →+* Rp(p,R)}

private def completedLeg (U : PDTest p.val) (i : R →+* U.B) : Rp(p,R) →+* U.B :=
  letI := test_complete_p U
  AdicCompletion.liftOfComplete (J := pI(p.val,U.B)) i
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

private theorem completedLeg_apply (x : R) :
    completedLeg U i (algebraMap R Rp(p,R) x) = i x := by
  have := test_complete_p U
  exact AdicCompletion.liftOfComplete_algebraMap _ _ _

private theorem ker_le_specialization (h : Determined U i) (hj : U.J ≤ RingHom.ker g)
    (hi : ∀ x, g (i x) = algebraMap R Rp(p,R) x)
    {L : Type} [CommRing L] [IsHausdorff (pI(p.val,L)) L] (hp : IsLeftRegular (p.val : L))
    (f : U.B →+* L) (hf : U.J ≤ RingHom.ker f) : RingHom.ker g ≤ RingHom.ker f := by
  let u := f.comp (completedLeg U i)
  have hu : RingHom.ker g ≤ RingHom.ker (u.comp g) := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  have he : f = u.comp g := by
    apply h hp _ _ hf (hj.trans hu)
    intro x
    rw [RingHom.comp_apply, hi, show u = _ from rfl, RingHom.comp_apply, completedLeg_apply]
  exact he.symm ▸ hu

end Factorization

section Prism

open RingTheory.Sequence TaylorCrystal.Relative

variable {l : ℕ} [Fact l.Prime] (U : PDTest l)
local notation "K(" U ")" => Ideal.span {QCrys.qInteger (PDTest.q U) l}

-- Modulo p the ideal ([p]_q) contains h^p, a nonzerodivisor by the
-- swapped regular sequence. Swap once more to cancel p modulo [p]_q.
private theorem prism_p_regular (hr : IsWeaklyRegular U.B [U.q - 1, (l : U.B)]) :
    IsLeftRegular (l : U.B ⧸ K(U)) := by
  have h := (hr.isSMulRegular_quotient_pow_smul_top 1).pow l
  rw [pow_one, Ideal.smul_eq_mul, Ideal.mul_top,
    isSMulRegular_quotient_iff_mem_of_smul_mem] at h
  have hc (z : U.B) (hz : QCrys.qInteger U.q l * z ∈ pI(l,U.B)) : z ∈ pI(l,U.B) := by
    obtain ⟨a, b, he⟩ := Ideal.mem_span_pair.mp (sub_one_pow_mem_span_qInt l U.q)
    apply h
    rw [smul_eq_mul, ← he, add_mul, mul_assoc b]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩))
      (Ideal.mul_mem_left _ b hz)
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.eq_zero_iff_mem]
  exact fun hz => mem_span_singleton_of_mul_mem_swap U.preg.left hc hz

private theorem prism_separated (hb : DivisionBound (ph(l,U.B,U.q)) (QCrys.qInteger U.q l)) :
    IsHausdorff (pI(l,U.B ⧸ K(U))) (U.B ⧸ K(U)) := by
  have := U.complete
  have hclosed := closed_of_divisionBound _ _ hb
  constructor
  intro x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  apply hclosed.le
  refine Ideal.mem_iInf.mpr fun n => ?_
  obtain ⟨y, hy⟩ := hx n
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_natCast (Ideal.Quotient.mk K(U)), ← map_pow, ← map_mul, Ideal.Quotient.eq] at hy
  exact Submodule.mem_sup.mpr ⟨_, hy, _,
    Ideal.mul_mem_right y _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) n),
    sub_add_cancel _ _⟩

end Prism

section Enlargement

open RingTheory.Sequence TaylorCrystal.Relative

variable {U : PDTest p.val} {i : R →+* U.B} {g : U.B →+* Rp(p,R)}

-- The composite of Frobenius with reduction modulo [p]_q is itself a
-- specialization killing the old ideal. Hence it kills the new kernel.
private theorem augmentation_pre (h : Determined U i) (hj : U.J ≤ RingHom.ker g)
    (hi : ∀ x, g (i x) = algebraMap R Rp(p,R) x)
    (hr : IsWeaklyRegular U.B [U.q - 1, (p.val : U.B)])
    (hb : DivisionBound (ph(p.val,U.B,U.q)) (QCrys.qInteger U.q p.val)) :
    RingHom.ker g ≤ QCrys.frobeniusPreimageIdeal p.val U.q := by
  let K := Ideal.span {QCrys.qInteger U.q p.val}
  let f := (Ideal.Quotient.mk K).comp (DeltaRing.frobenius p.val U.B)
  have he : RingHom.ker f = QCrys.frobeniusPreimageIdeal p.val U.q := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      QCrys.mem_frobeniusPreimageIdeal, Ideal.mem_span_singleton]
  have := prism_separated U hb
  rw [← he]
  exact ker_le_specialization h hj hi (prism_p_regular U hr) f (he.symm ▸ U.pre)

private theorem augmentation_gamma (hp : IsRegular (p.val : Rp(p,R)))
    (hq : g U.q = 1) (hpre : RingHom.ker g ≤ QCrys.frobeniusPreimageIdeal p.val U.q)
    (z : U.B) (hz : z ∈ RingHom.ker g) : QCrys.gamma p.val U.q z ∈ RingHom.ker g := by
  have he := congrArg g (QCrys.pAnalog_mul_gamma (hpre hz))
  rw [map_mul, QCrys.map_qInteger, hq, QCrys.qInteger_one_left, map_add,
    DeltaRing.frobenius_apply, map_add, map_pow, RingHom.mem_ker.mp hz,
    zero_pow p.property.ne_zero, zero_add, map_mul, map_natCast, mul_add, add_eq_right] at he
  exact hp.left (he.trans (mul_zero _).symm)

private theorem augmentation_closed (hq : g U.q = 1) :
    (⨅ n : ℕ, RingHom.ker g ⊔ ph(p.val,U.B,U.q) ^ n) = RingHom.ker g := by
  have := complete_p p.val R
  exact special_closed hq

end Enlargement

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The pair augmentation is
completed multiplication on the ambient ring and specializes both legs
to the canonical map to Rₚ. -/
theorem mixedTest_aug_spec (A : MixedTest F G p.val) :
    let g := A.special_augmentation.choose
    g.comp A.ambient = MixedTest.multiply p.val R ∧ A.test.J ≤ RingHom.ker g ∧
      (∀ x, g (A.left (constIncl R x)) = algebraMap R Rp(p,R) x) ∧
      (∀ x, g (A.right (constIncl R x)) = algebraMap R Rp(p,R) x) ∧ g A.test.q = 1 := by
  intro g
  obtain ⟨ha, hj⟩ := A.special_augmentation.choose_spec
  refine ⟨ha, hj, fun x => ?_, fun x => ?_, special_q hj A.test.base⟩
  · rw [← A.ambient_first]
    exact (RingHom.congr_fun ha _).trans (multiply_first p.val x)
  · rw [← A.ambient_second]
    exact (RingHom.congr_fun ha _).trans (multiply_second p.val x)

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The triple augmentation has
the same value on each of the three copies of R. -/
theorem mixedTriple_aug_spec (E : MixedTriple F G H p.val) :
    let g := E.special_augmentation.choose
    E.test.J ≤ RingHom.ker g ∧
      (∀ x, g (E.left (constIncl R x)) = algebraMap R Rp(p,R) x) ∧
      (∀ x, g (E.middle (constIncl R x)) = algebraMap R Rp(p,R) x) ∧
      (∀ x, g (E.right (constIncl R x)) = algebraMap R Rp(p,R) x) ∧ g E.test.q = 1 := by
  obtain ⟨hq, hj, hab, hbc, hr⟩ := E.special_augmentation.choose_spec
  exact ⟨hj, fun x => (RingHom.congr_fun (hab.trans hbc) _).trans (hr x),
    fun x => (RingHom.congr_fun hbc _).trans (hr x), hr, hq⟩

/-- The triple augmentation restricts to completed multiplication on
the full three-factor coefficient ring. -/
theorem mixedTriple_aug_multiply (E : MixedTriple F G H p.val) :
    E.special_augmentation.choose.comp
      (MixedTriple.onConstants E.test E.left E.middle E.right) = MixedTriple.multiply p.val R := by
  have := complete_p p.val R
  have hc := MixedTriple.onConstants_spec E.test E.left E.middle E.right
  have hm := MixedTriple.multiply_spec (R := R) p.val
  obtain ⟨_, hl, hb, hr, _⟩ := mixedTriple_aug_spec E
  apply MixedTriple.joint_ext p.val
  · intro x
    rw [RingHom.comp_apply, (hc x).1, hl, (hm x).1]
  · intro x
    rw [RingHom.comp_apply, (hc x).2.1, hb, (hm x).2.1]
  · intro x
    rw [RingHom.comp_apply, (hc x).2.2, hr, (hm x).2.2]

section Kernels

open RingTheory.Sequence TaylorCrystal.Relative

private theorem augmentation_properties {U : PDTest p.val} {i : R →+* U.B}
    {g : U.B →+* Rp(p,R)} (h : Determined U i) (hj : U.J ≤ RingHom.ker g)
    (hi : ∀ x, g (i x) = algebraMap R Rp(p,R) x) (hp : IsRegular (p.val : Rp(p,R)))
    (hr : IsWeaklyRegular U.B [U.q - 1, (p.val : U.B)])
    (hb : DivisionBound (ph(p.val,U.B,U.q)) (QCrys.qInteger U.q p.val)) :
    let J := RingHom.ker g
    (⨅ n : ℕ, J ⊔ ph(p.val,U.B,U.q) ^ n) = J ∧
      J ≤ QCrys.frobeniusPreimageIdeal p.val U.q ∧
      ∀ z ∈ J, QCrys.gamma p.val U.q z ∈ J := by
  have hq := special_q hj U.base
  have he := augmentation_pre h hj hi hr hb
  exact ⟨augmentation_closed hq, he, augmentation_gamma hp hq he⟩

/-- The pair augmentation kernel is a closed q-PD ideal. -/
theorem mixedTest_aug_ideal (A : MixedTest F G p.val) :
    let J := RingHom.ker A.special_augmentation.choose
    (⨅ n : ℕ, J ⊔ ph(p.val,A.test.B,A.test.q) ^ n) = J ∧
      J ≤ QCrys.frobeniusPreimageIdeal p.val A.test.q ∧
      ∀ z ∈ J, QCrys.gamma p.val A.test.q z ∈ J := by
  have hs := mixedTest_aug_spec A
  exact augmentation_properties (pair_determined A) hs.2.1 hs.2.2.1
    (regular_p p.val (frame_regular F p.val)) (pair_regular A).1 (pair_bound A)

/-- The triple augmentation kernel is a closed q-PD ideal. -/
theorem mixedTriple_aug_ideal (E : MixedTriple F G H p.val) :
    let J := RingHom.ker E.special_augmentation.choose
    (⨅ n : ℕ, J ⊔ ph(p.val,E.test.B,E.test.q) ^ n) = J ∧
      J ≤ QCrys.frobeniusPreimageIdeal p.val E.test.q ∧
      ∀ z ∈ J, QCrys.gamma p.val E.test.q z ∈ J := by
  let A := mixedTest G H p.val
  have hs := mixedTriple_aug_spec E
  exact augmentation_properties (triple_determined E) hs.1 hs.2.1
    (regular_p p.val (frame_regular F p.val)) (triple_regular A E) (triple_bound A E)

end Kernels

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The mixed ring with the
kernel of ordinary augmentation as its q-PD ideal. -/
@[expose] def mixedTestChPD (A : MixedTest F G p.val) : PDTest p.val :=
  { A.test with
    J := RingHom.ker A.special_augmentation.choose
    base := (mixedTest_aug_spec A).2.1 A.test.base
    closed := (mixedTest_aug_ideal A).1
    pre := (mixedTest_aug_ideal A).2.1
    gamma := (mixedTest_aug_ideal A).2.2 }

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The same enlargement on the
triple envelope preserves its ring, q and δ-structure. -/
@[expose] def mixedTripleChPD (E : MixedTriple F G H p.val) : PDTest p.val :=
  { E.test with
    J := RingHom.ker E.special_augmentation.choose
    base := (mixedTriple_aug_spec E).1 E.test.base
    closed := (mixedTriple_aug_ideal E).1
    pre := (mixedTriple_aug_ideal E).2.1
    gamma := (mixedTriple_aug_ideal E).2.2 }

/-- The change of ideal retains the original pair ideal. -/
theorem mixedTestChPD_le (A : MixedTest F G p.val) :
    A.test.J ≤ (mixedTestChPD A).J :=
  (mixedTest_aug_spec A).2.1

/-- The change of ideal retains the original triple ideal. -/
theorem mixedTripleChPD_le (E : MixedTriple F G H p.val) :
    E.test.J ≤ (mixedTripleChPD E).J :=
  (mixedTriple_aug_spec E).1

section Points

private theorem point_bijective_of_section {A : Type} [CommRing A] {g : A →+* Rp(p,R)}
    (u : Rp(p,R) →+* A ⧸ RingHom.ker g)
    (hu : ∀ x, g.kerLift (u (algebraMap R Rp(p,R) x)) = algebraMap R Rp(p,R) x) :
    Function.Bijective u := by
  have := complete_p p.val R
  have he : g.kerLift.comp u = RingHom.id _ := by
    apply AdicCompletion.ringHom_ext (J := pI(p.val,Rp(p,R))) (Submodule.fg_span_singleton _)
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span,
        Set.image_singleton, map_natCast]
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span,
        Set.image_singleton, map_natCast]
    exact RingHom.ext hu
  have hl : Function.LeftInverse g.kerLift u := RingHom.congr_fun he
  exact ⟨hl.injective, fun x => ⟨g.kerLift x, g.kerLift_injective (hl _)⟩⟩

/-- Any completed point induced by the first leg of the pair identifies
the entire quotient, including points constructed via a framed lift. -/
theorem mixedTestChPD_point_bijective_of_const (A : MixedTest F G p.val)
    (u : Rp(p,R) →+* (mixedTestChPD A).B ⧸ (mixedTestChPD A).J)
    (hu : ∀ x, u (algebraMap R Rp(p,R) x) =
      Ideal.Quotient.mk (mixedTestChPD A).J (A.left (constIncl R x))) : Function.Bijective u := by
  apply point_bijective_of_section (g := A.special_augmentation.choose)
  intro x
  refine (congrArg A.special_augmentation.choose.kerLift (hu x)).trans ?_
  exact (mixedTest_aug_spec A).2.2.1 x

/-- Any completed point induced by the first leg of the triple is bijective. -/
theorem mixedTripleChPD_point_bijective_of_const (E : MixedTriple F G H p.val)
    (u : Rp(p,R) →+* (mixedTripleChPD E).B ⧸ (mixedTripleChPD E).J)
    (hu : ∀ x, u (algebraMap R Rp(p,R) x) =
      Ideal.Quotient.mk (mixedTripleChPD E).J (E.left (constIncl R x))) : Function.Bijective u := by
  apply point_bijective_of_section (g := E.special_augmentation.choose)
  intro x
  refine (congrArg E.special_augmentation.choose.kerLift (hu x)).trans ?_
  exact (mixedTriple_aug_spec E).2.1 x

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The point induced by completing
the first coefficient inclusion and passing to the new quotient. -/
def mixedTestChPoint (A : MixedTest F G p.val) :
    Rp(p,R) →+* (mixedTestChPD A).B ⧸ (mixedTestChPD A).J :=
  (Ideal.Quotient.mk (mixedTestChPD A).J).comp (completedLeg A.test (A.left.comp (constIncl R)))

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The point of the triple
induced by the completed first coefficient inclusion. -/
def mixedTripleChPoint (E : MixedTriple F G H p.val) :
    Rp(p,R) →+* (mixedTripleChPD E).B ⧸ (mixedTripleChPD E).J :=
  (Ideal.Quotient.mk (mixedTripleChPD E).J).comp (completedLeg E.test (E.left.comp (constIncl R)))

/-- Both legs induce the same pair point on constants. -/
theorem mixedTestChPoint_apply (A : MixedTest F G p.val) (x : R) :
    mixedTestChPoint A (algebraMap R Rp(p,R) x) =
      Ideal.Quotient.mk (mixedTestChPD A).J (A.left (constIncl R x)) ∧
    mixedTestChPoint A (algebraMap R Rp(p,R) x) =
      Ideal.Quotient.mk (mixedTestChPD A).J (A.right (constIncl R x)) := by
  have he : mixedTestChPoint A (algebraMap R Rp(p,R) x) =
      Ideal.Quotient.mk (mixedTestChPD A).J (A.left (constIncl R x)) :=
    congrArg (Ideal.Quotient.mk (mixedTestChPD A).J)
      (completedLeg_apply (U := A.test) (i := A.left.comp (constIncl R)) x)
  rw [he]
  exact ⟨rfl, Ideal.Quotient.eq.mpr (mixedTestChPD_le A (A.endpoints.agree _))⟩

/-- All three legs induce the same triple point on constants. -/
theorem mixedTripleChPoint_apply (E : MixedTriple F G H p.val) (x : R) :
    mixedTripleChPoint E (algebraMap R Rp(p,R) x) =
      Ideal.Quotient.mk (mixedTripleChPD E).J (E.left (constIncl R x)) ∧
    mixedTripleChPoint E (algebraMap R Rp(p,R) x) =
      Ideal.Quotient.mk (mixedTripleChPD E).J (E.middle (constIncl R x)) ∧
    mixedTripleChPoint E (algebraMap R Rp(p,R) x) =
      Ideal.Quotient.mk (mixedTripleChPD E).J (E.right (constIncl R x)) := by
  have he : mixedTripleChPoint E (algebraMap R Rp(p,R) x) =
      Ideal.Quotient.mk (mixedTripleChPD E).J (E.left (constIncl R x)) :=
    congrArg (Ideal.Quotient.mk (mixedTripleChPD E).J)
      (completedLeg_apply (U := E.test) (i := E.left.comp (constIncl R)) x)
  rw [he]
  exact ⟨rfl, Ideal.Quotient.eq.mpr (mixedTripleChPD_le E (E.ab.agree _)),
    Ideal.Quotient.eq.mpr (mixedTripleChPD_le E (E.ac.agree _))⟩

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The enlarged pair is a
thickening with bijective point as required by [Ch, Definition 1.1.1]. -/
theorem mixedTestChPD_point_bijective (A : MixedTest F G p.val) :
    Function.Bijective (mixedTestChPoint A) :=
  mixedTestChPD_point_bijective_of_const A _ (fun x => (mixedTestChPoint_apply A x).1)

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The enlarged triple has
bijective point as required by [Ch, Definition 1.1.1]. -/
theorem mixedTripleChPD_point_bijective (E : MixedTriple F G H p.val) :
    Function.Bijective (mixedTripleChPoint E) :=
  mixedTripleChPD_point_bijective_of_const E _ (fun x => (mixedTripleChPoint_apply E x).1)

end Points

section Compatibility

private theorem map_augmentation {U : PDTest p.val} {i : R →+* U.B} {g : U.B →+* Rp(p,R)}
    (h : Determined U i) (hj : U.J ≤ RingHom.ker g)
    (hi : ∀ x, g (i x) = algebraMap R Rp(p,R) x) (hp : IsRegular (p.val : Rp(p,R)))
    {L : Type} [CommRing L] {J : Ideal L} {u : Rp(p,R) →+* L ⧸ J}
    (hu : Function.Bijective u) (f : U.B →+* L) (hf : U.J ≤ J.comap f) :
    RingHom.ker g ≤ J.comap f := by
  have := complete_p p.val R
  obtain ⟨r, hr⟩ := point_kernel hu
  have he : J.comap f = RingHom.ker (r.comp f) := by
    rw [← hr]
    rfl
  rw [he] at hf ⊢
  exact ker_le_specialization h hj hi hp.left _ hf

/-- Any map of the original pair into a test with bijective point carries
the enlarged ideal into the test ideal. No choice of lifts is required. -/
theorem mixedTestChPD_map_ideal (A : MixedTest F G p.val) (T : Test p R)
    (hT : Function.Bijective T.point) (f : A.test.B →+* B(T))
    (hf : A.test.J ≤ T.pair.ideal.comap f) :
    (mixedTestChPD A).J ≤ T.pair.ideal.comap f := by
  have hs := mixedTest_aug_spec A
  exact map_augmentation (pair_determined A) hs.2.1 hs.2.2.1
    (regular_p p.val (frame_regular F p.val)) hT f hf

/-- Every map of the original triple to a test with bijective point
also preserves the enlarged ideal. -/
theorem mixedTripleChPD_map_ideal (E : MixedTriple F G H p.val) (T : Test p R)
    (hT : Function.Bijective T.point) (f : E.test.B →+* B(T))
    (hf : E.test.J ≤ T.pair.ideal.comap f) :
    (mixedTripleChPD E).J ≤ T.pair.ideal.comap f := by
  have hs := mixedTriple_aug_spec E
  exact map_augmentation (triple_determined E) hs.1 hs.2.1
    (regular_p p.val (frame_regular F p.val)) hT f hf

variable {U : PDTest p.val} {a b c : Ah(R) →+* U.B}

/-- The existing universal pair map respects the new ideal whenever
the target has a bijective completed point. -/
theorem mixedTestChPD_toTest (A : MixedTest F G p.val)
    {u : Rp(p,R) →+* U.B ⧸ U.J} (hu : Function.Bijective u) (ab : Endpoints U F G a b) :
    (mixedTestChPD A).J ≤ U.J.comap (A.toTest ab) := by
  have hs := mixedTest_aug_spec A
  exact map_augmentation (pair_determined A) hs.2.1 hs.2.2.1
    (regular_p p.val (frame_regular F p.val)) hu _ (A.toTest_spec ab).2.1

/-- The existing universal triple map respects the new ideal whenever
the target has a bijective completed point. -/
theorem mixedTripleChPD_toTest (E : MixedTriple F G H p.val)
    {u : Rp(p,R) →+* U.B ⧸ U.J} (hu : Function.Bijective u)
    (ab : Endpoints U F G a b) (bc : Endpoints U G H b c) :
    (mixedTripleChPD E).J ≤ U.J.comap (E.toTest ab bc) := by
  have hs := mixedTriple_aug_spec E
  exact map_augmentation (triple_determined E) hs.1 hs.2.1
    (regular_p p.val (frame_regular F p.val)) hu _ (E.toTest_spec ab bc).2.1

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Each of the three original
pair maps into the triple respects the enlarged ideals. -/
theorem mixedTestChPD_toTriple {m n : ℕ} {X : ZFrame m R} {Y : ZFrame n R}
    (A : MixedTest X Y p.val) (E : MixedTriple F G H p.val)
    {x y : Ah(R) →+* E.test.B} (xy : Endpoints E.test X Y x y) :
    (mixedTestChPD A).J ≤ (mixedTripleChPD E).J.comap (A.toTest xy) := by
  have hs := mixedTest_aug_spec A
  exact map_augmentation (pair_determined A) hs.2.1 hs.2.2.1
    (regular_p p.val (frame_regular X p.val)) (mixedTripleChPD_point_bijective E) _
    (fun _ hz => mixedTripleChPD_le E ((A.toTest_spec xy).2.1 hz))

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Each right dilation of the
mixed pair preserves the kernel of ordinary augmentation. -/
theorem mixedTestChPD_sigma (A : MixedTest F G p.val) (i : Fin e) :
    (mixedTestChPD A).J ≤ (mixedTestChPD A).J.comap (sigma A i) := by
  have hs := mixedTest_aug_spec A
  exact map_augmentation (pair_determined A) hs.2.1 hs.2.2.1
    (regular_p p.val (frame_regular F p.val)) (mixedTestChPD_point_bijective A) _
    (fun _ hz => mixedTestChPD_le A ((rightShift A i).ideal hz))

end Compatibility

end Masullo.ADII.Scholze.PComplete
