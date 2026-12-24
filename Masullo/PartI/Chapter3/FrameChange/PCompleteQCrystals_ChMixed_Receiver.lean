module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChTest
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Receiver_Imports

/-!
# Evaluation in a possibly p-torsion receiving ring

Complete I.3.5.7.3, p. 113. The auxiliary PDTest requires p-regularity.
Use the polynomial presentation over the second chart and the δ sum and
product rules to construct the map without cancelling p in its target.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete.Ch
open Masullo.ADI.Comparison
open TauCeti DeltaRing TaylorCrystal MixedTest
open scoped TensorProduct

section Completion

variable {p : Nat.Primes} {R : Type} [CommRing R]
local instance instPrimeReceiver (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Boundedness of the oriented prism gives classical completeness for (p,h). -/
public theorem receiver_complete (T : Test p R) :
    IsAdicComplete (Ideal.span {(p.val : T.pair.ring), qElt p T.pair.ring - 1}) T.pair.ring := by
  let := T.pair.delta
  have hc := Masullo.ADIV.PrimeComparison.boundedPrism_complete
    T.pair.prism T.pair.bounded ⟨_, T.pair.prism_ideal⟩
  rw [T.pair.prism_ideal, ← Ideal.span_insert] at hc
  let I := Ideal.span {(p.val : T.pair.ring), qElt p T.pair.ring - 1}
  have hK : I ^ (1+p.val) ≤ Ideal.span {(p.val : T.pair.ring),
      QCrys.qInteger (qElt p T.pair.ring) p.val} := by
    refine (Ideal.span_pair_pow_add_le_span_pow_pair _ _ 1 p.val).trans ?_
    rw [pow_one, Ideal.span_le, Set.pair_subset_iff]
    exact ⟨Ideal.subset_span (Set.mem_insert ..), sub_one_pow_mem_span_qInt _ _⟩
  have hfg : I.FG := Submodule.fg_span ((Set.finite_singleton _).insert _)
  have := IsAdicComplete.of_fg_le (M := T.pair.ring) hfg.pow hK
  exact IsAdicComplete.of_pow (I := I) (by omega : 1+p.val ≠ 0)

end Completion

variable {d e p : ℕ} [Fact p.Prime] {R B : Type} [CommRing R] [CommRing B] [DeltaRing p B]
  {F : ZFrame d R} {G : ZFrame e R}
local notation "I(" q ")" => Ideal.span {(p : B), q - 1}
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Q" => algebraMap S Ah(R) Polynomial.X

section Presentation

open MvPolynomial TaylorCrystal.Relative
variable {T : PDTest p} (f : T.B →+* B) (c : Fin d → T.B) (x : Fin d → B)
local notation "L(" T "," c ")" => integral (PDTest.preg T) (PDTest.q T) c
local notation "P(" T ")" => MvPolynomial (Fin d × ℕ) (PDTest.B T)
local notation "D(" T "," c ")" => AdicCompletion (joint T c) (P(T) ⧸ L(T,c))

private def substPoint : P(T) →+* B :=
  eval₂Hom f fun i => match i.2 with
    | 0 => x i.1
    | n+1 => let z := x i.1 - f (c i.1)
             (delta p)^[n] (QCrys.gamma p (f T.q) z + delta p z)

private theorem subst_C (b : T.B) : substPoint f c x (C b) = f b := by
  rw [substPoint, eval₂Hom_C]

private theorem subst_X (i : Fin d) : substPoint f c x (X (i,0)) = x i := by
  rw [substPoint, eval₂Hom_X']

private theorem subst_delta (hf : IsDeltaMap p f) (hx : ∀ i, delta p (x i) = 0) :
    letI := structureMap (Fin d) T.preg
    IsDeltaMap p (substPoint f c x) := by
  let := structureMap (Fin d) T.preg
  have hv (j : Fin d × ℕ) :
      substPoint f c x (delta p (X j)) = delta p (substPoint f c x (X j)) := by
    rw [variable_delta _ T.preg]
    rcases j with ⟨i,_|n⟩
    · rw [Relative.next, ite_eq_left rfl, map_zero, subst_X, hx]
    simp only [Relative.next, Nat.succ_ne_zero, ↓reduceIte, substPoint, eval₂Hom_X',
      Function.iterate_succ_apply']
  constructor
  intro y
  induction y using MvPolynomial.induction_on with
  | C b => rw [← (Relative.coeff _ T.preg).map_delta, subst_C, subst_C, hf.map_delta]
  | add u v hu hv => rw [delta_add, map_add, map_add, hu, hv, map_addCorrection, map_add, delta_add]
  | mul_X u i hu => simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, hu, hv]

private theorem subst_ker (hf : IsDeltaMap p f) (hx : ∀ i, delta p (x i) = 0)
    (hc : ∀ i, x i - f (c i) ∈ QCrys.frobeniusPreimageIdeal p (f T.q)) :
    L(T,c) ≤ RingHom.ker (substPoint f c x) := by
  let := structureMap (Fin d) T.preg
  have hd := subst_delta f c x hf hx
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i,n⟩,rfl⟩
  apply RingHom.mem_ker.mpr
  rw [reduced, MvPolynomial.map_id]
  induction n with
  | zero =>
    rw [relation, Function.iterate_zero_apply, map_sub, map_mul, QCrys.map_qInteger,
      subst_C, hd.map_frobenius, map_sub, subst_X, subst_C, substPoint, eval₂Hom_X']
    exact sub_eq_zero.mpr (QCrys.pAnalog_mul_gamma (hc i))
  | succ n ih =>
    rw [relation, Function.iterate_succ_apply', hd.map_delta,
      show substPoint f c x ((delta p)^[n] _) = 0 from ih, delta_zero]

private theorem subst_extend [IsAdicComplete (I(f T.q)) B]
    (hf : IsDeltaMap p f) (hx : ∀ i, delta p (x i) = 0)
    (hc : ∀ i, x i - f (c i) ∈ QCrys.frobeniusPreimageIdeal p (f T.q)) :
    ∃ g : D(T,c) →+* B, g.comp (poly T c) = substPoint f c x := by
  let a := Ideal.Quotient.lift (L(T,c)) (substPoint f c x) (fun _ hy => subst_ker f c x hf hx hc hy)
  have hm : (joint T c).map a ≤ I(f T.q) := by
    rw [joint, Ideal.map_map, Ideal.map_map]
    have ha : a.comp ((Ideal.Quotient.mk (L(T,c))).comp C) = f := RingHom.ext (subst_C f c x)
    rw [RingHom.comp_assoc,ha,Ideal.map_span,Set.image_pair,map_natCast,map_sub,map_one]
  exact ⟨AdicCompletion.liftOfComplete a hm, RingHom.ext fun z =>
    AdicCompletion.liftOfComplete_algebraMap a hm (Ideal.Quotient.mk _ z)⟩

end Presentation

private theorem map_pow_mem (T : PDTest p) (u : T.B →+* B) {q : B} (hu : u T.q = q)
    {n : ℕ} {z w : T.B} (hz : z - w ∈ Ideal.span {(p : T.B), T.q - 1} ^ n) : u z - u w ∈ I(q) ^ n := by
  have h := Ideal.mem_map_of_mem u hz
  rwa [Ideal.map_pow, Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_one, hu, map_sub] at h

private theorem dense_delta {T : PDTest p} {A : Type} [CommRing A] [DeltaRing p A]
    (i : A →+* T.B) (hi : IsDeltaMap p i)
    (hd : ∀ n : ℕ, ∀ z, ∃ x, z - i x ∈ Ideal.span {(p : T.B), T.q - 1} ^ n)
    (u : T.B →+* B) [IsHausdorff (I(u T.q)) B] (he : IsDeltaMap p (u.comp i)) :
    IsDeltaMap p u := by
  constructor
  intro z
  apply (IsHausdorff.eq_iff_smodEq (I := I(u T.q))).mpr
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨x,hx⟩ := hd (n+1) z
  have h₁ := map_pow_mem T u rfl (delta_sub_delta_mem_pow (p := p)
    (Ideal.subset_span (Set.mem_insert ..)) hx)
  have h₂ := delta_sub_delta_mem_pow (p := p) (Ideal.subset_span (Set.mem_insert ..))
    (map_pow_mem T u rfl hx)
  rw [← hi.map_delta, ← RingHom.comp_apply u i, he.map_delta, RingHom.comp_apply] at h₁
  simpa only [sub_sub_sub_cancel_right] using sub_mem h₁ h₂

section Extension

open TaylorCrystal.Relative
variable (A : MixedTest F G p) {q : B}

private theorem pair_map [IsAdicComplete (I(q)) B] (W : Chart G p) (f : W.T.B →+* B)
    (hf : IsDeltaMap p f) (hq : f W.T.q = q) (x : Fin d → B) (hx : ∀ i, delta p (x i) = 0)
    (hc : ∀ i, x i - f (W.a (F.lift.t i)) ∈ QCrys.frobeniusPreimageIdeal p q) :
    ∃ u : A.test.B →+* B, IsDeltaMap p u ∧ u.comp A.right = f.comp W.a ∧
      ∀ i, u (A.left (F.lift.t i)) = x i := by
  subst q
  let c := fun i => W.a (F.lift.t i)
  let y := fun i => A.left (F.lift.t i)
  obtain ⟨a,ha,hb⟩ := W.exists_map A.right A.endpoints.second A.endpoints.y
  obtain ⟨j,hj⟩ := W.pair_iso A a ha hb
  obtain ⟨g,hg⟩ := subst_extend f c x hf hx hc
  let u := g.comp j.symm.toRingHom
  have he : u.comp (Relative.evaluate a c y) = substPoint f c x := by
    rw [← hj, ← RingHom.comp_assoc, show u.comp j.toRingHom = g from
      RingHom.ext fun z => congrArg g (j.symm_apply_apply z), hg]
  have hu : u.comp a = f := RingHom.ext fun z => by
    have h := RingHom.congr_fun he (MvPolynomial.C z)
    rw [RingHom.comp_apply, evaluate_coeff, subst_C] at h
    exact h
  have hq' : u A.test.q = f W.T.q :=
    (congrArg u (W.right_q A hb).symm).trans (RingHom.congr_fun hu _)
  have : IsHausdorff (I(u A.test.q)) B := by rw [hq']; infer_instance
  refine ⟨u,?_,by rw [← hb,← RingHom.comp_assoc,hu],fun i => ?_⟩
  · let := structureMap (Fin d) W.T.preg
    refine dense_delta (Relative.evaluate a c y) (evaluate_delta _ _ _ ha A.endpoints.x)
      (W.dense A a ha hb) u ?_
    rw [he]
    exact subst_delta f c x hf hx
  have h := RingHom.congr_fun he (MvPolynomial.X (i,0))
  rw [RingHom.comp_apply, evaluate_zero, subst_X] at h
  exact h

private theorem in_radical [IsAdicComplete (I(q)) B] {z : B} (hz : z ∈ QCrys.frobeniusPreimageIdeal p q) :
    z ∈ Ring.jacobson B := by
  have h : DeltaRing.frobenius p B z ∈ I(q) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (qInt_mem_span_ph p q)
      (Ideal.mem_span_singleton.mpr (QCrys.mem_frobeniusPreimageIdeal.mp hz))
  rw [DeltaRing.frobenius_apply] at h
  have hr : (Ring.jacobson B).IsRadical := by
    rw [← Ideal.jacobson_bot]
    exact Ideal.isRadical_jacobson _
  exact hr ⟨p,IsAdicComplete.le_jacobson (I(q)) ((Submodule.add_mem_iff_left _
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert ..)))).mp h)⟩

private theorem left_eq [IsAdicComplete (I(q)) B] (u : A.test.B →+* B) (hu : IsDeltaMap p u)
    (l r : Ah(R) →+* B) (hl : l Q = q) (hr : r Q = q)
    (ha : ∀ z, l z - r z ∈ QCrys.frobeniusPreimageIdeal p q)
    (hb : u.comp A.right = r) (hx : ∀ i, u (A.left (F.lift.t i)) = l (F.lift.t i)) :
    u.comp A.left = l := by
  have hq : u A.test.q = q := by rw [← A.endpoints.second,← RingHom.comp_apply,hb,hr]
  have h (z) : u (A.left z) - l z ∈ Ring.jacobson B := by
    have hm := A.test.pre (A.endpoints.agree z)
    obtain ⟨w,hw⟩ := QCrys.mem_frobeniusPreimageIdeal.mp hm
    have hv := congrArg u hw
    rw [hu.map_frobenius,map_sub,map_mul,QCrys.map_qInteger,hq,
      ← RingHom.comp_apply u A.right,hb] at hv
    rw [← sub_sub_sub_cancel_right _ _ (r z)]
    exact sub_mem (in_radical (q := q) (QCrys.mem_frobeniusPreimageIdeal.mpr ⟨_,hv⟩))
      (in_radical (ha z))
  apply MixedTest.lift_ext (I(q))
  · rw [RingHom.comp_apply,A.endpoints.first,hq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [RingHom.comp_apply,A.endpoints.first,hq,hl]
  have he := sec9h_etale_ext F.x.toRingHom F.etale ((u.comp A.left).comp (constIncl R))
    (l.comp (constIncl R)) (by
      apply MvPolynomial.ringHom_ext
      · intro z
        rw [show (MvPolynomial.C z : MvPolynomial (Fin d) ℤ) = (z : MvPolynomial (Fin d) ℤ)
          from map_intCast MvPolynomial.C z, map_intCast, map_intCast]
      intro i
      have ht := hx i
      rw [EtaleFrame.t, F.lift_g_X] at ht
      exact ht) (fun z => h _)
  exact RingHom.congr_fun he

/-- The two legs into an arbitrary complete δ-ring determine a common
δ-map when their differences admit divided Frobenius. -/
public theorem receiver_map [IsAdicComplete (I(q)) B] (U : PDTest p) (b : Ah(R) →+* U.B) (hb : Endpoints U G G b b)
    (r : U.B →+* B) (hr : IsDeltaMap p r) (hq : r U.q = q)
    (l : Ah(R) →+* B) (hl : l Q = q) (hx : ∀ i, delta p (l (F.lift.t i)) = 0)
    (ha : ∀ z, l z - r (b z) ∈ QCrys.frobeniusPreimageIdeal p q) :
    ∃ u : A.test.B →+* B, IsDeltaMap p u ∧ u.comp A.left = l ∧ u.comp A.right = r.comp b := by
  obtain ⟨W⟩ := chart_exists (p := p) G
  obtain ⟨g,hg,hb'⟩ := W.exists_map b hb.first hb.x
  have he : (r.comp g).comp W.a = r.comp b := by rw [RingHom.comp_assoc,hb']
  have hq' : (r.comp b) Q = q := (congrArg r hb.first).trans hq
  obtain ⟨u,hu,hu',ht⟩ := pair_map A W _ (hr.comp hg)
    (show (r.comp g) W.T.q = q by rw [← W.point.first,← RingHom.comp_apply,he,hq'])
    (fun i => l (F.lift.t i)) hx (fun i => by rw [← RingHom.comp_apply,he]; exact ha _)
  exact ⟨u,hu,left_eq A u hu l _ hl hq' ha (hu'.trans he) ht,hu'.trans he⟩

end Extension

section Uniqueness

variable {T : PDTest p} {q : B} {a b : Ah(R) →+* T.B}

private theorem separated {I : Ideal B} [IsHausdorff I B] {x y : B}
    (hxy : ∀ n : ℕ, x - y ∈ I ^ n) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hxy

private theorem map_gamma (hreg : IsRegular (QCrys.qInteger q p)) (f : T.B →+* B) (hf : DeltaRing.IsDeltaMap p f)
    (hq : f T.q = q) {x : T.B} (hx : x ∈ T.J) :
    f (QCrys.gamma p T.q x) = QCrys.gamma p q (f x) := by
  apply Eq.symm
  apply QCrys.gamma_eq_of_mul_eq hreg
  have he := congrArg f (QCrys.pAnalog_mul_gamma (T.pre hx))
  rw [map_mul, QCrys.map_qInteger, hq, map_add, hf.map_delta,
    DeltaRing.frobenius_apply, map_add, map_pow, map_mul, map_natCast, hf.map_delta] at he
  rw [DeltaRing.frobenius_apply]
  exact he

/-- Uniqueness uses only regularity of the q-integer in the receiving ring. -/
public theorem receiver_unique [IsHausdorff (I(q)) B] (hreg : IsRegular (QCrys.qInteger q p)) (hgen : T.GeneratedBy a b) (hq : ∃ x, a x = T.q)
    (f g : T.B →+* B) (hf : DeltaRing.IsDeltaMap p f) (hg : DeltaRing.IsDeltaMap p g)
    (hfq : f T.q = q) (ha : f.comp a = g.comp a) (hb : f.comp b = g.comp b) :
    f = g := by
  obtain ⟨x, hx⟩ := hq
  have hgq : g T.q = q := by rw [← hfq, ← hx]; exact (RingHom.congr_fun ha x).symm
  refine RingHom.ext fun z => RingHom.mem_eqLocus.mp
    (hgen (f.eqLocus g) (RingHom.congr_fun ha) (RingHom.congr_fun hb) ?_ ?_ ?_ z)
  · intro u hu
    rw [RingHom.mem_eqLocus] at hu ⊢
    rw [hf.map_delta, hg.map_delta, hu]
  · intro u hu hj
    rw [RingHom.mem_eqLocus] at hu ⊢
    rw [map_gamma hreg f hf hfq hj, map_gamma hreg g hg hgq hj, hu]
  · intro u hu
    rw [RingHom.mem_eqLocus]
    apply separated (I := Ideal.span {(p : B), q - 1})
    intro n
    obtain ⟨y, hy, hmem⟩ := hu n
    have hmap (l : T.B →+* B) (hl : l T.q = q) :
        l u - l y ∈ Ideal.span {(p : B), q - 1} ^ n := by
      have ht := Ideal.mem_map_of_mem l hmem
      rwa [Ideal.map_pow, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast,
        map_sub, map_one, hl, map_sub] at ht
    have he := sub_mem (hmap f hfq) (hmap g hgq)
    rwa [RingHom.mem_eqLocus.mp hy, sub_sub_sub_cancel_right] at he

end Uniqueness

end Masullo.ADII.Scholze.PComplete.Ch
