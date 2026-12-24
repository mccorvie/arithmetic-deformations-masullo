module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTest.Envelope
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Jets_Imports

/-!
# Two positions in the finite jet envelope

Complete I.3.5.7.1 and I.3.5.7.3, pp. 112–113. Use the two-factor
presentation of the completed coefficient ring to equip a mixed test with
the indexed envelope structure. Compute the two restrictions before
passing to the completed frame.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete.Ch
open TauCeti MixedTest MixedFrameJets
open scoped TensorProduct
local notation "pIdeal(" p "," A ")" => Ideal.span {((p : ℕ) : A)}
local notation "pComplete(" p "," A ")" => AdicCompletion (pIdeal(p, A)) A
local notation "tensor(" n "," R ")" => PiTensorProduct ℤ (fun _ : Fin n ↦ R)
local notation "coefficients(" p "," n "," R ")" => pComplete(p, tensor(n, R))
local notation "cut(" A "," m ")" => AdjoinRoot ((Polynomial.X : Polynomial A) ^ (m : ℕ))

section Tensor

variable {n p : ℕ} {R B : Type} [CommRing R] [CommRing B]

/-- An indexed family of substitutions on the factors induces a ring map
out of their tensor product over the integers. -/
private def tensorMap (f : Fin n → R →+* B) : tensor(n, R) →+* B :=
  let a := (MultilinearMap.mkPiAlgebra ℤ (Fin n) B).compLinearMap
    (fun i ↦ (f i).toIntAlgHom.toLinearMap)
  have ha (x : Fin n → R) : a x = ∏ i, f i (x i) := rfl
  (PiTensorProduct.liftAlgHom a
    (by simp only [ha, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y ↦ by simp only [ha, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])).toRingHom

private def completedMap (p : ℕ) [IsAdicComplete (pIdeal(p, B)) B]
    (f : Fin n → R →+* B) : coefficients(p, n, R) →+* B :=
  AdicCompletion.liftOfComplete (J := pIdeal(p, B)) (tensorMap f)
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

private theorem completedMap_factor (p : ℕ) [IsAdicComplete (pIdeal(p, B)) B]
    (f : Fin n → R →+* B) (i : Fin n) (x : R) :
    completedMap p f (factor p i x) = f i x := by
  change AdicCompletion.liftOfComplete (J := pIdeal(p, B)) (tensorMap f) _
    (algebraMap (tensor(n, R)) _ (PiTensorProduct.singleAlgHom
      (R := ℤ) (A := fun _ : Fin n ↦ R) i x)) = _
  rw [AdicCompletion.liftOfComplete_algebraMap]
  unfold tensorMap
  change PiTensorProduct.lift _ (PiTensorProduct.tprod ℤ (MonoidHom.mulSingle (fun _ : Fin n ↦ R) i x)) = _
  rw [PiTensorProduct.lift.tprod]
  change (∏ j, f j (MonoidHom.mulSingle (fun _ : Fin n ↦ R) i x j)) = _
  rw [Finset.prod_eq_single i]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

end Tensor

private theorem coefficients_ext {n p : ℕ} {R B : Type} [CommRing R] [CommRing B]
    [IsHausdorff (pIdeal(p, B)) B] {f g : coefficients(p, n, R) →+* B}
    (h : ∀ i x, f (factor p i x) = g (factor p i x)) : f = g := by
  apply AdicCompletion.ringHom_ext (J := pIdeal(p, B)) (Submodule.fg_span_singleton _)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]
  · let a : tensor(n, R) →+* coefficients(p, n, R) := algebraMap _ _
    let f' : tensor(n, R) →ₐ[ℤ] B :=
      { f.comp a with commutes' := fun z ↦
          RingHom.congr_fun (RingHom.ext_int ((f.comp a).comp (algebraMap ℤ _)) (algebraMap ℤ B)) z }
    let g' : tensor(n, R) →ₐ[ℤ] B :=
      { g.comp a with commutes' := fun z ↦
          RingHom.congr_fun (RingHom.ext_int ((g.comp a).comp (algebraMap ℤ _)) (algebraMap ℤ B)) z }
    have he : f' = g' := by
      apply PiTensorProduct.algHom_ext (R := ℤ) (A := fun _ : Fin n ↦ R)
      exact fun i ↦ AlgHom.ext (h i)
    exact congrArg AlgHom.toRingHom he

private theorem toric_frame_map {p d : ℕ} [Fact p.Prime] {R A B : Type}
    [CommRing R] [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B]
    [IsHausdorff (pIdeal(p, B)) B] (F : ZFrame d R) (a : R →+* A) (f : A →+* B)
    (ha : ∀ i, DeltaRing.delta p (a (F.x (MvPolynomial.X i))) = 0)
    (hf : ∀ i, DeltaRing.delta p (f (a (F.x (MvPolynomial.X i)))) = 0) (x : R) :
    f (DeltaRing.frobenius p A (a x)) = DeltaRing.frobenius p B (f (a x)) := by
  let P := MvPolynomial (Fin d) ℤ
  let u := (f.comp (DeltaRing.frobenius p A)).comp a
  let v := (DeltaRing.frobenius p B).comp (f.comp a)
  have he : u.comp F.x.toRingHom = v.comp F.x.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [show (MvPolynomial.C z : P) = (z : P) from map_intCast MvPolynomial.C z,
        map_intCast, map_intCast]
    · intro i
      simp only [u, v, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        DeltaRing.frobenius_apply_of_delta_eq_zero (ha i),
        DeltaRing.frobenius_apply_of_delta_eq_zero (hf i), map_pow]
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P B := (v.comp F.x.toRingHom).toAlgebra
  have : Algebra.Etale P R := F.etale
  let u' : R →ₐ[P] B := { u with commutes' := RingHom.congr_fun he }
  let v' : R →ₐ[P] B := { v with commutes' := fun _ ↦ rfl }
  have hsep : (⨅ j : ℕ, pIdeal(p, B) ^ j) = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsHausdorff.iInf_pow_smul (I := pIdeal(p, B)) (M := B) inferInstance)
  have huv : u' = v' := Algebra.FormallyUnramified.ext_of_iInf _ hsep fun y ↦ by
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    have hu := map_dvd f ((DeltaRing.isFrobeniusLift_frobenius p A).dvd_sub_pow (a y))
    rw [map_natCast, map_sub, map_pow] at hu
    have hv := (DeltaRing.isFrobeniusLift_frobenius p B).dvd_sub_pow (f (a y))
    change (p : B) ∣ f (DeltaRing.frobenius p A (a y)) -
      DeltaRing.frobenius p B (f (a y))
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hu hv
  exact AlgHom.congr_fun huv x

private theorem formal_delta_map {p : ℕ} [Fact p.Prime] {A : Type}
    [CommRing A] [DeltaRing p A] [DeltaRing p (PowerSeries A)] (T : PDTest p)
    (f : PowerSeries A →+* T.B) (hC : DeltaRing.IsDeltaMap p (PowerSeries.C (R := A)))
    (hf : DeltaRing.IsDeltaMap p (f.comp PowerSeries.C))
    (hq : f (1 + PowerSeries.X) = T.q) (ht : DeltaRing.delta p (1 + PowerSeries.X : PowerSeries A) = 0) :
    DeltaRing.IsDeltaMap p f := by
  let I := Ideal.span {(p : T.B), T.q - 1}
  have := T.complete
  have hX (g : PowerSeries A →+* T.B) : g PowerSeries.X = g (1 + PowerSeries.X) - 1 := by
    rw [map_add, map_one, add_sub_cancel_left]
  rw [DeltaRing.isDeltaMap_iff_comp_frobenius T.preg]
  have he : (f.comp (DeltaRing.frobenius p (PowerSeries A))) (1 + PowerSeries.X) =
      T.q ^ p := by
    rw [RingHom.comp_apply, DeltaRing.frobenius_apply_of_delta_eq_zero ht, map_pow, hq]
  have he' : ((DeltaRing.frobenius p T.B).comp f) (1 + PowerSeries.X) = T.q ^ p := by
    rw [RingHom.comp_apply, hq, DeltaRing.frobenius_apply_of_delta_eq_zero T.toric]
  apply RingHom.ext_powerSeries_of_isHausdorff (I := I)
  · intro x
    simpa only [RingHom.comp_apply, ← hC.map_frobenius x] using hf.map_frobenius x
  · rw [hX, hX, he, he']
  · rw [hX, he, ← QCrys.qInteger_mul_sub_one]
    exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

section Pair

variable {R : Type} [CommRing R] {d e p : ℕ} [Fact p.Prime]
  {F : ZFrame d R} {G : ZFrame e R} (A : MixedTest F G p)
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Q" => algebraMap S Ah(R) Polynomial.X
local notation "I(" T ")" => Ideal.span {(p : PDTest.B T), PDTest.q T - 1}
local notation "P" => coefficients(p,2,R)
local notation "D" => PowerSeries P
local notation "K" => RingHom.ker (MixedFrameJets.multiply p 2 R)
local notation "J" => Ideal.span {(PowerSeries.X : D)} ⊔ Ideal.map PowerSeries.C (K)
local notation "pos(" i ")" => (factor p (n := 2) (R := R) i)
local notation "Env" => Envelope p (fun i ↦ Sigma.snd (frames F G i))

private theorem series_map {Z : Type} [CommRing Z] (T : PDTest p) (v : Z →+* T.B) :
    ∃ j : PowerSeries Z →+* T.B, (∀ x, j (PowerSeries.C x) = v x) ∧ j PowerSeries.X = T.q - 1 := by
  have := T.complete
  obtain ⟨f,hf,he⟩ := MixedTest.lift_exists (I(T)) v T.q
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  let j := f.comp (constLiftEquiv Z).symm.toRingHom
  have hj (x) : j (PowerSeries.C x) = v x := by
    change f ((constLiftEquiv Z).symm _) = _
    rw [← (constLiftEquiv_spec Z).2, RingEquiv.symm_apply_apply, he]
  have hx : j PowerSeries.X = T.q - 1 := by
    change f ((constLiftEquiv Z).symm _) = _
    rw [← (constLiftEquiv_spec Z).1, RingEquiv.symm_apply_apply]
    change f (algebraMap S Ah(Z) (Polynomial.X - 1)) = _
    rw [map_sub,map_one,
      map_sub,map_one,hf]
  exact ⟨j,hj,hx⟩

private theorem diff_mem {Z W : Type} [CommRing Z] [CommRing W] (v : Z →+* W)
    (I : Ideal W) {x y : Z} (h : v (x - y) ∈ I) : v x - v y ∈ I := by rwa [map_sub] at h

/-- A map of ambient rings inducing both endpoints. -/
public theorem incl_exists :
    ∃ j : D →+* A.test.B, j (1 + PowerSeries.X) = A.test.q ∧
      (∀ r, j (PowerSeries.C (pos(0) r)) = A.left (constIncl R r)) ∧
      (∀ r, j (PowerSeries.C (pos(1) r)) = A.right (constIncl R r)) ∧
      J ≤ A.test.J.comap j := by
  have := A.test.complete
  have := complete_p p (R ⊗[ℤ] R)
  let t := completedMap p ![first p R, second p R]
  have ht : (MixedTest.multiply p R).comp t = MixedFrameJets.multiply p 2 R := by
    have := complete_p p R
    apply coefficients_ext
    intro i x
    rw [RingHom.comp_apply,show t (factor p i x) = _ from completedMap_factor p _ i x,
      multiply_factor]
    fin_cases i
    · exact multiply_first _ _
    · exact multiply_second _ _
  obtain ⟨j,hj,hx⟩ := series_map A.test (A.ambient.comp t)
  refine ⟨j,by rw [map_add,map_one,hx,add_comm,sub_add_cancel],?_,?_,?_⟩
  · intro r
    rw [hj,RingHom.comp_apply,show t (pos(0) r) = first p R r from completedMap_factor p _ _ _]
    exact A.ambient_first _
  · intro r
    rw [hj,RingHom.comp_apply,show t (pos(1) r) = second p R r from completedMap_factor p _ _ _]
    exact A.ambient_second _
  rw [sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,hx,Ideal.map_le_iff_le_comap]
  refine ⟨A.test.base,fun z hz => ?_⟩
  rw [Ideal.mem_comap,Ideal.mem_comap,hj,RingHom.comp_apply]
  exact A.diagonal_le (show t z ∈ RingHom.ker (MixedTest.multiply p R) from
    (RingHom.congr_fun ht z).trans hz)

private theorem leg_series (T : PDTest p) (j : D →+* T.B) (hq : j (1 + PowerSeries.X) = T.q)
    (i : Fin 2) (l : Ah(R) →+* T.B) (hl : l Q = T.q)
    (hc : ∀ r, j (PowerSeries.C (pos(i) r)) = l (constIncl R r)) :
    j.comp ((PowerSeries.map pos(i)).comp (constLiftEquiv R).toRingHom) = l := by
  have := T.complete
  have he : constLiftEquiv R Q = 1 + PowerSeries.X := by
    have h₁ := (constLiftEquiv_spec R).1
    change constLiftEquiv R (algebraMap S Ah(R) (Polynomial.X - 1)) = _ at h₁
    rw [map_sub,map_one,map_sub,map_one] at h₁
    rw [← h₁,add_comm,sub_add_cancel]
  have hq' : j (PowerSeries.map pos(i) (constLiftEquiv R Q)) = T.q := by
    rw [he,map_add,map_one,PowerSeries.map_X,hq]
  apply MixedTest.lift_ext (I(T)) _ (hq'.trans hl.symm)
  · intro r
    change j (PowerSeries.map pos(i) (constLiftEquiv R _)) = _
    rw [(constLiftEquiv_spec R).2,PowerSeries.map_C,hc]
  rw [show (j.comp _ : Ah(R) →+* T.B) Q = T.q from hq']
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem ker_diff {Z W : Type} [CommRing Z] [CommRing W] (v : Z →+* W)
    {x y : Z} (h : v x = v y) : x - y ∈ RingHom.ker v := by
  rw [RingHom.mem_ker,map_sub,h,sub_self]

private theorem env_universal [DeltaRing p D] (j : D →+* A.test.B)
    (hq : j (1 + PowerSeries.X) = A.test.q)
    (hl : ∀ r, j (PowerSeries.C (pos(0) r)) = A.left (constIncl R r))
    (hr : ∀ r, j (PowerSeries.C (pos(1) r)) = A.right (constIncl R r))
    (hF : ∀ i, DeltaRing.delta p (PowerSeries.C (pos(0) (F.x (MvPolynomial.X i)))) = 0)
    (hG : ∀ i, DeltaRing.delta p (PowerSeries.C (pos(1) (G.x (MvPolynomial.X i)))) = 0)
    (T : PDTest p) (u : D →+* T.B) (hu : DeltaRing.IsDeltaMap p u)
    (huq : u (1 + PowerSeries.X) = T.q) (hi : J ≤ T.J.comap u) :
    ∃! f : A.test.B →+* T.B, DeltaRing.IsDeltaMap p f ∧ A.test.J ≤ T.J.comap f ∧
      f.comp j = u := by
  have := test_complete_p T
  have := T.complete
  let v : P →+* T.B := u.comp PowerSeries.C
  have hab (x : R) : v (pos(0) x) - v (pos(1) x) ∈ T.J := by
    apply diff_mem v
    change u (PowerSeries.C _) ∈ T.J
    apply hi
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (show pos(0) x - pos(1) x ∈ K by
      apply ker_diff
      rw [multiply_factor, multiply_factor]))
  obtain ⟨a,b,c,ha,hb⟩ := endpoints_of_constants T F G (v.comp pos(0)) (v.comp pos(1)) hab
    (fun i => (hu.map_delta _).symm.trans ((congrArg u (hF i)).trans (map_zero u)))
    (fun i => (hu.map_delta _).symm.trans ((congrArg u (hG i)).trans (map_zero u)))
  obtain ⟨f,⟨hf,hj,fl,fr⟩,huniq⟩ := A.universal T a b c
  have hfq : f A.test.q = T.q := by rw [← A.endpoints.first,← RingHom.comp_apply,fl,c.first]
  refine ⟨f,⟨hf,hj,?_⟩,?_⟩
  · have he : (f.comp j).comp PowerSeries.C = v := by
      apply coefficients_ext
      intro i x
      fin_cases i
      · change f (j (PowerSeries.C (pos(0) x))) = _
        rw [hl,← RingHom.comp_apply,fl,ha]; rfl
      · change f (j (PowerSeries.C (pos(1) x))) = _
        rw [hr,← RingHom.comp_apply,fr,hb]; rfl
    rw [map_add,map_one] at hq huq
    apply RingHom.ext_powerSeries_of_isHausdorff (I := I(T)) (RingHom.congr_fun he)
    · rw [RingHom.comp_apply,show j PowerSeries.X = A.test.q - 1 by rw [← hq,add_sub_cancel_left],map_sub,map_one,hfq,← huq,add_sub_cancel_left]
    · rw [RingHom.comp_apply,show j PowerSeries.X = A.test.q - 1 by rw [← hq,add_sub_cancel_left],
        map_sub,map_one,hfq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rintro g ⟨hg,hgi,he⟩
  apply huniq
  refine ⟨hg,hgi,?_,?_⟩
  · rw [← leg_series A.test j hq 0 A.left A.endpoints.first hl,← RingHom.comp_assoc,he]
    exact leg_series T u huq 0 a c.first (fun x => (ha x).symm)
  rw [← leg_series A.test j hq 1 A.right A.endpoints.second hr,← RingHom.comp_assoc,he]
  exact leg_series T u huq 1 b c.second (fun x => (hb x).symm)

/-- The universal property on the full indexed ambient ring. -/
public theorem indexed_property (E : Env) (j : D →+* A.test.B)
    (hq : j (1 + PowerSeries.X) = A.test.q)
    (hl : ∀ r, j (PowerSeries.C (pos(0) r)) = A.left (constIncl R r))
    (hr : ∀ r, j (PowerSeries.C (pos(1) r)) = A.right (constIncl R r))
    (hi : J ≤ A.test.J.comap j) :
    letI := E.ambientDelta
    PDTest.IsEnvelope p (1 + PowerSeries.X : D) (J) A.test j := by
  let := E.coefficientsDelta
  let := E.ambientDelta
  have := test_complete_p A.test
  have hF : ∀ i, DeltaRing.delta p (pos(0) (F.x (MvPolynomial.X i))) = 0 := E.toric_factors 0
  have hG : ∀ i, DeltaRing.delta p (pos(1) (G.x (MvPolynomial.X i))) = 0 := E.toric_factors 1
  refine ⟨formal_delta_map _ j E.coefficient_map ?_ hq E.toric_parameter,hq,hi,?_,?_⟩
  · rw [DeltaRing.isDeltaMap_iff_comp_frobenius A.test.preg]
    apply coefficients_ext
    intro i r
    fin_cases i
    · refine toric_frame_map F pos(0) (j.comp PowerSeries.C) hF ?_ r
      intro k
      rw [RingHom.comp_apply,hl]
      have h₁ := A.endpoints.x k
      rw [EtaleFrame.t,F.lift_g_X] at h₁
      exact h₁
    refine toric_frame_map G pos(1) (j.comp PowerSeries.C) hG ?_ r
    intro k
    rw [RingHom.comp_apply,hr]
    have h₁ := A.endpoints.y k
    rw [EtaleFrame.t,G.lift_g_X] at h₁
    exact h₁
  · intro L hj
    apply A.generated L
    · rw [← leg_series A.test j hq 0 A.left A.endpoints.first hl]
      exact fun _ => hj _
    rw [← leg_series A.test j hq 1 A.right A.endpoints.second hr]
    exact fun _ => hj _
  exact env_universal A j hq hl hr
    (fun i => (E.coefficient_map.map_delta _).symm.trans ((congrArg PowerSeries.C (hF i)).trans
      (map_zero PowerSeries.C)))
    (fun i => (E.coefficient_map.map_delta _).symm.trans ((congrArg PowerSeries.C (hG i)).trans
      (map_zero PowerSeries.C)))

/-- The two-place envelope on the mixed ring with its original ideal.
This presentation is used for the maps of I.3.5.7.1, before changing
the ideal used on the crystalline site. -/
@[expose] public def indexedPair : Env :=
  let E : Env := Classical.choice (envelope_exists p (fun i ↦ Sigma.snd (frames F G i)))
  let hj := (incl_exists A).choose_spec
  { E with
    test := A.test
    incl := (incl_exists A).choose
    isEnvelope := indexed_property A E _ hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 }

/-- Position zero is the first frame. -/
public theorem indexed_first (r : R) :
    (indexedPair A).incl (PowerSeries.C (pos(0) r)) = A.left (constIncl R r) :=
  (incl_exists A).choose_spec.2.1 r

/-- Position one is the second frame. -/
public theorem indexed_second (r : R) :
    (indexedPair A).incl (PowerSeries.C (pos(1) r)) = A.right (constIncl R r) :=
  (incl_exists A).choose_spec.2.2.1 r

private theorem map_trunc {U V : Type} [CommRing U] [CommRing V] (g : U →+* V) (m : ℕ)
    (w : PowerSeries U) :
    parameterMap g (le_refl m) (AdjoinRoot.mk _ (PowerSeries.trunc m w)) =
      AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map g w)) := by
  have eq : (parameterMap g (le_refl m)).comp (AdjoinRoot.mk (Polynomial.X ^ m)) =
      (AdjoinRoot.mk (Polynomial.X ^ m)).comp (Polynomial.mapRingHom g) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AdjoinRoot.mk_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C, parameterMap, AdjoinRoot.map_of]
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, Polynomial.coe_mapRingHom,
        Polynomial.map_X, parameterMap, AdjoinRoot.map_root]
  rw [← RingHom.comp_apply, eq, RingHom.comp_apply, Polynomial.coe_mapRingHom, AdjoinRoot.mk_eq_mk,
    Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_map, PowerSeries.coeff_trunc,
    PowerSeries.coeff_trunc, ite_eq_left hi, PowerSeries.coeff_map, ite_eq_left hi, sub_self]

local notation "rat" => Localization.Away (p : pComplete(p,R))

/-- The order-zero evaluation on either formal leg is ordinary truncation
with the canonical map on coefficients. -/
public theorem indexed_leg (i : Fin 2) (l : Ah(R) →+* A.test.B)
    (hl : l Q = A.test.q)
    (hc : ∀ r, (indexedPair A).incl (PowerSeries.C (pos(i) r)) = l (constIncl R r))
    (m : ℕ) (hm : 1 ≤ m) (z : Ah(R)) :
    toDiagonal p 2 R m (evaluate (indexedPair A) 0 m hm (l z)) =
      AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map (algebraMap pComplete(p,R) rat)
        (PowerSeries.map (algebraMap R pComplete(p,R)) (constLiftEquiv R z)))) := by
  have he := leg_series A.test (indexedPair A).incl (incl_exists A).choose_spec.1 i l hl hc
  let w := PowerSeries.map pos(i) (constLiftEquiv R z)
  have hv : l z = (indexedPair A).incl w := (RingHom.congr_fun he z).symm
  rw [hv,← RingHom.comp_apply (evaluate _ _ _ _),evaluation_ambient,ordinary_apply,
    ← RingHom.comp_apply (toDiagonal _ _ _ _),toDiagonal_lattice,RingHom.comp_apply,
    map_trunc,diagonalInclusion,map_trunc]
  have ht : ((diagonalCoefficients p 2 R).comp (Ideal.Quotient.mk (K ^ (0 + 1)))).comp pos(i) =
      algebraMap R pComplete(p,R) := RingHom.ext (multiply_factor p i)
  dsimp only [w]
  rw [← RingHom.comp_apply (PowerSeries.map (diagonalCoefficients _ _ _)),
    ← PowerSeries.map_comp,← RingHom.comp_apply (PowerSeries.map (_ : P →+* _)),
    ← PowerSeries.map_comp,ht]

end Pair

end Masullo.ADII.Scholze.PComplete.Ch
