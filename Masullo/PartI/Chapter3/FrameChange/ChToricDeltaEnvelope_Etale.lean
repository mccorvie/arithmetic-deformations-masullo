module

public import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope_Presenter
import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope_Etale_Imports

/-!
# Toric arrows over arbitrary receiving tests

Ch, Proposition 1.1.2, p. 3. Only finitely many equations need to vanish
to lift the residue point. To retain δ in the presence of p-torsion we
compare the Witt sections themselves on the étale algebra.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChToric
open CategoryTheory TauCeti DeltaRing
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise

section Algebra

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {d : ℕ} {K : Ideal B}

private theorem chart_ext (F : ZFrame d R) {f g : R →+* B}
    (hx : ∀ i, f (F.x (MvPolynomial.X i)) = g (F.x (MvPolynomial.X i)))
    (hj : ∀ x, f x - g x ∈ Ring.jacobson B) : f = g := by
  apply sec9h_etale_ext _ F.etale f g _ hj
  apply MvPolynomial.ringHom_ext _ hx
  intro z
  rw [show (MvPolynomial.C z : MvPolynomial (Fin d) ℤ) = (z : MvPolynomial _ ℤ) from
    map_intCast MvPolynomial.C z, map_intCast, map_intCast]

private theorem lift_chart [IsAdicComplete K B] (F : ZFrame d R)
    (J : Ideal B) (hj : J ≤ K.radical) (r : R →+* B ⧸ J) (y : Fin d → B)
    (hy : ∀ i, Ideal.Quotient.mk J (y i) = r (F.x (MvPolynomial.X i))) :
    ∃ f : R →+* B, (∀ i, f (F.x (MvPolynomial.X i)) = y i) ∧
      ∀ x, Ideal.Quotient.mk J (f x) = r x := by
  let P := MvPolynomial (Fin d) ℤ
  let c : P →+* B := (MvPolynomial.aeval y).toRingHom
  have e : (Ideal.Quotient.mk J).comp c = r.comp F.x.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [show (MvPolynomial.C z : P) = (z : P) from map_intCast MvPolynomial.C z,
        map_intCast, map_intCast]
    · intro i
      change Ideal.Quotient.mk J (MvPolynomial.aeval y (MvPolynomial.X i)) = _
      rw [MvPolynomial.aeval_X]
      exact hy i
  let : Algebra P R := F.x.toRingHom.toAlgebra
  let : Algebra P B := c.toAlgebra
  have : Algebra.Etale P R := F.etale
  let g : R →ₐ[P] B ⧸ J := { r with commutes' := fun x => (RingHom.congr_fun e x).symm }
  obtain ⟨L,hL,u,fg,hu⟩ := exists_lift_through_fg_subideal J g
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (hL.trans hj) fg
  have : IsAdicComplete (K ⊔ L) B := IsAdicComplete.sup_of_pow_le hk
  have : IsAdicComplete L B := IsAdicComplete.of_fg_le (I := K ⊔ L) fg le_sup_right
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete u
  refine ⟨f.toRingHom, fun i => (f.commutes (MvPolynomial.X i)).trans
    (MvPolynomial.aeval_X y i), ?_⟩
  rw [← hf] at hu
  exact fun x => AlgHom.congr_fun hu x

variable {l : ℕ} [Fact l.Prime]
open TruncatedWittVector

private theorem witt_jacobson (hp : (l : B) ∈ Ring.jacobson B)
    (x : TruncatedWittVector l 2 B) (hx : constantCoeff x = 0) :
    x ∈ Ring.jacobson _ := by
  apply Ring.mem_jacobson_iff.mpr
  intro y
  apply (isUnit_iff_isUnit_ghostComponents _).mpr
  constructor
  · rw [← constantCoeff_apply, map_add, map_mul, hx, zero_mul, zero_add, map_one]
    exact isUnit_one
  rw [map_add, map_mul, map_one, ghostComponent_one x, ← constantCoeff_apply, hx,
    zero_pow (Fact.out : l.Prime).ne_zero, zero_add]
  exact Ring.mem_jacobson_iff.mp (Ideal.mul_mem_right _ _ hp) _

variable [DeltaRing l A] [DeltaRing l B]

private theorem witt_agree (f : A →+* B) {x : A}
    (h : f (delta l x) = delta l (f x)) :
    wittSection l B (f x) = TruncatedWittVector.map 2 f (wittSection l A x) := by
  ext i
  fin_cases i <;> simp [h]

private theorem delta_chart (F : ZFrame d R) (c : R →+* A) (f : A →+* B)
    (hp : (l : B) ∈ Ring.jacobson B)
    (ht : ∀ i, f (delta l (c (F.x (MvPolynomial.X i)))) =
      delta l (f (c (F.x (MvPolynomial.X i))))) (x : R) :
    f (delta l (c x)) = delta l (f (c x)) := by
  let u := (wittSection l B).comp (f.comp c)
  let v := (TruncatedWittVector.map 2 f).comp ((wittSection l A).comp c)
  have e : u = v := by
    apply chart_ext F (fun i => witt_agree f (ht i))
    intro z
    apply witt_jacobson hp
    simp only [u, v, map_sub, RingHom.comp_apply, constantCoeff_apply,
      TruncatedWittVector.map_coeff, wittSection_coeff_zero, sub_self]
  have h := congrArg (TruncatedWittVector.coeff 1) (RingHom.congr_fun e x)
  simpa only [u, v, RingHom.comp_apply, TruncatedWittVector.map_coeff, wittSection_coeff_one] using h.symm

private theorem delta_closed [IsHausdorff K B] (hp : (l : B) ∈ K) (f : A →+* B) (x : A)
    (h : ∀ n : ℕ, ∃ y, x - y ∈ K.comap f ^ n ∧ f (delta l y) = delta l (f y)) :
    f (delta l x) = delta l (f x) := by
  have ha : (l : A) ∈ K.comap f := by rw [Ideal.mem_comap, map_natCast]; exact hp
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I := K)
  intro n
  obtain ⟨y,hm,hy⟩ := h (n+1)
  have h₁ := Ideal.map_mem_pow_of_le_comap f (le_refl (K.comap f))
    (delta_sub_delta_mem_pow ha hm)
  have h₂ := Ideal.map_mem_pow_of_le_comap f (le_refl (K.comap f)) hm
  rw [map_sub, hy] at h₁
  rw [map_sub] at h₂
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact Ideal.Quotient.eq.mp ((Ideal.Quotient.eq.mpr h₁).trans
    (Ideal.Quotient.eq.mpr (delta_sub_delta_mem_pow hp h₂)).symm)

private theorem delta_constants [IsHausdorff K B] (hp : (l : B) ∈ K)
    (c : AdicCompletion (Ideal.span {(l : R)}) R →+* A) (f : A →+* B)
    (h : ∀ r : R, f (delta l (c (algebraMap R _ r))) = delta l (f (c (algebraMap R _ r))))
    (x : AdicCompletion (Ideal.span {(l : R)}) R) :
    f (delta l (c x)) = delta l (f (c x)) := by
  apply delta_closed hp
  intro n
  obtain ⟨r,hr⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton _) n x
  refine ⟨_, ?_, h r⟩
  rw [← map_sub]
  rw [Ideal.map_pow] at hr
  apply Ideal.map_mem_pow_of_le_comap c _ hr
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_comap, Ideal.mem_comap, map_natCast, map_natCast]
  exact hp

private theorem delta_series [IsHausdorff K B] (hp : (l : B) ∈ K)
    (c : PowerSeries R →+* A) (f : A →+* B) (hx : f (c PowerSeries.X) ∈ K)
    (hc : ∀ r, f (delta l (c (PowerSeries.C r))) = delta l (f (c (PowerSeries.C r))))
    (ht : f (delta l (c PowerSeries.X)) = delta l (f (c PowerSeries.X))) (x : PowerSeries R) :
    f (delta l (c x)) = delta l (f (c x)) := by
  let j := c.comp Polynomial.coeToPowerSeries.ringHom
  have he : (wittSection l B).comp (f.comp j) =
      (TruncatedWittVector.map 2 f).comp ((wittSection l A).comp j) := by
    apply Polynomial.ringHom_ext
    · intro r
      simpa [j] using witt_agree f (hc r)
    simpa [j] using witt_agree f ht
  apply delta_closed hp
  intro n
  refine ⟨j (PowerSeries.trunc n x), ?_, ?_⟩
  · change c x - c (PowerSeries.trunc n x : PowerSeries R) ∈ _
    rw [show c x = _ from congrArg c (PowerSeries.eq_X_pow_mul_shift_add_trunc n x)]
    rw [map_add, add_sub_cancel_right, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (show c PowerSeries.X ∈ K.comap f from hx) _)
  have h := congrArg (TruncatedWittVector.coeff 1) (RingHom.congr_fun he (PowerSeries.trunc n x))
  simpa only [RingHom.comp_apply, TruncatedWittVector.map_coeff, wittSection_coeff_one] using h.symm

end Algebra

local instance instChEtaleFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {F : ZFrame d R}
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "Dp" => AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ)
local notation "Rp" => AdicCompletion (Ideal.span {(p.val : R)}) R
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "hU(" U ")" => hElt p B(U)
local notation "I(" U ")" => precision U ⊔ Ideal.span {hU(U)}
local notation "π(" U ")" => Ideal.Quotient.mk (QPDTest.ideal (Test.pair U))

/-- The named rank-one generator of the completed framed lift. -/
@[expose] def parameter (a : Lift p F) (i : Fin d) : B(a.T) :=
  a.chart (PowerSeries.C (algebraMap R Rp (F.x (MvPolynomial.X i))))

theorem parameter_delta (a : Lift p F) (i : Fin d) :
    a.T.pair.delta.delta (parameter a i) = 0 := a.toric i

theorem parameter_residue (a : Lift p F) (i : Fin d) :
    π(a.T) (parameter a i) = residue a.T F i := (a.residue _).symm

section Maps
variable (U : Test p R) (a : Lift p F)

private theorem complete_h : IsAdicComplete I(U) B(U) := by
  have := precision_complete U
  exact IsAdicComplete.sup_span_singleton_of_pow_mem (pd_pow U U.pair.base_mem)

private theorem h_eq : hU(U) = qElt p B(U) - 1 := by
  rw [hElt,h,map_sub,map_one,map_sub,map_one]
  rfl

private theorem p_ext {B : Type} [CommRing B] (K : Ideal B) [IsHausdorff K B]
    (hp : (p.val : B) ∈ K) {f g : Rp →+* B}
    (h : ∀ x, f (algebraMap R Rp x) = g (algebraMap R Rp x)) : f = g := by
  apply AdicCompletion.ringHom_ext (J := K) (Submodule.fg_span_singleton _)
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      map_natCast, Ideal.span_singleton_le_iff_mem]
    exact hp
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      map_natCast, Ideal.span_singleton_le_iff_mem]
    exact hp
  exact RingHom.ext h

private theorem lift_constants (hU : Function.Bijective U.point) (y : Fin d → B(U))
    (hy : ∀ i, π(U) (y i) = residue U F i) :
    ∃ c : Rp →+* B(U), (∀ i, c (algebraMap R Rp (F.x (MvPolynomial.X i))) = y i) ∧
      ∀ x, π(U) (c x) = U.point x := by
  have := precision_complete U
  obtain ⟨f,hf,he⟩ := lift_chart (K := precision U) F U.pair.ideal
    (fun x hx => ⟨p.val,pd_pow U hx⟩) (U.point.comp (algebraMap R Rp)) y hy
  let c := AdicCompletion.liftOfComplete (I := Ideal.span {(p.val : R)}) (J := precision U)
    f (by rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
          exact precision_p U)
  have hc (x) : c (algebraMap R Rp x) = f x :=
    AdicCompletion.liftOfComplete_algebraMap _ _ _
  refine ⟨c,fun i => (hc _).trans (hf i),?_⟩
  let e := (RingEquiv.ofBijective U.point hU).symm
  have := MixedTest.complete_p p.val R
  have heq : e.toRingHom.comp ((π(U)).comp c) = e.toRingHom.comp U.point := by
    apply p_ext (Ideal.span {(p.val : Rp)}) (Ideal.mem_span_singleton_self _)
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, hc, he, RingHom.comp_apply]
    rfl
  exact fun x => e.injective (RingHom.congr_fun heq x)

private theorem arrow_delta (f : B(a.T) →+* B(U))
    (hb : f.comp (algebraMap Dp B(a.T)) = algebraMap Dp B(U))
    (ht : ∀ i, U.pair.delta.delta (f (parameter a i)) = 0) :
    ∀ z, f (a.T.pair.delta.delta z) = U.pair.delta.delta (f z) := by
  let := a.T.pair.delta
  let := U.pair.delta
  have := complete_h U
  have hp : (p.val : B(U)) ∈ I(U) := Ideal.mem_sup_left (precision_p U)
  have hx : f (a.chart PowerSeries.X) = hU(U) := by
    rw [a.parameter]
    exact RingHom.congr_fun hb _
  have hd : f (delta p.val (a.chart PowerSeries.X)) = delta p.val (f (a.chart PowerSeries.X)) := by
    rw [hx, a.parameter]
    rw [hElt, hElt, a.T.pair.delta_base, U.pair.delta_base]
    exact RingHom.congr_fun hb _
  intro z
  obtain ⟨x,rfl⟩ := a.chart.surjective z
  apply delta_series hp a.chart.toRingHom f (by
    change f (a.chart _) ∈ _
    rw [hx]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) _ hd x
  apply delta_constants hp (a.chart.toRingHom.comp PowerSeries.C) f
  apply delta_chart F ((a.chart.toRingHom.comp PowerSeries.C).comp (algebraMap R Rp)) f
    (IsAdicComplete.le_jacobson I(U) hp)
  intro i
  change f (a.T.pair.delta.delta (parameter a i)) = U.pair.delta.delta (f (parameter a i))
  rw [parameter_delta, map_zero, ht]

private theorem arrow_exists (hbij : Function.Bijective U.point) (y : Fin d → B(U))
    (hr : ∀ i, π(U) (y i) = residue U F i)
    (ht : ∀ i, U.pair.delta.delta (y i) = 0) :
    ∃ u : a.T ⟶ U, ∀ i, ρ(u) (parameter a i) = y i := by
  obtain ⟨c,hc,he⟩ := lift_constants (F := F) U hbij y hr
  have := complete_h U
  have hh : hU(U) ∈ I(U) := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  let g := PowerSeries.adicEval₂Hom c I(U) hh
  let f := g.comp a.chart.symm.toRingHom
  have hf (x) : f (a.chart x) = g x := congrArg g (a.chart.symm_apply_apply x)
  have hx : f hU(a.T) = hU(U) := by
    rw [← a.parameter, hf]
    exact PowerSeries.adicEval₂Hom_X _ _ _
  have hq : f (qElt p B(a.T)) = qElt p B(U) := by
    rwa [h_eq, h_eq, map_sub, map_one, sub_left_inj] at hx
  have hb : f.comp (algebraMap Dp B(a.T)) = algebraMap Dp B(U) := by
    apply pqc_base_ext I(U) (Ideal.mem_sup_left (precision_p U)) hq
    change f (qElt p B(a.T)) - 1 ∈ _
    rwa [hq, ← h_eq]
  have hfc (r) : f (a.chart (PowerSeries.C r)) = c r :=
    (hf _).trans (PowerSeries.adicEval₂Hom_C _ _ _ _)
  have hy (i) : f (parameter a i) = y i := (hfc _).trans (hc i)
  have hi : a.T.pair.ideal ≤ U.pair.ideal.comap f := by
    rw [a.ideal, a.parameter, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, hx]
    exact U.pair.base_mem
  let k : B(a.T) →ₐ[Dp] B(U) := { f with commutes' := RingHom.congr_fun hb }
  have hd := arrow_delta U a f hb (fun i => by rw [hy, ht])
  refine ⟨⟨⟨CommAlgCat.ofHom k,hd,hi,?_⟩,?_⟩,hy⟩
  · intro r x h
    obtain ⟨s,rfl⟩ := pqc_base_repr r
    rw [a.T.pair.over_base] at h
    rw [U.pair.over_base, ← RingHom.congr_fun hb]
    have e := hi (Ideal.Quotient.eq.mp h)
    rw [Ideal.mem_comap, map_sub] at e
    exact Ideal.Quotient.eq.mpr e
  intro r x h
  rw [a.residue] at h
  have e := hi (Ideal.Quotient.eq.mp h)
  rw [Ideal.mem_comap, map_sub, hfc] at e
  exact (he r).symm.trans (Ideal.Quotient.eq.mpr e)

end Maps

variable {U : Test p R}

/-- A site arrow out of the framed lift is determined by its toric coordinates. -/
theorem arrow_ext (a : Lift p F) {u v : a.T ⟶ U}
    (h : ∀ i, ρ(u) (parameter a i) = ρ(v) (parameter a i)) : u = v := by
  have := complete_h U
  let c (w : a.T ⟶ U) := (ρ(w).comp a.chart.toRingHom).comp PowerSeries.C
  have hc : c u = c v := by
    apply p_ext I(U) (Ideal.mem_sup_left (precision_p U))
    suffices e : (c u).comp (algebraMap R Rp) = (c v).comp (algebraMap R Rp) from
      RingHom.congr_fun e
    apply chart_ext F h
    intro x
    have hx (w : a.T ⟶ U) : U.point (algebraMap R Rp x) =
        π(U) (c w (algebraMap R Rp x)) := w.point _ _ (a.residue _)
    have hJ := Ideal.Quotient.eq.mp ((hx u).symm.trans (hx v))
    have := precision_complete U
    let z := c u (algebraMap R Rp x) - c v (algebraMap R Rp x)
    have : IsAdicComplete (precision U ⊔ Ideal.span {z}) B(U) :=
      IsAdicComplete.sup_span_singleton_of_pow_mem (pd_pow U hJ)
    exact IsAdicComplete.le_jacobson (precision U ⊔ Ideal.span {z})
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hh (w : a.T ⟶ U) : ρ(w) (a.chart PowerSeries.X) = hU(U) := by
    rw [a.parameter]
    exact w.hom.map.hom.commutes _
  have e : ρ(u).comp a.chart.toRingHom = ρ(v).comp a.chart.toRingHom := by
    apply RingHom.ext_powerSeries_of_isHausdorff (I := I(U)) (RingHom.congr_fun hc)
      ((hh u).trans (hh v).symm)
    change ρ(u) (a.chart PowerSeries.X) ∈ _
    rw [hh]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  apply Arrow.ext
  apply QPDTest.Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  obtain ⟨z,rfl⟩ := a.chart.surjective x
  exact RingHom.congr_fun e z

/-- Paper: Ch Proposition 1.1.2, p. 3, for the toric frames of Complete I.3.5.6.2.
A rank-one tuple lifting the given residue coordinates determines exactly one
arrow of pointed q-PD tests, including its action on the whole completed point. -/
theorem toric_arrow (a : Lift p F) (hbij : Function.Bijective U.point) (y : Fin d → B(U))
    (hr : ∀ i, π(U) (y i) = residue U F i)
    (ht : ∀ i, U.pair.delta.delta (y i) = 0) :
    ∃! u : a.T ⟶ U, ∀ i, ρ(u) (parameter a i) = y i := by
  obtain ⟨u,hu⟩ := arrow_exists U a hbij y hr ht
  exact ⟨u,hu,fun v hv => arrow_ext a fun i => (hv i).trans (hu i).symm⟩

end Masullo.ADII.Scholze.PComplete.ChToric
