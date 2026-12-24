module

public import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope
public import Masullo.PartI.Chapter3.FrameChange.ChRetraction_Envelope
public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Site
import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Presentation_Imports

/-! # The actual toric frame map into the ring of differences -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open Ch ChToric
local instance instPrimeSmallPresentation (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "π(" T ")" => Ideal.Quotient.mk (QPDTest.ideal (Test.pair T))
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "Dp" => AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ)
local notation "qT(" T ")" => qElt p B(T)
local notation "hT(" T ")" => hElt p B(T)
local notation "pc(" l "," A ")" => AdicCompletion (Ideal.span {((l : ℕ) : A)}) A

open DeltaRing ChRetraction

-- The étale and Witt-vector arguments of ChToricDeltaEnvelope_Etale
-- apply also to the series ring, which is not itself a test.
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
    (J : Ideal B) (hj : J ≤ (K).radical) (r : R →+* B ⧸ J) (y : Fin d → B)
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

local notation "Rp" => pc(p.val,R)
local notation "W(" T ")" => MvPowerSeries (Fin d) B(T)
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

section FrameMap
variable {T : Test p R} {F : ZFrame d R} (b : Coordinates T F) (a : Lift p F)
local notation "K" => Ideal.comap
  (MvPowerSeries.constantCoeff : W(T) →+* B(T)) (precision T ⊔ Ideal.span {hT(T)})
local notation "cc" => (MvPowerSeries.constantCoeff : W(T) →+* B(T))
local notation "Y" => (fun i => MvPowerSeries.C (b.a i) + MvPowerSeries.X i : Fin d → W(T))

private theorem complete_series : IsAdicComplete K W(T) := by
  have := precision_complete T
  have : IsAdicComplete (precision T ⊔ Ideal.span {hT(T)}) B(T) :=
    IsAdicComplete.sup_span_singleton_of_pow_mem (pd_pow T T.pair.base_mem)
  exact series_complete d _

private theorem p_series : (p.val : W(T)) ∈ K := by
  rw [Ideal.mem_comap, map_natCast]
  exact Ideal.mem_sup_left (precision_p T)

private theorem lift_series_constants (ht : Function.Bijective T.point) :
    ∃ c : Rp →+* W(T), (∀ i, c (algebraMap R Rp (F.x (MvPolynomial.X i))) = Y i) ∧
      ∀ x, π(T) (cc (c x)) = T.point x := by
  have := complete_series (T := T) (d := d)
  let L := T.pair.ideal.comap cc
  let z := Ideal.quotientMap T.pair.ideal cc (le_refl L)
  let r := (Ideal.Quotient.mk L).comp (MvPowerSeries.C : B(T) →+* W(T))
  have hi : T.pair.ideal ≤ RingHom.ker r := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_comap, MvPowerSeries.constantCoeff_C]
    exact hx
  let g := Ideal.Quotient.lift T.pair.ideal r (fun _ hx => hi hx)
  have hg (x) : z (g x) = x := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    change π(T) (cc (MvPowerSeries.C x)) = _
    rw [MvPowerSeries.constantCoeff_C]
  have hl : L ≤ (K).radical := by
    intro x hx
    refine ⟨p.val, ?_⟩
    rw [Ideal.mem_comap, map_pow]
    exact Ideal.mem_sup_left (pd_pow T hx)
  have hy (i) : Ideal.Quotient.mk L (Y i) =
      g (T.point (algebraMap R Rp (F.x (MvPolynomial.X i)))) := by
    rw [← show π(T) (b.a i) = T.point _ from b.lift i]
    change Ideal.Quotient.mk L _ = Ideal.Quotient.mk L (MvPowerSeries.C (b.a i))
    rw [Ideal.Quotient.eq, add_sub_cancel_left, Ideal.mem_comap, MvPowerSeries.constantCoeff_X]
    exact zero_mem _
  obtain ⟨f,hf,he⟩ := lift_chart F L hl (g.comp (T.point.comp (algebraMap R Rp))) Y hy
  let c := AdicCompletion.liftOfComplete (I := Ideal.span {(p.val : R)}) (J := K)
    f (by rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
          exact p_series (T := T) (d := d))
  have hc (x) : c (algebraMap R Rp x) = f x := AdicCompletion.liftOfComplete_algebraMap _ _ _
  refine ⟨c, fun i => (hc _).trans (hf i), ?_⟩
  let e := (RingEquiv.ofBijective T.point ht).symm
  have := MixedTest.complete_p p.val R
  have eq : e.toRingHom.comp ((π(T)).comp ((cc).comp c)) = e.toRingHom.comp T.point := by
    apply p_ext (Ideal.span {(p.val : Rp)}) (Ideal.mem_span_singleton_self _)
    intro x
    simp only [RingHom.comp_apply, hc]
    exact congrArg e ((congrArg z (he x)).trans (hg _))
  exact fun x => e.injective (RingHom.congr_fun eq x)

private theorem lift_series (ht : Function.Bijective T.point) :
    ∃ u : B(a.T) →+* W(T),
      (∀ z, u (algebraMap Dp B(a.T) z) = MvPowerSeries.C (algebraMap Dp B(T) z)) ∧
      (∀ i, u (ChToric.parameter a i) = Y i) ∧
      ∀ r, π(T) (cc (u (a.chart (PowerSeries.C r)))) = T.point r := by
  obtain ⟨c,hc,he⟩ := lift_series_constants b ht
  have := complete_series (T := T) (d := d)
  have hh : (MvPowerSeries.C (hT(T)) : W(T)) ∈ K := by
    rw [Ideal.mem_comap, MvPowerSeries.constantCoeff_C]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  let g := PowerSeries.adicEval₂Hom c K hh
  let u := g.comp a.chart.symm.toRingHom
  have hu (x) : u (a.chart x) = g x := congrArg g (a.chart.symm_apply_apply x)
  have hx : u (hT(a.T)) = MvPowerSeries.C (hT(T)) := by
    rw [← a.parameter, hu]
    exact PowerSeries.adicEval₂Hom_X _ _ _
  have hq : u (qT(a.T)) = MvPowerSeries.C (qT(T)) := by
    have eq (U : Test p R) : hT(U) = qT(U) - 1 := by
      rw [hElt,h,map_sub,map_one,map_sub,map_one]
      rfl
    rwa [eq, eq, map_sub, map_one, map_sub, map_one, sub_left_inj] at hx
  have hb : u.comp (algebraMap Dp B(a.T)) = MvPowerSeries.C.comp (algebraMap Dp B(T)) := by
    apply pqc_base_ext K (p_series (T := T) (d := d)) hq
    change u (qT(a.T)) - 1 ∈ _
    rw [hq, ← map_one (MvPowerSeries.C : B(T) →+* W(T)), ← map_sub]
    simpa only [hElt,h,map_sub,map_one,qElt] using hh
  have huC (r) : u (a.chart (PowerSeries.C r)) = c r :=
    (hu _).trans (PowerSeries.adicEval₂Hom_C _ _ _ _)
  exact ⟨u, RingHom.congr_fun hb, fun i => (huC _).trans (hc i), fun r => by rw [huC,he]⟩

private theorem lift_series_delta (u : B(a.T) →+* W(T))
    (hu : ∀ z, u (algebraMap Dp B(a.T) z) = MvPowerSeries.C (algebraMap Dp B(T) z))
    (hy : ∀ i, u (ChToric.parameter a i) = Y i) :
    ∀ z, u (a.T.pair.delta.delta z) = (series b).deltaRing.delta (u z) := by
  let := a.T.pair.delta
  let := T.pair.delta
  have := precision_complete T
  let := seriesDelta (precision_fg T) (precision_p T) b.a
  have := complete_series (T := T) (d := d)
  have hp := p_series (T := T) (d := d)
  have hx : u (a.chart PowerSeries.X) = MvPowerSeries.C (hT(T)) := by
    rw [a.parameter]
    exact hu _
  have hd : u (delta p.val (a.chart PowerSeries.X)) = delta p.val (u (a.chart PowerSeries.X)) := by
    rw [hx, a.parameter, hElt, hElt, a.T.pair.delta_base, hu,
      ← (series_coeff (precision_fg T) (precision_p T) b.a).map_delta, T.pair.delta_base]
  intro z
  obtain ⟨x,rfl⟩ := a.chart.surjective z
  apply delta_series hp a.chart.toRingHom u (by
    change u (a.chart _) ∈ _
    rw [hx, Ideal.mem_comap, MvPowerSeries.constantCoeff_C]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) _ hd x
  apply delta_constants hp (a.chart.toRingHom.comp PowerSeries.C) u
  apply delta_chart F ((a.chart.toRingHom.comp PowerSeries.C).comp (algebraMap R Rp)) u
    (IsAdicComplete.le_jacobson K hp)
  intro i
  change u (a.T.pair.delta.delta (ChToric.parameter a i)) =
    delta p.val (u (ChToric.parameter a i))
  rw [parameter_delta, map_zero, hy]
  dsimp only
  rw [add_comm]
  exact (series_toric (precision_fg T) (precision_p T) b.a i).symm

/-- Paper: Ch Proposition 1.1.2, p. 3. The lift to the series presenter,
including the reduction of every lifted constant. -/
theorem exists_presentation (ht : Function.Bijective T.point) :
    ∃ P : DifferencePresentation T F, P.coord = b.a ∧ P.delta = (series b).deltaRing ∧
      ∀ r, π(T) (cc (P.tau (P.frame.chart (PowerSeries.C r)))) = T.point r := by
  let L := Classical.choice (lift_exists p F)
  obtain ⟨u,hu,hy,he⟩ := lift_series b L ht
  let := T.pair.delta
  have := precision_complete T
  let := seriesDelta (precision_fg T) (precision_p T) b.a
  exact ⟨⟨L, (series b).deltaRing, fun x =>
    ((series_coeff (precision_fg T) (precision_p T) b.a).map_delta x).symm,
    u, fun x => (lift_series_delta b L u hu hy x).symm, hu, b.a, fun i => (b.lift i).symm, hy⟩, rfl,rfl,he⟩

end FrameMap

section Leg

private theorem series_residue {A Z : Type} [CommRing A] [CommRing Z]
    {L : Ideal Z} [IsHausdorff L Z] (f g : MvPowerSeries (Fin d) A →+* Z)
    (hc : ∀ x, f (MvPowerSeries.C x) = g (MvPowerSeries.C x))
    (hx : ∀ i, f (MvPowerSeries.X i) = 0) (hy : ∀ i, g (MvPowerSeries.X i) = 0) : f = g := by
  let P := MvPolynomial (Fin d) A
  let I := MvPolynomial.idealOfVars (Fin d) A
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) A).toRingEquiv
  let u := e.symm.toRingHom
  have hu (x : P) : u (algebraMap P (AdicCompletion I P) x) = x := by
    rw [← show e x = algebraMap P (AdicCompletion I P) x from MvPowerSeries.toAdicCompletion_coe x]
    exact e.symm_apply_apply _
  let k := algebraMap P (AdicCompletion I P)
  have he : (f.comp u).comp k = (g.comp u).comp k := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [k,RingHom.comp_apply,hu,MvPolynomial.coe_C,hc]
    intro i
    simp only [k,RingHom.comp_apply,hu,MvPolynomial.coe_X,hx,hy]
  have hm : I.map ((g.comp u).comp k) ≤ L := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    dsimp only [k]
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, RingHom.comp_apply,
      hu, MvPolynomial.coe_X, hy]
    exact zero_mem _
  have eq : f.comp u = g.comp u := by
    refine AdicCompletion.ringHom_ext (J := L) (MvPolynomial.fg_idealOfVars _ _) ?_ ?_ he
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
      exact (congrArg (fun m => I.map m) he).symm ▸ hm
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
      exact hm
  exact RingHom.ext fun z => by
    obtain ⟨w,rfl⟩ := e.symm.surjective z
    exact RingHom.congr_fun eq w

/-- Ch's lifted frame map gives the toric leg of the pointed envelope. -/
theorem exists_leg {T U : Test p R} {F : ZFrame d R}
    (P : DifferencePresentation T F)
    (hc : ∀ r, π(T) (MvPowerSeries.constantCoeff (P.tau (P.frame.chart (PowerSeries.C r)))) =
      T.point r) (hu : Function.Bijective U.point) (j : T ⟶ U)
    (g : W(T) →+* B(U)) (gd : ∀ x, g (P.delta.delta x) = U.pair.delta.delta (g x))
    (gc : ∀ x, g (MvPowerSeries.C x) = ρ(j) x)
    (gx : ∀ i, g (MvPowerSeries.X i) ∈ U.pair.ideal) :
    ∃ l : P.frame.T ⟶ U, g.comp P.tau = ρ(l) := by
  let f := g.comp P.tau
  have hb (z) : f (algebraMap Dp B(P.frame.T) z) = algebraMap Dp B(U) z := by
    rw [RingHom.comp_apply,P.tau_base,gc]
    exact j.hom.map.hom.commutes z
  have hi : P.frame.T.pair.ideal ≤ U.pair.ideal.comap f := by
    rw [P.frame.ideal, P.frame.parameter, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
      hElt, hb]
    exact U.pair.base_mem
  let e := (RingEquiv.ofBijective U.point hu).symm
  have := MixedTest.complete_p p.val R
  have he := series_residue (L := Ideal.span {(p.val : Rp)})
    (e.toRingHom.comp ((π(U)).comp g))
    (e.toRingHom.comp ((π(U)).comp (ρ(j).comp MvPowerSeries.constantCoeff)))
    (fun x => by simp only [RingHom.comp_apply, gc, MvPowerSeries.constantCoeff_C])
    (fun i => by simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (gx i), map_zero])
    (fun i => by simp only [RingHom.comp_apply, MvPowerSeries.constantCoeff_X, map_zero])
  have hr (r) : U.point r = π(U) (f (P.frame.chart (PowerSeries.C r))) :=
    (j.point _ _ (hc r).symm).trans (e.injective (RingHom.congr_fun he _).symm)
  let a : B(P.frame.T) →ₐ[Dp] B(U) := { f with commutes' := hb }
  have hd (x) : f (P.frame.T.pair.delta.delta x) = U.pair.delta.delta (f x) := by
    rw [RingHom.comp_apply,← P.tau_delta,gd]; rfl
  refine ⟨⟨⟨CommAlgCat.ofHom a,hd,hi,?_⟩,?_⟩,rfl⟩
  · intro r x hx
    obtain ⟨s,rfl⟩ := pqc_base_repr r
    rw [P.frame.T.pair.over_base] at hx
    rw [U.pair.over_base,← hb]
    have h := hi (Ideal.Quotient.eq.mp hx)
    rw [Ideal.mem_comap,map_sub] at h
    exact Ideal.Quotient.eq.mpr h
  intro r x hx
  rw [P.frame.residue] at hx
  have h := hi (Ideal.Quotient.eq.mp hx)
  rw [Ideal.mem_comap,map_sub] at h
  exact (hr r).trans (Ideal.Quotient.eq.mpr h)

end Leg

end Masullo.ADII.Scholze.PComplete.ChEnvelope
