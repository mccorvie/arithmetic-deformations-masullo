module

public import Masullo.AppendixA.Comparisons.ChartPresentationsExact
public import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Chart
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Power_Imports

/-! # Maps on the completed toric power series ring

Complete I.3.5.6.2, p. 110. Convert a toric power series chart into a
closed test and extend maps out of the dense constant lift. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete
open CategoryTheory TauCeti TaylorCrystal MixedTest
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open Masullo.ADI.Scholze (deltaRingDp deltaRingDp_spec)
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Dp(" p ")" => AdicCompletion (phIdeal p S) S
local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "baseChart" =>
  AffObj.mk (CommAlgCat.of S (MvPolynomial (Fin 0) S))
    (Exists.intro 0 (Nonempty.intro (Masullo.ADI.Graph.identityChart 0)))

local instance instPrimeFactPowerFrame (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {F : ZFrame d R}
local notation "B(" T ")" => QPDTest.ring T
local notation "x(" F "," i ")" => ZFrame.x F (MvPolynomial.X i)
local notation "c(" p "," R "," x ")" => PowerSeries.C (algebraMap R Rp(p,R) x)
local notation "qT(" Y ")" => qElt p B(Y)
local notation "J(" T ")" => Ideal.span {(p.val : PDTest.B T), PDTest.q T - 1}
local notation "Q" => algebraMap S Ah(R) Polynomial.X

/-- Ring data underlying a toric frame before choosing dilation arrows. -/
structure PowerFrame (p : Nat.Primes) (F : ZFrame d R) where
  T : QPDTest p baseChart
  chart : PowerSeries Rp(p,R) ≃+* B(T)
  parameter : chart PowerSeries.X = hElt p T.ring
  ideal : T.ideal = Ideal.span {chart PowerSeries.X}
  toric : ∀ i, T.delta.delta (chart c(p,R,x(F,i))) = 0

/-- Inclusion of the uncompleted coefficients into the power series chart. -/
@[expose] def PowerFrame.includeBase (L : PowerFrame p F) : Ah(R) →+* B(L.T) :=
  L.chart.toRingHom.comp ((PowerSeries.map (algebraMap R Rp(p,R))).comp
    (constLiftEquiv R).toRingHom)

/-- The formal parameter is q minus one. -/
theorem PowerFrame.h_eq (a : PowerFrame p F) : a.chart PowerSeries.X = qT(a.T) - 1 := by
  rw [a.parameter]
  change algebraMap Dp(p) B(a.T) (algebraMap S Dp(p) (Polynomial.X - 1)) = _
  rw [map_sub,map_one,map_sub,map_one]
  rfl

/-- Inclusion preserves the formal parameter. -/
theorem PowerFrame.inc_h (a : PowerFrame p F) :
    a.includeBase (algebraMap S Ah(R) h) = a.chart PowerSeries.X := by
  change a.chart (PowerSeries.map (algebraMap R Rp(p,R)) (constLiftEquiv R _)) = _
  rw [(constLiftEquiv_spec R).1,PowerSeries.map_X]

/-- Inclusion preserves q. -/
theorem PowerFrame.inc_q (a : PowerFrame p F) : a.includeBase Q = qT(a.T) := by
  have hh := a.inc_h.trans a.h_eq
  change a.includeBase (algebraMap S Ah(R) (Polynomial.X - 1)) = _ at hh
  rw [map_sub,map_one,map_sub,map_one] at hh
  exact sub_left_inj.mp hh

/-- Image of a constant coefficient. -/
theorem PowerFrame.inc_const (a : PowerFrame p F) (r : R) :
    a.includeBase (constIncl R r) = a.chart c(p,R,r) := by
  change a.chart (PowerSeries.map (algebraMap R Rp(p,R)) (constLiftEquiv R _)) = _
  rw [(constLiftEquiv_spec R).2,PowerSeries.map_C]

/-- Image of a toric coordinate. -/
theorem PowerFrame.inc_t (a : PowerFrame p F) (i : Fin d) :
    a.includeBase (F.lift.t i) = a.chart c(p,R,x(F,i)) :=
  (congrArg a.includeBase (congrArg (algebraMap (S ⊗[ℤ] R) Ah(R)) (F.lift_g_X i))).trans
    (a.inc_const _)

private theorem pqc_complete (A : Type) [CommRing A] (p : ℕ)
    [IsAdicComplete (Ideal.span {(p : A)}) A] :
    IsAdicComplete (Ideal.span {(p : PowerSeries A), PowerSeries.X}) (PowerSeries A) := by
  have he : Ideal.span {(p : PowerSeries A), PowerSeries.X} =
      (Ideal.span {(p : A)}).comap PowerSeries.constantCoeff := by
    apply le_antisymm
    · rw [Ideal.span_le,Set.pair_subset_iff,SetLike.mem_coe,SetLike.mem_coe,Ideal.mem_comap,Ideal.mem_comap,
        map_natCast,PowerSeries.constantCoeff_X]
      exact ⟨Ideal.mem_span_singleton_self _,Ideal.zero_mem _⟩
    intro z hz
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp hz)
    have hd : PowerSeries.X ∣ z - (p : PowerSeries A) * PowerSeries.C v := by
      rw [PowerSeries.X_dvd_iff,map_sub,map_mul,map_natCast,PowerSeries.constantCoeff_C,hv,sub_self]
    rw [← sub_add_cancel z ((p : PowerSeries A)*PowerSeries.C v)]
    exact Ideal.add_mem _
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
        (Ideal.mem_span_singleton.mpr hd))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert ..)))
  rw [he]
  exact PowerSeries.isAdicComplete_comap_constantCoeff _

private theorem PowerFrame.complete (a : PowerFrame p F) :
    IsAdicComplete (Ideal.span {(p.val : B(a.T)),qT(a.T)-1}) B(a.T) := by
  have := complete_p p.val R
  have hc := (IsAdicComplete.congr_ringEquiv _ a.chart).mpr (pqc_complete Rp(p,R) p.val)
  rwa [Ideal.map_span, Set.image_pair,map_natCast,a.h_eq] at hc

private theorem PowerFrame.closed (a : PowerFrame p F) :
    (⨅ n : ℕ, a.T.ideal ⊔ Ideal.span {(p.val : B(a.T)),qT(a.T)-1} ^ n) = a.T.ideal := by
  let r := PowerSeries.constantCoeff.comp a.chart.symm.toRingHom
  have hr (x : B(a.T)) : x ∈ a.T.ideal ↔ r x = 0 := by
    rw [a.ideal,Ideal.mem_span_singleton,← map_dvd_iff a.chart.symm,
      RingEquiv.symm_apply_apply,PowerSeries.X_dvd_iff]
    rfl
  apply le_antisymm _ (le_iInf fun _ => le_sup_left)
  intro x hx
  apply (hr x).mpr
  have := complete_p p.val R
  apply IsHausdorff.haus' (I := Ideal.span {(p.val : Rp(p,R))})
  intro n
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (Ideal.mem_iInf.mp hx n)
  rw [SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,sub_zero,map_add,(hr y).mp hy,zero_add]
  have he : r (qT(a.T)-1) = 0 := (hr _).mp (by rw [← a.h_eq,a.parameter]; exact a.T.base_mem)
  have hw := Ideal.mem_map_of_mem r hz
  rwa [Ideal.map_pow,Ideal.map_span,Set.image_pair,map_natCast,he,Ideal.span_pair_zero] at hw

private theorem PowerFrame.preg (a : PowerFrame p F) : IsRegular (p.val : B(a.T)) := by
  rw [← map_natCast a.chart,← map_natCast PowerSeries.C]
  apply regular_equiv
  apply isLeftRegular_iff_isRegular.mp
  intro x y hxy
  ext1 n
  have he := congrArg (PowerSeries.coeff n) hxy
  dsimp only at he
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at he
  exact (regular_p p.val (frame_regular F p.val)).left he

/-- The base parameter q is toric. -/
theorem PowerFrame.q_delta (a : PowerFrame p F) : a.T.delta.delta (qT(a.T)) = 0 := by
  let v := algebraMap S Dp(p) Polynomial.X
  have he := deltaRingDp_spec p v
  unfold v at he
  rw [frobDp_algebraMap,Polynomial.expand_X,map_pow] at he
  have hz := congrArg (algebraMap Dp(p) B(a.T)) (add_left_cancel
    (show v ^ p.val + (p.val : Dp(p)) * (deltaRingDp p).delta v = v ^ p.val + 0 from
      he.symm.trans (add_zero _).symm))
  rw [map_mul,map_natCast,map_zero,← a.T.delta_base] at hz
  exact a.preg.left (hz.trans (mul_zero _).symm)

/-- The closed PD test of a power series chart. -/
@[expose] def PowerFrame.pd (a : PowerFrame p F) : PDTest p.val where
  B := B(a.T)
  delta := a.T.delta
  q := qT(a.T)
  J := a.T.ideal
  toric := a.q_delta
  base := by rw [← a.h_eq,a.parameter]; exact a.T.base_mem
  complete := by exact a.complete
  closed := by exact a.closed
  preg := by exact a.preg
  regular := a.T.regular
  pre := by
    let := a.T.delta
    exact a.T.gamma_mem.trans (QCrys.gammaIdeal_le_frobeniusPreimageIdeal _ _)
  gamma := by
    let := a.T.delta
    exact fun _ hz => ((QCrys.mem_gammaIdeal a.T.regular).mp (a.T.gamma_mem hz)).2.2

/-- The chart supplies two identical endpoints. -/
theorem PowerFrame.endpoint (a : PowerFrame p F) :
    Endpoints a.pd F F a.includeBase a.includeBase := by
  have hx (i) : a.pd.delta.delta (a.includeBase (F.lift.t i)) = 0 := by
    rw [a.inc_t]; exact a.toric i
  exact ⟨a.inc_q,a.inc_q,fun r => by rw [sub_self]; exact Ideal.zero_mem _,hx,hx⟩

/-- Maps over the dense constant lift agree by completeness. -/
theorem PowerFrame.ext_map (a : PowerFrame p F) (U : PDTest p.val) {u v : B(a.T) →+* U.B}
    (hq : u (qT(a.T))-1 ∈ J(U)) (he : u.comp a.includeBase = v.comp a.includeBase) :
    u = v := by
  have := U.complete
  have := test_complete_p U
  have he' (x) : u (a.includeBase x) = v (a.includeBase x) := RingHom.congr_fun he x
  have hc : (u.comp a.chart.toRingHom).comp PowerSeries.C =
      (v.comp a.chart.toRingHom).comp PowerSeries.C := by
    apply AdicCompletion.ringHom_ext (J := Ideal.span {(p.val : U.B)}) (Submodule.fg_span_singleton _)
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,Ideal.map_span,Set.image_singleton,map_natCast]
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,Ideal.map_span,Set.image_singleton,map_natCast]
    exact RingHom.ext fun r => by
      have h := he' (constIncl R r)
      rw [a.inc_const] at h
      exact h
  have h : u.comp a.chart.toRingHom = v.comp a.chart.toRingHom := by
    apply RingHom.ext_powerSeries_of_isHausdorff (I := J(U)) (RingHom.congr_fun hc)
    · have hh := he' (algebraMap S Ah(R) h)
      rw [a.inc_h] at hh
      exact hh
    · change u (a.chart PowerSeries.X) ∈ _
      rwa [a.h_eq,map_sub,map_one]
  exact RingHom.ext fun z => by
    obtain ⟨x,rfl⟩ := a.chart.surjective z
    exact RingHom.congr_fun h x

/-- A map preserving q and toric coordinates commutes with δ by étaleness. -/
theorem PowerFrame.map_delta (a : PowerFrame p F) (U : PDTest p.val) (f : B(a.T) →+* U.B)
    (hq : f (qT(a.T)) = U.q) (ht : ∀ i, U.delta.delta (f (a.chart c(p,R,x(F,i)))) = 0) :
    ∀ z, f (a.T.delta.delta z) = U.delta.delta (f z) := by
  let := a.T.delta
  have := U.complete
  let g := f.comp (DeltaRing.frobenius p.val B(a.T))
  let k := (DeltaRing.frobenius p.val U.B).comp f
  have hg : g (qT(a.T)) = U.q ^ p.val := by
    rw [RingHom.comp_apply, DeltaRing.frobenius_apply_of_delta_eq_zero a.q_delta, map_pow,hq]
  have hk : k (qT(a.T)) = U.q ^ p.val := by
    rw [RingHom.comp_apply,hq,DeltaRing.frobenius_apply_of_delta_eq_zero U.toric]
  have hm : g (qT(a.T)) - 1 ∈ J(U) := by
    rw [hg,← QCrys.qInteger_mul_sub_one]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have he : g = k := by
    apply a.ext_map U hm
    apply MixedTest.lift_ext (J(U))
    · rwa [RingHom.comp_apply,a.inc_q]
    · change g (a.includeBase Q) = k (a.includeBase Q)
      rw [a.inc_q,hg,hk]
    suffices e : (g.comp a.includeBase).comp (constIncl R) =
        (k.comp a.includeBase).comp (constIncl R) from RingHom.congr_fun e
    apply sec9h_etale_ext _ F.etale
    · apply MvPolynomial.ringHom_ext
      · intro z
        rw [show (MvPolynomial.C z : MvPolynomial (Fin d) ℤ) = (z : MvPolynomial _ ℤ)
          from map_intCast MvPolynomial.C z,map_intCast,map_intCast]
      · intro i
        change g (a.includeBase (constIncl R x(F,i))) = k (a.includeBase (constIncl R x(F,i)))
        rw [a.inc_const,RingHom.comp_apply,RingHom.comp_apply,
          DeltaRing.frobenius_apply_of_delta_eq_zero (a.toric i),
          DeltaRing.frobenius_apply_of_delta_eq_zero (ht i),map_pow]
    intro r
    apply IsAdicComplete.le_jacobson (J(U))
    let z := a.includeBase (constIncl R r)
    change f (DeltaRing.frobenius p.val _ z) - DeltaRing.frobenius p.val _ (f z) ∈ _
    rw [DeltaRing.frobenius_apply,DeltaRing.frobenius_apply,map_add,map_mul,map_natCast,map_pow,
      add_sub_add_left_eq_sub,← mul_sub]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert ..))
  exact ((DeltaRing.isDeltaMap_iff_comp_frobenius U.preg f).mpr he).map_delta

/-- Extend a map on the constant lift to the completed chart. -/
theorem PowerFrame.leg (a : PowerFrame p F) (U : PDTest p.val) (b : Ah(R) →+* U.B)
    (hq : b Q = U.q) :
    ∃ f : B(a.T) →+* U.B, f.comp a.includeBase = b := by
  have := U.complete
  have := test_complete_p U
  let r : Rp(p,R) →+* U.B := AdicCompletion.liftOfComplete (J := Ideal.span {(p.val : U.B)})
    (b.comp (constIncl R)) (by rw [Ideal.map_span,Set.image_singleton,map_natCast])
  obtain ⟨g,hg,hc⟩ := MixedTest.lift_exists (J(U)) r U.q
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  let f := g.comp ((constLiftEquiv Rp(p,R)).symm.toRingHom.comp a.chart.symm.toRingHom)
  have hh : f (a.chart PowerSeries.X) = U.q-1 := by
    change g ((constLiftEquiv _).symm (a.chart.symm (a.chart PowerSeries.X))) = _
    rw [RingEquiv.symm_apply_apply,← (constLiftEquiv_spec Rp(p,R)).1,RingEquiv.symm_apply_apply]
    change g (algebraMap S Ah(Rp(p,R)) (Polynomial.X - 1)) = _
    rw [map_sub,map_one]
    exact (map_sub g _ _).trans (congrArg₂ (· - ·) hg (map_one g))
  have he : (f.comp a.includeBase) Q = U.q := by
    rw [RingHom.comp_apply,a.inc_q]
    rwa [a.h_eq,map_sub,map_one,sub_left_inj] at hh
  refine ⟨f,MixedTest.lift_ext (J(U)) ?_ (he.trans hq.symm) (fun x => ?_)⟩
  · rw [he]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [RingHom.comp_apply,a.inc_const]
  change g ((constLiftEquiv _).symm (a.chart.symm (a.chart c(p,R,x)))) = _
  rw [RingEquiv.symm_apply_apply,← (constLiftEquiv_spec Rp(p,R)).2,
    RingEquiv.symm_apply_apply,hc]
  exact AdicCompletion.liftOfComplete_algebraMap _ _ _

/-- Continuous maps of the completed base are determined by q. -/
theorem pqc_base_ext {W : Type} [CommRing W] (I : Ideal W) [IsHausdorff I W]
    (hp : (p.val : W) ∈ I) {f g : Dp(p) →+* W}
    (hq : f (algebraMap S Dp(p) Polynomial.X) = g (algebraMap S Dp(p) Polynomial.X))
    (hh : f (algebraMap S Dp(p) Polynomial.X) - 1 ∈ I) : f = g := by
  have hm (u : Dp(p) →+* W) (hu : u (algebraMap S Dp(p) Polynomial.X) - 1 ∈ I) :
      (phIdeal p S).map (algebraMap S Dp(p)) ≤ I.comap u := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_map]
    simp only [phIdeal, Algebra.algebraMap_self_apply,h]
    rw [Ideal.map_span,Set.image_pair,map_natCast,map_sub,map_one,
      Ideal.span_le, Set.pair_subset_iff]
    exact ⟨hp,hu⟩
  apply AdicCompletion.ringHom_ext (Submodule.fg_span ((Set.finite_singleton _).insert _))
    (hm f hh) (hm g (hq ▸ hh))
  apply Polynomial.ringHom_ext _ hq
  intro n
  rw [show (Polynomial.C n : S) = (n : S) from map_intCast Polynomial.C n,
    map_intCast,map_intCast]

/-- Every element of the empty chart comes from its base. -/
theorem pqc_base_repr (r : (baseChart).ring) :
    ∃ s : S, r = algebraMap S (baseChart).ring s := by
  let f : MvPolynomial (Fin 0) S →+* S := MvPolynomial.eval₂Hom (RingHom.id _) Fin.elim0
  have h : MvPolynomial.C.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [f,RingHom.comp_apply,MvPolynomial.eval₂Hom_C,RingHom.id_apply]
    · exact fun i => Fin.elim0 i
  exact ⟨f r,(RingHom.congr_fun h r).symm⟩

/-- Agreement modulo a closed ideal extends from R to its completion. -/
theorem pqc_point_ext (U : PDTest p.val) (u v : Rp(p,R) →+* U.B)
    (h : ∀ x : R, u (algebraMap R Rp(p,R) x) - v (algebraMap R Rp(p,R) x) ∈ U.J) (z) :
    u z - v z ∈ U.J := by
  rw [← U.closed]
  apply Ideal.mem_iInf.mpr
  intro n
  obtain ⟨x,hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p.val : R)) n z
  have hmem (g : Rp(p,R) →+* U.B) : g (z - algebraMap R Rp(p,R) x) ∈ J(U) ^ n := by
    have hm := Ideal.mem_map_of_mem g hx
    rw [Ideal.map_map,Ideal.map_pow, Ideal.map_span,Set.image_singleton,map_natCast] at hm
    exact Ideal.pow_right_mono (Ideal.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_insert ..))) _ hm
  have hv := Ideal.sub_mem _ (hmem u) (hmem v)
  rw [map_sub,map_sub,sub_sub_sub_comm] at hv
  exact Submodule.mem_sup.mpr ⟨_,h x,_,hv,add_sub_cancel ..⟩

/-- Pointwise nilpotence and scalar linearity on a dense subring imply uniform decay. -/
theorem pqc_uniform {B A M W : Type} [CommRing A] [CommRing B] [CommRing W]
    [Algebra B A] [AddCommGroup M] [Module A M] (I : Ideal B) (J : Ideal A)
    (hJ : I.map (algebraMap B A) = J) (ι : W →+* A) (dense : ∀ x, ∃ z, x - ι z ∈ J)
    (hfin : Module.Finite A M) (p : ℕ) (hp : 0 < p)
    (D : M →+ M) (hbase : ∀ b v, D (algebraMap B A b • v) = algebraMap B A b • D v)
    (hlin : ∀ z v, D^[p] (ι z • v) - ι z • D^[p] v ∈ J • (⊤ : Submodule A M))
    (hn : ∀ v, ∃ n : ℕ, ∀ k ≥ n, D^[k] v ∈ J • (⊤ : Submodule A M)) (n : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ v, D^[j] v ∈ J ^ n • (⊤ : Submodule A M) := by
  let : Module B M := Module.compHom M (algebraMap B A)
  have : IsScalarTower B A M := IsScalarTower.of_compHom B A M
  let T : Module.End B M := { D with map_smul' := hbase }
  have hst (v : M) (hv : v ∈ J • (⊤ : Submodule A M)) :
      D^[p] v ∈ J • (⊤ : Submodule A M) := by
    rw [← hJ,← Submodule.restrictScalars_mem B, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top] at hv ⊢
    change (⇑T)^[p] v ∈ _
    rw [← pow_apply_eq_iterate]
    exact Submodule.smul_top_le_comap_smul_top I (T ^ p) hv
  have he (x : A) (v : M) : D^[p] (x • v) - x • D^[p] v ∈ J • (⊤ : Submodule A M) := by
    obtain ⟨z,hz⟩ := dense x
    have hs (v : M) := Submodule.smul_mem_smul hz (Submodule.mem_top (x := v))
    have h := add_mem (sub_mem (hst _ (hs v)) (hs (D^[p] v))) (hlin z v)
    rwa [sub_smul,sub_smul,iterate_map_sub,sub_sub_sub_comm,sub_add_cancel] at h
  obtain ⟨e,_,_,he⟩ := QN.uniform_bound I J hJ T hfin p hp he hn
  refine ⟨n*e,fun j hj v => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Function.iterate_add_apply]
  exact he n _

section Existence
local notation "D(" R ")" => S ⊗[ℤ] R
local notation "A" => PowerSeries Rp(p,R)
local notation "K" => Ideal.span {(p.val : A),PowerSeries.X}
local notation "r" => algebraMap R Rp(p,R)

private theorem chart_map (C : Chart F p.val) :
    ∃ g : A →+* C.T.B, g PowerSeries.X = C.T.q - 1 ∧
      ∀ z : R, g c(p,R,z) = C.a (constIncl R z) := by
  have := C.T.complete
  have := test_complete_p C.T
  let b : Rp(p,R) →+* C.T.B := AdicCompletion.liftOfComplete
    (J := Ideal.span {(p.val : C.T.B)}) (C.a.comp (constIncl R))
    (by rw [Ideal.map_span,Set.image_singleton,map_natCast])
  obtain ⟨g,hg,hc⟩ := MixedTest.lift_exists (J(C.T)) b C.T.q
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  refine ⟨g.comp (constLiftEquiv Rp(p,R)).symm.toRingHom,?_,fun z => ?_⟩
  · change g ((constLiftEquiv _).symm PowerSeries.X) = _
    rw [← (constLiftEquiv_spec Rp(p,R)).1,RingEquiv.symm_apply_apply]
    change g (algebraMap S Ah(Rp(p,R)) (Polynomial.X - 1)) = _
    rw [map_sub,map_one]
    exact (map_sub g _ _).trans (congrArg₂ (· - ·) hg (map_one g))
  · change g ((constLiftEquiv _).symm c(p,R,z)) = _
    rw [← (constLiftEquiv_spec Rp(p,R)).2,RingEquiv.symm_apply_apply,hc]
    exact AdicCompletion.liftOfComplete_algebraMap _ _ _

private theorem chart_inv (C : Chart F p.val) :
    ∃ v : C.T.B →+* A, v C.T.q - 1 = PowerSeries.X ∧
      ∀ z : R, v (C.a (constIncl R z)) = c(p,R,z) := by
  have := complete_p p.val R
  have := pqc_complete Rp(p,R) p.val
  let I := Ideal.span {(p.val : D(R)),algebraMap S D(R) h}
  let w : Ah(R) →+* A := (PowerSeries.map r).comp (constLiftEquiv R).toRingHom
  have wh : w (algebraMap S Ah(R) h) = PowerSeries.X := by
    change PowerSeries.map r (constLiftEquiv R _) = _
    rw [(constLiftEquiv_spec R).1,PowerSeries.map_X]
  let u := w.comp (algebraMap D(R) Ah(R))
  have hm : I.map u ≤ K := by
    rw [Ideal.map_span,Set.image_pair,map_natCast]
    change Ideal.span {(p.val:A),w (algebraMap D(R) Ah(R) (algebraMap S D(R) h))} ≤ K
    rw [← IsScalarTower.algebraMap_apply,wh]
  let v := (AdicCompletion.liftOfComplete u hm).comp C.ring.symm.toRingHom
  have hv (z : D(R)) : v (C.a (algebraMap D(R) Ah(R) z)) = u z := by
    rw [C.coeff]
    change AdicCompletion.liftOfComplete u hm (C.ring.symm (C.ring _)) = _
    rw [RingEquiv.symm_apply_apply,AdicCompletion.liftOfComplete_algebraMap]
  refine ⟨v,?_,fun z => ?_⟩
  · rw [← C.point.first,← map_one v,← map_sub,← map_one C.a,← map_sub,
      ← map_one (algebraMap S Ah(R)),← map_sub]
    change v (C.a (algebraMap S Ah(R) h)) = _
    rw [IsScalarTower.algebraMap_apply S D(R) Ah(R),hv]
    change w (algebraMap D(R) Ah(R) (algebraMap S D(R) h)) = _
    rw [← IsScalarTower.algebraMap_apply,wh]
  · change v (C.a (algebraMap D(R) Ah(R) ((1:S) ⊗ₜ[ℤ] z))) = _
    rw [hv]
    change PowerSeries.map r (constLiftEquiv R (constIncl R z)) = _
    rw [(constLiftEquiv_spec R).2,PowerSeries.map_C]

private theorem chart_equiv (C : Chart F p.val) :
    ∃ g : A ≃+* C.T.B, g PowerSeries.X = C.T.q - 1 ∧
      ∀ z : R, g c(p,R,z) = C.a (constIncl R z) := by
  obtain ⟨g,hg,hgc⟩ := chart_map (p := p) C
  obtain ⟨v,hv,hvc⟩ := chart_inv (p := p) C
  have := complete_p p.val R
  have := pqc_complete Rp(p,R) p.val
  have : IsAdicComplete (Ideal.span {(p.val:A)}) A :=
    IsAdicComplete.span_singleton_of_mem (I := K) (Ideal.subset_span (Set.mem_insert ..))
  have := C.T.complete
  have hq : (g.comp v) C.T.q = C.T.q := by
    suffices (g.comp v) C.T.q - 1 = C.T.q - 1 from sub_left_inj.mp this
    rw [RingHom.comp_apply,← map_one g,← map_sub,hv,hg,map_one]
  have h₁ : g.comp v = RingHom.id _ := by
    apply C.ext (U := C.T) _ _ hq
    apply MixedTest.lift_ext (J(C.T))
    · rw [RingHom.comp_apply,C.point.first,hq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · rw [RingHom.comp_apply,C.point.first,hq,RingHom.id_comp,C.point.first]
    intro z
    rw [RingHom.comp_apply,RingHom.comp_apply,hvc,hgc,RingHom.id_comp]
  have hc : (v.comp g).comp PowerSeries.C = PowerSeries.C := by
    apply AdicCompletion.ringHom_ext (J := Ideal.span {(p.val:A)}) (Submodule.fg_span_singleton _)
    · rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,Ideal.map_span,Set.image_singleton,map_natCast]
    · rw [← Ideal.map_le_iff_le_comap,Ideal.map_map,Ideal.map_span,Set.image_singleton,map_natCast]
    refine RingHom.ext fun z => ?_
    change v (g c(p,R,z)) = _
    rw [hgc,hvc]
    rfl
  have h₂ : v.comp g = RingHom.id _ := by
    have h : (v.comp g) PowerSeries.X = PowerSeries.X := by
      rw [RingHom.comp_apply,hg,map_sub,map_one,hv]
    apply RingHom.ext_powerSeries_of_isHausdorff (I := K) (RingHom.congr_fun hc) h
    rw [h]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  let e : A ≃+* C.T.B := RingEquiv.ofRingHom g v h₁ h₂
  exact ⟨e,hg,hgc⟩

end Existence

section Construction

private theorem base_map (U : PDTest p.val) :
    ∃ u : Dp(p) →+* U.B, u (algebraMap S Dp(p) Polynomial.X) = U.q ∧
      ∀ x, U.delta.delta (u x) = u ((deltaRingDp p).delta x) := by
  have := U.complete
  let g := Polynomial.eval₂RingHom (Int.castRingHom U.B) U.q
  have hg : (phIdeal p S).map g ≤ J(U) := by
    rw [phIdeal,Algebra.algebraMap_self_apply,Ideal.map_span,Set.image_pair,map_natCast,
      h,map_sub,map_one,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
  let u := AdicCompletion.liftOfComplete g hg
  have hq : u (algebraMap S Dp(p) Polynomial.X) = U.q := by
    unfold u
    rw [AdicCompletion.liftOfComplete_algebraMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
  let := deltaRingDp p
  let v := algebraMap S Dp(p) Polynomial.X
  have hv : DeltaRing.frobenius p.val Dp(p) v = v ^ p.val := by
    have he := deltaRingDp_spec p v
    unfold v at he
    rw [frobDp_algebraMap,Polynomial.expand_X,map_pow] at he
    rw [DeltaRing.frobenius_apply]
    exact he.symm
  refine ⟨u,hq,?_⟩
  suffices h : DeltaRing.IsDeltaMap p.val u from fun x => (h.map_delta x).symm
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius U.preg u).mpr
  apply pqc_base_ext (J(U)) (Ideal.subset_span (Set.mem_insert ..))
  · rw [RingHom.comp_apply,RingHom.comp_apply,hv,map_pow,hq,
      DeltaRing.frobenius_apply_of_delta_eq_zero U.toric]
  · rw [RingHom.comp_apply,hv,map_pow,hq,← QCrys.qInteger_mul_sub_one]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- The single chart, including its δ-structure, defines a toric power series frame. -/
theorem PowerFrame.exists_frame (p : Nat.Primes) (F : ZFrame d R) :
    Nonempty (PowerFrame p F) := by
  obtain ⟨C⟩ := chart_exists (p := p.val) F
  obtain ⟨e,hX,hc⟩ := chart_equiv (p := p) C
  obtain ⟨u,hq,hd⟩ := base_map (p := p) C.T
  let := u.toAlgebra
  let Z := CommAlgCat.of Dp(p) C.T.B
  have hq' : qElt p Z = C.T.q := hq
  have hh : hElt p Z = C.T.q - 1 := by
    change u (algebraMap S Dp(p) (Polynomial.X - 1)) = _
    rw [map_sub,map_one,map_sub,map_one,hq]
  have hU := prism_data C.T (chart_regular C)
  let f : (baseChart).ring →+* S := MvPolynomial.eval₂Hom (RingHom.id _) Fin.elim0
  let Y : QPDTest p baseChart :=
    { ring := Z
      delta := C.T.delta
      ideal := C.T.J
      prism := hU.2.2.choose
      prism_ideal := by rw [hq']; exact hU.2.2.choose_spec.1
      bounded := hU.2.2.choose_spec.2
      delta_base := hd
      base_mem := hh.symm ▸ C.T.base
      regular := by rw [hq']; exact C.T.regular
      gamma_mem := by
        intro x hx
        apply (QCrys.mem_gammaIdeal _).mpr
        exact ⟨hx,by rw [hq']; exact C.T.pre hx,by rw [hq']; exact C.T.gamma _ hx⟩
      ideal_complete := by rw [hq']; exact pd_idealComplete_qInt C.T
      special_regular := by rw [hh]; exact hU.2.1
      tor_amplitude := quotientTor (show IsLeftRegular (hElt p Z) from hh.symm ▸ hU.1) _
      point := (Ideal.Quotient.mk C.T.J).comp (u.comp ((algebraMap S Dp(p)).comp f))
      over_base := fun s => by
        have hf : f (algebraMap S (baseChart).ring s) = s :=
          MvPolynomial.eval₂Hom_C _ _ _
        rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,hf]
        rfl }
  refine ⟨Y,e,hX.trans hh.symm,?_,fun i => ?_⟩
  · erw [hX]
    exact C.base
  erw [hc]
  have ht : F.lift.t i = constIncl R x(F,i) :=
    congrArg (algebraMap (S ⊗[ℤ] R) Ah(R)) (F.lift_g_X i)
  rw [← ht]
  exact C.point.x i

end Construction

/-- The map on the special fibre agrees with any specialization taking q to 1. -/
theorem PowerFrame.over_base (a : PowerFrame p F) (u : Dp(p) →+* Rp(p,R))
    (hu : u (algebraMap S Dp(p) Polynomial.X) = 1) (x : Dp(p)) :
    Ideal.Quotient.mk a.T.ideal (a.chart (PowerSeries.C (u x))) =
      Ideal.Quotient.mk a.T.ideal (algebraMap Dp(p) B(a.T) x) := by
  have := complete_p p.val R
  let r := PowerSeries.constantCoeff.comp a.chart.symm.toRingHom
  have he : u = r.comp (algebraMap Dp(p) B(a.T)) := by
    apply pqc_base_ext (Ideal.span {(p.val:Rp(p,R))}) (Ideal.mem_span_singleton_self _)
    · rw [hu]
      change 1 = r (qT(a.T))
      have hv : r (qT(a.T) - 1) = 0 := by
        rw [← a.h_eq]
        change PowerSeries.constantCoeff (a.chart.symm (a.chart _)) = 0
        rw [RingEquiv.symm_apply_apply,PowerSeries.constantCoeff_X]
      rw [map_sub,map_one,sub_eq_zero] at hv
      exact hv.symm
    rw [hu,sub_self]
    exact Ideal.zero_mem _
  rw [Ideal.Quotient.eq,a.ideal,Ideal.mem_span_singleton,← map_dvd_iff a.chart.symm,
    map_sub,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply,PowerSeries.X_dvd_iff,
    map_sub,PowerSeries.constantCoeff_C,sub_eq_zero]
  exact RingHom.congr_fun he x

/-- Dilations are δ-maps over the completed base. They fix the residue of every constant. -/
theorem PowerFrame.shift (a : PowerFrame p F) (i : Fin d) :
    ∃ f : B(a.T) →+* B(a.T),
      (∀ z, f (a.T.delta.delta z) = a.T.delta.delta (f z)) ∧
      a.T.ideal ≤ a.T.ideal.comap f ∧
      f.comp (algebraMap Dp(p) B(a.T)) = algebraMap Dp(p) B(a.T) ∧
      (∀ z, a.chart (PowerSeries.C z) - f (a.chart (PowerSeries.C z)) ∈ a.T.ideal) ∧
      ∀ j, f (a.chart c(p,R,x(F,j))) = (if j = i then qT(a.T) else 1) * a.chart c(p,R,x(F,j)) := by
  have e := shift_right a.endpoint i
  obtain ⟨f,hf⟩ := a.leg a.pd _ e.second
  change B(a.T) →+* B(a.T) at f
  change f.comp a.includeBase = a.includeBase.comp (F.lift.shift i).toRingHom at hf
  have hq : f (qT(a.T)) = qT(a.T) := by
    rw [← a.inc_q,← RingHom.comp_apply,hf]
    exact e.second.trans a.inc_q.symm
  refine ⟨f,a.map_delta a.pd f hq ?_,?_,?_,?_,fun j => ?_⟩
  · intro j
    rw [← a.inc_t]
    exact (congrArg a.pd.delta.delta (RingHom.congr_fun hf _)).trans (e.y j)
  · rw [a.ideal,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,a.h_eq,map_sub,map_one,hq]
    exact Ideal.mem_span_singleton_self _
  · have := a.complete
    apply pqc_base_ext (Ideal.span {(p.val:B(a.T)),qT(a.T)-1}) (Ideal.subset_span (Set.mem_insert ..)) hq
    change f (qT(a.T)) - 1 ∈ _
    rw [hq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · exact pqc_point_ext a.pd (a.chart.toRingHom.comp PowerSeries.C)
      ((f.comp a.chart.toRingHom).comp PowerSeries.C) (fun z => by
        have h := e.agree (constIncl R z)
        have hv : a.includeBase (constIncl R z) - f (a.includeBase (constIncl R z)) ∈ a.T.ideal := by
          rw [← RingHom.comp_apply f a.includeBase,hf]
          exact h
        rw [a.inc_const] at hv
        exact hv)
  · rw [← a.inc_t,← RingHom.comp_apply,hf]
    change a.includeBase (F.lift.shift i (F.lift.t j)) = _
    rw [F.lift.shift_t]
    split
    · rw [map_mul,a.inc_q]
    rw [one_mul]

end Masullo.ADII.Scholze.PComplete
