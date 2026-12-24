module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Classical
public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Frobenius

/-! # Comparison with the completed PD polynomial ring on the classical fibre -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open Ch ChToric
local instance instPrimeSmallSpecial (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "hT(" T ")" => hElt p B(T)
local notation "bar(" T ")" => B(T) ⧸ Ideal.span {hT(T)}
local notation "pc(" l "," A ")" => AdicCompletion (Ideal.span {((l : ℕ) : A)}) A

local notation "pI(" l "," A ")" => Ideal.span {((l : ℕ) : A)}
local notation "r(" T ")" => Ideal.Quotient.mk (Ideal.span {hT(T)})

section Rigidity

variable {A D : Type} [CommRing A] [CommRing D]
variable [DeltaRing p.val A] [DeltaRing p.val D]
local notation "C" => pc(p.val,PDPoly A d)
local notation "c" => RingHom.comp (inc p.val (PDPoly A d)) (algebraMap A (PDPoly A d))
local notation "ε(" i ")" => inc p.val _ (PDPoly.X A d i)

-- To check Frobenius commutation, it suffices to check constants and
-- the translated rank-one coordinates. Factorial cancellation gives
-- agreement on all divided monomials.
private theorem linear_delta [DeltaRing p.val C] [IsAdicComplete (pI(p.val,D)) D]
    (hp : IsRegular (p.val : D)) (f : C →+* D)
    (hc : DeltaRing.IsDeltaMap p.val c)
    (hb : DeltaRing.IsDeltaMap p.val (f.comp c)) (a : Fin d → A)
    (ht : ∀ i, DeltaRing.delta p.val (ε(i) + c (a i)) = 0)
    (hu : ∀ i, DeltaRing.delta p.val (f (ε(i) + c (a i))) = 0) :
    DeltaRing.IsDeltaMap p.val f := by
  let L := f.comp (DeltaRing.frobenius p.val C)
  let H := (DeltaRing.frobenius p.val D).comp f
  have h (b) : L (c b) = H (c b) := by
    have e : L.comp c = H.comp c := by
      dsimp only [L,H]
      rw [RingHom.comp_assoc,← hc.comp_frobenius,← RingHom.comp_assoc,hb.comp_frobenius]
      rfl
    exact RingHom.congr_fun e b
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius hp _).mpr
  apply completed_pd_ext hp.left L H h
  intro i
  have he : L (ε(i) + c (a i)) = H (ε(i) + c (a i)) := by
    change f (DeltaRing.frobenius p.val C (ε(i) + c (a i))) =
      DeltaRing.frobenius p.val D (f (ε(i) + c (a i)))
    rw [DeltaRing.frobenius_apply_of_delta_eq_zero (ht i),map_pow,
      DeltaRing.frobenius_apply_of_delta_eq_zero (hu i)]
  rw [map_add,map_add,h] at he
  exact add_right_cancel he

end Rigidity

namespace Pointed
variable {T : Test p R} {F : ZFrame d R} (W : Pointed T F)
local notation "A" => bar(T)
local notation "C" => pc(p.val,PDPoly A d)
local notation "c" => RingHom.comp (inc p.val (PDPoly A d)) (algebraMap A (PDPoly A d))
local notation "ε(" i ")" => inc p.val _ (PDPoly.X A d i)
local notation "E" => bar(W.U)
local notation "X(" i ")" => W.series (MvPowerSeries.X i)
local notation "t(" i ")" => W.presentation.coord i
local notation "b" => ρ(W.base)

private theorem rank (i : Fin d) : W.U.pair.delta.delta (X(i) + b (t(i))) = 0 := by
  rw [← W.series_C, ← map_add, ← W.series_delta,W.toric,map_zero]

private theorem reduce_ideal :
    W.U.pair.ideal ≤ (RingHom.ker (aug W.U)).comap r(W.U) := by
  intro x hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

private theorem base_ideal {x : B(T)} (hx : x ∈ T.pair.ideal) :
    b x ∈ W.U.pair.ideal := W.base.hom.map_ideal hx

private theorem maps_h : b (hT(T)) = hT(W.U) := W.base.hom.map.hom.commutes _

private def reducedBase : (A) →+* (E) :=
  Ideal.quotientMap _ b (by
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,W.maps_h]
    exact Ideal.mem_span_singleton_self _)

/-- The inverse candidate is defined by evaluating the divided monomial
basis using γ on the envelope, reduced modulo h. -/
private theorem inverse_exists :
    ∃ v : C →+* (E), (∀ a, v (c a) = W.reducedBase a) ∧
      ∀ i, v (ε(i)) = r(W.U) (X(i)) := by
  have := bar_complete W.U
  obtain ⟨v,hc,hx,_⟩ := pd_lift (bar_regular W.U).left W.reducedBase (bar_closed W.U)
    (fun i => r(W.U) (X(i))) (fun i => W.reduce_ideal (W.series_X i))
  obtain ⟨f,hf⟩ := complete_lift p.val v
  exact ⟨f,fun a => (hf _).trans (hc a),fun i => (hf _).trans (hx i)⟩

private theorem inverse_ideal (v : C →+* (E)) (vc : ∀ a, v (c a) = W.reducedBase a)
    (vx : ∀ i, v (ε(i)) = r(W.U) (X(i))) (s : C →+* (A))
    (sc : ∀ a, s (c a) = a) (sx : ∀ i, s (ε(i)) = 0) :
    RingHom.ker ((aug T).comp s) ≤ (RingHom.ker (aug W.U)).comap v := by
  let Y : ChTest p R := ⟨W.U,W.residue⟩
  have : IsAdicComplete (pI(p.val,B(W.U) ⧸ W.U.pair.ideal)) (B(W.U) ⧸ W.U.pair.ideal) :=
    residue_complete Y
  let w := Ideal.quotientMap W.U.pair.ideal b W.base.hom.map_ideal
  have he : (aug W.U).comp v = w.comp ((aug T).comp s) := by
    apply completed_pd_ext (p := p.val) (D := B(W.U) ⧸ W.U.pair.ideal) (residue_regular Y F)
    · intro a
      change aug W.U (v (c a)) = w (aug T (s (c a)))
      rw [vc,sc]
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
      rfl
    intro i
    change aug W.U (v (ε(i))) = w (aug T (s (ε(i))))
    rw [vx,sx,map_zero,map_zero]
    exact W.reduce_ideal (W.series_X i)
  intro x hx
  change ((aug W.U).comp v) x = 0
  rw [he,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]

section Uniqueness
private theorem reduce_unique [DeltaRing p.val (E)] (hd : ∀ x, r(W.U) (W.U.pair.delta.delta x) =
    DeltaRing.delta p.val (r(W.U) x)) (u : B(W.U) →+* (E))
    (ud : ∀ a, u (W.U.pair.delta.delta a) = DeltaRing.delta p.val (u a))
    (ui : W.U.pair.ideal ≤ (RingHom.ker (aug W.U)).comap u)
    (uc : ∀ a, u (b a) = r(W.U) (b a)) (ux : ∀ i, u (X(i)) = r(W.U) (X(i))) :
    u = r(W.U) := by
  have := bar_complete W.U
  have : IsAdicComplete (pI(p.val,B(W.U) ⧸ W.U.pair.ideal)) (B(W.U) ⧸ W.U.pair.ideal) :=
    residue_complete (⟨W.U,W.residue⟩ : ChTest p R)
  let f := RingHom.comp r(W.U) b
  have H : Target T f (aug W.U) := by
    refine ⟨bar_regular W.U,bar_closed W.U,fun z => ?_,
      fun _ hx => W.reduce_ideal (W.base_ideal hx),?_⟩
    · exact (congrArg r(W.U) (W.base.hom.map_delta z)).trans (hd _)
    exact (congrArg r(W.U) (W.base.hom.map.hom.commutes _)).trans (red_q W.U)
  have ht (i) : DeltaRing.delta p.val (r(W.U) (X(i)) + f (t(i))) = 0 := by
    rw [RingHom.comp_apply,← map_add,← hd,W.rank,map_zero]
  exact (W.classical H _ (fun i => W.reduce_ideal (W.series_X i)) ht).unique
    ⟨ud,ui,RingHom.ext uc,ux⟩ ⟨hd,W.reduce_ideal,rfl,fun _ => rfl⟩

end Uniqueness

private theorem inverse_delta [DeltaRing p.val (A)] [DeltaRing p.val (E)]
    [DeltaRing p.val C]
    (hd : ∀ x, r(T) (T.pair.delta.delta x) = DeltaRing.delta p.val (r(T) x))
    (hd' : ∀ x, r(W.U) (W.U.pair.delta.delta x) = DeltaRing.delta p.val (r(W.U) x))
    (hc : ∀ a, c (DeltaRing.delta p.val a) = DeltaRing.delta p.val (c a))
    (ht : ∀ i, DeltaRing.delta p.val (ε(i) + c (r(T) (t(i)))) = 0)
    (v : C →+* (E)) (vc : ∀ a, v (c a) = W.reducedBase a)
    (vx : ∀ i, v (ε(i)) = r(W.U) (X(i))) :
    DeltaRing.IsDeltaMap p.val v := by
  have := bar_complete W.U
  apply linear_delta (bar_regular W.U) v ⟨hc⟩ _ (fun i => r(T) (t(i))) ht
  · intro i
    rw [map_add,vx,vc]
    change DeltaRing.delta p.val (r(W.U) (X(i)) + r(W.U) (b (t(i)))) = 0
    rw [← map_add,← hd',W.rank,map_zero]
  rw [show v.comp c = W.reducedBase from RingHom.ext vc]
  refine ⟨fun z => ?_⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← hd]
  exact (congrArg r(W.U) (W.base.hom.map_delta x)).trans (hd' _)

private theorem forward_exists [DeltaRing p.val (A)] [DeltaRing p.val C]
    (hd : ∀ x, r(T) (T.pair.delta.delta x) = DeltaRing.delta p.val (r(T) x))
    (hc : ∀ a, c (DeltaRing.delta p.val a) = DeltaRing.delta p.val (c a))
    (ht : ∀ i, DeltaRing.delta p.val (ε(i) + c (r(T) (t(i)))) = 0)
    (s : C →+* (A)) (sc : ∀ a, s (c a) = a) (sx : ∀ i, s (ε(i)) = 0)
    (hs : PowerClosed p.val (RingHom.ker ((aug T).comp s))) :
    ∃ u : B(W.U) →+* C,
      (∀ a, u (W.U.pair.delta.delta a) = DeltaRing.delta p.val (u a)) ∧
      W.U.pair.ideal ≤ (RingHom.ker ((aug T).comp s)).comap u ∧
      (∀ a, u (b a) = c (r(T) a)) ∧ ∀ i, u (X(i)) = ε(i) := by
  have := pd_complete p.val d (A)
  have : IsAdicComplete (pI(p.val,B(T) ⧸ T.pair.ideal)) (B(T) ⧸ T.pair.ideal) :=
    residue_complete (⟨T,W.point⟩ : ChTest p R)
  have H : Target T (RingHom.comp c r(T)) ((aug T).comp s) := by
    refine ⟨pd_regular (bar_regular T) d,hs,fun z =>
      (congrArg c (hd z)).trans (hc _),?_,?_⟩
    · intro z hz
      change aug T (s (c (r(T) z))) = 0
      rw [sc]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [RingHom.comp_apply,red_q,map_one]
  have hx (i) : ε(i) ∈ RingHom.ker ((aug T).comp s) := by
    rw [RingHom.mem_ker,RingHom.comp_apply,sx,map_zero]
  obtain ⟨u,⟨ud,ui,uc,ux⟩,_⟩ := W.classical H _ hx ht
  exact ⟨u,ud,ui,RingHom.congr_fun uc,ux⟩

private theorem equiv_of_inverse (u : B(W.U) →+* C)
    (uc : ∀ a, u (b a) = c (r(T) a)) (ux : ∀ i, u (X(i)) = ε(i))
    (v : C →+* (E)) (vc : ∀ a, v (c a) = W.reducedBase a)
    (vx : ∀ i, v (ε(i)) = r(W.U) (X(i))) (he : v.comp u = r(W.U)) :
    ∃ e : (E) ≃+* C, (∀ a, e (r(W.U) (b a)) = c (r(T) a)) ∧
      ∀ i, e (r(W.U) (X(i))) = ε(i) := by
  have h : Ideal.span {hT(W.U)} ≤ RingHom.ker u := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,← W.maps_h,uc,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),map_zero]
  let f := Ideal.Quotient.lift _ u h
  have := pd_complete p.val d (A)
  have hf : f.comp v = RingHom.id C := by
    apply completed_pd_ext (pd_regular (bar_regular T) d).left
    · intro a
      change f (v (c a)) = c a
      rw [vc]
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact uc x
    intro i
    change f (v (ε(i))) = ε(i)
    rw [vx]
    exact ux i
  have hv (z) : v (f z) = z := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact RingHom.congr_fun he x
  exact ⟨{ f with invFun := v, left_inv := hv, right_inv := RingHom.congr_fun hf },uc,ux⟩

-- The composite out of U is reduction by pointed uniqueness. The other
-- composite fixes the PD variables and coefficients, hence the completion.
private theorem special_exists :
    ∃ e : (E) ≃+* C, (∀ a, e (r(W.U) (b a)) = c (r(T) a)) ∧
      ∀ i, e (r(W.U) (X(i))) = ε(i) := by
  obtain ⟨δ,hd⟩ := bar_delta T
  obtain ⟨δ',hd'⟩ := bar_delta W.U
  have := bar_complete T
  obtain ⟨δC,s,sc,sx,hs,hc,ht⟩ := pd_target (bar_regular T)
    (fun i => r(T) (t(i))) (aug T) (bar_closed T)
    (residue_regular (⟨T,W.point⟩ : ChTest p R) F)
  obtain ⟨u,ud,ui,uc,ux⟩ := W.forward_exists hd hc ht s sc sx hs
  obtain ⟨v,vc,vx⟩ := W.inverse_exists
  have vd := W.inverse_delta hd hd' hc ht v vc vx
  have vi := W.inverse_ideal v vc vx s sc sx
  apply W.equiv_of_inverse u uc ux v vc vx
  apply W.reduce_unique hd'
  · exact fun a => (congrArg v (ud a)).trans (vd.map_delta _)
  · exact fun _ hz => vi (ui hz)
  · intro a
    rw [RingHom.comp_apply,uc,vc]; rfl
  intro i
  rw [RingHom.comp_apply,ux,vx]

/-- Paper: Ch Proposition 1.1.2, pp. 3–4. The classical fibre of the
pointed envelope is the completed divided power polynomial ring. -/
def special : (E) ≃+* C := W.special_exists.choose

theorem special_C (a) : W.special (r(W.U) (b a)) = c (r(T) a) :=
  W.special_exists.choose_spec.1 a

theorem special_X (i) : W.special (r(W.U) (X(i))) = ε(i) :=
  W.special_exists.choose_spec.2 i

end Pointed

end Masullo.ADII.Scholze.PComplete.ChEnvelope
