module

public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Pointed
public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_PD
import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Classical_Imports

/-! # Classical tests and reduction of the q-PD structure -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open Ch ChToric
local instance instPrimeSmallClassical (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "Dp" => AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ)
local notation "qT(" T ")" => qElt p B(T)
local notation "hT(" T ")" => hElt p B(T)
local notation "bar(" T ")" => B(T) ⧸ Ideal.span {hT(T)}

local notation "pI(" l "," A ")" => Ideal.span {((l : ℕ) : A)}
local notation "r(" T ")" => Ideal.Quotient.mk (Ideal.span {hT(T)})

section Reduction
open scoped Pointwise

theorem bar_regular (T : Test p R) : IsRegular (p.val : bar(T)) :=
  ⟨T.pair.special_regular,IsLeftRegular.right_of_commute (fun _ => mul_comm ..)
    T.pair.special_regular⟩

theorem bar_complete (T : Test p R) : IsAdicComplete (pI(p.val,bar(T))) (bar(T)) := by
  have he : IsDerivedComplete (precision T) B(T) := (test_pair T).ringComplete
  have hd := (he.of_le ((Ideal.span_singleton_le_iff_mem _).mpr (precision_p T))).quotSMulTop (hT(T))
  change IsDerivedComplete (pI(p.val,B(T))) (B(T) ⧸ (hT(T) • (⊤ : Submodule B(T) B(T)))) at hd
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top] at hd
  have hs : IsSMulRegular (bar(T)) (p.val : B(T)) := by
    intro x y h
    apply (bar_regular T).left
    simpa only [Nat.cast_smul_eq_nsmul,nsmul_eq_mul] using h
  have hc := (isAdicComplete_iff_isDerivedComplete_and_isHausdorff
    (Submodule.fg_span_singleton _)).mpr ⟨hd,hd.isHausdorff_span_singleton_of_isSMulRegular hs⟩
  have hm := (IsAdicComplete.map_algebraMap_iff (S := bar(T)) _ _).mpr hc
  rw [Ideal.map_span,Set.image_singleton,map_natCast] at hm
  exact hm

/-- Reduction from the classical fibre to the residue ring. -/
@[expose] def aug (T : Test p R) : (bar(T)) →+* B(T) ⧸ T.pair.ideal :=
  Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).mpr T.pair.base_mem)

theorem red_q (T : Test p R) : r(T) (qT(T)) = 1 := by
  rw [← sub_eq_zero, ← map_one r(T), ← map_sub, ← h_eq T, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem bar_closed (T : Test p R) : PowerClosed p.val (RingHom.ker (aug T)) := by
  let := T.pair.delta
  intro z hz
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx : x ∈ T.pair.ideal := Ideal.Quotient.eq_zero_iff_mem.mp hz
  refine ⟨r(T) (QCrys.gamma p.val (qT(T)) x),
    Ideal.Quotient.eq_zero_iff_mem.mpr ((test_pair T).gamma_mem _ hx),?_⟩
  have hx' : x ∈ QCrys.frobeniusPreimageIdeal p.val (qT(T)) := (test_pair T).frobenius hx
  have h := congrArg r(T) (QCrys.pAnalog_mul_gamma hx')
  rw [DeltaRing.frobenius_apply, map_mul, map_add, QCrys.map_qInteger, red_q,
    QCrys.qInteger_one_left, mul_add, map_add, map_pow, map_mul, map_natCast] at h
  exact add_right_cancel h

theorem bar_delta (T : Test p R) :
    ∃ δ : DeltaRing p.val (bar(T)), ∀ x, r(T) (T.pair.delta.delta x) = δ.delta (r(T) x) := by
  let := T.pair.delta
  have hd : DeltaRing.delta p.val (qT(T)) = 0 := (test_pair T).delta_q
  have h : Ideal.span {hT(T)} ≤ RingHom.ker (r(T).comp (DeltaRing.frobenius p.val B(T))) := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,RingHom.comp_apply,h_eq T,
      map_sub,map_one,DeltaRing.frobenius_apply_of_delta_eq_zero hd,map_sub,map_one,
      map_pow,← h_eq T,red_q,one_pow,sub_self]
  let φ := Ideal.Quotient.lift _ _ h
  have hf : DeltaRing.IsFrobeniusLift p.val φ := by
    apply (DeltaRing.isFrobeniusLift_iff_exists φ).mpr
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨r(T) (DeltaRing.delta p.val x),?_⟩
    change r(T) (DeltaRing.frobenius p.val B(T) x) = _
    rw [DeltaRing.frobenius_apply,map_add,map_pow,map_mul,map_natCast]
  let δ := DeltaRing.ofFrobeniusLift (bar_regular T) φ hf
  refine ⟨δ,?_⟩
  have hu : DeltaRing.IsDeltaMap p.val r(T) := by
    apply (DeltaRing.isDeltaMap_iff_comp_frobenius (bar_regular T) _).mpr
    erw [DeltaRing.frobenius_ofFrobeniusLift]
    rfl
  exact hu.map_delta

end Reduction

section Classical
variable {D V : Type} [CommRing D] [CommRing V]

private theorem classical_tor (l : ℕ) (D : Type) [CommRing D] (hp : IsRegular (l : D))
    (I : Ideal D) :
    IsLeftRegular (l : D ⧸ Ideal.span {(1 : D) - 1}) ∧
      finiteCompleteTor D I (ModuleCat.of D (D ⧸ Ideal.span {(1 : D) - 1})) := by
  have ht : Ideal.span {(1 : D) - 1} = ⊥ := Ideal.span_singleton_eq_bot.mpr (sub_self _)
  let e := Submodule.quotEquivOfEqBot _ ht
  have : Module.Flat D (D ⧸ Ideal.span {(1 : D) - 1}) := Module.Flat.of_linearEquiv e
  refine ⟨?_,0,fun N _ n hn => ?_⟩
  · intro x y h
    apply e.injective
    apply hp.left
    change (l : _ ) * x = _ * y at h
    rw [← nsmul_eq_mul,← nsmul_eq_mul] at h
    have he := congrArg e h
    rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at he
    exact he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact isZero_Tor_succ_of_flat _ N k

private theorem complete_kernel (l : ℕ) (g : D →+* V)
    [IsAdicComplete (pI(l,D)) D] [IsAdicComplete (pI(l,V)) V] :
    IsDerivedComplete (pI(l,D)) (RingHom.ker g) := by
  let := g.toAlgebra
  have : IsAdicComplete (pI(l,D)) V := by
    apply (IsAdicComplete.map_algebraMap_iff (S := V) _ _).mp
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
    infer_instance
  exact IsDerivedComplete.of_isAdicComplete.ker IsDerivedComplete.of_isAdicComplete
    (Algebra.linearMap D V)

variable [DeltaRing p.val D]

private def crystal (hp : IsRegular (p.val : D)) [IsAdicComplete (pI(p.val,D)) D] :
    BP.{0} p.val :=
  ⟨PrismCat.of (Prism.crystalline hp IsDerivedComplete.of_isAdicComplete),
    Prism.isBounded_crystalline _ _⟩

private theorem crystal_pair (hp : IsRegular (p.val : D))
    [IsAdicComplete (pI(p.val,D)) D] [IsAdicComplete (pI(p.val,V)) V]
    (g : D →+* V) (hc : PowerClosed p.val (RingHom.ker g)) :
    IsQPD (crystal (p := p) hp) (1 : D) (RingHom.ker g) := by
  have ht := classical_tor p.val D hp (Ideal.span {(p.val : D),QCrys.qInteger 1 p.val})
  have hf : RingHom.ker g ≤ QCrys.frobeniusPreimageIdeal p.val 1 := by
    intro x hx
    obtain ⟨y,_,hy⟩ := hc _ hx
    rw [QCrys.mem_frobeniusPreimageIdeal,QCrys.qInteger_one_left,DeltaRing.frobenius_apply]
    exact dvd_add ⟨y,hy.symm⟩ (dvd_mul_right ..)
  have he : Ideal.span {(p.val : D),QCrys.qInteger 1 p.val} = pI(p.val,D) := by
    rw [QCrys.qInteger_one_left,Set.pair_eq_singleton]
  refine ⟨DeltaRing.delta_one,by erw [sub_self (1 : D)]; exact zero_mem _,?_,?_,?_,?_,hf,?_,ht.1,ht.2⟩
  · erw [QCrys.qInteger_one_left]; exact Prism.crystalline_ideal hp IsDerivedComplete.of_isAdicComplete
  · erw [QCrys.qInteger_one_left]; exact hp
  · erw [he]; exact IsDerivedComplete.of_isAdicComplete (M := D) (I := pI(p.val,D))
  · erw [he]; exact complete_kernel p.val g
  intro x hx
  obtain ⟨y,hy,ey⟩ := hc x hx
  have e : QCrys.gamma p.val 1 x = y :=
    hp.left ((QCrys.natCast_mul_gamma_of_eq_one rfl (hf hx)).trans ey.symm)
  exact e.symm ▸ hy

variable {T : Test p R} {F : ZFrame d R}
variable [IsAdicComplete (pI(p.val,D)) D] [IsAdicComplete (pI(p.val,V)) V]

/-- A classical target for evaluating a relative envelope, with quotient
map g used to specify its ideal. -/
structure Target (T : Test p R) (f : B(T) →+* D) (g : D →+* V) : Prop where
  reg : IsRegular (p.val : D)
  closed : PowerClosed p.val (RingHom.ker g)
  delta : ∀ x, f (T.pair.delta.delta x) = DeltaRing.delta p.val (f x)
  ideal : T.pair.ideal ≤ (RingHom.ker g).comap f
  one : f (qT(T)) = 1

variable {f : B(T) →+* D} {g : D →+* V}

private def Target.test (H : Target T f g) : Test p R :=
  induced T (crystal (p := p) H.reg) (RingHom.ker g) f H.delta H.ideal
    (Ideal.quotientMap _ f H.ideal) (fun _ => rfl) (by
      erw [H.one]
      exact crystal_pair H.reg g H.closed)

private def Target.arrow (H : Target T f g) : T ⟶ H.test :=
  let a : B(T) →ₐ[Dp] B(H.test) := { f with commutes' := fun _ => rfl }
  let s := Ideal.quotientMap _ f H.ideal
  ⟨⟨CommAlgCat.ofHom (X := B(T)) (Y := B(H.test)) a,H.delta,H.ideal,fun _ _ h => congrArg s h⟩,
    fun _ _ h => congrArg s h⟩

local notation "X(" W "," i ")" => Pointed.series W (MvPowerSeries.X i)

/-- Specialization of the universal property to a classical pair. -/
theorem Pointed.classical (W : Pointed T F) (H : Target T f g) (x : Fin d → D)
    (hx : ∀ i, x i ∈ RingHom.ker g)
    (ht : ∀ i, DeltaRing.delta p.val (x i + f (W.presentation.coord i)) = 0) :
    ∃! u : B(W.U) →+* D, (∀ a, u (W.U.pair.delta.delta a) = DeltaRing.delta p.val (u a)) ∧
      W.U.pair.ideal ≤ (RingHom.ker g).comap u ∧ u.comp ρ(W.base) = f ∧
      ∀ i, u (X(W,i)) = x i := by
  let := (f.comp (algebraMap Dp B(T))).toAlgebra
  obtain ⟨k,⟨kd,kc,kx⟩,uniq⟩ := W.evaluate H.test H.arrow x hx ht
  obtain ⟨u,⟨hu,he⟩,unique⟩ := W.universal H.test H.arrow k kd kc (fun i => by rw [kx]; exact hx i)
  have hb : ρ(u).comp ρ(W.base) = ρ(H.arrow) := by rw [← hu]; rfl
  refine ⟨ρ(u),⟨u.hom.map_delta,u.hom.map_ideal,hb,fun i =>
    (RingHom.congr_fun he _).trans (kx i)⟩,?_⟩
  rintro v ⟨vd,vi,vb,vx⟩
  let a := arrowOver (T := (⟨T,W.point⟩ : ChTest p R)) W.base H.arrow v vd vi vb
  have h : ρ(a).comp W.series = k := by
    apply uniq
    refine ⟨fun z => ?_, fun z => ?_, vx⟩
    · rw [RingHom.comp_apply, W.series_delta]
      exact vd _
    rw [RingHom.comp_apply,W.series_C]
    exact RingHom.congr_fun vb z
  have ea : a = u := unique a ⟨arrow_inj vb,h⟩
  exact congrArg (fun w : W.U ⟶ H.test => ρ(w)) ea

end Classical

end Masullo.ADII.Scholze.PComplete.ChEnvelope
