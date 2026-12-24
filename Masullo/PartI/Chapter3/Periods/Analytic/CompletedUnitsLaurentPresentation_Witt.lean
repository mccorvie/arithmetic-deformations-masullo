module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer
public import TauCeti.RingTheory.Perfectoid.Integral.Map
import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Witt_Imports

/-!
# The pointed Witt test over the period pair

Paper: Complete I.3.5.3.1, p. 102, BS Theorem 17.2, pp. 118–119.
The q-PD ideal is the kernel of θ. The prism ideal is its Frobenius translate.
The perfectoid algebra may have zero divisors.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Opposite TauCeti TauCeti.Perfectoid TauCeti.QCrys
open EtaleKummerTower
open scoped nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

/-- Identify the period functor on arrows, by testing on Teichmüller lifts. -/
theorem periodMap_eq_map {l : ℕ} [Fact l.Prime] {A T : Type} [CommRing A] [CommRing T]
    [Fact ¬IsUnit (l : A)] [Fact ¬IsUnit (l : T)] (f : A →+* T) :
    periodMap l f = WittVector.map (PreTilt.map l f) := by
  apply WittVector.ringHom_ext_teichmuller
  intro a
  rw [periodMap_teich, WittVector.map_teichmuller]

theorem periodMap_theta {l : ℕ} [Fact l.Prime] {A T : Type} [CommRing A] [CommRing T]
    [Fact ¬IsUnit (l : A)] [Fact ¬IsUnit (l : T)]
    [IsAdicComplete (Ideal.span {(l : A)}) A] [IsAdicComplete (Ideal.span {(l : T)}) T]
    (f : A →+* T) (x : WittVector l (PreTilt A l)) :
    WittVector.fontaineTheta T l (periodMap l f x) = f (WittVector.fontaineTheta A l x) := by
  rw [periodMap_eq_map, WittVector.theta_natural]

section

private theorem torBound {D : Type} [CommRing D] {x : D} (hx : IsRegular x) (I : Ideal D) :
    finiteCompleteTor D I (ModuleCat.of D (D ⧸ Ideal.span {x})) := by
  let J := Ideal.span {x}
  let e := LinearEquiv.funUnique (Fin 1) D D
  let f := J.mkQ.comp e.toLinearMap
  have hf : Function.Surjective f := J.mkQ_surjective.comp e.surjective
  have h : Submodule.map e.toLinearMap (LinearMap.ker f) = J := by
    rw [show LinearMap.ker f = Submodule.comap e.toLinearMap J by
      rw [show f = J.mkQ.comp e.toLinearMap from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]]
    exact Submodule.map_comap_eq_of_surjective e.surjective _
  let a := LinearEquiv.toSpanSingletonOfInjective x hx.right
  let : Module.Flat D (LinearMap.ker f) :=
    Module.Flat.of_linearEquiv ((e.ofSubmodules _ J h).trans a.symm)
  refine ⟨1, fun N _ n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n from hn)
  exact (isZero_Tor_succ_of_flat (ModuleCat.of D (LinearMap.ker f)) N k).of_iso
    (torShiftIsoApp k (ModuleCat.of D (D ⧸ J)) f hf N)

variable {l : ℕ} [Fact l.Prime] {T : Type} [CommRing T] [Fact ¬IsUnit (l : T)]
  [IsIntegralPerfectoid l T]

local notation "W" => WittVector l (PreTilt T l)
local notation "θ" => WittVector.fontaineTheta T l

private theorem stableTheta (q x : W) (hq : θ q = 1)
    (hr : IsRegular (qInteger q l)) (hp : (l : T) ∈ T⁰)
    (hx : RingHom.ker θ = Ideal.span {x}) (hd : DeltaRing.frobenius l W x = qInteger q l) :
    RingHom.ker θ ≤ gammaIdeal hr (RingHom.ker θ) := by
  have hx₀ : θ x = 0 := RingHom.mem_ker.mp (hx.symm ▸ Ideal.mem_span_singleton_self _)
  have he := congrArg θ hd
  rw [map_qInteger, hq, qInteger_one_left, DeltaRing.frobenius_apply, map_add, map_pow, hx₀,
    zero_pow (Fact.out : l.Prime).ne_zero, zero_add, map_mul, map_natCast] at he
  have hδ : θ (DeltaRing.delta l x) = 1 :=
    (isRegular_iff_mem_nonZeroDivisors.mpr hp).left (he.trans (mul_one _).symm)
  rw [hx]
  apply (span_le_gammaIdeal_iff _).mpr
  intro z hz
  have e : z = x := hz
  subst z
  refine ⟨Ideal.mem_span_singleton_self _, mem_frobeniusPreimageIdeal.mpr ?_, ?_⟩
  · rw [hd]
  · have hg : gamma l q x = 1 - DeltaRing.delta l x :=
      gamma_eq_of_mul_eq hr (by rw [sub_add_cancel, mul_one, hd])
    rw [hg, ← hx, RingHom.mem_ker, map_sub, map_one, hδ, sub_self]

private theorem pRegQuot (x : W) (h : x.coeff 0 ∈ (PreTilt T l)⁰) :
    IsLeftRegular (l : W ⧸ Ideal.span {x}) := by
  have e := WittVector.mk_natCast_mem_nonZeroDivisors x h
  rw [map_natCast] at e
  exact (isRegular_iff_mem_nonZeroDivisors.mpr e).left

private theorem wittPairExists (q x : W) (hq : θ q = 1) (hqδ : DeltaRing.delta l q = 0)
    (hp : (l : T) ∈ T⁰) (hx : RingHom.ker θ = Ideal.span {x})
    (hd : DeltaRing.frobenius l W x = qInteger q l)
    (hdis : DeltaRing.IsDistinguished l (qInteger q l))
    (hμ : IsRegular (q - 1)) (hcμ : (q - 1).coeff 0 ∈ (PreTilt T l)⁰) :
    ∃ (P : Prism l W) (hb : P.IsBounded),
      IsQPD (⟨PrismCat.of P, hb⟩ : BP l) q (RingHom.ker θ) := by
  have hxreg := IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hx
  have hcx : x.coeff 0 ∈ (PreTilt T l)⁰ := by
    apply PreTilt.mem_nonZeroDivisors_of_untilt
    obtain ⟨a,ha⟩ := (IsIntegralPerfectoid.associated_untilt_coeff_zero hx).dvd
    rw [ha] at hp
    exact (mul_mem_nonZeroDivisors.mp hp).1
  rw [frobenius_wittVector] at hd
  have hr : IsRegular (qInteger q l) := by
    rw [← hd, ← WittVector.frobeniusEquiv_apply, isRegular_iff_mem_nonZeroDivisors]
    rw [← MulEquivClass.map_nonZeroDivisors (WittVector.frobeniusEquiv l (PreTilt T l))]
    exact ⟨x, hxreg, rfl⟩
  have he : (qInteger q l).coeff 0 = (x.coeff 0) ^ l := by
    rw [← hd, WittVector.coeff_frobenius_charP]
  let I := Ideal.span {(l : W), qInteger q l}
  have := IsIntegralPerfectoid.isAdicComplete_span_coeff_zero hx
  have : IsAdicComplete I W :=
    WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero (ϖ := x.coeff 0)
      (by rw [WittVector.coeff_p_zero]; exact dvd_zero _) (by
        rw [he]
        exact dvd_pow_self _ (Fact.out : l.Prime).ne_zero)
  have hc : IsDerivedComplete I W := .of_isAdicComplete
  have hj : IsDerivedComplete I (RingHom.ker θ) := by
    rw [hx]
    exact hc.of_linearEquiv (LinearEquiv.toSpanSingletonOfInjective x
      (isRegular_iff_mem_nonZeroDivisors.mpr hxreg).right)
  let P := Prism.ofIsDistinguished hr hdis (by rw [← Ideal.span_insert]; exact hc)
  have hP : P.ideal = Ideal.span {qInteger q l} := Prism.ofIsDistinguished_ideal _ _ _
  have hb : P.IsBounded := P.isBounded_of_isLeftRegular (by
    rw [hP]
    apply pRegQuot
    rw [he]
    exact pow_mem hcx _)
  have hs := stableTheta q x hq hr hp hx (by rw [frobenius_wittVector, hd])
  exact ⟨P, hb, hqδ, RingHom.mem_ker.mpr (by rw [map_sub, hq, map_one, sub_self]), hP,
    hr, hc, hj, hs.trans (gammaIdeal_le_frobeniusPreimageIdeal _ _),
    fun _ h => ((mem_gammaIdeal _).mp (hs h)).2.2, pRegQuot _ hcμ, torBound hμ I⟩

end

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {T : Type} [CommRing T] [Fact ¬IsUnit (p.val : T)] [IsIntegralPerfectoid p.val T]

local notation "l" => p.val
local notation "O" => 𝒪[Cyclo.C c]
local notation "b" => QBase.period c
local notation "W" => WittVector l (PreTilt T l)
local notation "θ" => WittVector.fontaineTheta T l

section

private theorem basePerfectoid : IsIntegralPerfectoid l O := by
  have : IsPerfectoidTateRing l c.C := by
    apply isPerfectoidTateRing_of_isAlgClosed
    rw [← map_natCast (algebraMap ℚ_[l] c.C), norm_algebraMap', Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  exact (Huber.isRingOfIntegralElements_integer c.C).isIntegralPerfectoid

private theorem coeffRegular (a : O →+* T) (hr : (l : T) ∈ T⁰) :
    (periodMap l a (WittVector.teichmuller l c.ε) - 1).coeff 0 ∈ (PreTilt T l)⁰ := by
  rw [periodMap_teich, WittVector.sub_coeff_zero, WittVector.teichmuller_coeff_zero,
    WittVector.one_coeff_zero, ← map_one (PreTilt.map l a), ← map_sub]
  apply PreTilt.mem_nonZeroDivisors_of_untilt
  rw [PreTilt.untilt_natural]
  have h : PreTilt.untilt (c.ε - 1) ≠ 0 := by
    apply PreTilt.untilt_ne_zero_iff.mpr
    intro h
    exact c.roots.2 (by rw [sub_eq_zero.mp h, map_one, map_one])
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ¬ (l : O) ^ n ∣ PreTilt.untilt (c.ε - 1) := by
    by_contra! e
    exact h (IsHausdorff.eq_zero_of_forall_pow_dvd (l : O) e)
  have hd := map_dvd a ((ValuationRing.dvd_total _ _).resolve_right hn)
  rw [map_pow, map_natCast] at hd
  obtain ⟨z,hz⟩ := hd
  have h' := pow_mem hr n
  rw [hz] at h'
  exact (mul_mem_nonZeroDivisors.mp h').1

private theorem pairExists (a : O →+* T) (hr : (l : T) ∈ T⁰) :
    ∃ (P : Prism l W) (hb : P.IsBounded),
      IsQPD (⟨PrismCat.of P, hb⟩ : BP l) (periodMap l a (b).q) (RingHom.ker θ) := by
  have := basePerfectoid c
  let f := periodMap l a
  have hf := isDeltaMap_wittVector f
  have hk : RingHom.ker θ = Ideal.span {f c.ξ} :=
    by
      dsimp only [f]
      rw [periodMap_eq_map]
      exact WittVector.ker_fontaineTheta_eq_span_map a (PeriodPair.kernel (c := c))
  refine wittPairExists (f (WittVector.teichmuller l c.ε)) (f c.ξ) ?_ ?_ hr hk ?_ ?_ ?_ (coeffRegular c a hr)
  · exact (periodMap_theta a (b).q).trans
      ((congrArg a (QBase.reduce_q b)).trans (map_one a))
  · exact (hf.map_delta (WittVector.teichmuller l c.ε)).symm.trans
      ((congrArg f (b).pair.delta_q).trans (map_zero f))
  · rw [← hf.map_frobenius, frobenius_wittVector, Cyclo.ξ,
      ← WittVector.frobeniusEquiv_apply, RingEquiv.apply_symm_apply, map_qInteger]
  · let o : (b).P.obj.prism.Orientation := ⟨qInteger (b).q l, (b).pair.prismIdeal⟩
    rw [← map_qInteger]
    exact o.isDistinguished.map hf
  · rw [isRegular_iff_mem_nonZeroDivisors, ← map_one f, ← map_sub]
    exact regularMu c a hr

end

/-- Paper: BS Theorem 17.2, p. 119. The bounded prism on the Witt vectors
of a p-torsion-free integral perfectoid algebra over the coefficient ring. -/
def wittPrism (a : O →+* T) (hr : (l : T) ∈ T⁰) : Prism l W := (pairExists c a hr).choose

theorem wittBounded (a : O →+* T) (hr : (l : T) ∈ T⁰) : (wittPrism c a hr).IsBounded :=
  (pairExists c a hr).choose_spec.choose

theorem wittQPD (a : O →+* T) (hr : (l : T) ∈ T⁰) :
    IsQPD (⟨PrismCat.of (wittPrism c a hr), wittBounded c a hr⟩ : BP l)
      (periodMap l a (b).q) (RingHom.ker θ) :=
  (pairExists c a hr).choose_spec.choose_spec

/-- The residue of the Witt test is the given perfectoid algebra. -/
def wittResidue (p : Nat.Primes) [Fact p.val.Prime] (T : Type) [CommRing T]
    [Fact ¬IsUnit (p.val : T)] [IsIntegralPerfectoid p.val T] :
    (WittVector p.val (PreTilt T p.val) ⧸ RingHom.ker (WittVector.fontaineTheta T p.val)) ≃+* T :=
  RingHom.quotientKerEquivOfSurjective IsIntegralPerfectoid.surjective_fontaineTheta

theorem wittResidue_mk (x : W) : wittResidue p T (Ideal.Quotient.mk (RingHom.ker θ) x) = θ x :=
  by rfl

/-- Bundle a bounded q-PD prism whose residue is given by a ring epimorphism. -/
@[expose] def testOfResidue {B : QBase p} {A S : Type} [CommRing A] [CommRing S]
    [DeltaRing l A] (P : Prism l A) (hb : P.IsBounded)
    (f : B.P.obj.carrier →+* A) (hf : DeltaRing.IsDeltaMap l f)
    (r : A →+* S) (a : B.V →+* S) (e : (A ⧸ RingHom.ker r) ≃+* S)
    (he : ∀ x, e (Ideal.Quotient.mk (RingHom.ker r) x) = r x)
    (hs : ∀ x, r (f x) = a (B.reduce x))
    (hP : IsQPD (⟨PrismCat.of P, hb⟩ : BP l) (f B.q) (RingHom.ker r)) : QTest B := by
  have hi : Ideal.map f B.P.obj.prism.ideal ≤ P.ideal := by
    have h : P.ideal = Ideal.span {qInteger (f B.q) l} := hP.prismIdeal
    rw [B.pair.prismIdeal, h, Ideal.map_span, Set.image_singleton, map_qInteger]
  let u : B.P ⟶ (⟨PrismCat.of P, hb⟩ : BP l) :=
    ObjectProperty.homMk (Prism.Hom.mk f hf hi)
  exact {
    U := Under.mk u
    J := RingHom.ker r
    pair := hP
    over := by
      change B.H ≤ (RingHom.ker r).comap f
      rw [← B.kernel]
      intro x hx
      exact RingHom.mem_ker.mpr ((hs x).trans ((congrArg a (RingHom.mem_ker.mp hx)).trans
        (map_zero a)))
    scalar := e.symm.toRingHom.comp a
    scalar_reduce := fun x => e.symm_apply_eq.mpr ((he (f x)).trans (hs x)).symm }

/-- The underlying q-test with its period scalars. -/
@[expose] def wittTest (a : O →+* T) (hr : (l : T) ∈ T⁰) : QTest b :=
  testOfResidue (B := b) (A := W) (S := T) (wittPrism c a hr) (wittBounded c a hr)
    (periodMap l a) (isDeltaMap_wittVector (periodMap l a)) θ a (wittResidue p T)
    (wittResidue_mk (p := p) (T := T)) (periodMap_theta («l» := p.val) a) (wittQPD c a hr)

variable {R : smoothZ.FullSubcategory}
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) R)

/-- Point the Witt q-test by a specified map from the completed model. -/
@[expose] def wittPoint (a : O →+* T) (hr : (l : T) ∈ T⁰) (v : Model →+* T)
    (hv : ∀ x, v (algebraMap (QBase.period c).V Model x) = a x) :
    ((qPoints b).obj (op R)).Elements :=
  ((qPoints b).obj (op R)).elementsMk (wittTest c a hr)
    (QTest.overHom (A := (qTarget b).obj R) (B := QTest.residue b (wittTest c a hr))
      ((wittResidue p T).symm.toRingHom.comp v) (fun x => congrArg (wittResidue p T).symm (hv x)))

section

private def testMap {B : QBase p} (X Y : QTest B)
    (f : X.U.right.obj.carrier →+* Y.U.right.obj.carrier)
    (hd : DeltaRing.IsDeltaMap l f)
    (ha : f.comp X.U.hom.hom.toRingHom = Y.U.hom.hom.toRingHom)
    (hJ : X.J ≤ Y.J.comap f) : X ⟶ Y := by
  have hi : X.U.right.obj.prism.ideal.map f ≤ Y.U.right.obj.prism.ideal := by
    rw [X.pair.prismIdeal, Y.pair.prismIdeal, Ideal.map_span, Set.image_singleton,
      map_qInteger, ← RingHom.comp_apply, ha]
  let k : Prism.Hom X.U.right.obj.prism Y.U.right.obj.prism := ⟨f, hd, hi⟩
  refine ⟨Under.homMk (ObjectProperty.homMk k) ?_, hJ⟩
  apply ObjectProperty.hom_ext
  apply Prism.Hom.ext
  exact (Prism.Hom.comp_toRingHom k X.U.hom.hom).trans ha

end

theorem wittPoint_reduce (a : O →+* T) (hr : (l : T) ∈ T⁰) (v : Model →+* T)
    (hv : ∀ x, v (algebraMap (QBase.period c).V Model x) = a x)
    (x : W) (z : Model) :
    Ideal.Quotient.mk (wittPoint c a hr v hv).obj.J x =
      qPointHom b (R := R) (E := (wittTest c a hr)) (wittPoint c a hr v hv).val z ↔
      θ x = v z := by
  change Ideal.Quotient.mk (RingHom.ker θ) x = (wittResidue p T).symm (v z) ↔ _
  rw [RingEquiv.eq_symm_apply, wittResidue_mk]

variable {T' : Type} [CommRing T'] [Fact ¬IsUnit (p.val : T')] [IsIntegralPerfectoid p.val T']

/-- A map over the model induces a morphism of pointed q-PD tests. -/
def wittPointMap (a : O →+* T) (hr : (l : T) ∈ T⁰) (v : Model →+* T)
    (a' : O →+* T') (hr' : (p.val : T') ∈ T'⁰) (v' : Model →+* T')
    (hv : ∀ x, v (algebraMap (QBase.period c).V Model x) = a x)
    (hv' : ∀ x, v' (algebraMap (QBase.period c).V Model x) = a' x)
    (g : T →+* T') (h : ∀ z, g (v z) = v' z) :
    wittPoint c a hr v hv ⟶ wittPoint c a' hr' v' hv' := by
  have he : g.comp a = a' := RingHom.ext fun x => by
    exact (congrArg g (hv x).symm).trans ((h _).trans (hv' x))
  have hs : (periodMap l g).comp (periodMap l a) = periodMap l a' := by
    rw [← periodMap_comp, he]
  have hj : RingHom.ker θ ≤ (RingHom.ker (WittVector.fontaineTheta T' l)).comap (periodMap l g) := by
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, periodMap_theta, RingHom.mem_ker.mp hx, map_zero]
  let k := testMap (wittTest c a hr) (wittTest c a' hr') (periodMap l g)
    (isDeltaMap_wittVector (periodMap l g)) hs hj
  refine ⟨k, ?_⟩
  apply ConcreteCategory.hom_ext
  intro z
  change QTest.modJ b k ((wittResidue p T).symm (v z)) = (wittResidue p T').symm (v' z)
  obtain ⟨x,hx⟩ := IsIntegralPerfectoid.surjective_fontaineTheta (p := l) (v z)
  have hm : (wittResidue p T).symm (v z) = Ideal.Quotient.mk (RingHom.ker θ) x :=
    (wittResidue p T).symm_apply_eq.mpr (hx.symm.trans (wittResidue_mk (p := p) x).symm)
  erw [hm, QTest.modJ_mk]
  apply (wittResidue p T').eq_symm_apply.mpr
  exact (wittResidue_mk (p := p) (periodMap l g x)).trans
    ((periodMap_theta («l» := p.val) g x).trans ((congrArg g hx).trans (h z)))

theorem wittPointMap_apply (a : O →+* T) (hr : (l : T) ∈ T⁰) (v : Model →+* T)
    (a' : O →+* T') (hr' : (p.val : T') ∈ T'⁰) (v' : Model →+* T')
    (hv : ∀ x, v (algebraMap (QBase.period c).V Model x) = a x)
    (hv' : ∀ x, v' (algebraMap (QBase.period c).V Model x) = a' x)
    (g : T →+* T') (h : ∀ z, g (v z) = v' z) (x : W) :
    (wittPointMap c a hr v a' hr' v' hv hv' g h).hom.map.right.hom.toRingHom x =
      periodMap l g x := by rfl

end Masullo.Foundations.PrismaticSite.AOmega
