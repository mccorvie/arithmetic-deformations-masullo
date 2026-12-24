module

public import Masullo.Foundations.PrismaticSite.QCrystallineSite
public import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Tor
public import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope
public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Site
import Masullo.PartI.Chapter3.FrameChange.ChToricSmallEnvelope_Base_Imports

/-! # Relative q-PD bases on Ch tests -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChEnvelope

open CategoryTheory TauCeti Masullo.Foundations.PrismaticSite
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open Ch ChToric
local instance instPrimeSmallBase (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ}
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "π(" T ")" => Ideal.Quotient.mk (QPDTest.ideal (Test.pair T))
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "Dp" => AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ)
local notation "qT(" T ")" => qElt p B(T)
local notation "hT(" T ")" => hElt p B(T)

open Masullo.ADI.Scholze (deltaRingDp deltaRingDp_spec)
open MixedTest

theorem h_eq (T : Test p R) : hT(T) = qT(T) - 1 := by
  rw [hElt, h, map_sub, map_one, map_sub, map_one]
  rfl

section Taylor
local notation "A" => PowerSeries (PadicInt p.val)
local notation "v" => algebraMap (Polynomial ℤ) Dp Polynomial.X

private theorem taylor_delta (e : Dp ≃+* A) (he : e v = 1 + PowerSeries.X) :
    letI := deltaRingDp p
    letI := DeltaRing.qDeRham p.val
    DeltaRing.IsDeltaMap p.val e.toRingHom := by
  let := deltaRingDp p
  let := DeltaRing.qDeRham p.val
  have hv : DeltaRing.frobenius p.val Dp v = v ^ p.val := by
    have hφ := deltaRingDp_spec p v
    rw [frobDp_algebraMap, Polynomial.expand_X, map_pow] at hφ
    rw [DeltaRing.frobenius_apply]
    exact hφ.symm
  have hp : (p.val : A) ≠ 0 := by
    intro hz
    have hz' := congrArg PowerSeries.constantCoeff hz
    rw [map_natCast, map_zero] at hz'
    exact (Nat.cast_ne_zero.mpr p.property.ne_zero) hz'
  have hc := PrismReduction.prism_complete (Prism.qDeRham p.val) Prism.isBounded_qDeRham
  rw [Prism.qDeRham_ideal, ← Ideal.span_insert] at hc
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius (isRegular_iff_ne_zero.mpr hp) _).mpr
  apply pqc_base_ext (p := p) (Ideal.span {(p.val : A),
    QCrys.qInteger (1 + PowerSeries.X) p.val}) (Ideal.subset_span (Set.mem_insert ..))
  · rw [RingHom.comp_apply, RingHom.comp_apply, hv, map_pow, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, he, DeltaRing.frobenius_apply_of_delta_eq_zero
        DeltaRing.delta_one_add_X_qDeRham]
  · rw [RingHom.comp_apply, hv, map_pow, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      he, ← QCrys.qInteger_mul_sub_one]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- The actual bounded prism of the test. -/
@[expose] def prismOfTest (T : Test p R) : BP.{0} p.val :=
  letI := T.pair.delta
  ⟨PrismCat.of T.pair.prism, T.pair.bounded⟩

theorem taylor_over (T : Test p R) :
    ∃ u : taylorPrism p ⟶ prismOfTest T, u.hom.toRingHom (1 + PowerSeries.X) = qT(T) := by
  obtain ⟨e,he,_⟩ := base_identification p
  let := deltaRingDp p
  let := DeltaRing.qDeRham p.val
  let := T.pair.delta
  let f := (algebraMap Dp B(T)).comp e.symm.toRingHom
  have hf : f (1 + PowerSeries.X) = qT(T) := by
    rw [← he, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
    rfl
  have hd : DeltaRing.IsDeltaMap p.val f := by
    refine ⟨fun x => ?_⟩
    obtain ⟨z,rfl⟩ := e.surjective x
    have hz : e (DeltaRing.delta p.val z) = DeltaRing.delta p.val (e z) :=
      (taylor_delta e he).map_delta z
    rw [← hz, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    exact (T.pair.delta_base z).symm
  have hi : Ideal.map f (Prism.qDeRham p.val).ideal ≤ T.pair.prism.ideal := by
    rw [T.pair.prism_ideal, Prism.qDeRham_ideal, Ideal.map_span, Set.image_singleton,
      QCrys.map_qInteger, hf]
  let u : Prism.Hom (Prism.qDeRham p.val) T.pair.prism := ⟨f,hd,hi⟩
  exact ⟨ObjectProperty.homMk u,hf⟩

end Taylor

theorem test_pair (T : Test p R) : IsQPD (prismOfTest T) (qT(T)) T.pair.ideal := by
  let := T.pair.delta
  obtain ⟨u,hu⟩ := taylor_over T
  have hd : DeltaRing.delta p.val (qT(T)) = 0 := by
    rw [← hu]
    exact (u.hom.isDeltaMap.map_delta _).symm.trans
      ((congrArg u.hom.toRingHom (taylor_pair p).delta_q).trans (map_zero _))
  have hc := T.pair.prism.isDerivedComplete
  rw [T.pair.prism_ideal, ← Ideal.span_insert] at hc
  refine ⟨hd, (h_eq T) ▸ T.pair.base_mem, T.pair.prism_ideal, T.pair.regular,
    hc, T.pair.ideal_complete, T.pair.gamma_mem.trans (QCrys.gammaIdeal_le_frobeniusPreimageIdeal _ _),
    fun _ hx => ((QCrys.mem_gammaIdeal _).mp (T.pair.gamma_mem hx)).2.2, ?_, ?_⟩
  · have hs := T.pair.special_regular
    rw [h_eq T] at hs
    exact hs
  · have hs := T.pair.tor_amplitude
    rw [h_eq T] at hs
    exact (finiteCompleteTor_iff _ _).mpr hs

/-- Paper: BS Definition 16.12, p. 111. The relative base of Ch Proposition
1.1.2 with its actual quotient by J as residue algebra. -/
@[expose] def qBaseOfChTest (T : ChTest p R) : QBase p where
  P := prismOfTest T.obj
  ι := (taylor_over T.obj).choose
  q := qT(T.obj)
  parameter := (taylor_over T.obj).choose_spec
  H := T.obj.pair.ideal
  pair := test_pair T.obj
  V := CommRingCat.of (B(T.obj) ⧸ T.obj.pair.ideal)
  reduce := π(T.obj)
  onto := @Ideal.Quotient.mk_surjective B(T.obj) _ T.obj.pair.ideal _
  kernel := show RingHom.ker π(T.obj) = T.obj.pair.ideal from Ideal.mk_ker

theorem residue_complete (T : ChTest p R) :
    IsAdicComplete (Ideal.span {(p.val : (qBaseOfChTest T).V)}) (qBaseOfChTest T).V := by
  let e := RingEquiv.ofBijective T.obj.point T.property
  have hc := (IsAdicComplete.congr_ringEquiv _ e).mpr (complete_p p.val R)
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at hc
  exact hc

theorem residue_regular (T : ChTest p R) (F : ZFrame d R) :
    IsLeftRegular (p.val : (qBaseOfChTest T).V) := by
  change IsLeftRegular (p.val : B(T.obj) ⧸ T.obj.pair.ideal)
  let e := (RingEquiv.ofBijective T.obj.point T.property).symm
  intro x y hxy
  apply e.injective
  have he := congrArg e hxy
  change e ((p.val : B(T.obj) ⧸ T.obj.pair.ideal) * x) = e (p.val * y) at he
  rw [map_mul, map_mul, map_natCast] at he
  exact (regular_p p.val (frame_regular F p.val)).left he

section Relative

variable {T : ChTest p R} {Y : Test p R}

/-- Any arrow out of T gives a test over the corresponding relative base. -/
@[expose] def relativeTest (v : T.obj ⟶ Y) : QTest (qBaseOfChTest T) :=
  letI := T.obj.pair.delta
  letI := Y.pair.delta
  let φ : Prism.Hom T.obj.pair.prism Y.pair.prism :=
    ⟨ρ(v), ⟨v.hom.map_delta⟩, by
      rw [T.obj.pair.prism_ideal, Y.pair.prism_ideal, Ideal.map_span, Set.image_singleton,
        QCrys.map_qInteger, show ρ(v) (qT(T.obj)) = qT(Y) from v.hom.map.hom.commutes _]⟩
  { U := Under.mk (ObjectProperty.homMk (X := (qBaseOfChTest T).P) (Y := prismOfTest Y) φ)
    J := Y.pair.ideal
    pair := by
      change IsQPD (prismOfTest Y) (ρ(v) (qT(T.obj))) _
      rw [show ρ(v) (qT(T.obj)) = qT(Y) from v.hom.map.hom.commutes _]
      exact test_pair Y
    over := v.hom.map_ideal
    scalar := Ideal.quotientMap Y.pair.ideal ρ(v) v.hom.map_ideal
    scalar_reduce _ := rfl }

/-- Transport a q-PD structure over a test along its structure map. -/
@[expose] def induced (X : Test p R) (P : BP.{0} p.val) (J : Ideal P.obj.carrier)
    (f : B(X) →+* P.obj.carrier)
    (fd : ∀ x, f (X.pair.delta.delta x) = DeltaRing.delta p.val (f x))
    (fi : X.pair.ideal ≤ J.comap f)
    (s : (B(X) ⧸ X.pair.ideal) →+* P.obj.carrier ⧸ J)
    (hs : ∀ x, s (π(X) x) = Ideal.Quotient.mk J (f x))
    (hp : IsQPD P (f (qT(X))) J) : Test p R :=
  let u := f.comp (algebraMap Dp B(X))
  letI := u.toAlgebra
  let Z := CommAlgCat.of Dp P.obj.carrier
  let hh : hElt p Z = f (qT(X)) - 1 := by
    change f (hT(X)) = _
    rw [h_eq, map_sub, map_one]
  let he : qElt p Z = f (qT(X)) := rfl
  { pair :=
      { ring := Z
        delta := P.obj.deltaRing
        ideal := J
        prism := P.obj.prism
        prism_ideal := by rw [he]; exact hp.prismIdeal
        bounded := P.property
        delta_base := fun x => (fd _).symm.trans
          (congrArg f (X.pair.delta_base x))
        base_mem := fi X.pair.base_mem
        regular := by rw [he]; exact hp.regular
        gamma_mem := fun _ hx => (QCrys.mem_gammaIdeal _).mpr
          ⟨hx,by rw [he]; exact hp.frobenius hx,by rw [he]; exact hp.gamma_mem _ hx⟩
        ideal_complete := by rw [he]; exact hp.idealComplete
        special_regular := by rw [hh]; exact hp.pRegular
        tor_amplitude := by
          rw [hh, he]
          exact (finiteCompleteTor_iff _ _).mp hp.tor
        point := s.comp X.pair.point
        over_base := fun s => by
          rw [RingHom.comp_apply,X.pair.over_base]
          exact hs _ }
    point := s.comp X.point
    over := fun z => by
      rw [RingHom.comp_apply,X.over]
      exact hs _ }

/-- Forget the relative structure, retaining the entire completed point. -/
@[expose] def fromRelative (E : QTest (qBaseOfChTest T)) : Test p R :=
  let f : B(T.obj) →+* E.U.right.obj.carrier := E.U.hom.hom.toRingHom
  let s : (B(T.obj) ⧸ T.obj.pair.ideal) →+* E.U.right.obj.carrier ⧸ E.J := E.scalar
  induced T.obj E.U.right E.J f (fun x => E.U.hom.hom.isDeltaMap.map_delta x)
    E.over s (fun x => E.scalar_reduce x) E.pair

/-- The relative structure arrow. -/
@[expose] def inclusion (E : QTest (qBaseOfChTest T)) : T.obj ⟶ fromRelative E :=
  let a : B(T.obj) →ₐ[Dp] B(fromRelative E) := { E.U.hom.hom.toRingHom with commutes' := fun _ => rfl }
  ⟨⟨CommAlgCat.ofHom (X := B(T.obj)) (Y := B(fromRelative E)) a,
      fun x => E.U.hom.hom.isDeltaMap.map_delta x, E.over,
      fun _ x h => (congrArg E.scalar h).trans (E.scalar_reduce x)⟩,
    fun _ x h => (congrArg E.scalar h).trans (E.scalar_reduce x)⟩

theorem arrow_inj {X : Test p R} {u v : X ⟶ Y} (h : ρ(u) = ρ(v)) : u = v :=
  Arrow.ext (QPDTest.Hom.ext (CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun h))))

/-- A relative δ-pair map is automatically pointed over the base point. -/
@[expose] def arrowOver {X : Test p R} (s : T.obj ⟶ X) (v : T.obj ⟶ Y)
    (f : B(X) →+* B(Y)) (hd : ∀ z, f (X.pair.delta.delta z) = Y.pair.delta.delta (f z))
    (hi : X.pair.ideal ≤ Y.pair.ideal.comap f) (hb : f.comp ρ(s) = ρ(v)) :
    X ⟶ Y := by
  have ha (z) : f (algebraMap Dp B(X) z) = algebraMap Dp B(Y) z := by
    rw [← s.hom.map.hom.commutes]
    exact (RingHom.congr_fun hb _).trans (v.hom.map.hom.commutes z)
  let a : B(X) →ₐ[Dp] B(Y) := { f with commutes' := ha }
  refine ⟨⟨CommAlgCat.ofHom a,hd,hi,?_⟩,?_⟩
  · intro r x hx
    obtain ⟨z,rfl⟩ := pqc_base_repr r
    rw [X.pair.over_base] at hx
    rw [Y.pair.over_base,← ha]
    apply Ideal.Quotient.eq.mpr
    have he := hi (Ideal.Quotient.eq.mp hx)
    rw [Ideal.mem_comap, map_sub] at he
    exact he
  · intro r x hx
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (T.obj.point r)
    rw [v.point _ _ hy.symm]
    have hxy := (s.point _ _ hy.symm).symm.trans hx
    apply Ideal.Quotient.eq.mpr
    change ρ(v) y - f x ∈ _
    rw [← hb, RingHom.comp_apply, ← map_sub]
    exact hi (Ideal.Quotient.eq.mp hxy)

end Relative

end Masullo.ADII.Scholze.PComplete.ChEnvelope
