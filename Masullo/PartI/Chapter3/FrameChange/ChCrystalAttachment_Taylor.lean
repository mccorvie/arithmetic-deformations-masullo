module

public import Masullo.PartI.Chapter3.FrameChange.ChEnvelopeUnconditional

/-! # Taylor transport on toric charts of Chatzistamatiou tests

Complete I.3.5.6.2, pp. 110–111. We first evaluate the convergent series
on the self-coproduct, then specialize to arbitrary pairs of legs.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.Ch

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest MixedFrameJets TaylorCrystal
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "χ(" f ")" => ρ(InducedCategory.Hom.hom f)
local instance instPrimeChAttachment (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {p : Nat.Primes} {R : Type} [CommRing R] {d : ℕ} {F : ZFrame d R} {a : Lift p F}

open TauCeti ChRetraction

local notation "qT(" T ")" => qElt p B(T)
local notation "Q" => algebraMap S Ah(R) Polynomial.X
/-- Restrict an arrow of the chart along the original h-adic base. -/
@[expose] def chLeg {T : ChTest p R} (l : a.chTest ⟶ T) : Ah(R) →+* B(T.obj) :=
  χ(l).comp a.includeBase

local notation "leg(" l ")" => chLeg l

section Regular

/-- A Ch test on which p is regular admits direct evaluation of the
ordered Taylor series. The ideal is closed by the residue identification. -/
@[expose, reducible] def regularPD (T : ChTest p R) (hp : IsRegular (p.val : B(T.obj))) : PDTest p.val where
  B := B(T.obj)
  delta := T.obj.pair.delta
  q := qT(T.obj)
  J := T.obj.pair.ideal
  toric := (ChEnvelope.test_pair T.obj).delta_q
  base := (ChEnvelope.h_eq T.obj) ▸ T.obj.pair.base_mem
  complete := by
    have := joint_complete T.obj
    obtain ⟨h₁,k,h₂⟩ := joint_cofinal T.obj
    rw [ChEnvelope.h_eq] at h₁ h₂
    exact IsAdicComplete.of_pow_le_of_pow_le h₂ ((pow_one _).le.trans h₁)
  closed := T.obj.ideal_closed_of_bijective T.property
  preg := hp
  regular := T.obj.pair.regular
  pre := (ChEnvelope.test_pair T.obj).frobenius
  gamma := (ChEnvelope.test_pair T.obj).gamma_mem

variable {T : ChTest p R}

private theorem leg_q (l : a.chTest ⟶ T) : leg(l) Q = qT(T.obj) :=
  (congrArg χ(l) (Lift.inc_q a)).trans (pqc_q l.hom)

private theorem leg_toric (l : a.chTest ⟶ T) (i : Fin d) :
    T.obj.pair.delta.delta (leg(l) (F.lift.t i)) = 0 := by
  rw [chLeg, RingHom.comp_apply, Lift.inc_t a]
  exact (l.hom.hom.map_delta _).symm.trans ((congrArg χ(l) (a.toric i)).trans (map_zero _))

/-- Any two arrows out of the fixed chart agree modulo the test ideal. -/
theorem legEndpoints (hp : IsRegular (p.val : B(T.obj))) (l r : a.chTest ⟶ T) :
    Endpoints (regularPD T hp) F F leg(l) leg(r) := by
  refine ⟨leg_q l, leg_q r, ?_, leg_toric l, leg_toric r⟩
  let f := Ideal.Quotient.mk T.obj.pair.ideal
  have he : f.comp leg(l) = f.comp leg(r) := by
    apply MixedTest.lift_ext ⊥
    · erw [RingHom.comp_apply, leg_q l, ← map_one f, ← map_sub, Ideal.mem_bot,
        Ideal.Quotient.eq_zero_iff_mem]
      exact (regularPD T hp).base
    · exact congrArg f ((leg_q l).trans (leg_q r).symm)
    intro x
    change f (χ(l) (a.includeBase (constIncl R x))) = f (χ(r) (a.includeBase (constIncl R x)))
    rw [Lift.inc_const a]
    exact (l.hom.point _ _ (a.residue _)).symm.trans (r.hom.point _ _ (a.residue _))
  exact fun x => Ideal.Quotient.eq.mp (RingHom.congr_fun he x)

/-- The underlying ring of the self-coproduct is p-torsion-free. -/
theorem ChMixed.prime_regular (P : ChMixed a a) : IsRegular (p.val : B(P.T.obj)) := by
  rw [← map_natCast P.ring.symm]
  exact regular_equiv _ P.E.test.preg

end Regular

section Taylor

/-- Paper: Complete Lemma I.3.5.6.2, p. 111, equation (I.3.5.6.2).
Ordered Taylor transport on the self-coproduct, in direct scalar extensions. -/
@[expose] def chTaylorIso (X : QObj F) (P : ChMixed a a) :
    (extendScalars leg(P.right)).obj X.M ≅ (extendScalars leg(P.left)).obj X.M :=
  (pdTaylorIso (legEndpoints P.prime_regular P.left P.right)).app X

/-- Paper: Complete Lemma I.3.5.6.2, p. 111. Modulo any power of
(p,[p]q), all sufficiently large finite partial sums give the comparison
on a generator. The ordered iterates act on the original module. -/
theorem chTaylorIso_converges (X : QObj F) (P : ChMixed a a) (v : X.M) (n : ℕ) :
    let M := (extendScalars leg(P.left)).obj X.M
    let Γ : (Fin d → ℕ) → B(P.T.obj) := pdTaylorCoeff _ _ _ (legEndpoints P.prime_regular P.left P.right)
    let D := fun ν : Fin d → ℕ =>
      (Finset.univ : Finset (Fin d)).toList.foldr (fun i w => (⇑(X.conn.D i))^[ν i] w) v
    ∃ s : Finset (Fin d → ℕ), ∀ t : Finset (Fin d → ℕ), s ⊆ t →
      (∑ ν ∈ t, Γ ν • gen leg(P.left) X.M (D ν)) ≡
        (chTaylorIso X P).hom (gen leg(P.right) X.M v)
          [SMOD (joint P.T.obj ^ n • (⊤ : Submodule B(P.T.obj) M))] := by
  intro M Γ D
  obtain ⟨k, hk⟩ := (joint_cofinal P.T.obj).2
  rw [ChEnvelope.h_eq] at hk
  have h := pow_le_pow_left' hk n
  rw [← pow_mul] at h
  let c := legEndpoints P.prime_regular P.left P.right
  obtain ⟨s, hs⟩ := testTaylorSum_spec (T := regularPD P.T P.prime_regular)
    (a := leg(P.left)) X c.first Γ v (k * n)
  refine ⟨s, fun t ht => ?_⟩
  have he : (chTaylorIso X P).hom (gen leg(P.right) X.M v) =
      testTaylorSum X (regularPD P.T P.prime_regular) leg(P.left) c.first Γ v :=
    (congrArg (fun f => f (gen leg(P.right) X.M v)) (pdTaylorIso_hom_app c X)).trans
      (pdTaylorTransport_eval c X v)
  rw [he]
  exact SModEq.mono (Submodule.smul_mono h le_rfl) (hs t ht)

/-- Scalar extension preserves both finiteness and projectivity. -/
theorem ch_extended_projective (X : QObj F) {A : Type} [CommRing A] (f : Ah(R) →+* A) :
    Module.Finite A ((extendScalars f).obj X.M) ∧
      Module.Projective A ((extendScalars f).obj X.M) := by
  let := f.toAlgebra
  have := X.finite
  have := X.projective
  exact ⟨inferInstanceAs (Module.Finite A (A ⊗[Ah(R)] X.M)),
    inferInstanceAs (Module.Projective A (A ⊗[Ah(R)] X.M))⟩

/-- Paper: Complete Lemma I.3.5.6.2, pp. 110–111. The module on the toric
lift with the comparison from the right pullback to the left pullback. -/
@[expose] def chTaylorFrame (X : QObj F) (P : ChMixed a a) : ChFrameModule P where
  M := (extendScalars a.includeBase).obj X.M
  finite := (ch_extended_projective X a.includeBase).1
  projective := (ch_extended_projective X a.includeBase).2
  comparison := (through χ(P.right) (a := a.includeBase) rfl X.M) ≪≫
    chTaylorIso X P ≪≫ (through χ(P.left) (a := a.includeBase) rfl X.M).symm

end Taylor

section RelativeEnvelope
open ChToric TauCeti
variable {T U : Test p R}
local notation "P(" T ")" => MvPowerSeries (Fin d) B(T)

-- The δ-structure in a difference presentation agrees with the one on
-- the universal series presenter. First identify the underlying ring map.
private theorem series_id {A : Type} [CommRing A] (f : MvPowerSeries (Fin d) A →+* MvPowerSeries (Fin d) A)
    (hc : f.comp MvPowerSeries.C = MvPowerSeries.C) (hx : ∀ i, f (MvPowerSeries.X i) = MvPowerSeries.X i) :
    f = RingHom.id _ := by
  let P := MvPolynomial (Fin d) A
  let E := MvPowerSeries (Fin d) A
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) A).toRingEquiv
  let g := e.symm.toRingHom
  have hg (x : P) : g (algebraMap P _ x) = (x : E) := by
    have hv : e x = algebraMap P _ x := MvPowerSeries.toAdicCompletion_coe x
    rw [← hv]
    exact e.symm_apply_apply _
  have hf : (f.comp g).comp (algebraMap P _) = g.comp (algebraMap P _) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, hg, MvPolynomial.coe_C]
      exact RingHom.congr_fun hc x
    intro i
    simp only [RingHom.comp_apply, hg, MvPolynomial.coe_X, hx]
  let J := Ideal.span (Set.range (MvPowerSeries.X : Fin d → E))
  have hm : (MvPolynomial.idealOfVars (Fin d) A).map (g.comp (algebraMap P _)) ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    apply Set.range_subset_iff.mpr
    intro i
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, hg, MvPolynomial.coe_X]
    exact Ideal.subset_span ⟨i,rfl⟩
  have he : f.comp g = g := by
    apply AdicCompletion.ringHom_ext (J := J) (MvPolynomial.fg_idealOfVars _ _) _ _ hf
    · rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map, hf]
    · rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map]
  exact RingHom.ext fun z => by
    obtain ⟨w,rfl⟩ := e.symm.surjective z
    exact RingHom.congr_fun he w

private def coordinatesOf (W : GeneralEnvelopeWitness T F) : Coordinates T F :=
  ⟨W.presentation.coord, fun i => (W.presentation.residue i).symm⟩

private theorem presentation_delta (W : GeneralEnvelopeWitness T F) (x : P(T)) :
    (series (coordinatesOf W)).deltaRing.delta x = W.presentation.delta.delta x := by
  let D := W.presentation
  let := T.pair.delta
  let := D.delta
  let K := (precision T).comap (MvPowerSeries.constantCoeff : P(T) →+* B(T))
  have := precision_complete T
  have : IsAdicComplete K P(T) := series_complete d _
  have hc : DeltaRing.IsDeltaMap p.val (MvPowerSeries.C : B(T) →+* P(T)) :=
    ⟨fun z => (D.delta_C z).symm⟩
  have hm : (precision T).map (MvPowerSeries.C : B(T) →+* P(T)) ≤ K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change MvPowerSeries.constantCoeff (MvPowerSeries.C z : P(T)) ∈ precision T
    rwa [MvPowerSeries.constantCoeff_C]
  have hn (i : Fin d) : (MvPowerSeries.X i : P(T)) ∈ K.radical := by
    apply Ideal.le_radical
    change MvPowerSeries.constantCoeff (MvPowerSeries.X i : P(T)) ∈ precision T
    rw [MvPowerSeries.constantCoeff_X]
    exact zero_mem _
  have ht (i) : D.delta.delta (MvPowerSeries.X i + MvPowerSeries.C (D.coord i)) = 0 := by
    rw [add_comm, ← D.difference, D.tau_delta, D.frame.toric, map_zero]
  obtain ⟨f, ⟨hd, hf, hx⟩, _⟩ :=
    series_lift (precision_fg T) (precision_p T) D.coord hc hm _ hn ht
  rw [series_id f hf hx] at hd
  obtain ⟨h⟩ := hd
  exact h x

-- A leg from any specified lift, with the prescribed images of its parameters.
private theorem envelope_leg (a : Lift p F) (W : GeneralEnvelopeWitness T F) :
    ∃ l : a.T ⟶ W.U, ∀ i,
      ρ(l) (ChToric.parameter a i) = W.epsilon i + ρ(W.base) (W.presentation.coord i) := by
  obtain ⟨l,hl,_⟩ := toric_arrow a W.residue
    (fun i => ρ(W.leg) (ChToric.parameter W.presentation.frame i))
    (fun i => (W.leg.point _ _ (parameter_residue _ i).symm).symm)
    (fun i => (W.leg.hom.map_delta _).symm.trans (by rw [parameter_delta, map_zero]))
  refine ⟨l, fun i => ?_⟩
  rw [hl, W.epsilon_eq, sub_add_cancel]
  rfl

private theorem universal_series (W : GeneralEnvelopeWitness T F) :
    (series (coordinatesOf W)).IsEnvelope W.base W.series := by
  let := W.U.pair.delta
  refine ⟨⟨⟨fun x => ?_⟩, RingHom.ext W.series_C, W.series_X⟩, ?_⟩
  · erw [presentation_delta W]
    exact W.series_delta x
  intro Y _ v g hg
  apply W.universal Y v g _ (RingHom.congr_fun hg.2.1) hg.2.2
  intro x
  rw [← presentation_delta W]
  obtain ⟨h⟩ := hg.1
  exact h x

end RelativeEnvelope

/-- A relative envelope with its leg from the prescribed toric chart. -/
structure Cover (a : Lift p F) (T : ChTest p R) where
  W : GeneralEnvelopeWitness T.obj F
  l : a.T ⟶ W.U
  coord : ∀ i, ρ(l) (ChToric.parameter a i) = W.epsilon i + ρ(W.base) (W.presentation.coord i)

namespace Cover

variable {T Y Z : ChTest p R}

/-- The original test with one freely adjoined toric chart. -/
@[expose, reducible] def top (K : Cover a T) : ChTest p R := ⟨K.W.U, K.W.residue⟩

/-- Coefficient inclusion. -/
@[expose, reducible] def base (K : Cover a T) : T ⟶ K.top := ⟨K.W.base⟩

/-- The new chart on the relative envelope. -/
@[expose] def face (K : Cover a T) : a.chTest ⟶ K.top := ⟨K.l⟩

/-- Every relative witness can use the given toric chart. -/
theorem ofWitness (a : Lift p F) (T : ChTest p R) (W : GeneralEnvelopeWitness T.obj F) :
    ∃ K : Cover a T, K.W = W := by
  obtain ⟨l,hl⟩ := envelope_leg a W
  exact ⟨⟨W,l,hl⟩, rfl⟩

/-- The relative envelope, with the prescribed toric chart. -/
def choose (a : Lift p F) (T : ChTest p R) : Cover a T :=
  (ofWitness a T (ChEnvelope.generalEnvelopeWitness T F)).choose

/-- The underlying witness is the general envelope of the original test. -/
theorem choose_witness (a : Lift p F) (T : ChTest p R) :
    (choose a T).W = ChEnvelope.generalEnvelopeWitness T F :=
  (ofWitness a T (ChEnvelope.generalEnvelopeWitness T F)).choose_spec

/-- On pointed tests the two legs exhibit the coproduct. -/
theorem universal (K : Cover a T) (f : T ⟶ Y) (r : a.chTest ⟶ Y) :
    ∃! g : K.top ⟶ Y, K.base ≫ g = f ∧ K.face ≫ g = r := by
  have he := universal_series K.W
  have hc := (ChToric.Presenter.envelope_iff_coproduct (a := a) (w := K.l)
    he.1 K.coord).mp he
  obtain ⟨u,⟨hu,hw⟩,uniq⟩ := hc Y.obj Y.property f.hom r.hom
  exact ⟨⟨u⟩, ⟨InducedCategory.hom_ext hu, InducedCategory.hom_ext hw⟩, fun v hv =>
    InducedCategory.hom_ext (uniq v.hom ⟨congrArg InducedCategory.Hom.hom hv.1,
      congrArg InducedCategory.Hom.hom hv.2⟩)⟩

section Coefficients

variable {A ι : Type} [CommRing A] {I : Ideal A}

/-- The coefficient maps detect zero on the completed free module. -/
theorem completion_zero [IsAdicComplete I A] (fg : I.FG)
    (x : AdicCompletion I (ι →₀ A))
    (hx : ∀ i, ChRetraction.extend I (Finsupp.lapply i) x = 0) : x = 0 := by
  classical
  have := AdicCompletion.isAdicComplete (M := ι →₀ A) fg
  apply IsHausdorff.haus (I := I) inferInstance
  intro n
  obtain ⟨y,hy⟩ := approximate fg x n
  have he (i) : y i ∈ I ^ n := by
    have h := Submodule.smul_top_le_comap_smul_top (I ^ n)
      (ChRetraction.extend I (Finsupp.lapply i)) hy
    rwa [Submodule.mem_comap, map_sub, hx, zero_sub, neg_mem_iff, ChRetraction.extend_of,
      Finsupp.lapply_apply, Ideal.smul_eq_mul, Ideal.mul_top] at h
  have hm : y ∈ I ^ n • (⊤ : Submodule A (ι →₀ A)) := by
    rw [← Finsupp.sum_single y]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← mul_one (y i), ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem_smul (he i) Submodule.mem_top
  rw [SModEq.sub_mem, sub_zero]
  simpa only [sub_add_cancel] using add_mem hy
    (show AdicCompletion.of I _ y ∈ I ^ n • (⊤ : Submodule A (AdicCompletion I (ι →₀ A)))
     from Submodule.smul_top_le_comap_smul_top _ _ hm)

/-- The coefficient projections separate points, so regularity of p
passes to a relative envelope without assuming its ordinary flatness. -/
theorem prime_regular (K : Cover a T) (h : IsRegular (p.val : B(T.obj))) :
    IsRegular (p.val : B(K.top.obj)) := by
  let := ρ(K.W.base).toAlgebra
  have := joint_complete T.obj
  suffices hl : IsLeftRegular (p.val : B(K.W.U)) from
    ⟨hl, IsLeftRegular.right_of_commute (fun _ => mul_comm ..) hl⟩
  intro x y he
  change (p.val : B(K.W.U)) * x = (p.val : B(K.W.U)) * y at he
  have hz : (p.val : B(T.obj)) • (x - y) = 0 := by
    rw [Algebra.smul_def, map_natCast, mul_sub, he, sub_self]
  apply sub_eq_zero.mp
  apply K.W.gammaEquiv.symm.injective
  rw [map_zero]
  apply completion_zero (joint_fg T.obj)
  intro i
  let g : B(K.W.U) →ₗ[B(T.obj)] B(T.obj) :=
    ChRetraction.extend (joint T.obj) (Finsupp.lapply i) ∘ₗ K.W.gammaEquiv.symm.toLinearMap
  have hh := congrArg g hz
  rw [map_smul, map_zero, smul_eq_mul] at hh
  exact h.left (hh.trans (mul_zero _).symm)

end Coefficients

end Cover

section Transport

variable {T U V : ChTest p R} (X : QObj F) (P : ChMixed a a)

/-- Compatibility of the chart map with composition. -/
theorem leg_comp {l : a.chTest ⟶ T} {r : a.chTest ⟶ U}
    (f : T ⟶ U) (e : l ≫ f = r) : χ(f).comp leg(l) = leg(r) := by
  subst r
  rfl

private def pairArrow (l r : a.chTest ⟶ T) := (P.desc l r).choose

private theorem pair_left (l r : a.chTest ⟶ T) :
    P.left ≫ pairArrow P l r = l := (P.desc l r).choose_spec.1

private theorem pair_right (l r : a.chTest ⟶ T) :
    P.right ≫ pairArrow P l r = r := (P.desc l r).choose_spec.2

private theorem pair_comp (l r : a.chTest ⟶ T) (f : T ⟶ U) :
    pairArrow P l r ≫ f = pairArrow P (l ≫ f) (r ≫ f) := by
  apply Limits.BinaryCofan.IsColimit.hom_ext P.coproduct
  · change P.left ≫ _ = P.left ≫ _
    rw [← Category.assoc, pair_left, pair_left]
  · change P.right ≫ _ = P.right ≫ _
    rw [← Category.assoc, pair_right, pair_right]

/-- Paper: Complete Lemma I.3.5.6.2, p. 111. Pull the ordered series on
the self-coproduct back to two legs of any test, allowing p-torsion. -/
def chTransport (l r : a.chTest ⟶ T) :
    (extendScalars leg(r)).obj X.M ≅ (extendScalars leg(l)).obj X.M :=
  TaylorCrystal.evaluate χ(pairArrow P l r) (leg_comp _ (pair_left P l r))
    (leg_comp _ (pair_right P l r)) (chTaylorIso X P)

private theorem transport_gen (l r : a.chTest ⟶ T) (v : X.M) :
    (chTransport X P l r).hom (gen leg(r) X.M v) =
      changeScalars χ(pairArrow P l r) (leg_comp _ (pair_left P l r)) X.M
        ((chTaylorIso X P).hom (gen leg(P.right) X.M v)) :=
  evaluate_gen _ _ _ _ _

/-- On p-torsion-free tests pullback is direct Taylor transport. -/
theorem chTransport_regular (hp : IsRegular (p.val : B(T.obj))) (l r : a.chTest ⟶ T) :
    (chTransport X P l r).hom = pdTaylorTransport _ _ _ (legEndpoints hp l r) X := by
  let f := pairArrow P l r
  let c := legEndpoints P.prime_regular P.left P.right
  let := P.T.obj.pair.delta
  let := T.obj.pair.delta
  have h := pdTaylorIso_pull c (U := regularPD T hp) χ(f) ⟨f.hom.hom.map_delta⟩
    (leg_comp _ (pair_left P l r)) (leg_comp _ (pair_right P l r)) (legEndpoints hp l r)
  rw [← pdTaylorIso_hom_app, ← h]
  refine ExtendScalars.hom_ext fun v => ?_
  exact (transport_gen X P l r v).trans
    (pull_gen χ(f) (leg_comp _ (pair_left P l r)) (leg_comp _ (pair_right P l r))
      (pdTaylorIso c) X v).symm

private theorem change_congr {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {b : A →+* B} {c : A →+* C} {f g : B →+* C} (h : f = g)
    (hf : f.comp b = c) (hg : g.comp b = c) (M : ModuleCat.{0} A) (v : (extendScalars b).obj M) :
    changeScalars f hf M v = changeScalars g hg M v := by subst g; rfl

/-- Naturality on every vector, for an arbitrary map of Ch tests. -/
theorem chTransport_change (l r : a.chTest ⟶ T) (f : T ⟶ U)
    (x : (extendScalars leg(r)).obj X.M) :
    changeScalars χ(f) (leg_comp f (l := l) rfl) X.M ((chTransport X P l r).hom x) =
      (chTransport X P (l ≫ f) (r ≫ f)).hom
        (changeScalars χ(f) (leg_comp f (l := r) rfl) X.M x) := by
  suffices he : (chTransport X P l r).hom ≫ push χ(f) (leg_comp f (l := l) rfl) X.M =
      push χ(f) (leg_comp f (l := r) rfl) X.M ≫
        (restrictScalars χ(f)).map (chTransport X P (l ≫ f) (r ≫ f)).hom from
    congrArg (fun u => u x) he
  refine ExtendScalars.hom_ext fun v => ?_
  change changeScalars χ(f) (leg_comp f (l := l) rfl) X.M
    ((chTransport X P l r).hom (gen leg(r) X.M v)) =
    (chTransport X P (l ≫ f) (r ≫ f)).hom
      (push χ(f) (leg_comp f (l := r) rfl) X.M (gen leg(r) X.M v))
  rw [push_gen, transport_gen, transport_gen]
  have h : (χ(f).comp χ(pairArrow P l r)).comp leg(P.left) = leg(l ≫ f) :=
    leg_comp (pairArrow P l r ≫ f) (l := P.left) (by rw [← Category.assoc, pair_left])
  rw [← changeScalars_comp _ _ _ _ h]
  exact change_congr (congrArg (fun u : P.T ⟶ U => χ(u)) (pair_comp P l r f)) _ _ _ _

private theorem cocycle_down (l m r : a.chTest ⟶ T) (f : T ⟶ U)
    (h : (chTransport X P m r).hom ≫ (chTransport X P l m).hom = (chTransport X P l r).hom) :
    (chTransport X P (m ≫ f) (r ≫ f)).hom ≫ (chTransport X P (l ≫ f) (m ≫ f)).hom =
      (chTransport X P (l ≫ f) (r ≫ f)).hom := by
  refine ExtendScalars.hom_ext fun v => ?_
  have hgen : changeScalars χ(f) (leg_comp f (l := r) rfl) X.M (gen leg(r) X.M v) =
      gen leg(r ≫ f) X.M v := push_gen _ _ _ _
  change ((chTransport X P (m ≫ f) (r ≫ f)).hom ≫ _ ) (gen leg(r ≫ f) X.M v) =
    (chTransport X P (l ≫ f) (r ≫ f)).hom (gen leg(r ≫ f) X.M v)
  rw [ModuleCat.comp_apply, ← hgen, ← chTransport_change, ← chTransport_change,
    ← chTransport_change, ← ModuleCat.comp_apply, h]

/-- Paper: Complete Lemma I.3.5.6.2, p. 111. The triple identity holds
even with p-torsion in the receiving test. Check it on a relative envelope
over the self-coproduct, then specialize along its three legs. -/
theorem chTransport_cocycle (l m r : a.chTest ⟶ T) :
    (chTransport X P m r).hom ≫ (chTransport X P l m).hom = (chTransport X P l r).hom := by
  let K := Cover.choose a P.T
  let L := P.left ≫ K.base
  let M := P.right ≫ K.base
  have hp := K.prime_regular P.prime_regular
  have h : (chTransport X P M K.face).hom ≫ (chTransport X P L M).hom =
      (chTransport X P L K.face).hom := by
    rw [chTransport_regular X P hp, chTransport_regular X P hp, chTransport_regular X P hp]
    exact pdTaylorTransport_cocycle _ _ _ _
  obtain ⟨f, ⟨hf, he⟩, _⟩ := K.universal (pairArrow P l m) r
  have hh := cocycle_down X P L M K.face f h
  dsimp only [L, M] at hh
  rwa [Category.assoc, Category.assoc, hf, pair_left, pair_right, he] at hh

/-- The comparison on coincident legs is the identity. -/
theorem chTransport_diag (l : a.chTest ⟶ T) : (chTransport X P l l).hom = 𝟙 _ := by
  apply (cancel_epi (chTransport X P l l).hom).mp
  rw [chTransport_cocycle, Category.comp_id]

end Transport

namespace Attachment

variable {T U V : ChTest p R} (X : QObj F) (P : ChMixed a a)
/-- Evaluation on the chosen leg. -/
@[expose, reducible] def fibre (l : a.chTest ⟶ T) : ModuleCat.{0} B(T.obj) :=
  (extendScalars (chLeg l)).obj X.M
local notation "M(" l ")" => fibre X l

/-- Restriction between two charts, followed by the change to the chosen
leg on the destination. The map of tests need not preserve that leg. -/
@[expose] def move (l : a.chTest ⟶ T) (r : a.chTest ⟶ U) (f : T ⟶ U) :
    M(l) ⟶ (restrictScalars χ(f)).obj M(r) :=
  push χ(f) (leg_comp f (l := l) rfl) X.M ≫
    (restrictScalars χ(f)).map (chTransport X P r (l ≫ f)).hom

/-- Underlying additive restriction. -/
@[expose] def go (l : a.chTest ⟶ T) (r : a.chTest ⟶ U) (f : T ⟶ U) :
    M(l) →+ M(r) := (move X P l r f).hom.toAddMonoidHom

/-- Restriction is scalar extension followed by Taylor transport. -/
theorem go_apply (l : a.chTest ⟶ T) (r : a.chTest ⟶ U) (f : T ⟶ U) (v : M(l)) :
    go X P l r f v = (chTransport X P r (l ≫ f)).hom
      (changeScalars χ(f) (leg_comp f (l := l) rfl) X.M v) := rfl

/-- Restriction is semilinear over the map of tests. -/
theorem go_smul (l : a.chTest ⟶ T) (r : a.chTest ⟶ U) (f : T ⟶ U) (b : B(T.obj)) (v : M(l)) :
    go X P l r f (b • v) = χ(f) b • go X P l r f v := map_smul (move X P l r f).hom b v

/-- Successive restrictions compose by the triple identity. -/
theorem go_comp (l : a.chTest ⟶ T) (m : a.chTest ⟶ U) (r : a.chTest ⟶ V)
    (f : T ⟶ U) (g : U ⟶ V) (v : M(l)) :
    go X P m r g (go X P l m f v) = go X P l r (f ≫ g) v := by
  rw [go_apply, go_apply, go_apply, chTransport_change, ← ModuleCat.comp_apply,
    chTransport_cocycle]
  exact congrArg (chTransport X P r (l ≫ f ≫ g)).hom
    (changeScalars_comp χ(f) χ(g) (leg_comp f (l := l) rfl) (leg_comp g (l := l ≫ f) rfl)
      (leg_comp (f ≫ g) (l := l) rfl) X.M v).symm

/-- Restriction at an unchanged leg is the identity. -/
theorem go_id (l : a.chTest ⟶ T) (v : M(l)) : go X P l l (𝟙 T) v = v := by
  have he : move X P l l (𝟙 T) = 𝟙 M(l) := by
    refine ExtendScalars.hom_ext fun x => ?_
    change go X P l l (𝟙 T) (gen leg(l) X.M x) = gen leg(l) X.M x
    rw [go_apply, changeScalars, push_gen]
    exact congrArg (fun g => g (gen leg(l) X.M x)) (chTransport_diag X P l)
  exact congrArg (fun g => g v) he

/-- The comparison is an isomorphism after scalar extension. -/
theorem cart (l : a.chTest ⟶ T) (r : a.chTest ⟶ U) (f : T ⟶ U) :
    IsIso (extension χ(f) (M := M(l)) (N := M(r)) (move X P l r f)) := by
  let e := through χ(f) (leg_comp f (l := l) rfl) X.M ≪≫ chTransport X P r (l ≫ f)
  suffices h : extension χ(f) (M := M(l)) (N := M(r)) (move X P l r f) = e.hom from
    h.symm ▸ e.isIso_hom
  refine ExtendScalars.hom_ext fun x => ?_
  refine (extension_gen χ(f) (M := M(l)) (N := M(r)) (move X P l r f) x).trans ?_
  exact congrArg (chTransport X P r (l ≫ f)).hom
    (through_apply χ(f) (leg_comp f (l := l) rfl) X.M x).symm

theorem induct (l : a.chTest ⟶ T) (r : a.chTest ⟶ U) (f : T ⟶ U)
    (Q' : M(r) → Prop) (ha : ∀ x y, Q' x → Q' y → Q' (x + y))
    (hs : ∀ (b : B(U.obj)) (v : M(l)), Q' (b • go X P l r f v)) (v : M(r)) : Q' v := by
  let := χ(f).toAlgebra
  let e := extension χ(f) (M := M(l)) (N := M(r)) (move X P l r f)
  obtain ⟨w,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective e).mp (cart X P l r f)).2 v
  let k : B(U.obj) ⊗[B(T.obj)] M(l) →ₗ[B(U.obj)] M(r) := e.hom
  change Q' (k w)
  induction (show B(U.obj) ⊗[B(T.obj)] M(l) from w) using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy
  | tmul b v =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
    have he : k (gen χ(f) M(l) v) = go X P l r f v :=
      extension_gen χ(f) (M := M(l)) (N := M(r)) (move X P l r f) v
    change Q' (b • k (gen χ(f) M(l) v))
    rw [he]
    exact hs b v

end Attachment

end Masullo.ADII.Scholze.PComplete.Ch
