module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Coproduct
public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Jets
public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Diagonal

/-! # Existence of the mixed comparison object
Complete I.3.5.7.3, p. 113. Both diagonal maps are the restrictions of
the same finite jet evaluation.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.PComplete.Ch

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest MixedFrameJets
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

local instance instPrimeFactChEnvelope (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "χ(" f ")" => ρ(InducedCategory.Hom.hom f)
variable {p : Nat.Primes} {R : Type} [CommRing R]
variable {d e k : ℕ} {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}

local notation "x(" F "," i ")" => ZFrame.x F (MvPolynomial.X i)
local notation "c(" p "," R "," x ")" => PowerSeries.C (algebraMap R Rp(p,R) x)

local notation "cut(" A "," m ")" => AdjoinRoot ((Polynomial.X : Polynomial A) ^ (m : ℕ))
local notation "rat(" p "," R ")" => Localization.Away ((Subtype.val p : ℕ) : Rp(p,R))
local notation "K(" p "," R "," m ")" => cut(rat(p,R),m)
local notation "π(" L "," p "," R "," m ")" => Lift.reduce L (algebraMap Rp(p,R) rat(p,R)) m
local notation "ι(" L "," m ")" => Lift.reduce L (RingHom.id _) m

open TauCeti TaylorCrystal
local notation "qT(" Y ")" => qElt p B(Y)
local notation "Q" => algebraMap S Ah(R) Polynomial.X

local notation "pairEnv(" p "," F "," G ")" =>
  Envelope (Subtype.val p) (fun i ↦ Sigma.snd (frames F G i))

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The mixed double envelope as a
coproduct on the pointed site. Its ambient legs on R and both restrictions
of the ordinary diagonal are specified. -/
structure ChMixed (a : Lift p F) (b : Lift p G) where
  E_mixed : MixedTest F G p.val
  T : ChTest p R
  left : a.chTest ⟶ T
  right : b.chTest ⟶ T
  coproduct : Limits.IsColimit (Limits.BinaryCofan.mk left right)
  ring : B(T.obj) ≃+* (indexedPair E_mixed).test.B
  ideal : T.obj.pair.ideal = (mixedTestChPD E_mixed).J.comap ring.toRingHom
  delta : ∀ r, ring (T.obj.pair.delta.delta r) = (indexedPair E_mixed).test.delta.delta (ring r)
  first : ∀ r, ring (χ(left) (a.chart c(p,R,r))) =
    (indexedPair E_mixed).incl (PowerSeries.C (factor p.val (n := 2) 0 r))
  second : ∀ r, ring (χ(right) (b.chart c(p,R,r))) =
    (indexedPair E_mixed).incl (PowerSeries.C (factor p.val (n := 2) 1 r))
  leg₀ : ∀ m (hm : 1 ≤ m),
    (diagonalMap (T := T.obj) (indexedPair E_mixed) ring m hm).comp χ(left) =
      π(a,p,R,m)
  leg₁ : ∀ m (hm : 1 ≤ m),
    (diagonalMap (T := T.obj) (indexedPair E_mixed) ring m hm).comp χ(right) =
      π(b,p,R,m)

variable {a : Lift p F} {b : Lift p G}

/-- Finite jet presentation on the underlying mixed ring. -/
@[expose] def ChMixed.E (P : ChMixed a b) : pairEnv(p,F,G) := indexedPair P.E_mixed

/-- The original envelope ideal is contained in the site ideal. -/
theorem ChMixed.old_ideal_le (P : ChMixed a b) :
    P.E.test.J.comap P.ring.toRingHom ≤ P.T.obj.pair.ideal := by
  rw [P.ideal]
  exact fun _ hz => mixedTestChPD_le P.E_mixed hz

section Bounds

private theorem Lift.retraction (a : Lift p F) (A : MixedTest F F p.val)
    (g : B(a.T) →+* A.test.B) (hg : g.comp a.includeBase = A.right) :
    (A.toTest (Lift.endpoint a)).comp g = RingHom.id B(a.T) := by
  have he := (A.toTest_spec (Lift.endpoint a)).2.2.2
  apply Lift.ext_map a (Lift.pd a)
  · erw [← Lift.inc_q a,← RingHom.comp_apply,RingHom.comp_assoc,hg,he,Lift.inc_q a]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  erw [RingHom.comp_assoc,hg,he,RingHom.id_comp]

/-- The image of q − 1 vanishes to order m in the integral truncation. -/
theorem Lift.nil (a : Lift p F) (m : ℕ) :
    ((ι(a,m).comp a.includeBase) Q - 1)^m = 0 := by
  rw [RingHom.comp_apply,Lift.inc_q a,← map_one ι(a,m),← map_sub,← Lift.h_eq a,← map_pow,← map_pow]
  change AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map (RingHom.id _)
    (a.chart.symm (a.chart _)))) = 0
  rw [RingEquiv.symm_apply_apply,map_pow,PowerSeries.map_X,AdjoinRoot.mk_eq_zero]
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [PowerSeries.coeff_trunc,ite_eq_left hi,PowerSeries.coeff_X_pow]
  rw [ite_eq_right hi.ne]

/-- On the common base every chart induces the same finite specialization. -/
theorem Lift.same (a : Lift p F) (b : Lift p G) (m : ℕ) :
    (diagonalInclusion p.val R m).comp (ι(a,m).comp a.includeBase) =
      π(b,p,R,m).comp b.includeBase := by
  have he : ι(a,m).comp a.includeBase = ι(b,m).comp b.includeBase := by
    ext1 z
    let w := PowerSeries.map (algebraMap R Rp(p,R)) (constLiftEquiv R z)
    change AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map (RingHom.id _)
      (a.chart.symm (a.chart w)))) = AdjoinRoot.mk _ (PowerSeries.trunc m
        (PowerSeries.map (RingHom.id _) (b.chart.symm (b.chart w))))
    rw [RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
  rw [he,← RingHom.comp_assoc]
  exact congrArg (fun f => RingHom.comp f b.includeBase)
    (b.reduce_change (RingHom.id _) (algebraMap Rp(p,R) rat(p,R)) (le_refl m))

private theorem Lift.nil_rat (a : Lift p F) (m : ℕ) :
    IsNilpotent (π(a,p,R,m) (qT(a.T)) - 1) := by
  have hh := congrArg (diagonalInclusion p.val R m) (Lift.nil a m)
  erw [map_pow,map_sub,map_one,map_zero,← RingHom.comp_apply,Lift.same a a,RingHom.comp_apply,Lift.inc_q a] at hh
  exact ⟨m,hh⟩

/-- A uniformly bounded map to the rational truncation is determined
by its restriction to the base. Apply diagonal uniqueness to the self-pair. -/
theorem Lift.bounded_ext (a : Lift p F) (m : ℕ)
    (f : B(a.T) →+* K(p,R,m)) (hf : f.comp a.includeBase = π(a,p,R,m).comp a.includeBase)
    (hb : ∃ N : ℕ, ∀ z, ∃ y, (p.val : K(p,R,m)) ^ N * f z = diagonalInclusion p.val R m y) :
    f = π(a,p,R,m) := by
  let A := mixedTest F F p.val
  let t := A.toTest (Lift.endpoint a)
  have ht := A.toTest_spec (Lift.endpoint a)
  have he : (π(a,p,R,m).comp t).comp A.left = π(a,p,R,m).comp a.includeBase := by
    erw [RingHom.comp_assoc,ht.2.2.1]
  have h : π(a,p,R,m).comp t = f.comp t := by
    refine diagonal_ext A _ _ ?_ ?_ ?_ ?_ ?_
    · erw [he,RingHom.comp_assoc,ht.2.2.1,hf]
    · erw [RingHom.comp_assoc,RingHom.comp_assoc,ht.2.2.2,hf]
    · erw [← A.endpoints.first,← RingHom.comp_apply,he,RingHom.comp_apply,Lift.inc_q a]
      exact Lift.nil_rat a m
    · refine ⟨0,fun z => ⟨ι(a,m) (t z),?_⟩⟩
      rw [pow_zero,one_mul]
      exact (RingHom.congr_fun (a.reduce_change (RingHom.id _)
        (algebraMap Rp(p,R) rat(p,R)) (le_refl m)) (t z)).symm
    obtain ⟨N,hN⟩ := hb
    exact ⟨N,fun z => hN (t z)⟩
  obtain ⟨g,hg⟩ := Lift.leg a A.test A.right A.endpoints.second
  have hl : t.comp g = RingHom.id B(a.T) := Lift.retraction a A g hg
  exact RingHom.ext fun x => (congrArg f (RingHom.congr_fun hl x).symm).trans
    ((RingHom.congr_fun h.symm (g x)).trans (congrArg π(a,p,R,m) (RingHom.congr_fun hl x)))

/-- On either completed leg the order-zero jet induces the ordinary
rational specialization of the lift. -/
theorem eval_leg (L : Lift p H) (A : MixedTest F G p.val) (i : Fin 2)
    (l : Ah(R) →+* A.test.B) (hl : l Q = A.test.q)
    (hc : ∀ z, (indexedPair A).incl (PowerSeries.C (factor p.val (n := 2) i z)) =
      l (constIncl R z))
    (f : B(L.T) →+* A.test.B) (hf : f.comp L.includeBase = l) (m : ℕ) (hm : 1 ≤ m) :
    ((toDiagonal p.val 2 R m).comp (evaluate (indexedPair A) 0 m hm)).comp f = π(L,p,R,m) := by
  apply Lift.bounded_ext L m
  · erw [RingHom.comp_assoc,hf]
    ext1 z
    refine (indexed_leg A i l hl hc m hm z).trans ?_
    change _ = AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map _
      (L.chart.symm (L.chart _))))
    rw [RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨N,hN⟩ := evaluation_bound (indexedPair A) hm
  exact ⟨N,fun z => hN (f z)⟩

end Bounds

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The mixed envelope is a
coproduct in the full category of thickenings with bijective point,
and ordinary evaluation restricts to the two finite reductions. -/
theorem chMixed_exists (a : Lift p F) (b : Lift p G) : Nonempty (ChMixed a b) := by
  let A := mixedTest F G p.val
  obtain ⟨f,hf⟩ := Lift.leg a A.test A.left A.endpoints.first
  obtain ⟨g,hg⟩ := Lift.leg b A.test A.right A.endpoints.second
  obtain ⟨l,r,hl,hr⟩ := pair_legs a b A f hf g hg
  have hl' : χ(l).comp a.includeBase = A.left := by erw [hl]; exact hf
  have hr' : χ(r).comp b.includeBase = A.right := by erw [hr]; exact hg
  obtain ⟨hcol⟩ := pair_coproduct A f hf l r hl' hr'
  refine ⟨⟨A,pairSite a A f hf,l,r,hcol,RingEquiv.refl _,rfl,fun _ => rfl,?_,?_,?_,?_⟩⟩
  · intro z
    rw [← Lift.inc_const a]
    exact (RingHom.congr_fun hl' _).trans (indexed_first A z).symm
  · intro z
    rw [← Lift.inc_const b]
    exact (RingHom.congr_fun hr' _).trans (indexed_second A z).symm
  · exact eval_leg a A 0 A.left A.endpoints.first (indexed_first A) _ hl'
  exact eval_leg b A 1 A.right A.endpoints.second (indexed_second A) _ hr'

section Uniqueness

local notation "diag(" P "," m "," hm ")" =>
  diagonalMap (T := ObjectProperty.FullSubcategory.obj (ChMixed.T P)) (ChMixed.E P) (ChMixed.ring P) m hm

private theorem ChMixed.base (P : ChMixed a b) : qT(P.T.obj) - 1 ∈ P.T.obj.pair.ideal := by
  have h := P.left.hom.hom.map_ideal a.T.pair.base_mem
  erw [Ideal.mem_comap,← a.parameter,Lift.h_eq a,map_sub,map_one,pqc_q] at h
  exact h

private def ChMixed.asTest (P : ChMixed a b) : PDTest p.val where
  B := B(P.T.obj)
  delta := P.T.obj.pair.delta
  q := qT(P.T.obj)
  J := P.T.obj.pair.ideal
  toric := by
    rw [← pqc_q P.left.hom]
    exact (P.left.hom.hom.map_delta _).symm.trans
      ((congrArg χ(P.left) (Lift.q_delta a)).trans (map_zero _))
  base := P.base
  complete := (complete_over (mixedTestChPD P.E_mixed) P.ring _ P.ideal P.base).1
  closed := (complete_over (mixedTestChPD P.E_mixed) P.ring _ P.ideal P.base).2
  preg := by
    rw [← map_natCast P.ring.symm]
    exact regular_equiv _ P.E.test.preg
  regular := P.T.obj.pair.regular
  pre := by
    let := P.T.obj.pair.delta
    exact P.T.obj.pair.gamma_mem.trans (QCrys.gammaIdeal_le_frobeniusPreimageIdeal _ _)
  gamma := by
    let := P.T.obj.pair.delta
    exact fun _ hz => ((QCrys.mem_gammaIdeal P.T.obj.pair.regular).mp (P.T.obj.pair.gamma_mem hz)).2.2

private theorem ChMixed.ends (P : ChMixed a b) :
    Endpoints P.asTest F G (χ(P.left).comp a.includeBase) (χ(P.right).comp b.includeBase) := by
  have ha : (χ(P.left).comp a.includeBase) Q = qT(P.T.obj) :=
    (congrArg χ(P.left) (Lift.inc_q a)).trans (pqc_q P.left.hom)
  have hb : (χ(P.right).comp b.includeBase) Q = qT(P.T.obj) :=
    (congrArg χ(P.right) (Lift.inc_q b)).trans (pqc_q P.right.hom)
  refine ⟨ha,hb,?_,?_,?_⟩
  · let f := Ideal.Quotient.mk P.T.obj.pair.ideal
    have he : f.comp (χ(P.left).comp a.includeBase) = f.comp (χ(P.right).comp b.includeBase) := by
      apply MixedTest.lift_ext ⊥
      · erw [RingHom.comp_apply,ha,← map_one f,← map_sub,Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
        exact P.base
      · exact congrArg f (ha.trans hb.symm)
      intro x
      change f (χ(P.left) (a.includeBase (constIncl R x))) =
        f (χ(P.right) (b.includeBase (constIncl R x)))
      rw [Lift.inc_const a,Lift.inc_const b]
      exact (P.left.hom.point _ _ (a.residue _)).symm.trans (P.right.hom.point _ _ (b.residue _))
    exact fun x => Ideal.Quotient.eq.mp (RingHom.congr_fun he x)
  · intro i
    change P.T.obj.pair.delta.delta (χ(P.left) (a.includeBase (F.lift.t i))) = 0
    rw [Lift.inc_t a]
    exact (P.left.hom.hom.map_delta _).symm.trans
      ((congrArg χ(P.left) (a.toric i)).trans (map_zero _))
  intro i
  change P.T.obj.pair.delta.delta (χ(P.right) (b.includeBase (G.lift.t i))) = 0
  rw [Lift.inc_t b]
  exact (P.right.hom.hom.map_delta _).symm.trans
    ((congrArg χ(P.right) (b.toric i)).trans (map_zero _))

/-- Factor a pair of maps through the mixed coproduct. -/
theorem ChMixed.desc (P : ChMixed a b) {Y : ChTest p R} (l : a.chTest ⟶ Y) (r : b.chTest ⟶ Y) :
    ∃ u : P.T ⟶ Y, P.left ≫ u = l ∧ P.right ≫ u = r :=
  ⟨P.coproduct.desc (Limits.BinaryCofan.mk l r),
    P.coproduct.fac _ ⟨Limits.WalkingPair.left⟩, P.coproduct.fac _ ⟨Limits.WalkingPair.right⟩⟩

/-- The coproduct in the given witness supplies a section of the map
from a mixed test with the same endpoints. -/
private theorem ChMixed.surjective (P : ChMixed a b) (A : MixedTest F G p.val) :
    Function.Surjective (A.toTest P.ends) := by
  obtain ⟨f,hf⟩ := Lift.leg a A.test A.left A.endpoints.first
  obtain ⟨g,hg⟩ := Lift.leg b A.test A.right A.endpoints.second
  obtain ⟨l,r,hl,hr'⟩ := pair_legs a b A f hf g hg
  have ti := mixedTestChPD_toTest A (U := P.asTest) (u := P.T.obj.point) P.T.property P.ends
  obtain ⟨td,_,tl,tr⟩ := A.toTest_spec P.ends
  have h₁ : (A.toTest P.ends).comp f = χ(P.left) := by
    apply Lift.ext_map a P.asTest
    · erw [← Lift.inc_q a,← RingHom.comp_apply,RingHom.comp_assoc,hf,tl,P.ends.first]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    erw [RingHom.comp_assoc,hf,tl]
    rfl
  have h₂ : (A.toTest P.ends).comp g = χ(P.right) := by
    apply Lift.ext_map b P.asTest
    · erw [← Lift.inc_q b,← RingHom.comp_apply,RingHom.comp_assoc,hg,tr,P.ends.second]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    erw [RingHom.comp_assoc,hg,tr]
    rfl
  obtain ⟨w,hv⟩ := pqc_arrow_over (Y := (pairSite a A f hf).obj) (Z := P.T.obj)
    a l.hom P.left.hom (A.toTest P.ends) td.map_delta ti (by erw [hl]; exact h₁)
  let v : pairSite a A f hf ⟶ P.T := ⟨w⟩
  have hv : χ(v) = A.toTest P.ends := hv
  obtain ⟨u,hu,hu'⟩ := P.desc l r
  have h : u ≫ v = 𝟙 _ := by
    apply Limits.BinaryCofan.IsColimit.hom_ext P.coproduct
    · change P.left ≫ u ≫ v = P.left ≫ 𝟙 _
      rw [← Category.assoc,hu,Category.comp_id]
      apply ch_ext
      change χ(v).comp χ(l) = χ(P.left)
      erw [hv,hl]; exact h₁
    · change P.right ≫ u ≫ v = P.right ≫ 𝟙 _
      rw [← Category.assoc,hu',Category.comp_id]
      apply ch_ext
      change χ(v).comp χ(r) = χ(P.right)
      erw [hv,hr']; exact h₂
  intro x
  refine ⟨χ(u) x,?_⟩
  have hh := congrArg (fun w : P.T ⟶ P.T => χ(w) x) h
  change χ(v) (χ(u) x) = x at hh
  erw [hv] at hh
  exact hh

/-- A bounded map out of a mixed coproduct with the two prescribed
restrictions equals its finite diagonal evaluation. -/
theorem ChMixed.unique (P : ChMixed a b) (m : ℕ) (hm : 1 ≤ m)
    (f : B(P.T.obj) →+* K(p,R,m)) (ha : f.comp χ(P.left) = π(a,p,R,m))
    (hb : f.comp χ(P.right) = π(b,p,R,m))
    (hf : ∃ N : ℕ, ∀ z, ∃ y, (p.val : K(p,R,m)) ^ N * f z = diagonalInclusion p.val R m y) :
    f = diag(P,m,hm) := by
  let A := mixedTest F G p.val
  let t := A.toTest P.ends
  have hs := A.toTest_spec P.ends
  have he : (f.comp t).comp A.left = π(a,p,R,m).comp a.includeBase := by
    erw [RingHom.comp_assoc,hs.2.2.1,← RingHom.comp_assoc,ha]
  suffices h : f.comp t = diag(P,m,hm).comp t by
    exact RingHom.ext fun x => by
      obtain ⟨z,rfl⟩ := P.surjective A x
      exact RingHom.congr_fun h z
  refine diagonal_ext A _ _ ?_ ?_ ?_ ?_ ?_
  · rw [he]
    erw [RingHom.comp_assoc,hs.2.2.1,← P.leg₀ m hm]
    rfl
  · erw [RingHom.comp_assoc,hs.2.2.2,← RingHom.comp_assoc,hb,
      RingHom.comp_assoc,hs.2.2.2,← P.leg₁ m hm]
    rfl
  · erw [← A.endpoints.first,← RingHom.comp_apply,he,RingHom.comp_apply,Lift.inc_q a]
    exact Lift.nil_rat a m
  · obtain ⟨N,hN⟩ := hf
    exact ⟨N,fun z => hN (t z)⟩
  obtain ⟨N,hN⟩ := evaluation_bound P.E hm
  exact ⟨N,fun z => hN (P.ring (t z))⟩

end Uniqueness

end Masullo.ADII.Scholze.PComplete.Ch
