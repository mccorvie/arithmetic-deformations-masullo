module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Envelope
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Comparison_Imports

/-! # Finite logarithms and the mixed cocycle
Complete I.3.5.7.3, pp. 113–114. Evaluate the crystal on the enlarged
pair and triple tests. Both directions on the double are restrictions
of actual endomorphisms and the three edges agree on the triple.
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

local instance instPrimeFactChComparison (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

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

variable {a : Lift p F} {b : Lift p G} {c : Lift p H}

variable {X : QObj F}

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Equation (I.3.5.7.1)
gives the two restrictions used in the integral comparison (cₐ)⁻¹ cᵦ. -/
@[expose] def chMixedIso (C : ChCrystal p R) (P : ChMixed a b) :
    (extendScalars χ(P.right)).obj (chValue C b.chTest) ≅
      (extendScalars χ(P.left)).obj (chValue C a.chTest) :=
  (CrystalEvaluation.baseChange (chRings p R) P.right.op.op).app C ≪≫
    ((CrystalEvaluation.baseChange (chRings p R) P.left.op.op).app C).symm

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The evaluation of
(cₐ)⁻¹ cᵦ at s = 0, from the b-evaluation to the a-evaluation. -/
@[expose] def chComparison (C : ChCrystal p R) (P : ChMixed a b) (m : ℕ) (hm : 1 ≤ m) :
    (extendScalars π(b,p,R,m)).obj (chValue C b.chTest) ≅
      (extendScalars π(a,p,R,m)).obj (chValue C a.chTest) :=
  TaylorCrystal.evaluate (diagonalMap (T := P.T.obj) P.E P.ring m hm)
    (P.leg₀ m hm) (P.leg₁ m hm) (chMixedIso C P)

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c1. Mixed diagonal
evaluation induces an isomorphism over Rₚ[1/p][h]/h^m. -/
theorem chComparison_isIso (A : ChAssociated p X) (P : ChMixed A.source b) (m : ℕ) (hm : 1 ≤ m) :
    IsIso (chComparison A.crystal P m hm).hom := by
  exact Iso.isIso_hom _

section ChLogarithms

variable {U : Type} [CommRing U]

local notation "baseChange(" j "," C "," L ")" => (Functor.obj (extendScalars j) (chValue C (Lift.chTest L)) : ModuleCat _)

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Data for computing (I.3.4.1.3)
on the base-changed evaluation. The Jackson operators descend from restriction
on the lift, with the twisted scalar rule on all vectors. LogData records the
inverse identities for the denominators, including the unit log(q)/h. -/
structure ChLogarithm (C : ChCrystal p R) (L : Lift p F) (m : ℕ) (j : B(L.T) →+* U) where
  original : ChOperators C L
  coeff : TaylorCrystal.LogData m U
  parameter : coeff.h = j (L.chart PowerSeries.X)
  scalar : Fin d → (U →+ U)
  D : Fin d → (baseChange(j,C,L) →+ baseChange(j,C,L))
  scalar_base : ∀ i r, scalar i (j r) = j (original.scalar i r)
  generators : ∀ i v, D i (gen j _ v) = gen j _ (original.D i v)
  rule : ∀ i (r : U) v, D i (r • v) = scalar i r • v +
    (r + coeff.h * j (L.chart c(p,R,x(F,i))) * scalar i r) • D i v
  scalar_rule : ∀ i (r s : U), scalar i (r * s) = scalar i r * s +
    (r + coeff.h * j (L.chart c(p,R,x(F,i))) * scalar i r) * scalar i s

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Horizontality for the
finite logarithms in different coordinates. In direction aᵢ one uses
the coefficients ∂bⱼ/∂aᵢ of the change of frame on the b side. -/
@[expose] def ChHorizontal (C : ChCrystal p R) (a : Lift p F) (b : Lift p G)
    (m : ℕ) (j : B(a.T) →+* U) (l : B(b.T) →+* U)
    (f : baseChange(l,C,b) ⟶ baseChange(j,C,a)) : Prop :=
  ∃ (A : ChLogarithm C a m j) (B' : ChLogarithm C b m l), ∀ i v,
    A.coeff.log (j (a.chart c(p,R,x(F,i)))) (A.D i) (f v) =
      ∑ t : Fin e, A.coeff.log (j (a.chart c(p,R,x(F,i)))) (A.scalar i)
        (l (b.chart c(p,R,x(G,t)))) •
          f (B'.coeff.log (l (b.chart c(p,R,x(G,t)))) (B'.D t) v)

end ChLogarithms

section Operators

private theorem Lift.residue_all (a : Lift p F) (x : B(a.T)) :
    a.T.point (PowerSeries.constantCoeff (a.chart.symm x)) = Ideal.Quotient.mk _ x := by
  rw [a.residue,Ideal.Quotient.eq,a.ideal,Ideal.mem_span_singleton,← map_dvd_iff a.chart.symm,
    map_sub,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply,PowerSeries.X_dvd_iff,
    map_sub,PowerSeries.constantCoeff_C,sub_self]

private theorem Lift.shift_inc (a : Lift p F) (i : Fin d) :
    ρ(a.dilation i).comp a.includeBase = a.includeBase.comp (F.lift.shift i).toRingHom := by
  have c := shift_right (Lift.endpoint a) i
  refine Endpoints.eq_of_coordinates (T := (Lift.pd a)) (F := F)
    ⟨(congrArg ρ(a.dilation i) (Lift.inc_q a)).trans (pqc_q _),c.second,?_,?_,c.y⟩ ?_
  · intro z
    have h := Lift.residue_all a (a.includeBase z)
    have he := Ideal.add_mem a.T.pair.ideal
      (Ideal.Quotient.eq.mp (((a.dilation i).point _ _ h).symm.trans h)) (c.agree z)
    erw [sub_add_sub_cancel] at he
    exact he
  · intro j
    change a.T.pair.delta.delta (ρ(a.dilation i) (a.includeBase (F.lift.t j))) = 0
    rw [Lift.inc_t a]
    exact ((a.dilation i).hom.map_delta _).symm.trans
      ((congrArg ρ(a.dilation i) (a.toric j)).trans (map_zero _))
  intro j
  change ρ(a.dilation i) (a.includeBase (F.lift.t j)) = a.includeBase (F.lift.shift i (F.lift.t j))
  rw [Lift.inc_t a,a.scale,F.lift.shift_t]
  split
  · rw [map_mul,Lift.inc_q a,Lift.inc_t a]
  · rw [one_mul,Lift.inc_t a]

private theorem Lift.dilation_comm (a : Lift p F) (i j : Fin d) :
    a.dilation i ≫ a.dilation j = a.dilation j ≫ a.dilation i := by
  apply pqc_ext
  change ρ(a.dilation j).comp ρ(a.dilation i) = ρ(a.dilation i).comp ρ(a.dilation j)
  apply Lift.ext_map a (Lift.pd a)
  · change ρ(a.dilation j) (ρ(a.dilation i) (qT(a.T))) - 1 ∈ _
    rw [pqc_q,pqc_q]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hh (u v : Fin d) :
      (ρ(a.dilation u).comp ρ(a.dilation v)).comp a.includeBase =
      a.includeBase.comp ((F.lift.shift u).toRingHom.comp (F.lift.shift v).toRingHom) := by
    erw [RingHom.comp_assoc,Lift.shift_inc a,← RingHom.comp_assoc,Lift.shift_inc a,RingHom.comp_assoc]
  refine (hh j i).trans (Eq.trans ?_ (hh i j).symm)
  exact congrArg a.includeBase.comp (RingHom.ext fun x => F.lift.shift_commute j i x)

private theorem dilation_comm (a : Lift p F) (i j : Fin d) :
    a.chDilation i ≫ a.chDilation j = a.chDilation j ≫ a.chDilation i :=
  InducedCategory.hom_ext (Lift.dilation_comm a i j)

private theorem ch_q {Y Z : ChTest p R} (u : Y ⟶ Z) : χ(u) (qT(Y.obj)) = qT(Z.obj) :=
  pqc_q u.hom

private def res (C : ChCrystal p R) {Y Z : ChTest p R} (f : Y ⟶ Z) :
    chValue C Y →+ chValue C Z := (C.obj.map f.op.op).hom.toAddMonoidHom

private theorem res_smul (C : ChCrystal p R) {Y Z : ChTest p R} (f : Y ⟶ Z)
    (r : B(Y.obj)) (v : chValue C Y) :
    res C f (r • v) = χ(f) r • res C f v := C.obj.map_smul f.op.op r v

private theorem res_comp (C : ChCrystal p R) {Y Z W : ChTest p R} (f : Y ⟶ Z) (g : Z ⟶ W)
    (v : chValue C Y) : res C g (res C f v) = res C (f ≫ g) v :=
  (C.obj.map_comp_apply f.op.op g.op.op v).symm

private theorem res_id (C : ChCrystal p R) {Y : ChTest p R} (v : chValue C Y) :
    res C (𝟙 Y) v = v := by
  change C.obj.map (𝟙 (op (op Y))) v = _
  exact congrArg (fun g => g v) (C.obj.map_id (op (op Y)))

private theorem pqc_induct (C : ChCrystal p R) {Y Z : ChTest p R} (f : Y ⟶ Z)
    (P : chValue C Z → Prop) (ha : ∀ v w, P v → P w → P (v+w))
    (hs : ∀ (x : B(Z.obj)) (v : chValue C Y), P (x • res C f v)) (v : chValue C Z) : P v := by
  let e : (extendScalars χ(f)).obj (chValue C Y) ≅ chValue C Z :=
    (CrystalEvaluation.baseChange (chRings p R) f.op.op).app C
  obtain ⟨w,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).2 v
  refine gen_induct χ(f) (chValue C Y) (fun x => P (e.hom x)) ?_ ?_ w
  · intro x y hx hy
    rw [map_add]
    exact ha _ _ hx hy
  · intro x v
    rw [map_smul]
    have he : e.hom (gen χ(f) (chValue C Y) v) = res C f v :=
      extension_gen χ(f) (M := chValue C Y) (N := chValue C Z) (C.obj.map f.op.op) v
    rw [he]
    exact hs x v

local notation "step(" a "," i ")" => Lift.chart a PowerSeries.X * Lift.chart a c(p,R,x(F,i))
local notation "adic(" Y ")" => Ideal.span {(p.val : B(Y)),qT(Y)-1}

private theorem Lift.shift_right_comp (a : Lift p F) (A : MixedTest G F p.val)
    (g : B(a.T) →+* A.test.B) (hg : g.comp a.includeBase = A.right) (i : Fin d) :
    (sigma A i).comp g = g.comp ρ(a.dilation i) := by
  apply Lift.ext_map a A.test
  · erw [← Lift.inc_q a,← RingHom.comp_apply,RingHom.comp_assoc,hg,sigma_right]
    rw [(shift_right A.endpoints i).second]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  erw [RingHom.comp_assoc,hg,sigma_right,RingHom.comp_assoc,Lift.shift_inc a,← RingHom.comp_assoc,hg]

/-- Use the two copies of the frame in the mixed test. A shift in the right
copy fixes the left one, and restriction along the diagonal retracts the right leg. -/
private theorem pqc_diagram (a : Lift p F) (i : Fin d) :
    ∃ (Y : ChTest p R) (l r : a.chTest ⟶ Y) (π : Y ⟶ a.chTest) (s : Y ⟶ Y) (δ : B(Y.obj) →+ B(Y.obj)),
      r ≫ π = 𝟙 _ ∧ l ≫ s = l ∧ r ≫ s = a.chDilation i ≫ r ∧
      IsRegular (χ(r) step(a,i)) ∧
      (∀ z, χ(r) step(a,i) * δ z = χ(s) z - z) ∧
      (∀ z, ∃ n : ℕ, ∀ k ≥ n, δ^[k] z ∈ adic(Y.obj)) := by
  let A := mixedTest F F p.val
  obtain ⟨f,hf⟩ := Lift.leg a A.test A.left A.endpoints.first
  obtain ⟨g,hg⟩ := Lift.leg a A.test A.right A.endpoints.second
  have hq := (pqc_delta_leg a A.test A.left A.endpoints.first A.endpoints.x f hf).2.2
  let Y := pairSite a A f hf
  obtain ⟨l,r,hl,hr'⟩ := pair_legs a a A f hf g hg
  have hl' : χ(l).comp a.includeBase = A.left := by erw [hl]; exact hf
  have hr'' : χ(r).comp a.includeBase = A.right := by erw [hr']; exact hg
  obtain ⟨hc⟩ := pair_coproduct A f hf l r hl' hr''
  let π := hc.desc (Limits.BinaryCofan.mk (𝟙 a.chTest) (𝟙 a.chTest))
  have hπ : r ≫ π = 𝟙 a.chTest := hc.fac _ ⟨Limits.WalkingPair.right⟩
  have hs : (sigma A i).comp f = f := by
    apply Lift.ext_map a A.test
    · rw [RingHom.comp_apply,hq,sigma_q]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [RingHom.comp_assoc,hf,sigma_left]
  obtain ⟨w,hw⟩ := pqc_arrow_over (Y := Y.obj) (Z := Y.obj) a l.hom l.hom
    (sigma A i) (sigma_delta A i).map_delta (mixedTestChPD_sigma A i) (by erw [hl]; exact hs)
  let s : Y ⟶ Y := ⟨w⟩
  have hs' : χ(s) = sigma A i := hw
  refine ⟨Y,l,r,π,s,pairD A i,hπ,ch_ext ?_,ch_ext ?_,?_⟩
  · change χ(s).comp χ(l) = χ(l)
    erw [hs',hl]; exact hs
  · change χ(s).comp χ(r) = χ(r).comp χ(a.chDilation i)
    erw [hs',hr']
    exact Lift.shift_right_comp a A g hg i
  have hu : g step(a,i) = (A.test.q-1) * A.right (F.lift.t i) := by
    erw [map_mul,← Lift.inc_t a,← RingHom.comp_apply,hg,Lift.h_eq a,map_sub,map_one,← Lift.inc_q a,
      ← RingHom.comp_apply,hg,A.endpoints.second]
  erw [hr',hu]
  refine ⟨(right_coordinate A i).1,fun z => ?_,fun z => ?_⟩
  · erw [hs']; exact pairD_spec A i z
  · obtain ⟨n,hn⟩ := pairD_eventually A i 1 z
    rw [pow_one] at hn
    have he : qT(Y.obj) = A.test.q := hq
    rw [he]
    exact ⟨n,hn⟩

private theorem pqc_reg (C : ChCrystal p R) (Y : ChTest p R) {z : B(Y.obj)} (hz : IsRegular z) :
    IsSMulRegular (chValue C Y) z := by
  have : Module.Projective B(Y.obj) (chValue C Y) := (C.property.2 (op (op Y))).2
  exact Module.Flat.isSMulRegular_of_isRegular hz

/-- Cartesian base change along the fixed leg gives generators on which only
the scalar coefficient moves. Regularity makes division on the module unique. -/
private theorem pqc_pair_op (C : ChCrystal p R) {Z Y : ChTest p R} (l : Z ⟶ Y)
    (s : Y ⟶ Y) (δ : B(Y.obj) →+ B(Y.obj)) (z : B(Y.obj)) (hl : l ≫ s = l)
    (hr : IsRegular z) (hd : ∀ x, z * δ x = χ(s) x - x)
    (hn : ∀ x, ∃ n : ℕ, ∀ k ≥ n, δ^[k] x ∈ adic(Y.obj)) :
    ∃ D : chValue C Y →+ chValue C Y, (∀ v, z • D v = res C s v - v) ∧
      (∀ v, ∃ n : ℕ, ∀ k ≥ n, D^[k] v ∈ adic(Y.obj) • (⊤ : Submodule B(Y.obj) (chValue C Y))) := by
  have reg := pqc_reg C Y hr
  have hgen (x : B(Y.obj)) (v : chValue C Z) :
      res C s (x • res C l v) - x • res C l v = z • (δ x • res C l v) := by
    rw [res_smul,res_comp,hl,← mul_smul,hd,sub_smul]
  have hb (v : chValue C Y) : ∃ w, res C s v - v = z • w := by
    refine pqc_induct C l (fun v => ∃ w, res C s v - v = z • w) ?_
      (fun x v => ⟨_,hgen x v⟩) v
    rintro v w ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,add_sub_add_comm,ha,hb,smul_add]⟩
  choose u hu using hb
  let D : chValue C Y →+ chValue C Y :=
    { toFun := u
      map_zero' := reg (show z • u 0 = z • (0 : chValue C Y) by rw [← hu,map_zero,sub_self,smul_zero])
      map_add' v w := reg (show z • u (v+w) = z • (u v + u w) by
        rw [smul_add,← hu,← hu,← hu,map_add,add_sub_add_comm]) }
  have hg (x : B(Y.obj)) (v : chValue C Z) (n : ℕ) :
      D^[n] (x • res C l v) = δ^[n] x • res C l v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      exact reg ((hu _).symm.trans (hgen _ _))
  let P := adic(Y.obj) • (⊤ : Submodule B(Y.obj) (chValue C Y))
  refine ⟨D,fun v => (hu v).symm,pqc_induct C l
    (fun v => ∃ n : ℕ, ∀ k ≥ n, D^[k] v ∈ P) ?_ ?_⟩
  · rintro v w ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,fun k hk => ?_⟩
    rw [iterate_map_add]
    exact P.add_mem (ha k (le_of_max_le_left hk)) (hb k (le_of_max_le_right hk))
  intro x v
  obtain ⟨n,h⟩ := hn x
  refine ⟨n,fun k hk => ?_⟩
  rw [hg]
  exact Submodule.smul_mem_smul (h k hk) Submodule.mem_top

private theorem pqc_hom_comp {Y Z W : ChTest p R} (f : Y ⟶ Z) (g : Z ⟶ W) (z : B(Y.obj)) :
    χ(g) (χ(f) z) = χ(f ≫ g) z := rfl

private theorem pqc_res_mem (C : ChCrystal p R) {Y Z : ChTest p R} (f : Y ⟶ Z)
    (x : chValue C Y) (hx : x ∈ adic(Y.obj) • (⊤ : Submodule B(Y.obj) (chValue C Y))) :
    res C f x ∈ adic(Z.obj) • (⊤ : Submodule B(Z.obj) (chValue C Z)) := by
  refine Submodule.smul_induction_on hx (fun r hr v _ => ?_) (fun x y hx hy => ?_)
  · have hm := Ideal.mem_map_of_mem χ(f) hr
    rw [Ideal.map_span,Set.image_pair,map_natCast,map_sub,map_one,ch_q] at hm
    rw [res_smul]
    exact Submodule.smul_mem_smul hm Submodule.mem_top
  · rw [map_add]; exact add_mem hx hy

private theorem pqc_operator (C : ChCrystal p R) (a : Lift p F) (i : Fin d) :
    ∃ (d : B(a.T) →+ B(a.T)) (D : chValue C a.chTest →+ chValue C a.chTest),
      IsRegular step(a,i) ∧
      (∀ x, step(a,i) * d x = ρ(a.dilation i) x - x) ∧
      (∀ v, step(a,i) • D v = res C (a.chDilation i) v - v) ∧
      (∀ v, ∃ n : ℕ, ∀ k ≥ n, D^[k] v ∈ adic(a.T) • (⊤ : Submodule B(a.T) (chValue C a.chTest))) := by
  obtain ⟨Y,l,r,π,s,δ,hπ,hl,hs,hr,hd,hn⟩ := pqc_diagram a i
  obtain ⟨E,he,hm⟩ := pqc_pair_op C l s δ _ hl hr hd hn
  have hpr (x : B(a.T)) : χ(π) (χ(r) x) = x := by rw [pqc_hom_comp,hπ]; rfl
  have hvr (v : chValue C a.chTest) : res C π (res C r v) = v := by rw [res_comp,hπ,res_id]
  let D := (res C π).comp (E.comp (res C r))
  have hdv (v) : step(a,i) • D v = res C (a.chDilation i) v - v := by
    have h := congrArg (res C π) (he (res C r v))
    rw [res_smul,hpr,map_sub,res_comp C r,hs,← res_comp,hvr,hvr] at h
    exact h
  have hi (v) (k : ℕ) : res C r (D^[k] v) = E^[k] (res C r v) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      apply pqc_reg C Y hr
      dsimp only
      rw [he,← res_smul,hdv,map_sub,res_comp,res_comp,hs]
  refine ⟨χ(π).toAddMonoidHom.comp (δ.comp χ(r).toAddMonoidHom),D,?_,?_,hdv,?_⟩
  · apply isLeftRegular_iff_isRegular.mp
    intro x y h
    have h' := congrArg χ(r) h
    dsimp only at h'
    rw [map_mul,map_mul χ(r) _ y] at h'
    exact Function.LeftInverse.injective hpr (hr.left h')
  · intro x
    have h := congrArg χ(π) (hd (χ(r) x))
    rw [map_mul,hpr,map_sub,pqc_hom_comp r,hs,← pqc_hom_comp,hpr,hpr] at h
    exact h
  intro v
  obtain ⟨n,h⟩ := hm (res C r v)
  refine ⟨n,fun k hk => ?_⟩
  have hx := pqc_res_mem C π _ (h k hk)
  rwa [← hi,hvr] at hx

private theorem Lift.fixes (a : Lift p F) {i j : Fin d} (hij : i ≠ j) :
    ρ(a.dilation i) step(a,j) = step(a,j) := by
  erw [map_mul,Lift.h_eq a,map_sub,map_one,pqc_q,a.scale,ite_eq_right hij.symm,one_mul]

private theorem fix_ch (a : Lift p F) {i j : Fin d} (hij : i ≠ j) :
    χ(a.chDilation i) step(a,j) = step(a,j) := Lift.fixes a hij

private theorem pqc_ops (C : ChCrystal p R) (a : Lift p F) :
    ∃ D : ChOperators C a, (∀ i, IsRegular step(a,i)) ∧
      (∀ i v, ∃ n : ℕ, ∀ k ≥ n, (D.D i)^[k] v ∈
        adic(a.T) • (⊤ : Submodule B(a.T) (chValue C a.chTest))) := by
  choose δ D hr hδ hd hn using pqc_operator C a
  have hreg (i) : IsSMulRegular (chValue C a.chTest) step(a,i) := pqc_reg C a.chTest (hr i)
  have hcomm (i j : Fin d) (hij : i ≠ j) (v : chValue C a.chTest) :
      step(a,j) • step(a,i) • D i (D j v) =
      (res C (a.chDilation j ≫ a.chDilation i) v - res C (a.chDilation i) v) -
      (res C (a.chDilation j) v - v) := by
    rw [hd,smul_sub,← fix_ch a hij,← res_smul,fix_ch a hij,hd,map_sub,res_comp]
  refine ⟨⟨δ,D,?_,?_,?_,?_⟩,hr,hn⟩
  · intro i r
    rw [hδ,add_comm,sub_add_cancel]
  · intro i v
    rw [hd,add_comm,sub_add_cancel]
    rfl
  · intro i r v
    apply hreg i
    dsimp only
    rw [hd,res_smul,smul_add,← mul_smul,hδ,sub_smul,smul_comm step(a,i),hd,smul_sub]
    abel_nf
    exact add_comm _ _
  intro i j v
  by_cases hij : i = j
  · rw [hij]
  apply hreg j
  apply hreg i
  dsimp only
  rw [smul_comm step(a,i) _ (D i _),hcomm i j hij,hcomm j i (Ne.symm hij),dilation_comm a i j,sub_sub_sub_comm]

private theorem pqc_partial {C : ChCrystal p R} {a : Lift p F} (D : ChOperators C a)
    (hr : ∀ i, IsRegular step(a,i)) (j : Fin d) (x : Ah(R)) : D.scalar j (a.includeBase x) =
      a.includeBase (F.lift.partialOp j x) := by
  apply (hr j).left
  dsimp only
  have h := congrArg a.includeBase (F.lift.partial_difference j x)
  rw [map_mul,map_mul,Lift.inc_h a,Lift.inc_t a,map_sub] at h
  have he : ρ(a.dilation j) (a.includeBase x) = a.includeBase (F.lift.shift j x) :=
    RingHom.congr_fun (Lift.shift_inc a j) x
  rw [D.quotient] at he
  rw [h,← he,add_sub_cancel_left]

end Operators

section Triple

local notation "diag(" P "," m "," hm ")" =>
  diagonalMap (T := ObjectProperty.FullSubcategory.obj (ChMixed.T P)) (ChMixed.E P) (ChMixed.ring P) m hm

-- Transport the endpoint congruences along the actual face maps of the triple.
private theorem triple_face {n : ℕ} {K' : ZFrame n R}
    (E : MixedTriple F G H p.val) {x y : Ah(R) →+* E.test.B}
    (h : Endpoints E.test F K' x y) : Endpoints (mixedTripleChPD E) F K' x y := by
  let A := mixedTest F K' p.val
  have hi := mixedTestChPD_toTriple A E h
  refine ⟨h.first,h.second,fun z => ?_,h.x,h.y⟩
  have he := hi (mixedTestChPD_le A (A.endpoints.agree z))
  change A.toTest h (A.left z - A.right z) ∈ (mixedTripleChPD E).J at he
  obtain ⟨_,_,hl,hr⟩ := A.toTest_spec h
  rw [map_sub,← RingHom.comp_apply,hl,← RingHom.comp_apply,hr] at he
  exact he

/-- Use one test for all three lifts. The common denominator bound extends
the diagonal identities from the constant lifts to their completions. -/
private theorem pqc_triple (a : Lift p F) (b : Lift p G) (c : Lift p H) (m : ℕ) :
    ∃ (Y : ChTest p R) (l : a.chTest ⟶ Y) (u : b.chTest ⟶ Y) (r : c.chTest ⟶ Y) (t : B(Y.obj) →+* K(p,R,m)),
      t.comp χ(l) = π(a,p,R,m) ∧ t.comp χ(u) = π(b,p,R,m) ∧ t.comp χ(r) = π(c,p,R,m) ∧
      ∃ N : ℕ, ∀ z, ∃ y, (p.val : K(p,R,m)) ^ N * t z = diagonalInclusion p.val R m y := by
  let E := mixedTriple F G H p.val
  obtain ⟨f,hf⟩ := Lift.leg a E.test E.left E.ab.first
  obtain ⟨g,hg⟩ := Lift.leg b E.test E.middle E.ab.second
  obtain ⟨j,hj⟩ := Lift.leg c E.test E.right E.bc.second
  obtain ⟨hd,hi,hq⟩ := pqc_delta_leg a E.test E.left E.ab.first E.ab.x f hf
  let hr := triple_regular (mixedTest G H p.val) E
  have hj' : a.T.pair.ideal ≤ (mixedTripleChPD E).J.comap f :=
    fun _ hz => mixedTripleChPD_le E (hi hz)
  let Y := pqc_site a (mixedTripleChPD E) hr f hd hj' hq
  obtain ⟨l,hl⟩ := pqc_leg_arrow a (mixedTripleChPD E) hr f hd hj' hq
  obtain ⟨u,hu⟩ := pqc_other a b (mixedTripleChPD E) hr f hd hj' hq g
    (by erw [hf,hg]; exact triple_face E E.ab)
  obtain ⟨r,hr'⟩ := pqc_other a c (mixedTripleChPD E) hr f hd hj' hq j
    (by erw [hf,hj]; exact triple_face E E.ac)
  have hy : Function.Bijective Y.point := by
    apply mixedTripleChPD_point_bijective_of_const E
    intro x
    refine (l.point _ _ (a.residue _)).trans ?_
    apply congrArg (Ideal.Quotient.mk (mixedTripleChPD E).J)
    exact (RingHom.congr_fun hl _).trans ((congrArg f (Lift.inc_const a x).symm).trans (RingHom.congr_fun hf _))
  obtain ⟨t,ht,ht',ht'',N,hN⟩ := joint_diagonal E _ (Lift.nil a m)
  refine ⟨⟨Y,hy⟩,⟨l⟩,⟨u⟩,⟨r⟩,t,?_,?_,?_,N,hN⟩
  · apply Lift.bounded_ext a m
    · erw [RingHom.comp_assoc,hl,hf,ht]
      exact Lift.same a a m
    exact ⟨N,fun z => hN (ρ(l) z)⟩
  · apply Lift.bounded_ext b m
    · erw [RingHom.comp_assoc,hu,hg,ht']
      exact Lift.same a b m
    exact ⟨N,fun z => hN (ρ(u) z)⟩
  · apply Lift.bounded_ext c m
    · erw [RingHom.comp_assoc,hr',hj,ht'']
      exact Lift.same a c m
    exact ⟨N,fun z => hN (ρ(r) z)⟩

section Compare

variable {W : Type} [CommRing W] {Y Z T : ChTest p R}

private def pqc_bc (C : ChCrystal p R) (l : T ⟶ Y) :
    (extendScalars χ(l)).obj (chValue C T) ≅ chValue C Y :=
  (CrystalEvaluation.baseChange (chRings p R) l.op.op).app C

private theorem pqc_bc_gen (C : ChCrystal p R) (l : T ⟶ Y) (v : chValue C T) :
    (pqc_bc C l).hom (gen χ(l) _ v) = res C l v :=
  extension_gen χ(l) (M := chValue C T) (N := chValue C Y) (C.obj.map l.op.op) v

private def pqc_at (C : ChCrystal p R) (l : T ⟶ Y) (t : B(Y.obj) →+* W) {j : B(T.obj) →+* W}
    (h : t.comp χ(l) = j) :
    (extendScalars j).obj (chValue C T) ≅ (extendScalars t).obj (chValue C Y) :=
  (through t h (chValue C T)).symm ≪≫ (extendScalars t).mapIso (pqc_bc C l)

private theorem pqc_at_gen (C : ChCrystal p R) (l : T ⟶ Y) (t : B(Y.obj) →+* W) {j : B(T.obj) →+* W}
    (h : t.comp χ(l) = j) (x : chValue C T) :
    (pqc_at C l t h).hom (gen j _ x) = gen t _ (res C l x) := by
  have he : (through t h (chValue C T)).inv (gen j _ x) = gen t _ (gen χ(l) _ x) := by
    rw [← through_gen t h _ x,Iso.hom_inv_id_apply]
  change (extendScalars t).map (pqc_bc C l).hom ((through t h (chValue C T)).inv _) = _
  rw [he,← pqc_bc_gen C l x]
  rfl

private theorem pqc_at_change (C : ChCrystal p R) (l : T ⟶ Y) (u : Y ⟶ Z) (k : T ⟶ Z)
    (hk : l ≫ u = k) (s : B(Y.obj) →+* W) (t : B(Z.obj) →+* W) (hs : t.comp χ(u) = s)
    {j : B(T.obj) →+* W} (h : t.comp χ(k) = j) (hl : s.comp χ(l) = j)
    (v : (extendScalars χ(l)).obj (chValue C T)) :
    (pqc_at C k t h).hom (moved χ(l) s hl _ v) =
      gen t _ (res C u ((pqc_bc C l).hom v)) := by
  refine gen_induct χ(l) (chValue C T) (fun v =>
    (pqc_at C k t h).hom (moved χ(l) s hl _ v) =
      gen t _ (res C u ((pqc_bc C l).hom v))) ?_ ?_ v
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add,map_add]
    exact (map_add ((extendRestrictScalarsAdj t).unit.app (chValue C Z)).hom _ _).symm
  intro b v
  rw [moved_scalar,moved_gen,map_smul,pqc_at_gen,map_smul,pqc_bc_gen,res_smul,
    res_comp,hk,gen_scalar,← RingHom.comp_apply,hs]

end Compare

private theorem pqc_triangle (C : ChCrystal p R) (P : ChMixed a b) (m : ℕ) (hm : 1 ≤ m)
    {Y : ChTest p R} (l : a.chTest ⟶ Y) (r : b.chTest ⟶ Y) (t : B(Y.obj) →+* K(p,R,m))
    (hl : t.comp χ(l) = π(a,p,R,m)) (hr : t.comp χ(r) = π(b,p,R,m))
    (ht : ∃ N : ℕ, ∀ z, ∃ y, (p.val : K(p,R,m)) ^ N * t z = diagonalInclusion p.val R m y) :
    (chComparison C P m hm).hom ≫ (pqc_at C l t hl).hom = (pqc_at C r t hr).hom := by
  obtain ⟨u,hu,hv⟩ := P.desc l r
  have he : t.comp χ(u) = diag(P,m,hm) := by
    apply P.unique m hm
    · exact (congrArg (fun f => t.comp χ(f)) hu).trans hl
    · exact (congrArg (fun f => t.comp χ(f)) hv).trans hr
    · obtain ⟨N,hN⟩ := ht
      exact ⟨N,fun z => hN (χ(u) z)⟩
  apply ExtendScalars.hom_ext
  intro v
  change (pqc_at C l t hl).hom ((TaylorCrystal.evaluate diag(P,m,hm) (P.leg₀ m hm)
    (P.leg₁ m hm) (chMixedIso C P)).hom (gen π(b,p,R,m) _ v)) = _
  erw [evaluate_gen]
  refine (pqc_at_change C P.left u l hu _ t he hl (P.leg₀ m hm)
    ((chMixedIso C P).hom (gen χ(P.right) _ v))).trans ?_
  change gen t _ (res C u ((pqc_bc C P.left).hom ((pqc_bc C P.left).inv
    ((pqc_bc C P.right).hom (gen χ(P.right) _ v))))) = _
  rw [Iso.inv_hom_id_apply,pqc_bc_gen,res_comp,hv]
  exact (pqc_at_gen C r t hr v).symm

private theorem pqc_mul (C : ChCrystal p R) (P : ChMixed a b) (V : ChMixed b c) (W : ChMixed a c)
    (m : ℕ) (hm : 1 ≤ m) :
    (chComparison C V m hm).hom ≫ (chComparison C P m hm).hom =
      (chComparison C W m hm).hom := by
  obtain ⟨Y,l,u,r,t,hl,hu,hr,ht⟩ := pqc_triple a b c m
  rw [← cancel_mono (pqc_at C l t hl).hom,Category.assoc,
    pqc_triangle C P m hm l u t hl hu ht,pqc_triangle C V m hm u r t hu hr ht,
    pqc_triangle C W m hm l r t hl hr ht]

end Triple

/-- The integral lattice is embedded coefficient by coefficient. -/
theorem pqc_inclusion_injective (F : ZFrame d R) (p : Nat.Primes) (m : ℕ) :
    Function.Injective (diagonalInclusion p.val R m) := by
  let f := algebraMap Rp(p,R) rat(p,R)
  have hf : Function.Injective f := IsLocalization.injective _ (Submonoid.powers_le.mpr
    (isRegular_iff_mem_nonZeroDivisors.mp (regular_p p.val (frame_regular F p.val))))
  have he : (diagonalInclusion p.val R m).comp (AdjoinRoot.mk (Polynomial.X ^ m)) =
      (AdjoinRoot.mk (Polynomial.X ^ m)).comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AdjoinRoot.mk_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C, diagonalInclusion, parameterMap, AdjoinRoot.map_of, f]
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, Polynomial.coe_mapRingHom,
        Polynomial.map_X, diagonalInclusion, parameterMap, AdjoinRoot.map_root]
  intro x y hxy
  obtain ⟨z, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [← RingHom.comp_apply, ← RingHom.comp_apply (diagonalInclusion _ _ _) _ w, he,
    RingHom.comp_apply, RingHom.comp_apply, AdjoinRoot.mk_eq_mk, ← map_sub,
    Polynomial.X_pow_dvd_iff] at hxy
  rw [AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
  intro i hi
  apply hf
  simpa only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, map_zero] using hxy i hi

/-- Every integral truncated series comes from the original lift. -/
theorem pqc_reduce_surjective (L : Lift p F) (m : ℕ) :
    Function.Surjective ι(L,m) := by
  intro z
  obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective z
  refine ⟨L.chart w, ?_⟩
  change AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map (RingHom.id _)
    (L.chart.symm (L.chart _)))) = _
  rw [RingEquiv.symm_apply_apply, AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hi, PowerSeries.coeff_map,
    Polynomial.coeff_coe, RingHom.id_apply, sub_self]

section ChHorizontalProof

open TaylorCrystal TauCeti
local notation "step(" a "," i ")" => Lift.chart a PowerSeries.X * Lift.chart a c(p,R,x(F,i))
local notation "Am(" R "," m ")" => Ah(R) ⧸ (Ideal.span {algebraMap S Ah(R) h}) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m+1) : ℕ) : Am(R,m))
local notation "loc(" p "," R "," m ")" => diagonalInclusion (Subtype.val p) R m
local notation "coords(" a ")" => fun i => Lift.chart a c(p,R,x(F,i))

private theorem Lift.integral (a : Lift p F) (m : ℕ) :
    loc(p,R,m).comp ι(a,m) = π(a,p,R,m) :=
  a.reduce_change (RingHom.id _) _ (le_refl m)

private theorem Lift.fraction (a : Lift p F) (m : ℕ) (z : K(p,R,m)) :
    ∃ n : ℕ, ∃ v, (p.val : K(p,R,m))^n * z = π(a,p,R,m) v :=
  denominators ι(a,m) loc(p,R,m) _ (Lift.integral a m) (pqc_reduce_surjective a m)
    (root_localization (pqc_inclusion_injective F p m)) z

private theorem Lift.ker (a : Lift p F) (m : ℕ) (v : B(a.T)) :
    π(a,p,R,m) v = 0 ↔ (a.chart PowerSeries.X)^m ∣ v := by
  rw [← Lift.integral a,RingHom.comp_apply,← map_zero loc(p,R,m),
    (pqc_inclusion_injective F p m).eq_iff,← map_dvd_iff a.chart.symm,map_pow,
    RingEquiv.symm_apply_apply,PowerSeries.X_pow_dvd_iff]
  change AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map (RingHom.id _)
    (a.chart.symm v))) = 0 ↔ _
  rw [AdjoinRoot.mk_eq_zero,Polynomial.X_pow_dvd_iff]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  rw [PowerSeries.coeff_trunc,ite_eq_left hn,PowerSeries.coeff_map,RingHom.id_apply]

private theorem pqc_fixed {C : ChCrystal p R} {a : Lift p F} (D : ChOperators C a)
    (hr : ∀ i, IsRegular step(a,i)) (i : Fin d) (m : ℕ) (v : B(a.T)) :
    D.scalar i (a.chart PowerSeries.X ^ m * v) =
      a.chart PowerSeries.X ^ m * D.scalar i v := by
  apply (hr i).left
  dsimp only
  have he : ρ(a.dilation i) (a.chart PowerSeries.X) = a.chart PowerSeries.X := by
    rw [Lift.h_eq a,map_sub,map_one,pqc_q]
  have hx := D.quotient i (a.chart PowerSeries.X ^ m * v)
  rw [map_mul,map_pow,he,D.quotient,mul_add,add_right_inj] at hx
  rw [← hx,mul_left_comm]

private theorem pqc_data {C : ChCrystal p R} {a : Lift p F} (D : ChOperators C a)
    (hr : ∀ i, IsRegular step(a,i)) {m : ℕ} (k : Bm(R,m) →+* K(p,R,m))
    (hk : k.comp (precMap R m) = π(a,p,R,m).comp a.includeBase) :
    Nonempty (AtFrame F k π(a,p,R,m) (chValue C a.chTest) coords(a) D.D D.scalar) := by
  have hb (z) : k (precMap R m z) = π(a,p,R,m) (a.includeBase z) := RingHom.congr_fun hk z
  have ht : ((finiteLog R m).map k).h = π(a,p,R,m) (a.chart PowerSeries.X) :=
    (hb _).trans (congrArg _ (Lift.inc_h a))
  have ha (i : Fin d) (v) (hv : π(a,p,R,m) v = 0) : π(a,p,R,m) (D.scalar i v) = 0 := by
    obtain ⟨w,rfl⟩ := (Lift.ker a m _).mp hv
    exact (Lift.ker a m _).mpr ⟨_,pqc_fixed D hr _ _ _⟩
  have hu : IsUnit (p.val : K(p,R,m)) := unit_nat p.property.pos
  choose δ T hδ hT hv hx using fun i => specialize π(a,p,R,m) (chValue C a.chTest)
    hu (Lift.fraction a m) ρ(a.dilation i) (D.scalar i) (D.D i) _ (hr i)
    (D.quotient i) (D.leibniz i) (ha i)
  refine ⟨⟨T,δ,hT,hδ,?_,?_,?_,?_,?_⟩⟩
  · intro i r v
    rw [hv,ht,map_mul]
  · intro i r s
    rw [hx,ht,map_mul]
  · intro i
    rw [hb,Lift.inc_t a]
  · intro i x
    rw [hb,hδ,pqc_partial D hr,hb]
  intro i
  have h := D.quotient i (a.chart PowerSeries.X)
  rw [Lift.h_eq a,map_sub,map_one,pqc_q,eq_comm,add_eq_left] at h
  rw [← Lift.h_eq a] at h
  rw [ht,hδ,(hr i).left (h.trans (mul_zero _).symm),map_zero]

/-- Lift the scalar direction to the crystal value on a mixed test. It
restricts to the prescribed operator on the moving leg and kills the fixed one. -/
private theorem pqc_direction {C : ChCrystal p R} {a : Lift p F} (b : Lift p G)
    (D : ChOperators C a) (i : Fin d) {Y : ChTest p R} (l : b.chTest ⟶ Y) (r : a.chTest ⟶ Y)
    (σ : B(Y.obj) →+* B(Y.obj)) (δ : B(Y.obj) →+ B(Y.obj)) (z : B(Y.obj))
    (hd : ∀ x, σ (Y.obj.pair.delta.delta x) = Y.obj.pair.delta.delta (σ x))
    (hi : Y.obj.pair.ideal ≤ Y.obj.pair.ideal.comap σ)
    (hl : σ.comp χ(l) = χ(l)) (hr : σ.comp χ(r) = χ(r).comp χ(a.chDilation i))
    (hz : IsRegular z) (hu : χ(r) step(a,i) = z)
    (he : ∀ x, z * δ x = σ x - x)
    (hn : ∀ x, ∃ n : ℕ, ∀ k ≥ n, δ^[k] x ∈
      Ideal.span {(p.val : B(Y.obj)),qElt p B(Y.obj)-1}) :
    ∃ E : chValue C Y →+ chValue C Y, (∀ x v, E (x • v) = δ x • v + σ x • E v) ∧
      (∀ v, E (res C r v) = res C r (D.D i v)) ∧ (∀ v, E (res C l v) = 0) := by
  obtain ⟨w,hw⟩ := pqc_arrow_over (Y := Y.obj) (Z := Y.obj) b l.hom l.hom σ hd hi hl
  let s : Y ⟶ Y := ⟨w⟩
  have hs : χ(s) = σ := hw
  have h₁ : l ≫ s = l := ch_ext (show χ(s).comp χ(l) = χ(l) by rw [hs,hl])
  have h₂ : r ≫ s = a.chDilation i ≫ r :=
    ch_ext (show χ(s).comp χ(r) = χ(r).comp χ(a.chDilation i) by rw [hs,hr])
  obtain ⟨E,hE,_⟩ := pqc_pair_op C l s δ z h₁ hz (by rw [hs]; exact he) hn
  have hreg := pqc_reg C Y hz
  refine ⟨E,?_,?_,?_⟩
  · intro x v
    apply hreg
    dsimp only
    rw [hE,res_smul,hs,smul_add,← mul_smul,he,sub_smul,smul_comm z,hE,smul_sub]
    abel
  · intro v
    have h : res C (a.chDilation i) v = v + step(a,i) • D.D i v := D.action i v
    apply hreg
    dsimp only
    rw [hE,res_comp,h₂,← res_comp,h,map_add,res_smul,hu,add_sub_cancel_left]
  intro v
  apply hreg
  dsimp only
  rw [hE,res_comp,h₁,sub_self,smul_zero]

private theorem pqc_coeff (a : Lift p F) (b : Lift p G) (T : MixedTest G F p.val)
    (l : B(b.T) →+* T.test.B) (r : B(a.T) →+* T.test.B)
    (hl : l.comp b.includeBase = T.left) (hr : r.comp a.includeBase = T.right) (i : Fin d) :
    (sigma T i).comp l = l ∧ (sigma T i).comp r = r.comp ρ(a.dilation i) ∧
    r step(a,i) = (T.test.q-1) * T.right (F.lift.t i) ∧
    ∀ x, ∃ n : ℕ, ∀ k ≥ n, (pairD T i)^[k] x ∈ Ideal.span {(p.val : T.test.B),T.test.q-1} := by
  refine ⟨?_,Lift.shift_right_comp a T r hr i,?_,fun x => ?_⟩
  · apply Lift.ext_map b T.test
    · erw [← Lift.inc_q b,← RingHom.comp_apply,RingHom.comp_assoc,hl,sigma_left,T.endpoints.first]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [RingHom.comp_assoc,hl,sigma_left]
  · erw [map_mul,← Lift.inc_t a,← RingHom.comp_apply,hr,Lift.h_eq a,map_sub,map_one,← Lift.inc_q a,
      ← RingHom.comp_apply,hr,T.endpoints.second]
  obtain ⟨n,hn⟩ := pairD_eventually T i 1 x
  rw [pow_one] at hn
  exact ⟨n,hn⟩

private theorem pqc_diag_pair (m : ℕ) (hm : 1 ≤ m)
    (T : MixedTest G F p.val) (l : B(b.T) →+* T.test.B) (r : B(a.T) →+* T.test.B)
    (hl : l.comp b.includeBase = T.left) (hr : r.comp a.includeBase = T.right) :
    ∃ t : T.test.B →+* K(p,R,m), t.comp l = π(b,p,R,m) ∧ t.comp r = π(a,p,R,m) ∧
      Uniform p.val loc(p,R,m) t := by
  exact ⟨(toDiagonal p.val 2 R m).comp (evaluate (indexedPair T) 0 m hm),
    eval_leg b T 0 T.left T.endpoints.first (indexed_first T) l hl m hm,
    eval_leg a T 1 T.right T.endpoints.second (indexed_second T) r hr m hm,
    evaluation_bound (indexedPair T) hm⟩

private theorem pqc_k (a : Lift p F) (b : Lift p G) (m : ℕ) :
    ∃ k : Bm(R,m) →+* K(p,R,m), k.comp (precMap R m) = π(a,p,R,m).comp a.includeBase ∧
      k.comp (precMap R m) = π(b,p,R,m).comp b.includeBase := by
  have hh : (π(a,p,R,m).comp a.includeBase (algebraMap S Ah(R) h)) ^ m = 0 := by
    rw [RingHom.comp_apply,Lift.inc_h a,← map_pow]
    exact (Lift.ker a _ _).mpr dvd_rfl
  obtain ⟨k,hk⟩ := precision_factor _ hh
  exact ⟨k,hk,hk.trans ((Lift.same a a m).symm.trans (Lift.same a b m))⟩

private structure Double (a : Lift p F) (b : Lift p G) where
  T : MixedTest G F p.val
  u : B(b.T) →+* T.test.B
  v : B(a.T) →+* T.test.B
  hu : u.comp b.includeBase = T.left
  hv : v.comp a.includeBase = T.right
  uq : u (qElt p B(b.T)) = T.test.q
  l : b.chTest ⟶ pairSite b T u hu
  r : a.chTest ⟶ pairSite b T u hu
  hl : χ(l) = u
  hr : χ(r) = v

private def Double.site (W : Double a b) := pairSite b W.T W.u W.hu

private theorem pqc_double (a : Lift p F) (b : Lift p G) : Nonempty (Double a b) := by
  let T := mixedTest G F p.val
  obtain ⟨u,hu⟩ := Lift.leg b T.test T.left T.endpoints.first
  obtain ⟨v,hv⟩ := Lift.leg a T.test T.right T.endpoints.second
  obtain ⟨_,_,uq⟩ := pqc_delta_leg b T.test T.left T.endpoints.first T.endpoints.x u hu
  obtain ⟨l,r,hl,hr⟩ := pair_legs b a T u hu v hv
  exact ⟨⟨T,u,v,hu,hv,uq,l,r,hl,hr⟩⟩

private theorem Double.directions (W : Double a b) (C : ChCrystal p R) (D : ChOperators C a)
    (D' : ChOperators C b) (i : Fin d) :
    let : Module W.T.test.B (chValue C W.site) := inferInstanceAs (Module B(W.site.obj) (chValue C W.site))
    let : Module (reversePair W.T).test.B (chValue C W.site) := inferInstanceAs (Module W.T.test.B (chValue C W.site))
    ∃ (J : Direction W.T (chValue C W.site) i)
      (L : (j : Fin e) → Direction (reversePair W.T) (chValue C W.site) j),
      (∀ z, J.op (res C W.r z) = res C W.r (D.D i z)) ∧ (∀ z, J.op (res C W.l z) = 0) ∧
      (∀ j z, (L j).op (res C W.r z) = 0) ∧
      ∀ j z, (L j).op (res C W.l z) = res C W.l (D'.D j z) := by
  obtain ⟨T,u,v,hu,hv,uq,l,r,hl,hr⟩ := W
  let Y := pairSite b T u hu
  have hq : qElt p B(Y.obj) = T.test.q := uq
  let : Module T.test.B (chValue C Y) := inferInstanceAs (Module B(Y.obj) (chValue C Y))
  let : Module (reversePair T).test.B (chValue C Y) := inferInstanceAs (Module T.test.B (chValue C Y))
  obtain ⟨hs,hs',hz,hn⟩ := pqc_coeff a b T u v hu hv i
  obtain ⟨J,hJ,hJr,hJl⟩ := pqc_direction b D i l r (sigma T i) (pairD T i) _
    (sigma_delta T i).map_delta (mixedTestChPD_sigma T i) (by erw [hl]; exact hs)
    (by erw [hr]; exact hs') (right_coordinate T i).1 (by erw [hr]; exact hz)
    (pairD_spec T i) (by erw [hq]; exact hn)
  have hL (j : Fin e) : ∃ L : Direction (reversePair T) (chValue C Y) j,
      (∀ z, L.op (res C r z) = 0) ∧ ∀ z, L.op (res C l z) = res C l (D'.D j z) := by
    let A := reversePair T
    obtain ⟨hs,hs',hz,hn⟩ := pqc_coeff b a A v u hv hu j
    obtain ⟨L,hL,hl',hr'⟩ := pqc_direction a D' j r l (sigma A j) (pairD A j) _
      (sigma_delta A j).map_delta (mixedTestChPD_map_ideal T Y.obj Y.property (sigma A j)
        (fun _ hz => mixedTestChPD_le T ((rightShift A j).ideal hz))) (by erw [hr]; exact hs)
      (by erw [hl]; exact hs') (right_coordinate A j).1 (by erw [hl]; exact hz)
      (pairD_spec A j) (by erw [hq]; exact hn)
    exact ⟨⟨L,hL⟩,hr',hl'⟩
  choose L hLr hLl using hL
  let W₁ : Direction T (chValue C Y) i := ⟨J,hJ⟩
  exact ⟨W₁,L,hJr,hJl,hLr,hLl⟩

/-- Evaluate both directional actions on a single mixed test, then use
the logarithmic chain rule after specialization. -/
private theorem pqc_horizontal_at (C : ChCrystal p R) (P : ChMixed a b) (m : ℕ) (hm : 1 ≤ m)
    (k : Bm(R,m) →+* K(p,R,m))
    (hk : k.comp (precMap R m) = π(a,p,R,m).comp a.includeBase)
    (hk' : k.comp (precMap R m) = π(b,p,R,m).comp b.includeBase)
    (D : ChOperators C a) (D' : ChOperators C b)
    (E : AtFrame F k π(a,p,R,m) (chValue C a.chTest) coords(a) D.D D.scalar)
    (E' : AtFrame G k π(b,p,R,m) (chValue C b.chTest) (fun j => b.chart c(p,R,x(G,j))) D'.D D'.scalar)
    (i : Fin d) (z) :
    ((finiteLog R m).map k).log (π(a,p,R,m) (a.chart c(p,R,x(F,i)))) (E.op i)
      ((chComparison C P m hm).hom z) =
    ∑ j : Fin e, ((finiteLog R m).map k).log (π(a,p,R,m) (a.chart c(p,R,x(F,i)))) (E.scalar i)
      (π(b,p,R,m) (b.chart c(p,R,x(G,j)))) •
      (chComparison C P m hm).hom (((finiteLog R m).map k).log
        (π(b,p,R,m) (b.chart c(p,R,x(G,j)))) (E'.op j) z) := by
  obtain ⟨W⟩ := pqc_double a b
  obtain ⟨J,L,hJr,hJl,hLr,hLl⟩ := W.directions C D D' i
  obtain ⟨T,u,v,hu,hv,uq,l,r,hl,hr⟩ := W
  let Y := pairSite b T u hu
  let coeff := (finiteLog R m).map k
  have ha : coeff.h = π(a,p,R,m) (a.chart PowerSeries.X) :=
    (RingHom.congr_fun hk (algebraMap S Ah(R) h)).trans (congrArg π(a,p,R,m) (Lift.inc_h a))
  obtain ⟨t,htl,htr,ht⟩ := pqc_diag_pair (a := a) (b := b) m hm T u v hu hv
  have tl : (show B(Y.obj) →+* K(p,R,m) from t).comp χ(l) = π(b,p,R,m) := by erw [hl]; exact htl
  have tr : (show B(Y.obj) →+* K(p,R,m) from t).comp χ(r) = π(a,p,R,m) := by erw [hr]; exact htr
  have hp : coeff.h = t (T.test.q-1) := by
    rw [ha,← htr,RingHom.comp_apply,← Lift.inc_h a,← RingHom.comp_apply v,hv,mixed_h]
  let φ := pqc_at C r t tr
  let ψ := pqc_at C l t tl
  have hw := pqc_triangle C P m hm r l t tr tl ht
  let : Module T.test.B (chValue C Y) := inferInstanceAs (Module B(Y.obj) (chValue C Y))
  let : Module (reversePair T).test.B (chValue C Y) := inferInstanceAs (Module T.test.B (chValue C Y))
  let g := ((extendRestrictScalarsAdj t).unit.app (chValue C Y)).hom.toAddMonoidHom
  let := loc(p,R,m).toAlgebra
  have := root_localization (pqc_inclusion_injective F p m)
  obtain ⟨_,_⟩ := lattice_complete (p := p.val) (m := m) F
  have h₀ : Uniform p.val loc(p,R,m) π(a,p,R,m) := by
    refine ⟨0,fun z => ⟨ι(a,m) z,?_⟩⟩
    rw [pow_zero,one_mul]
    exact (RingHom.congr_fun (Lift.integral a m) z).symm
  have h₁ (z) : ∃ y, loc(p,R,m) z = π(a,p,R,m) y := by
    obtain ⟨y,rfl⟩ := pqc_reduce_surjective a m z
    exact ⟨y,RingHom.congr_fun (Lift.integral a m) y⟩
  refine horizontal E E' T t g (res C r) (res C l) φ ψ (chComparison C P m hm).hom
    i J L (W := cut(Rp(p,R),m)) h₀ h₁ (Lift.fraction b m) ht ?_ ?_ hp
    (pqc_at_gen C r t tr) (pqc_at_gen C l t tl) hw ?_ ?_ hJr hJl hLr hLl
    (gen_scalar t (chValue C Y)) (pqc_induct C r) z
  · rw [hk',← hu,← RingHom.comp_assoc,htl]
  · rw [hk,← hv,← RingHom.comp_assoc,htr]
  · intro z
    erw [res_smul,hr,← Lift.inc_t a,← RingHom.comp_apply,hv]
    rfl
  · intro j z
    erw [res_smul,hl,← Lift.inc_t b,← RingHom.comp_apply,hu]
    rfl

private theorem pqc_horizontal (C : ChCrystal p R) (P : ChMixed a b) (m : ℕ) (hm : 1 ≤ m) :
    ChHorizontal C a b m π(a,p,R,m) π(b,p,R,m) (chComparison C P m hm).hom := by
  obtain ⟨k,hk,hk'⟩ := pqc_k a b m
  obtain ⟨D,hd,_⟩ := pqc_ops C a
  obtain ⟨D',hd',_⟩ := pqc_ops C b
  obtain ⟨E⟩ := pqc_data D hd k hk
  obtain ⟨E'⟩ := pqc_data D' hd' k hk'
  let coeff := (finiteLog R m).map k
  have ha : coeff.h = π(a,p,R,m) (a.chart PowerSeries.X) :=
    (RingHom.congr_fun hk (algebraMap S Ah(R) h)).trans (congrArg π(a,p,R,m) (Lift.inc_h a))
  have hb : coeff.h = π(b,p,R,m) (b.chart PowerSeries.X) :=
    (RingHom.congr_fun hk' (algebraMap S Ah(R) h)).trans (congrArg π(b,p,R,m) (Lift.inc_h b))
  refine ⟨⟨D,coeff,ha,E.scalar,E.op,E.gen_scalar,E.gen_op,E.rule,E.scalar_rule⟩,
    ⟨D',coeff,hb,E'.scalar,E'.op,E'.gen_scalar,E'.gen_op,E'.rule,E'.scalar_rule⟩,?_⟩
  exact pqc_horizontal_at C P m hm k hk hk' D D' E E'

end ChHorizontalProof

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c2. The mixed map
is horizontal for the ordinary connections given by finite logarithms. -/
theorem chComparison_horizontal (A : ChAssociated p X) (P : ChMixed A.source b)
    (m : ℕ) (hm : 1 ≤ m) :
    ChHorizontal A.crystal A.source b m π(A.source,p,R,m) π(b,p,R,m)
      (chComparison A.crystal P m hm).hom := by
  exact pqc_horizontal A.crystal P m hm

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c3. The three
evaluated comparisons on a triple of frames satisfy (I.3.5.7.5). -/
theorem chComparison_mul (A : ChAssociated p X) (P : ChMixed A.source b)
    (Q : ChMixed b c) (W : ChMixed A.source c) (m : ℕ) (hm : 1 ≤ m) :
    (chComparison A.crystal Q m hm).hom ≫ (chComparison A.crystal P m hm).hom =
      (chComparison A.crystal W m hm).hom := by
  exact pqc_mul A.crystal P Q W m hm

end Masullo.ADII.Scholze.PComplete.Ch
