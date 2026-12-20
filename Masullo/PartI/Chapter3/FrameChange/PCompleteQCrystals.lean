module

public import Masullo.AppendixA.Comparisons.ChartPresentationsExact
public import Masullo.PartI.Chapter3.FrameChange.CrystalBridge
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedJets.Envelope
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.CrystalEvaluation
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.MixedTriple.JetsExact
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.Evaluate
public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.LogData
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Imports

/-!
# Crystals at a prime and the mixed comparison

Complete, I.3.5.6–7, pp. 110–114. The zero-variable chart of Appendix A supplies
the q-PD pairs over Dₚ. The point of a pair here has domain the p-adic completion
of R itself. No extension of an arbitrary map R → E/J to the completion is presumed.
Arrows follow the ring maps. With the indiscrete topology, finite projective
crystals are the finite cartesian modules on this diagram of rings.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.PComplete

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest MixedFrameJets
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Dp(" p ")" => AdicCompletion (phIdeal p S) S
local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "baseChart" =>
  AffObj.mk (CommAlgCat.of S (MvPolynomial (Fin 0) S))
    (Exists.intro 0 (Nonempty.intro (Masullo.ADI.Graph.identityChart 0)))

local instance instPrimeFactPCompleteQCrystals (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (p : Nat.Primes) (R : Type) [CommRing R]

/-- The identification of the Appendix A base carries the generator of the
base ideal to the formal parameter. -/
theorem base_identification :
    ∃ e : Dp(p) ≃+* PowerSeries (PadicInt p.val),
      e (algebraMap S Dp(p) Polynomial.X) = 1 + PowerSeries.X ∧
      e (algebraMap S Dp(p) h) = PowerSeries.X := by
  obtain ⟨e, he⟩ := exists_apEquiv_adic p
  refine ⟨e, ?_, (he h).trans (toAp_h p)⟩
  rw [he, toAp, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- The base action on Rₚ is the continuous extension of q ↦ 1. -/
@[expose] def specialBase : Dp(p) →+* Rp(p,R) :=
  letI := MixedJets.padic_complete p.val R
  AdicCompletion.liftOfComplete (J := Ideal.span {(p.val : Rp(p,R))})
    (Polynomial.eval₂RingHom (Int.castRingHom _) 1) (by
      rw [phIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
        map_natCast, Algebra.algebraMap_self_apply, h, map_sub, map_one,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, sub_self, Ideal.span_pair_zero])

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. A q-PD thickening over (Dₚ,(h))
with a point Rₚ → E/J over Dₚ/(h). The zero-variable chart already has a unique
point over S. -/
structure Test where
  pair : QPDTest p baseChart
  point : Rp(p,R) →+* pair.ring ⧸ pair.ideal
  over : ∀ z, point (specialBase p R z) =
    Ideal.Quotient.mk pair.ideal (algebraMap Dp(p) pair.ring z)

variable {p R}

/-- Morphisms of q-PD pairs must respect the entire completed point. -/
@[ext] structure Arrow (X Y : Test p R) where
  hom : X.pair ⟶ Y.pair
  point : ∀ r x, X.point r = Ideal.Quotient.mk _ x →
    Y.point r = Ideal.Quotient.mk _ (hom.map.hom x)

instance instCategoryPCompleteTest : Category.{0} (Test p R) where
  Hom := Arrow
  id _ := ⟨𝟙 _, fun _ _ e ↦ e⟩
  comp f g := ⟨f.hom ≫ g.hom, fun r x e ↦ g.point r _ (f.point r x e)⟩
  id_comp f := Arrow.ext (Category.id_comp f.hom)
  comp_id f := Arrow.ext (Category.comp_id f.hom)
  assoc f g k := Arrow.ext (Category.assoc f.hom g.hom k.hom)

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The structure sheaf on the
opposite of the category of pointed pairs has value E at (E,J). -/
@[expose] def rings (p : Nat.Primes) (R : Type) [CommRing R] :
    (Test p R)ᵒᵖᵒᵖ ⥤ CommRingCat.{0} where
  obj T := CommRingCat.of B(T.unop.unop)
  map f := CommRingCat.ofHom ρ(f.unop.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

local notation "Crystal(" p "," R ")" => ObjectProperty.FullSubcategory (Site.finiteCartesian (rings p R))

/-- Evaluation on an object of the pointed site. -/
@[expose] def value (C : Crystal(p,R)) (T : Test p R) : ModuleCat.{0} B(T) :=
  C.obj.obj (op (op T))

variable {d e k : ℕ} {F : ZFrame d R} {G : ZFrame e R} {H : ZFrame k R}

local notation "x(" F "," i ")" => ZFrame.x F (MvPolynomial.X i)
local notation "c(" p "," R "," x ")" => PowerSeries.C (algebraMap R Rp(p,R) x)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The lift of a frame has ring
Rₚ[[h]], ideal (h), tautological point and toric parameters. Its individual
dilations are arrows of the pointed site. -/
structure Lift (p : Nat.Primes) (F : ZFrame d R) where
  T : Test p R
  chart : PowerSeries Rp(p,R) ≃+* B(T)
  parameter : chart PowerSeries.X = hElt p T.pair.ring
  ideal : T.pair.ideal = Ideal.span {chart PowerSeries.X}
  residue : ∀ r, T.point r = Ideal.Quotient.mk _ (chart (PowerSeries.C r))
  toric : ∀ i, T.pair.delta.delta (chart c(p,R,x(F,i))) = 0
  dilation : Fin d → (T ⟶ T)
  scale : ∀ i j, ρ(dilation i) (chart c(p,R,x(F,j))) =
    (if j = i then qElt p T.pair.ring else 1) * chart c(p,R,x(F,j))

/-- The canonical extension R[[h]] → Rₚ[[h]] in the chart of the lift. -/
@[expose] def Lift.includeBase (L : Lift p F) : Ah(R) →+* B(L.T) :=
  L.chart.toRingHom.comp ((PowerSeries.map (algebraMap R Rp(p,R))).comp
    (constLiftEquiv R).toRingHom)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Jackson operators read off
from the crystal restrictions to the individual dilations. The scalar
difference quotient and its action are recorded before any reduction. -/
structure Operators (C : Crystal(p,R)) (L : Lift p F) where
  scalar : Fin d → (B(L.T) →+ B(L.T))
  D : Fin d → (value C L.T →+ value C L.T)
  quotient : ∀ i r, ρ(L.dilation i) r = r +
    (L.chart PowerSeries.X * L.chart c(p,R,x(F,i))) * scalar i r
  action : ∀ i (v : value C L.T), (C.obj.map (L.dilation i).op.op v : value C L.T) =
    v + (L.chart PowerSeries.X * L.chart c(p,R,x(F,i))) • D i v
  leibniz : ∀ i r v, D i (r • v) = scalar i r • v + ρ(L.dilation i) r • D i v
  commute : ∀ i j v, D i (D j v) = D j (D i v)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The association includes
Mₚ ≃ 𝓜(a) and the compatibility with each given Jackson operator on the
generators 1 ⊗ v. -/
structure Associated (p : Nat.Primes) (X : QObj F) where
  crystal : Crystal(p,R)
  source : Lift p F
  op : Operators crystal source
  iso : (extendScalars source.includeBase).obj X.M ≅ value crystal source.T
  recover : ∀ i v, op.D i (iso.hom (gen source.includeBase X.M v)) =
    iso.hom (gen source.includeBase X.M (X.conn.D i v))

section Pointed
open TauCeti TaylorCrystal
local notation "qT(" Y ")" => qElt p B(Y)
local notation "J(" T ")" => Ideal.span {(p.val : PDTest.B T), PDTest.q T - 1}
local notation "Q" => algebraMap S Ah(R) Polynomial.X

private def Lift.power (a : Lift p F) : PowerFrame p F :=
  ⟨a.T.pair,a.chart,a.parameter,a.ideal,a.toric⟩

private theorem Lift.h_eq (a : Lift p F) : a.chart PowerSeries.X = qT(a.T) - 1 :=
  a.power.h_eq

private theorem Lift.inc_h (a : Lift p F) :
    a.includeBase (algebraMap S Ah(R) h) = a.chart PowerSeries.X :=
  a.power.inc_h

private theorem Lift.inc_q (a : Lift p F) : a.includeBase Q = qT(a.T) :=
  a.power.inc_q

private theorem Lift.inc_const (a : Lift p F) (r : R) :
    a.includeBase (constIncl R r) = a.chart c(p,R,r) :=
  a.power.inc_const r

private theorem Lift.inc_t (a : Lift p F) (i : Fin d) :
    a.includeBase (F.lift.t i) = a.chart c(p,R,x(F,i)) :=
  a.power.inc_t i

private theorem Lift.q_delta (a : Lift p F) : a.T.pair.delta.delta (qT(a.T)) = 0 :=
  a.power.q_delta

private def Lift.pd (a : Lift p F) : PDTest p.val := a.power.pd

private theorem Lift.endpoint (a : Lift p F) :
    Endpoints a.pd F F a.includeBase a.includeBase :=
  a.power.endpoint

private theorem Lift.ext_map (a : Lift p F) (U : PDTest p.val) {u v : B(a.T) →+* U.B}
    (hq : u (qT(a.T))-1 ∈ J(U)) (he : u.comp a.includeBase = v.comp a.includeBase) :
    u = v :=
  a.power.ext_map U hq he

private theorem Lift.map_delta (a : Lift p F) (U : PDTest p.val) (f : B(a.T) →+* U.B)
    (hq : f (qT(a.T)) = U.q) (ht : ∀ i, U.delta.delta (f (a.chart c(p,R,x(F,i)))) = 0) :
    ∀ z, f (a.T.pair.delta.delta z) = U.delta.delta (f z) :=
  a.power.map_delta U f hq ht

private theorem Lift.leg (a : Lift p F) (U : PDTest p.val) (b : Ah(R) →+* U.B)
    (hq : b Q = U.q) :
    ∃ f : B(a.T) →+* U.B, f.comp a.includeBase = b :=
  a.power.leg U b hq

private theorem pqc_arrow {Y Z : Test p R} (f : B(Y) →+* B(Z))
    (hd : ∀ z, f (Y.pair.delta.delta z) = Z.pair.delta.delta (f z))
    (hi : Y.pair.ideal ≤ Z.pair.ideal.comap f)
    (hb : f.comp (algebraMap Dp(p) B(Y)) = algebraMap Dp(p) B(Z))
    (hp : ∀ r x, Y.point r = Ideal.Quotient.mk _ x → Z.point r = Ideal.Quotient.mk _ (f x)) :
    ∃ u : Y ⟶ Z, ρ(u) = f := by
  let a : B(Y) →ₐ[Dp(p)] B(Z) := { f with commutes' := RingHom.congr_fun hb }
  refine ⟨⟨⟨CommAlgCat.ofHom a,hd,hi,?_⟩,hp⟩,rfl⟩
  intro r x hx
  obtain ⟨s,rfl⟩ := pqc_base_repr r
  rw [Y.pair.over_base] at hx
  rw [Z.pair.over_base,← RingHom.congr_fun hb]
  apply Ideal.Quotient.eq.mpr
  have he := hi (Ideal.Quotient.eq.mp hx)
  rw [Ideal.mem_comap,map_sub] at he
  exact he

private theorem pqc_ext {Y Z : Test p R} {f g : Y ⟶ Z} (he : ρ(f) = ρ(g)) : f = g := by
  apply Arrow.ext
  apply QPDTest.Hom.ext
  apply CommAlgCat.hom_ext
  exact AlgHom.ext fun x => RingHom.congr_fun he x

private theorem pqc_q {Y Z : Test p R} (u : Y ⟶ Z) : ρ(u) (qT(Y)) = qT(Z) :=
  u.hom.map.hom.commutes _

private theorem pqc_delta_leg (a : Lift p F) (U : PDTest p.val)
    (b : Ah(R) →+* U.B) (hq : b Q = U.q)
    (ht : ∀ i, U.delta.delta (b (F.lift.t i)) = 0) (f : B(a.T) →+* U.B)
    (hf : f.comp a.includeBase = b) :
    (∀ z, f (a.T.pair.delta.delta z) = U.delta.delta (f z)) ∧
    a.T.pair.ideal ≤ U.J.comap f ∧ f (qT(a.T)) = U.q := by
  have he : f (qT(a.T)) = U.q := by rw [← a.inc_q, ← RingHom.comp_apply,hf,hq]
  refine ⟨a.map_delta U f he (fun i => ?_),?_,he⟩
  · rw [← a.inc_t, ← RingHom.comp_apply,hf,ht]
  · rw [a.ideal,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,a.h_eq,map_sub,map_one,he]
    exact U.base

private def pqc_site (a : Lift p F) (U : PDTest p.val)
    (hr : RingTheory.Sequence.IsWeaklyRegular U.B [U.q-1,(p.val : U.B)])
    (f : B(a.T) →+* U.B)
    (hd : ∀ z, f (a.T.pair.delta.delta z) = U.delta.delta (f z))
    (hi : a.T.pair.ideal ≤ U.J.comap f) (hq : f (qT(a.T)) = U.q) : Test p R :=
  let u := f.comp (algebraMap Dp(p) B(a.T))
  letI := u.toAlgebra
  let Z := CommAlgCat.of Dp(p) U.B
  let he : qElt p Z = U.q := hq
  let hh : hElt p Z = U.q - 1 := by
    change u (algebraMap S Dp(p) (Polynomial.X - 1)) = _
    rw [map_sub,map_one,map_sub,map_one]
    exact congrArg (· - 1) he
  let hU := prism_data U hr
  let pnt := Ideal.quotientMap U.J f hi
  { pair :=
      { ring := Z
        delta := U.delta
        ideal := U.J
        prism := hU.2.2.choose
        prism_ideal := by rw [he]; exact hU.2.2.choose_spec.1
        bounded := hU.2.2.choose_spec.2
        delta_base := fun x => (hd _).symm.trans (congrArg f (a.T.pair.delta_base x))
        base_mem := hh.symm ▸ U.base
        regular := by rw [he]; exact U.regular
        gamma_mem := by
          intro x hx
          apply (QCrys.mem_gammaIdeal _).mpr
          exact ⟨hx,by rw [he]; exact U.pre hx,by rw [he]; exact U.gamma _ hx⟩
        special_regular := by rw [hh]; exact hU.2.1
        tor_amplitude := quotientTor (show IsLeftRegular (hElt p Z) from hh.symm ▸ hU.1) _
        point := pnt.comp a.T.pair.point
        over_base := fun s => by rw [RingHom.comp_apply,a.T.pair.over_base]; rfl }
    point := pnt.comp a.T.point
    over := fun x => by rw [RingHom.comp_apply,a.T.over]; rfl }

private theorem pqc_leg_arrow (a : Lift p F) (U : PDTest p.val)
    (hr : RingTheory.Sequence.IsWeaklyRegular U.B [U.q-1,(p.val : U.B)])
    (f : B(a.T) →+* U.B)
    (hd : ∀ z, f (a.T.pair.delta.delta z) = U.delta.delta (f z))
    (hi : a.T.pair.ideal ≤ U.J.comap f) (hq : f (qT(a.T)) = U.q) :
    ∃ l : a.T ⟶ pqc_site a U hr f hd hi hq, ρ(l) = f := by
  refine pqc_arrow (Y := a.T) (Z := pqc_site a U hr f hd hi hq) f hd hi rfl ?_
  intro r x hx
  exact congrArg (Ideal.quotientMap U.J f hi) hx

private theorem pqc_arrow_over {Y Z : Test p R} (a : Lift p F) (s : a.T ⟶ Y) (t : a.T ⟶ Z)
    (f : B(Y) →+* B(Z)) (hd : ∀ z, f (Y.pair.delta.delta z) = Z.pair.delta.delta (f z))
    (hi : Y.pair.ideal ≤ Z.pair.ideal.comap f) (hf : f.comp ρ(s) = ρ(t)) :
    ∃ u : Y ⟶ Z, ρ(u) = f := by
  apply pqc_arrow f hd hi
  · exact RingHom.ext fun z => (congrArg f (s.hom.map.hom.commutes z).symm).trans
      ((RingHom.congr_fun hf _).trans (t.hom.map.hom.commutes z))
  intro r x hx
  have he := hi (Ideal.Quotient.eq.mp ((s.point r _ (a.residue r)).symm.trans hx))
  rw [Ideal.mem_comap,map_sub] at he
  exact (t.point r _ (a.residue r)).trans
    ((congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hf _).symm).trans
      (Ideal.Quotient.eq.mpr he))

private theorem pqc_other (a : Lift p F) (b : Lift p G) (U : PDTest p.val)
    (hr : RingTheory.Sequence.IsWeaklyRegular U.B [U.q-1,(p.val : U.B)])
    (f : B(a.T) →+* U.B)
    (hd : ∀ z, f (a.T.pair.delta.delta z) = U.delta.delta (f z))
    (hi : a.T.pair.ideal ≤ U.J.comap f) (hq : f (qT(a.T)) = U.q)
    (g : B(b.T) →+* U.B)
    (hg : Endpoints U F G (f.comp a.includeBase) (g.comp b.includeBase)) :
    ∃ l : b.T ⟶ pqc_site a U hr f hd hi hq, ρ(l) = g := by
  obtain ⟨gd,gi,gq⟩ := pqc_delta_leg b U _ hg.second hg.y g rfl
  have := U.complete
  apply pqc_arrow (Z := pqc_site a U hr f hd hi hq) g gd gi
  · exact pqc_base_ext (J(U)) (Ideal.subset_span (Set.mem_insert ..))
      (gq.trans hq.symm) (by change g (qT(b.T)) - 1 ∈ _; rw [gq]
                             exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  intro r x hx
  have he := pqc_point_ext U ((f.comp a.chart.toRingHom).comp PowerSeries.C)
    ((g.comp b.chart.toRingHom).comp PowerSeries.C) (fun z => by
      have hz := hg.agree (constIncl R z)
      rw [RingHom.comp_apply,RingHom.comp_apply,a.inc_const,b.inc_const] at hz
      exact hz) r
  have hx' := gi (Ideal.Quotient.eq.mp ((b.residue r).symm.trans hx))
  rw [Ideal.mem_comap,map_sub] at hx'
  change Ideal.quotientMap U.J f hi (a.T.point r) = _
  rw [a.residue,Ideal.quotientMap_mk]
  exact (Ideal.Quotient.eq.mpr he).trans (Ideal.Quotient.eq.mpr hx')

private theorem Lift.residue_all (a : Lift p F) (x : B(a.T)) :
    a.T.point (PowerSeries.constantCoeff (a.chart.symm x)) = Ideal.Quotient.mk _ x := by
  rw [a.residue,Ideal.Quotient.eq,a.ideal,Ideal.mem_span_singleton,← map_dvd_iff a.chart.symm,
    map_sub,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply,PowerSeries.X_dvd_iff,
    map_sub,PowerSeries.constantCoeff_C,sub_self]

private theorem Lift.shift_inc (a : Lift p F) (i : Fin d) :
    ρ(a.dilation i).comp a.includeBase = a.includeBase.comp (F.lift.shift i).toRingHom := by
  have c := shift_right a.endpoint i
  refine Endpoints.eq_of_coordinates (T := a.pd) (F := F)
    ⟨(congrArg ρ(a.dilation i) a.inc_q).trans (pqc_q _),c.second,?_,?_,c.y⟩ ?_
  · intro z
    have h := a.residue_all (a.includeBase z)
    have he := Ideal.add_mem a.T.pair.ideal
      (Ideal.Quotient.eq.mp (((a.dilation i).point _ _ h).symm.trans h)) (c.agree z)
    erw [sub_add_sub_cancel] at he
    exact he
  · intro j
    change a.T.pair.delta.delta (ρ(a.dilation i) (a.includeBase (F.lift.t j))) = 0
    rw [a.inc_t]
    exact ((a.dilation i).hom.map_delta _).symm.trans
      ((congrArg ρ(a.dilation i) (a.toric j)).trans (map_zero _))
  intro j
  change ρ(a.dilation i) (a.includeBase (F.lift.t j)) = a.includeBase (F.lift.shift i (F.lift.t j))
  rw [a.inc_t,a.scale,F.lift.shift_t]
  split
  · rw [map_mul,a.inc_q,a.inc_t]
  · rw [one_mul,a.inc_t]

private theorem Lift.dilation_comm (a : Lift p F) (i j : Fin d) :
    a.dilation i ≫ a.dilation j = a.dilation j ≫ a.dilation i := by
  apply pqc_ext
  change ρ(a.dilation j).comp ρ(a.dilation i) = ρ(a.dilation i).comp ρ(a.dilation j)
  apply a.ext_map a.pd
  · change ρ(a.dilation j) (ρ(a.dilation i) (qT(a.T))) - 1 ∈ _
    rw [pqc_q,pqc_q]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hh (u v : Fin d) :
      (ρ(a.dilation u).comp ρ(a.dilation v)).comp a.includeBase =
      a.includeBase.comp ((F.lift.shift u).toRingHom.comp (F.lift.shift v).toRingHom) := by
    erw [RingHom.comp_assoc,a.shift_inc,← RingHom.comp_assoc,a.shift_inc,RingHom.comp_assoc]
  refine (hh j i).trans (Eq.trans ?_ (hh i j).symm)
  exact congrArg a.includeBase.comp (RingHom.ext fun x => F.lift.shift_commute j i x)

private def res (C : Crystal(p,R)) {Y Z : Test p R} (f : Y ⟶ Z) :
    value C Y →+ value C Z := (C.obj.map f.op.op).hom.toAddMonoidHom

private theorem res_smul (C : Crystal(p,R)) {Y Z : Test p R} (f : Y ⟶ Z)
    (r : B(Y)) (v : value C Y) :
    res C f (r • v) = ρ(f) r • res C f v := C.obj.map_smul f.op.op r v

private theorem res_comp (C : Crystal(p,R)) {Y Z W : Test p R} (f : Y ⟶ Z) (g : Z ⟶ W)
    (v : value C Y) : res C g (res C f v) = res C (f ≫ g) v :=
  (C.obj.map_comp_apply f.op.op g.op.op v).symm

private theorem res_id (C : Crystal(p,R)) {Y : Test p R} (v : value C Y) :
    res C (𝟙 Y) v = v := by
  change C.obj.map (𝟙 (op (op Y))) v = _
  exact congrArg (fun g => g v) (C.obj.map_id (op (op Y)))

private theorem pqc_induct (C : Crystal(p,R)) {Y Z : Test p R} (f : Y ⟶ Z)
    (P : value C Z → Prop) (ha : ∀ v w, P v → P w → P (v+w))
    (hs : ∀ (x : B(Z)) (v : value C Y), P (x • res C f v)) (v : value C Z) : P v := by
  let e : (extendScalars ρ(f)).obj (value C Y) ≅ value C Z :=
    (CrystalEvaluation.baseChange (rings p R) f.op.op).app C
  obtain ⟨w,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).2 v
  refine gen_induct ρ(f) (value C Y) (fun x => P (e.hom x)) ?_ ?_ w
  · intro x y hx hy
    rw [map_add]
    exact ha _ _ hx hy
  · intro x v
    rw [map_smul]
    have he : e.hom (gen ρ(f) (value C Y) v) = res C f v :=
      extension_gen ρ(f) (M := value C Y) (N := value C Z) (C.obj.map f.op.op) v
    rw [he]
    exact hs x v

local notation "step(" a "," i ")" => Lift.chart a PowerSeries.X * Lift.chart a c(p,R,x(F,i))
local notation "adic(" Y ")" => Ideal.span {(p.val : B(Y)),qT(Y)-1}

private theorem Lift.retraction (a : Lift p F) (A : MixedTest F F p.val)
    (g : B(a.T) →+* A.test.B) (hg : g.comp a.includeBase = A.right) :
    (A.toTest a.endpoint).comp g = RingHom.id B(a.T) := by
  have he := (A.toTest_spec a.endpoint).2.2.2
  apply a.ext_map a.pd
  · erw [← a.inc_q,← RingHom.comp_apply,RingHom.comp_assoc,hg,he,a.inc_q]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  erw [RingHom.comp_assoc,hg,he,RingHom.id_comp]

private theorem Lift.shift_right_comp (a : Lift p F) (A : MixedTest G F p.val)
    (g : B(a.T) →+* A.test.B) (hg : g.comp a.includeBase = A.right) (i : Fin d) :
    (sigma A i).comp g = g.comp ρ(a.dilation i) := by
  apply a.ext_map A.test
  · erw [← a.inc_q,← RingHom.comp_apply,RingHom.comp_assoc,hg,sigma_right]
    rw [(shift_right A.endpoints i).second]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  erw [RingHom.comp_assoc,hg,sigma_right,RingHom.comp_assoc,a.shift_inc,← RingHom.comp_assoc,hg]

/-- Use the two copies of the frame in the mixed test. A shift in the right
copy fixes the left one, and restriction along the diagonal retracts the right leg. -/
private theorem pqc_diagram (a : Lift p F) (i : Fin d) :
    ∃ (Y : Test p R) (l r : a.T ⟶ Y) (π : Y ⟶ a.T) (s : Y ⟶ Y) (δ : B(Y) →+ B(Y)),
      r ≫ π = 𝟙 _ ∧ l ≫ s = l ∧ r ≫ s = a.dilation i ≫ r ∧
      IsRegular (ρ(r) step(a,i)) ∧
      (∀ z, ρ(r) step(a,i) * δ z = ρ(s) z - z) ∧
      (∀ z, ∃ n : ℕ, ∀ k ≥ n, δ^[k] z ∈ adic(Y)) := by
  let A := mixedTest F F p.val
  obtain ⟨f,hf⟩ := a.leg A.test A.left A.endpoints.first
  obtain ⟨g,hg⟩ := a.leg A.test A.right A.endpoints.second
  obtain ⟨hd,hi,hq⟩ := pqc_delta_leg a A.test A.left A.endpoints.first A.endpoints.x f hf
  let hr := (pair_regular A).1
  let Y := pqc_site a A.test hr f hd hi hq
  obtain ⟨l,hl⟩ := pqc_leg_arrow a A.test hr f hd hi hq
  obtain ⟨r,hr'⟩ := pqc_other a a A.test hr f hd hi hq g (by rw [hf,hg]; exact A.endpoints)
  obtain ⟨pd,pi,pl,_⟩ := A.toTest_spec a.endpoint
  have hp : (A.toTest a.endpoint).comp f = RingHom.id B(a.T) := by
    apply a.ext_map a.pd
    · erw [← a.inc_q,← RingHom.comp_apply,RingHom.comp_assoc,hf,pl,a.inc_q]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    erw [RingHom.comp_assoc,hf,pl,RingHom.id_comp]
  obtain ⟨π,hπ⟩ := pqc_arrow_over a l (𝟙 _) (A.toTest a.endpoint) pd.map_delta pi (by erw [hl]; exact hp)
  have hs : (sigma A i).comp f = f := by
    apply a.ext_map A.test
    · rw [RingHom.comp_apply,hq,sigma_q]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [RingHom.comp_assoc,hf,sigma_left]
  obtain ⟨s,hs'⟩ := pqc_arrow_over a l l (sigma A i) (sigma_delta A i).map_delta
    (rightShift A i).ideal (by erw [hl]; exact hs)
  refine ⟨Y,l,r,π,s,pairD A i,pqc_ext ?_,pqc_ext ?_,pqc_ext ?_,?_⟩
  · change ρ(π).comp ρ(r) = RingHom.id _
    erw [hπ,hr']
    exact a.retraction A g hg
  · change ρ(s).comp ρ(l) = ρ(l)
    erw [hs',hl]; exact hs
  · change ρ(s).comp ρ(r) = ρ(r).comp ρ(a.dilation i)
    erw [hs',hr']
    exact a.shift_right_comp A g hg i
  have hu : g step(a,i) = (A.test.q-1) * A.right (F.lift.t i) := by
    erw [map_mul,← a.inc_t,← RingHom.comp_apply,hg,a.h_eq,map_sub,map_one,← a.inc_q,
      ← RingHom.comp_apply,hg,A.endpoints.second]
  erw [hr',hu]
  refine ⟨(right_coordinate A i).1,fun z => ?_,fun z => ?_⟩
  · erw [hs']; exact pairD_spec A i z
  · obtain ⟨n,hn⟩ := pairD_eventually A i 1 z
    rw [pow_one] at hn
    have he : qT(Y) = A.test.q := hq
    rw [he]
    exact ⟨n,hn⟩

private theorem pqc_reg (C : Crystal(p,R)) (Y : Test p R) {z : B(Y)} (hz : IsRegular z) :
    IsSMulRegular (value C Y) z := by
  have : Module.Projective B(Y) (value C Y) := (C.property.2 (op (op Y))).2
  exact Module.Flat.isSMulRegular_of_isRegular hz

/-- Cartesian base change along the fixed leg gives generators on which only
the scalar coefficient moves. Regularity makes division on the module unique. -/
private theorem pqc_pair_op (C : Crystal(p,R)) {Z Y : Test p R} (l : Z ⟶ Y)
    (s : Y ⟶ Y) (δ : B(Y) →+ B(Y)) (z : B(Y)) (hl : l ≫ s = l)
    (hr : IsRegular z) (hd : ∀ x, z * δ x = ρ(s) x - x)
    (hn : ∀ x, ∃ n : ℕ, ∀ k ≥ n, δ^[k] x ∈ adic(Y)) :
    ∃ D : value C Y →+ value C Y, (∀ v, z • D v = res C s v - v) ∧
      (∀ v, ∃ n : ℕ, ∀ k ≥ n, D^[k] v ∈ adic(Y) • (⊤ : Submodule B(Y) (value C Y))) := by
  have reg := pqc_reg C Y hr
  have hgen (x : B(Y)) (v : value C Z) :
      res C s (x • res C l v) - x • res C l v = z • (δ x • res C l v) := by
    rw [res_smul,res_comp,hl,← mul_smul,hd,sub_smul]
  have hb (v : value C Y) : ∃ w, res C s v - v = z • w := by
    refine pqc_induct C l (fun v => ∃ w, res C s v - v = z • w) ?_
      (fun x v => ⟨_,hgen x v⟩) v
    rintro v w ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,add_sub_add_comm,ha,hb,smul_add]⟩
  choose u hu using hb
  let D : value C Y →+ value C Y :=
    { toFun := u
      map_zero' := reg (show z • u 0 = z • (0 : value C Y) by rw [← hu,map_zero,sub_self,smul_zero])
      map_add' v w := reg (show z • u (v+w) = z • (u v + u w) by
        rw [smul_add,← hu,← hu,← hu,map_add,add_sub_add_comm]) }
  have hg (x : B(Y)) (v : value C Z) (n : ℕ) :
      D^[n] (x • res C l v) = δ^[n] x • res C l v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      exact reg ((hu _).symm.trans (hgen _ _))
  let P := adic(Y) • (⊤ : Submodule B(Y) (value C Y))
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

private theorem pqc_hom_comp {Y Z W : Test p R} (f : Y ⟶ Z) (g : Z ⟶ W) (z : B(Y)) :
    ρ(g) (ρ(f) z) = ρ(f ≫ g) z := rfl

private theorem pqc_res_mem (C : Crystal(p,R)) {Y Z : Test p R} (f : Y ⟶ Z)
    (x : value C Y) (hx : x ∈ adic(Y) • (⊤ : Submodule B(Y) (value C Y))) :
    res C f x ∈ adic(Z) • (⊤ : Submodule B(Z) (value C Z)) := by
  refine Submodule.smul_induction_on hx (fun r hr v _ => ?_) (fun x y hx hy => ?_)
  · have hm := Ideal.mem_map_of_mem ρ(f) hr
    rw [Ideal.map_span,Set.image_pair,map_natCast,map_sub,map_one,pqc_q] at hm
    rw [res_smul]
    exact Submodule.smul_mem_smul hm Submodule.mem_top
  · rw [map_add]; exact add_mem hx hy

private theorem pqc_operator (C : Crystal(p,R)) (a : Lift p F) (i : Fin d) :
    ∃ (d : B(a.T) →+ B(a.T)) (D : value C a.T →+ value C a.T),
      IsRegular step(a,i) ∧
      (∀ x, step(a,i) * d x = ρ(a.dilation i) x - x) ∧
      (∀ v, step(a,i) • D v = res C (a.dilation i) v - v) ∧
      (∀ v, ∃ n : ℕ, ∀ k ≥ n, D^[k] v ∈ adic(a.T) • (⊤ : Submodule B(a.T) (value C a.T))) := by
  obtain ⟨Y,l,r,π,s,δ,hπ,hl,hs,hr,hd,hn⟩ := pqc_diagram a i
  obtain ⟨E,he,hm⟩ := pqc_pair_op C l s δ _ hl hr hd hn
  have hpr (x : B(a.T)) : ρ(π) (ρ(r) x) = x := by rw [pqc_hom_comp,hπ]; rfl
  have hvr (v : value C a.T) : res C π (res C r v) = v := by rw [res_comp,hπ,res_id]
  let D := (res C π).comp (E.comp (res C r))
  have hdv (v) : step(a,i) • D v = res C (a.dilation i) v - v := by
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
  refine ⟨ρ(π).toAddMonoidHom.comp (δ.comp ρ(r).toAddMonoidHom),D,?_,?_,hdv,?_⟩
  · apply isLeftRegular_iff_isRegular.mp
    intro x y h
    have h' := congrArg ρ(r) h
    dsimp only at h'
    rw [map_mul,map_mul ρ(r) _ y] at h'
    exact Function.LeftInverse.injective hpr (hr.left h')
  · intro x
    have h := congrArg ρ(π) (hd (ρ(r) x))
    rw [map_mul,hpr,map_sub,pqc_hom_comp r,hs,← pqc_hom_comp,hpr,hpr] at h
    exact h
  intro v
  obtain ⟨n,h⟩ := hm (res C r v)
  refine ⟨n,fun k hk => ?_⟩
  have hx := pqc_res_mem C π _ (h k hk)
  rwa [← hi,hvr] at hx

private theorem Lift.fixes (a : Lift p F) {i j : Fin d} (hij : i ≠ j) :
    ρ(a.dilation i) step(a,j) = step(a,j) := by
  erw [map_mul,a.h_eq,map_sub,map_one,pqc_q,a.scale,ite_eq_right hij.symm,one_mul]

private theorem pqc_ops (C : Crystal(p,R)) (a : Lift p F) :
    ∃ D : Operators C a, (∀ i, IsRegular step(a,i)) ∧
      (∀ i v, ∃ n : ℕ, ∀ k ≥ n, (D.D i)^[k] v ∈
        adic(a.T) • (⊤ : Submodule B(a.T) (value C a.T))) := by
  choose δ D hr hδ hd hn using pqc_operator C a
  have hcomm (i j : Fin d) (hij : i ≠ j) (v : value C a.T) :
      step(a,j) • step(a,i) • D i (D j v) =
      (res C (a.dilation j ≫ a.dilation i) v - res C (a.dilation i) v) -
      (res C (a.dilation j) v - v) := by
    rw [hd,smul_sub,← a.fixes hij,← res_smul,a.fixes hij,hd,map_sub,res_comp]
  refine ⟨⟨δ,D,?_,?_,?_,?_⟩,hr,hn⟩
  · intro i r
    rw [hδ,add_comm,sub_add_cancel]
  · intro i v
    rw [hd,add_comm,sub_add_cancel]
    rfl
  · intro i r v
    apply pqc_reg C _ (hr i)
    dsimp only
    rw [hd,res_smul,smul_add,← mul_smul,hδ,sub_smul,smul_comm step(a,i),hd,smul_sub]
    abel
  intro i j v
  by_cases hij : i = j
  · rw [hij]
  apply pqc_reg C _ (hr j)
  apply pqc_reg C _ (hr i)
  dsimp only
  rw [smul_comm step(a,i) _ (D i _),hcomm i j hij,hcomm j i (Ne.symm hij),a.dilation_comm i j,sub_sub_sub_comm]

private theorem pqc_dense (a : Lift p F) (x : B(a.T)) :
    ∃ z : Ah(R), x - a.includeBase z ∈ adic(a.T) := by
  let y := PowerSeries.constantCoeff (a.chart.symm x)
  obtain ⟨v,hv⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p.val : R)) 1 y
  have he := Ideal.mem_map_of_mem (a.chart.toRingHom.comp PowerSeries.C) hv
  erw [Ideal.map_map,Ideal.map_pow,pow_one,Ideal.map_span,Set.image_singleton,map_natCast,
    map_sub] at he
  refine ⟨constIncl R v,?_⟩
  rw [a.inc_const,← sub_add_sub_cancel x (a.chart (PowerSeries.C y))]
  apply Ideal.add_mem
  · have h := Ideal.sub_mem _ (Ideal.Quotient.eq.mp
      ((a.residue_all x).symm.trans (a.residue y))) (Ideal.zero_mem _)
    rw [sub_zero,a.ideal,a.h_eq] at h
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)) h
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert ..)) he

private theorem pqc_partial {C : Crystal(p,R)} {a : Lift p F} (D : Operators C a)
    (hr : ∀ i, IsRegular step(a,i)) (j : Fin d) (x : Ah(R)) : D.scalar j (a.includeBase x) =
      a.includeBase (F.lift.partialOp j x) := by
  apply (hr j).left
  dsimp only
  have h := congrArg a.includeBase (F.lift.partial_difference j x)
  rw [map_mul,map_mul,a.inc_h,a.inc_t,map_sub] at h
  have he : ρ(a.dilation j) (a.includeBase x) = a.includeBase (F.lift.shift j x) :=
    RingHom.congr_fun (a.shift_inc j) x
  rw [D.quotient] at he
  rw [h,← he,add_sub_cancel_left]

private theorem pqc_prime {C : Crystal(p,R)} {a : Lift p F} (D : Operators C a)
    (hr : ∀ i, IsRegular step(a,i)) (i : Fin d) (z : Ah(R)) (v : value C a.T) :
    (D.D i)^[p.val] (a.includeBase z • v) - a.includeBase z • (D.D i)^[p.val] v ∈
      adic(a.T) • (⊤ : Submodule B(a.T) (value C a.T)) := by
  let : Module Ah(R) (value C a.T) := Module.compHom _ a.includeBase
  have hl := pqc_partial D hr
  let E : QConnection F (value C a.T) :=
    ⟨D.D,D.commute,fun j x w => by
      change D.D j (a.includeBase x • w) = a.includeBase (F.lift.partialOp j x) • w +
        a.includeBase (F.lift.shift j x) • D.D j w
      rw [D.leibniz,hl]
      exact congrArg (fun r : B(a.T) => _ + r • D.D j w)
        (RingHom.congr_fun (a.shift_inc j) x)⟩
  have hh := frobenius_linear F E p.val p.property i z v
  generalize hx : (D.D i)^[p.val] (a.includeBase z • v) - a.includeBase z • (D.D i)^[p.val] v = w
  have hw : w ∈ Ideal.span {(p.val : Ah(R)),algebraMap S Ah(R) h} •
      (⊤ : Submodule Ah(R) (value C a.T)) := hx ▸ hh
  refine Submodule.smul_induction_on hw (fun r hr v _ => ?_) (fun _ _ hx hy => add_mem hx hy)
  have hm := Ideal.mem_map_of_mem a.includeBase hr
  rw [Ideal.map_span,Set.image_pair,map_natCast,a.inc_h,a.h_eq] at hm
  exact Submodule.smul_mem_smul hm Submodule.mem_top

/-- The p-th iterate is linear modulo the adic ideal on a dense subring.
Finite generation then turns pointwise decay into a uniform bound. -/
private theorem pqc_eval (C : Crystal(p,R)) (a : Lift p F) :
    ∃ D : Operators C a, ∀ (i : Fin d) (n : ℕ), ∃ N : ℕ, ∀ j ≥ N,
      ∀ v : value C a.T, (⇑(D.D i))^[j] v ∈
        Ideal.span {(p.val : B(a.T)), a.chart PowerSeries.X} ^ n •
          (⊤ : Submodule B(a.T) (value C a.T)) := by
  obtain ⟨D,hr,hn⟩ := pqc_ops C a
  have hm : (Ideal.span {(p.val : Dp(p)),algebraMap S Dp(p) Polynomial.X - 1}).map
      (algebraMap Dp(p) B(a.T)) = adic(a.T) := by
    erw [Ideal.map_span,Set.image_pair,map_natCast,map_sub,map_one]
    rfl
  refine ⟨D,fun i n => ?_⟩
  rw [a.h_eq]
  refine pqc_uniform (M := value C a.T) _ _ hm a.includeBase (pqc_dense a) (C.property.2 (op (op a.T))).1
    p.val p.property.pos (D.D i) ?_ (pqc_prime D hr i) (hn i) n
  intro b v
  have he := D.quotient i (algebraMap Dp(p) B(a.T) b)
  have hb : ρ(a.dilation i) (algebraMap Dp(p) B(a.T) b) = algebraMap Dp(p) B(a.T) b :=
    (a.dilation i).hom.map.hom.commutes _
  rw [hb,eq_comm,add_eq_left] at he
  have hz := (hr i).left (he.trans (mul_zero _).symm)
  erw [D.leibniz,hz,hb,zero_smul,zero_add]
  rfl

end Pointed

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Clause c1. Every object in
the initial frame gives a finite projective q-crystal at each prime. -/
theorem crystal_exists (p : Nat.Primes) (X : QObj F) : Nonempty (Associated p X) := by
  sorry

variable {X : QObj F}

/-- A toric lift exists in every frame, including for zero completion. -/
theorem lift_exists (p : Nat.Primes) (F : ZFrame d R) : Nonempty (Lift p F) := by
  obtain ⟨a⟩ := PowerFrame.exists_frame p F
  have hu : specialBase p R (algebraMap S Dp(p) Polynomial.X) = 1 := by
    have := complete_p p.val R
    dsimp only [specialBase]
    rw [AdicCompletion.liftOfComplete_algebraMap,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
  let Y : Test p R :=
    { pair := a.T
      point := (Ideal.Quotient.mk a.T.ideal).comp (a.chart.toRingHom.comp PowerSeries.C)
      over := a.over_base _ hu }
  have hd (i : Fin d) : ∃ u : Y ⟶ Y, ∀ j,
      ρ(u) (a.chart c(p,R,x(F,j))) = (if j = i then qElt p B(Y) else 1) * a.chart c(p,R,x(F,j)) := by
    obtain ⟨f,hf,hi,hb,hc,hs⟩ := a.shift i
    have hp (z v) (hv : Y.point z = Ideal.Quotient.mk _ v) :
        Y.point z = Ideal.Quotient.mk _ (f v) := by
      have h := hi (Ideal.Quotient.eq.mp hv)
      rw [Ideal.mem_comap,map_sub] at h
      exact (Ideal.Quotient.eq.mpr (hc z)).trans (Ideal.Quotient.eq.mpr h)
    obtain ⟨u,he⟩ := pqc_arrow (Y := Y) (Z := Y) f hf hi hb hp
    exact ⟨u,fun j => (RingHom.congr_fun he _).trans (hs j)⟩
  choose u hs using hd
  exact ⟨Y,a.chart,a.parameter,a.ideal,fun _ => rfl,a.toric,u,hs⟩

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Clause c2. Evaluation of the
associated crystal in any second frame is finite projective. -/
theorem evaluation_finite_projective (A : Associated p X) (L : Lift p G) :
    Module.Finite B(L.T) (value A.crystal L.T) ∧ Module.Projective B(L.T) (value A.crystal L.T) := by
  exact A.crystal.property.2 (op (op L.T))

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Clause c3. Evaluation in
any second frame has a quasi-nilpotent q-connection. The iterates tend to
zero uniformly in the (p,h)-adic topology. -/
theorem evaluation_quasi_nilpotent (A : Associated p X) (L : Lift p G) :
    ∃ D : Operators A.crystal L, ∀ (i : Fin e) (n : ℕ), ∃ N : ℕ, ∀ j ≥ N,
      ∀ v : value A.crystal L.T, (⇑(D.D i))^[j] v ∈
        Ideal.span {(p.val : B(L.T)), L.chart PowerSeries.X} ^ n •
          (⊤ : Submodule B(L.T) (value A.crystal L.T)) := by
  exact pqc_eval A.crystal L

local notation "cut(" A "," m ")" => AdjoinRoot ((Polynomial.X : Polynomial A) ^ (m : ℕ))
local notation "rat(" p "," R ")" => Localization.Away ((Subtype.val p : ℕ) : Rp(p,R))
local notation "K(" p "," R "," m ")" => cut(rat(p,R),m)

section Reduction

variable {U : Type} [CommRing U]

/-- The reduction of a lift to U[h]/h^m, with a specified map on coefficients. -/
@[expose] def Lift.reduce (L : Lift p F) (f : Rp(p,R) →+* U) (m : ℕ) :
    B(L.T) →+* cut(U,m) where
  toFun z := AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map f (L.chart.symm z)))
  map_zero' := by rw [map_zero, map_zero, map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add, map_add, map_add]
  map_one' := by
    rw [map_one, map_one, ← map_one (AdjoinRoot.mk (Polynomial.X ^ m)),
      AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hi,
      ← Polynomial.coe_one, Polynomial.coeff_coe, sub_self]
  map_mul' a b := by
    rw [map_mul, map_mul, ← map_mul (AdjoinRoot.mk _), AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
    intro i hi
    have eq := congrArg (fun t : Polynomial U ↦ t.coeff i) (PowerSeries.trunc_trunc_mul_trunc
      (n := m) (PowerSeries.map f (L.chart.symm a)) (PowerSeries.map f (L.chart.symm b)))
    rw [Polynomial.coeff_sub, sub_eq_zero]
    simpa only [← Polynomial.coe_mul, PowerSeries.coeff_trunc, ite_eq_left hi,
      Polynomial.coeff_coe] using eq.symm

/-- Changing coefficients and lowering h-precision commute with reduction of a lift. -/
theorem Lift.reduce_change (L : Lift p F) {W : Type} [CommRing W]
    (f : Rp(p,R) →+* U) (g : U →+* W) {l m : ℕ} (hm : m ≤ l) :
    (parameterMap g hm).comp (L.reduce f l) = L.reduce (g.comp f) m := by
  have eq : (parameterMap g hm).comp (AdjoinRoot.mk (Polynomial.X ^ l)) =
      (AdjoinRoot.mk (Polynomial.X ^ m)).comp (Polynomial.mapRingHom g) := by
    apply Polynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, AdjoinRoot.mk_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C, parameterMap, AdjoinRoot.map_of]
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, Polynomial.coe_mapRingHom,
        Polynomial.map_X, parameterMap, AdjoinRoot.map_root]
  ext1 z
  change (parameterMap g hm).comp (AdjoinRoot.mk _) (PowerSeries.trunc l
    (PowerSeries.map f (L.chart.symm z))) = AdjoinRoot.mk _ (PowerSeries.trunc m
      (PowerSeries.map (g.comp f) (L.chart.symm z)))
  rw [eq, RingHom.comp_apply, Polynomial.coe_mapRingHom, AdjoinRoot.mk_eq_mk,
    Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_map, PowerSeries.coeff_trunc,
    PowerSeries.coeff_trunc, ite_eq_left hi, ite_eq_left (hi.trans_le hm),
    PowerSeries.coeff_map, PowerSeries.coeff_map, RingHom.comp_apply, sub_self]

end Reduction

local notation "π(" L "," p "," R "," m ")" => Lift.reduce L (algebraMap Rp(p,R) rat(p,R)) m
local notation "ι(" L "," m ")" => Lift.reduce L (RingHom.id _) m

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Put the two given frames in
positions zero and one for the evaluation of Lemma I.3.5.7.1. -/
@[expose] def frames (F : ZFrame d R) (G : ZFrame e R) : Fin 2 → Σ n, ZFrame n R :=
  ![⟨d, F⟩, ⟨e, G⟩]

local notation "pairEnv(" p "," F "," G ")" =>
  Envelope (Subtype.val p) (fun i ↦ Sigma.snd (frames F G i))

/-- Evaluate a ring identified with the mixed envelope on the ordinary
diagonal, using the order-zero map of Lemma I.3.5.7.1. -/
@[expose] def diagonalMap {T : Test p R} (E : pairEnv(p,F,G)) (j : B(T) ≃+* E.test.B)
    (m : ℕ) (hm : 1 ≤ m) : B(T) →+* K(p,R,m) :=
  (toDiagonal p.val 2 R m).comp ((evaluate E 0 m hm).comp j.toRingHom)

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The mixed double envelope as a
coproduct on the pointed site. Its ambient legs on R and both restrictions
of the ordinary diagonal are specified. -/
structure Mixed (a : Lift p F) (b : Lift p G) where
  E : pairEnv(p,F,G)
  T : Test p R
  left : a.T ⟶ T
  right : b.T ⟶ T
  coproduct : Limits.IsColimit (Limits.BinaryCofan.mk left right)
  ring : B(T) ≃+* E.test.B
  ideal : T.pair.ideal = E.test.J.comap ring.toRingHom
  delta : ∀ r, ring (T.pair.delta.delta r) = E.test.delta.delta (ring r)
  first : ∀ r, ring (ρ(left) (a.chart c(p,R,r))) =
    E.incl (PowerSeries.C (factor p.val (n := 2) 0 r))
  second : ∀ r, ring (ρ(right) (b.chart c(p,R,r))) =
    E.incl (PowerSeries.C (factor p.val (n := 2) 1 r))
  leg₀ : ∀ m (hm : 1 ≤ m),
    (diagonalMap (T := T) E ring m hm).comp ρ(left) =
      π(a,p,R,m)
  leg₁ : ∀ m (hm : 1 ≤ m),
    (diagonalMap (T := T) E ring m hm).comp ρ(right) =
      π(b,p,R,m)

/-- The mixed double q-PD envelope gives a site coproduct for every pair
of lifts. This includes the identifications on the two ambient factors. -/
theorem mixed_exists (a : Lift p F) (b : Lift p G) : Nonempty (Mixed a b) := by
  sorry

variable {a : Lift p F} {b : Lift p G} {c : Lift p H}

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Equation (I.3.5.7.1)
gives the two restrictions used in the integral comparison (cₐ)⁻¹ cᵦ. -/
@[expose] def mixedIso (C : Crystal(p,R)) (P : Mixed a b) :
    (extendScalars ρ(P.right)).obj (value C b.T) ≅
      (extendScalars ρ(P.left)).obj (value C a.T) :=
  (CrystalEvaluation.baseChange (rings p R) P.right.op.op).app C ≪≫
    ((CrystalEvaluation.baseChange (rings p R) P.left.op.op).app C).symm

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. The evaluation of
(cₐ)⁻¹ cᵦ at s = 0, from the b-evaluation to the a-evaluation. -/
@[expose] def comparison (C : Crystal(p,R)) (P : Mixed a b) (m : ℕ) (hm : 1 ≤ m) :
    (extendScalars π(b,p,R,m)).obj (value C b.T) ≅
      (extendScalars π(a,p,R,m)).obj (value C a.T) :=
  TaylorCrystal.evaluate (diagonalMap (T := P.T) P.E P.ring m hm)
    (P.leg₀ m hm) (P.leg₁ m hm) (mixedIso C P)

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c1. Mixed diagonal
evaluation induces an isomorphism over Rₚ[1/p][h]/h^m. -/
theorem comparison_isIso (A : Associated p X) (P : Mixed A.source b) (m : ℕ) (hm : 1 ≤ m) :
    IsIso (comparison A.crystal P m hm).hom := by
  exact Iso.isIso_hom _

section Logarithms

variable {U : Type} [CommRing U]

local notation "baseChange(" j "," C "," L ")" => (Functor.obj (extendScalars j) (value C (Lift.T L)) : ModuleCat _)

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Data for computing (I.3.4.1.3)
on the base-changed evaluation. The Jackson operators descend from restriction
on the lift, with the twisted scalar rule on all vectors. LogData records the
inverse identities for the denominators, including the unit log(q)/h. -/
structure Logarithm (C : Crystal(p,R)) (L : Lift p F) (m : ℕ) (j : B(L.T) →+* U) where
  original : Operators C L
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
@[expose] def Horizontal (C : Crystal(p,R)) (a : Lift p F) (b : Lift p G)
    (m : ℕ) (j : B(a.T) →+* U) (l : B(b.T) →+* U)
    (f : baseChange(l,C,b) ⟶ baseChange(j,C,a)) : Prop :=
  ∃ (A : Logarithm C a m j) (B' : Logarithm C b m l), ∀ i v,
    A.coeff.log (j (a.chart c(p,R,x(F,i)))) (A.D i) (f v) =
      ∑ t : Fin e, A.coeff.log (j (a.chart c(p,R,x(F,i)))) (A.scalar i)
        (l (b.chart c(p,R,x(G,t)))) •
          f (B'.coeff.log (l (b.chart c(p,R,x(G,t)))) (B'.D t) v)

end Logarithms

section Triple

open TauCeti TaylorCrystal
local notation "qT(" Y ")" => qElt p B(Y)
local notation "J(" T ")" => Ideal.span {(p.val : PDTest.B T), PDTest.q T - 1}
local notation "Q" => algebraMap S Ah(R) Polynomial.X
local notation "diag(" P "," m "," hm ")" => diagonalMap (T := Mixed.T P) (Mixed.E P) (Mixed.ring P) m hm

private theorem Mixed.base (P : Mixed a b) : qT(P.T) - 1 ∈ P.T.pair.ideal := by
  have h := P.left.hom.map_ideal a.T.pair.base_mem
  erw [Ideal.mem_comap,← a.parameter,a.h_eq,map_sub,map_one,pqc_q] at h
  exact h

private def Mixed.asTest (P : Mixed a b) : PDTest p.val where
  B := B(P.T)
  delta := P.T.pair.delta
  q := qT(P.T)
  J := P.T.pair.ideal
  toric := by
    rw [← pqc_q P.left]
    exact (P.left.hom.map_delta _).symm.trans
      ((congrArg ρ(P.left) a.q_delta).trans (map_zero _))
  base := P.base
  complete := (complete_over P.E.test P.ring _ P.ideal P.base).1
  closed := (complete_over P.E.test P.ring _ P.ideal P.base).2
  preg := by
    rw [← map_natCast P.ring.symm]
    exact regular_equiv _ P.E.test.preg
  regular := P.T.pair.regular
  pre := by
    let := P.T.pair.delta
    exact P.T.pair.gamma_mem.trans (QCrys.gammaIdeal_le_frobeniusPreimageIdeal _ _)
  gamma := by
    let := P.T.pair.delta
    exact fun _ hz => ((QCrys.mem_gammaIdeal P.T.pair.regular).mp (P.T.pair.gamma_mem hz)).2.2

private theorem Mixed.ends (P : Mixed a b) :
    Endpoints P.asTest F G (ρ(P.left).comp a.includeBase) (ρ(P.right).comp b.includeBase) := by
  have ha : (ρ(P.left).comp a.includeBase) Q = qT(P.T) :=
    (congrArg ρ(P.left) a.inc_q).trans (pqc_q P.left)
  have hb : (ρ(P.right).comp b.includeBase) Q = qT(P.T) :=
    (congrArg ρ(P.right) b.inc_q).trans (pqc_q P.right)
  refine ⟨ha,hb,?_,?_,?_⟩
  · let f := Ideal.Quotient.mk P.T.pair.ideal
    have he : f.comp (ρ(P.left).comp a.includeBase) = f.comp (ρ(P.right).comp b.includeBase) := by
      apply MixedTest.lift_ext ⊥
      · erw [RingHom.comp_apply,ha,← map_one f,← map_sub,Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
        exact P.base
      · exact congrArg f (ha.trans hb.symm)
      intro x
      change f (ρ(P.left) (a.includeBase (constIncl R x))) =
        f (ρ(P.right) (b.includeBase (constIncl R x)))
      rw [a.inc_const,b.inc_const]
      exact (P.left.point _ _ (a.residue _)).symm.trans (P.right.point _ _ (b.residue _))
    exact fun x => Ideal.Quotient.eq.mp (RingHom.congr_fun he x)
  · intro i
    change P.T.pair.delta.delta (ρ(P.left) (a.includeBase (F.lift.t i))) = 0
    rw [a.inc_t]
    exact (P.left.hom.map_delta _).symm.trans
      ((congrArg ρ(P.left) (a.toric i)).trans (map_zero _))
  intro i
  change P.T.pair.delta.delta (ρ(P.right) (b.includeBase (G.lift.t i))) = 0
  rw [b.inc_t]
  exact (P.right.hom.map_delta _).symm.trans
    ((congrArg ρ(P.right) (b.toric i)).trans (map_zero _))

private theorem Mixed.desc (P : Mixed a b) {Y : Test p R} (l : a.T ⟶ Y) (r : b.T ⟶ Y) :
    ∃ u : P.T ⟶ Y, P.left ≫ u = l ∧ P.right ≫ u = r :=
  ⟨P.coproduct.desc (Limits.BinaryCofan.mk l r),
    P.coproduct.fac _ ⟨Limits.WalkingPair.left⟩, P.coproduct.fac _ ⟨Limits.WalkingPair.right⟩⟩

/-- The coproduct in the given witness supplies a section of the map
from a mixed test with the same endpoints. -/
private theorem Mixed.surjective (P : Mixed a b) (A : MixedTest F G p.val) :
    Function.Surjective (A.toTest P.ends) := by
  obtain ⟨f,hf⟩ := a.leg A.test A.left A.endpoints.first
  obtain ⟨g,hg⟩ := b.leg A.test A.right A.endpoints.second
  obtain ⟨hd,hi,hq⟩ := pqc_delta_leg a A.test A.left A.endpoints.first A.endpoints.x f hf
  let hr := (pair_regular A).1
  obtain ⟨l,hl⟩ := pqc_leg_arrow a A.test hr f hd hi hq
  obtain ⟨r,hr'⟩ := pqc_other a b A.test hr f hd hi hq g (by rw [hf,hg]; exact A.endpoints)
  obtain ⟨td,ti,tl,tr⟩ := A.toTest_spec P.ends
  have h₁ : (A.toTest P.ends).comp f = ρ(P.left) := by
    apply a.ext_map P.asTest
    · erw [← a.inc_q,← RingHom.comp_apply,RingHom.comp_assoc,hf,tl,P.ends.first]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    erw [RingHom.comp_assoc,hf,tl]
    rfl
  have h₂ : (A.toTest P.ends).comp g = ρ(P.right) := by
    apply b.ext_map P.asTest
    · erw [← b.inc_q,← RingHom.comp_apply,RingHom.comp_assoc,hg,tr,P.ends.second]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    erw [RingHom.comp_assoc,hg,tr]
    rfl
  obtain ⟨v,hv⟩ := pqc_arrow_over a l P.left (A.toTest P.ends) td.map_delta ti (by
    erw [hl]; exact h₁)
  obtain ⟨u,hu,hu'⟩ := P.desc l r
  have h : u ≫ v = 𝟙 _ := by
    apply Limits.BinaryCofan.IsColimit.hom_ext P.coproduct
    · change P.left ≫ u ≫ v = P.left ≫ 𝟙 _
      rw [← Category.assoc,hu,Category.comp_id]
      apply pqc_ext
      change ρ(v).comp ρ(l) = ρ(P.left)
      erw [hv,hl]; exact h₁
    · change P.right ≫ u ≫ v = P.right ≫ 𝟙 _
      rw [← Category.assoc,hu',Category.comp_id]
      apply pqc_ext
      change ρ(v).comp ρ(r) = ρ(P.right)
      erw [hv,hr']; exact h₂
  intro x
  refine ⟨ρ(u) x,?_⟩
  have hh := congrArg (fun w : P.T ⟶ P.T => ρ(w) x) h
  change ρ(v) (ρ(u) x) = x at hh
  erw [hv] at hh
  exact hh

private theorem Lift.nil (a : Lift p F) (m : ℕ) :
    ((ι(a,m).comp a.includeBase) Q - 1)^m = 0 := by
  rw [RingHom.comp_apply,a.inc_q,← map_one ι(a,m),← map_sub,← a.h_eq,← map_pow,← map_pow]
  change AdjoinRoot.mk _ (PowerSeries.trunc m (PowerSeries.map (RingHom.id _)
    (a.chart.symm (a.chart _)))) = 0
  rw [RingEquiv.symm_apply_apply,map_pow,PowerSeries.map_X,AdjoinRoot.mk_eq_zero]
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [PowerSeries.coeff_trunc,ite_eq_left hi,PowerSeries.coeff_X_pow]
  rw [ite_eq_right hi.ne]

private theorem Lift.same (a : Lift p F) (b : Lift p G) (m : ℕ) :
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
  have hh := congrArg (diagonalInclusion p.val R m) (a.nil m)
  erw [map_pow,map_sub,map_one,map_zero,← RingHom.comp_apply,a.same a,RingHom.comp_apply,a.inc_q] at hh
  exact ⟨m,hh⟩

private theorem Mixed.unique (P : Mixed a b) (m : ℕ) (hm : 1 ≤ m)
    (f : B(P.T) →+* K(p,R,m)) (ha : f.comp ρ(P.left) = π(a,p,R,m))
    (hb : f.comp ρ(P.right) = π(b,p,R,m))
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
  · erw [← A.endpoints.first,← RingHom.comp_apply,he,RingHom.comp_apply,a.inc_q]
    exact a.nil_rat m
  · obtain ⟨N,hN⟩ := hf
    exact ⟨N,fun z => hN (t z)⟩
  obtain ⟨N,hN⟩ := evaluation_bound P.E hm
  exact ⟨N,fun z => hN (P.ring (t z))⟩

private theorem Lift.bounded_ext (a : Lift p F) (m : ℕ)
    (f : B(a.T) →+* K(p,R,m)) (hf : f.comp a.includeBase = π(a,p,R,m).comp a.includeBase)
    (hb : ∃ N : ℕ, ∀ z, ∃ y, (p.val : K(p,R,m)) ^ N * f z = diagonalInclusion p.val R m y) :
    f = π(a,p,R,m) := by
  let A := mixedTest F F p.val
  let t := A.toTest a.endpoint
  have ht := A.toTest_spec a.endpoint
  have he : (π(a,p,R,m).comp t).comp A.left = π(a,p,R,m).comp a.includeBase := by
    erw [RingHom.comp_assoc,ht.2.2.1]
  have h : π(a,p,R,m).comp t = f.comp t := by
    refine diagonal_ext A _ _ ?_ ?_ ?_ ?_ ?_
    · erw [he,RingHom.comp_assoc,ht.2.2.1,hf]
    · erw [RingHom.comp_assoc,RingHom.comp_assoc,ht.2.2.2,hf]
    · erw [← A.endpoints.first,← RingHom.comp_apply,he,RingHom.comp_apply,a.inc_q]
      exact a.nil_rat m
    · refine ⟨0,fun z => ⟨ι(a,m) (t z),?_⟩⟩
      rw [pow_zero,one_mul]
      exact (RingHom.congr_fun (a.reduce_change (RingHom.id _)
        (algebraMap Rp(p,R) rat(p,R)) (le_refl m)) (t z)).symm
    obtain ⟨N,hN⟩ := hb
    exact ⟨N,fun z => hN (t z)⟩
  obtain ⟨g,hg⟩ := a.leg A.test A.right A.endpoints.second
  have hl : t.comp g = RingHom.id B(a.T) := a.retraction A g hg
  exact RingHom.ext fun x => (congrArg f (RingHom.congr_fun hl x).symm).trans
    ((RingHom.congr_fun h.symm (g x)).trans (congrArg π(a,p,R,m) (RingHom.congr_fun hl x)))

/-- Use one test for all three lifts. The common denominator bound extends
the diagonal identities from the constant lifts to their completions. -/
private theorem pqc_triple (a : Lift p F) (b : Lift p G) (c : Lift p H) (m : ℕ) :
    ∃ (Y : Test p R) (l : a.T ⟶ Y) (u : b.T ⟶ Y) (r : c.T ⟶ Y) (t : B(Y) →+* K(p,R,m)),
      t.comp ρ(l) = π(a,p,R,m) ∧ t.comp ρ(u) = π(b,p,R,m) ∧ t.comp ρ(r) = π(c,p,R,m) ∧
      ∃ N : ℕ, ∀ z, ∃ y, (p.val : K(p,R,m)) ^ N * t z = diagonalInclusion p.val R m y := by
  let E := mixedTriple F G H p.val
  obtain ⟨f,hf⟩ := a.leg E.test E.left E.ab.first
  obtain ⟨g,hg⟩ := b.leg E.test E.middle E.ab.second
  obtain ⟨j,hj⟩ := c.leg E.test E.right E.bc.second
  obtain ⟨hd,hi,hq⟩ := pqc_delta_leg a E.test E.left E.ab.first E.ab.x f hf
  let hr := triple_regular (mixedTest G H p.val) E
  obtain ⟨l,hl⟩ := pqc_leg_arrow a E.test hr f hd hi hq
  obtain ⟨u,hu⟩ := pqc_other a b E.test hr f hd hi hq g (by rw [hf,hg]; exact E.ab)
  obtain ⟨r,hr'⟩ := pqc_other a c E.test hr f hd hi hq j (by rw [hf,hj]; exact E.ac)
  obtain ⟨t,ht,ht',ht'',N,hN⟩ := joint_diagonal E _ (a.nil m)
  refine ⟨_,l,u,r,t,?_,?_,?_,N,hN⟩
  · apply a.bounded_ext m
    · erw [RingHom.comp_assoc,hl,hf,ht]
      exact a.same a m
    exact ⟨N,fun z => hN (ρ(l) z)⟩
  · apply b.bounded_ext m
    · erw [RingHom.comp_assoc,hu,hg,ht']
      exact a.same b m
    exact ⟨N,fun z => hN (ρ(u) z)⟩
  · apply c.bounded_ext m
    · erw [RingHom.comp_assoc,hr',hj,ht'']
      exact a.same c m
    exact ⟨N,fun z => hN (ρ(r) z)⟩

section Compare

variable {W : Type} [CommRing W] {Y Z T : Test p R}

private def pqc_bc (C : Crystal(p,R)) (l : T ⟶ Y) :
    (extendScalars ρ(l)).obj (value C T) ≅ value C Y :=
  (CrystalEvaluation.baseChange (rings p R) l.op.op).app C

private theorem pqc_bc_gen (C : Crystal(p,R)) (l : T ⟶ Y) (v : value C T) :
    (pqc_bc C l).hom (gen ρ(l) _ v) = res C l v :=
  extension_gen ρ(l) (M := value C T) (N := value C Y) (C.obj.map l.op.op) v

private def pqc_at (C : Crystal(p,R)) (l : T ⟶ Y) (t : B(Y) →+* W) {j : B(T) →+* W}
    (h : t.comp ρ(l) = j) :
    (extendScalars j).obj (value C T) ≅ (extendScalars t).obj (value C Y) :=
  (through t h (value C T)).symm ≪≫ (extendScalars t).mapIso (pqc_bc C l)

private theorem pqc_at_gen (C : Crystal(p,R)) (l : T ⟶ Y) (t : B(Y) →+* W) {j : B(T) →+* W}
    (h : t.comp ρ(l) = j) (x : value C T) :
    (pqc_at C l t h).hom (gen j _ x) = gen t _ (res C l x) := by
  have he : (through t h (value C T)).inv (gen j _ x) = gen t _ (gen ρ(l) _ x) := by
    rw [← through_gen t h _ x,Iso.hom_inv_id_apply]
  change (extendScalars t).map (pqc_bc C l).hom ((through t h (value C T)).inv _) = _
  rw [he,← pqc_bc_gen C l x]
  rfl

private theorem pqc_at_change (C : Crystal(p,R)) (l : T ⟶ Y) (u : Y ⟶ Z) (k : T ⟶ Z)
    (hk : l ≫ u = k) (s : B(Y) →+* W) (t : B(Z) →+* W) (hs : t.comp ρ(u) = s)
    {j : B(T) →+* W} (h : t.comp ρ(k) = j) (hl : s.comp ρ(l) = j)
    (v : (extendScalars ρ(l)).obj (value C T)) :
    (pqc_at C k t h).hom (moved ρ(l) s hl _ v) =
      gen t _ (res C u ((pqc_bc C l).hom v)) := by
  refine gen_induct ρ(l) (value C T) (fun v =>
    (pqc_at C k t h).hom (moved ρ(l) s hl _ v) =
      gen t _ (res C u ((pqc_bc C l).hom v))) ?_ ?_ v
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,map_add,map_add]
    exact (map_add ((extendRestrictScalarsAdj t).unit.app (value C Z)).hom _ _).symm
  intro b v
  rw [moved_scalar,moved_gen,map_smul,pqc_at_gen,map_smul,pqc_bc_gen,res_smul,
    res_comp,hk,gen_scalar,← RingHom.comp_apply,hs]

end Compare

private theorem pqc_triangle (C : Crystal(p,R)) (P : Mixed a b) (m : ℕ) (hm : 1 ≤ m)
    {Y : Test p R} (l : a.T ⟶ Y) (r : b.T ⟶ Y) (t : B(Y) →+* K(p,R,m))
    (hl : t.comp ρ(l) = π(a,p,R,m)) (hr : t.comp ρ(r) = π(b,p,R,m))
    (ht : ∃ N : ℕ, ∀ z, ∃ y, (p.val : K(p,R,m)) ^ N * t z = diagonalInclusion p.val R m y) :
    (comparison C P m hm).hom ≫ (pqc_at C l t hl).hom = (pqc_at C r t hr).hom := by
  obtain ⟨u,hu,hv⟩ := P.desc l r
  have he : t.comp ρ(u) = diag(P,m,hm) := by
    apply P.unique m hm
    · exact (congrArg (fun f => t.comp ρ(f)) hu).trans hl
    · exact (congrArg (fun f => t.comp ρ(f)) hv).trans hr
    · obtain ⟨N,hN⟩ := ht
      exact ⟨N,fun z => hN (ρ(u) z)⟩
  apply ExtendScalars.hom_ext
  intro v
  change (pqc_at C l t hl).hom ((TaylorCrystal.evaluate diag(P,m,hm) (P.leg₀ m hm)
    (P.leg₁ m hm) (mixedIso C P)).hom (gen π(b,p,R,m) _ v)) = _
  rw [evaluate_gen]
  refine (pqc_at_change C P.left u l hu _ t he hl (P.leg₀ m hm)
    ((mixedIso C P).hom (gen ρ(P.right) _ v))).trans ?_
  change gen t _ (res C u ((pqc_bc C P.left).hom ((pqc_bc C P.left).inv
    ((pqc_bc C P.right).hom (gen ρ(P.right) _ v))))) = _
  rw [Iso.inv_hom_id_apply,pqc_bc_gen,res_comp,hv]
  exact (pqc_at_gen C r t hr v).symm

private theorem pqc_mul (C : Crystal(p,R)) (P : Mixed a b) (V : Mixed b c) (W : Mixed a c)
    (m : ℕ) (hm : 1 ≤ m) :
    (comparison C V m hm).hom ≫ (comparison C P m hm).hom =
      (comparison C W m hm).hom := by
  obtain ⟨Y,l,u,r,t,hl,hu,hr,ht⟩ := pqc_triple a b c m
  rw [← cancel_mono (pqc_at C l t hl).hom,Category.assoc,
    pqc_triangle C P m hm l u t hl hu ht,pqc_triangle C V m hm u r t hu hr ht,
    pqc_triangle C W m hm l r t hl hr ht]

end Triple

/-- The integral lattice is embedded coefficient by coefficient. -/
private theorem pqc_inclusion_injective (F : ZFrame d R) (p : Nat.Primes) (m : ℕ) :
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
private theorem pqc_reduce_surjective (L : Lift p F) (m : ℕ) :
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

section HorizontalProof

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
  denominators ι(a,m) loc(p,R,m) _ (a.integral m) (pqc_reduce_surjective a m)
    (root_localization (pqc_inclusion_injective F p m)) z

private theorem Lift.ker (a : Lift p F) (m : ℕ) (v : B(a.T)) :
    π(a,p,R,m) v = 0 ↔ (a.chart PowerSeries.X)^m ∣ v := by
  rw [← a.integral,RingHom.comp_apply,← map_zero loc(p,R,m),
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

private theorem pqc_fixed {C : Crystal(p,R)} {a : Lift p F} (D : Operators C a)
    (hr : ∀ i, IsRegular step(a,i)) (i : Fin d) (m : ℕ) (v : B(a.T)) :
    D.scalar i (a.chart PowerSeries.X ^ m * v) =
      a.chart PowerSeries.X ^ m * D.scalar i v := by
  apply (hr i).left
  dsimp only
  have he : ρ(a.dilation i) (a.chart PowerSeries.X) = a.chart PowerSeries.X := by
    rw [a.h_eq,map_sub,map_one,pqc_q]
  have hx := D.quotient i (a.chart PowerSeries.X ^ m * v)
  rw [map_mul,map_pow,he,D.quotient,mul_add,add_right_inj] at hx
  rw [← hx,mul_left_comm]

private theorem pqc_data {C : Crystal(p,R)} {a : Lift p F} (D : Operators C a)
    (hr : ∀ i, IsRegular step(a,i)) {m : ℕ} (k : Bm(R,m) →+* K(p,R,m))
    (hk : k.comp (precMap R m) = π(a,p,R,m).comp a.includeBase) :
    Nonempty (AtFrame F k π(a,p,R,m) (value C a.T) coords(a) D.D D.scalar) := by
  have hb (z) : k (precMap R m z) = π(a,p,R,m) (a.includeBase z) := RingHom.congr_fun hk z
  have ht : ((finiteLog R m).map k).h = π(a,p,R,m) (a.chart PowerSeries.X) :=
    (hb _).trans (congrArg _ a.inc_h)
  have ha (i : Fin d) (v) (hv : π(a,p,R,m) v = 0) : π(a,p,R,m) (D.scalar i v) = 0 := by
    obtain ⟨w,rfl⟩ := (a.ker m _).mp hv
    exact (a.ker m _).mpr ⟨_,pqc_fixed D hr _ _ _⟩
  have hu : IsUnit (p.val : K(p,R,m)) := unit_nat p.property.pos
  choose δ T hδ hT hv hx using fun i => specialize π(a,p,R,m) (value C a.T)
    hu (a.fraction m) ρ(a.dilation i) (D.scalar i) (D.D i) _ (hr i)
    (D.quotient i) (D.leibniz i) (ha i)
  refine ⟨⟨T,δ,hT,hδ,?_,?_,?_,?_,?_⟩⟩
  · intro i r v
    rw [hv,ht,map_mul]
  · intro i r s
    rw [hx,ht,map_mul]
  · intro i
    rw [hb,a.inc_t]
  · intro i x
    rw [hb,hδ,pqc_partial D hr,hb]
  intro i
  have h := D.quotient i (a.chart PowerSeries.X)
  rw [a.h_eq,map_sub,map_one,pqc_q,eq_comm,add_eq_left] at h
  rw [← a.h_eq] at h
  rw [ht,hδ,(hr i).left (h.trans (mul_zero _).symm),map_zero]

/-- Lift the scalar direction to the crystal value on a mixed test. It
restricts to the prescribed operator on the moving leg and kills the fixed one. -/
private theorem pqc_direction {C : Crystal(p,R)} {a : Lift p F} (b : Lift p G)
    (D : Operators C a) (i : Fin d) {Y : Test p R} (l : b.T ⟶ Y) (r : a.T ⟶ Y)
    (σ : B(Y) →+* B(Y)) (δ : B(Y) →+ B(Y)) (z : B(Y))
    (hd : ∀ x, σ (Y.pair.delta.delta x) = Y.pair.delta.delta (σ x))
    (hi : Y.pair.ideal ≤ Y.pair.ideal.comap σ)
    (hl : σ.comp ρ(l) = ρ(l)) (hr : σ.comp ρ(r) = ρ(r).comp ρ(a.dilation i))
    (hz : IsRegular z) (hu : ρ(r) step(a,i) = z)
    (he : ∀ x, z * δ x = σ x - x)
    (hn : ∀ x, ∃ n : ℕ, ∀ k ≥ n, δ^[k] x ∈
      Ideal.span {(p.val : B(Y)),qElt p B(Y)-1}) :
    ∃ E : value C Y →+ value C Y, (∀ x v, E (x • v) = δ x • v + σ x • E v) ∧
      (∀ v, E (res C r v) = res C r (D.D i v)) ∧ (∀ v, E (res C l v) = 0) := by
  obtain ⟨s,hs⟩ := pqc_arrow_over b l l σ hd hi hl
  have h₁ : l ≫ s = l := pqc_ext (show ρ(s).comp ρ(l) = ρ(l) by rw [hs,hl])
  have h₂ : r ≫ s = a.dilation i ≫ r :=
    pqc_ext (show ρ(s).comp ρ(r) = ρ(r).comp ρ(a.dilation i) by rw [hs,hr])
  obtain ⟨E,hE,_⟩ := pqc_pair_op C l s δ z h₁ hz (by rw [hs]; exact he) hn
  have hreg := pqc_reg C Y hz
  refine ⟨E,?_,?_,?_⟩
  · intro x v
    apply hreg
    dsimp only
    rw [hE,res_smul,hs,smul_add,← mul_smul,he,sub_smul,smul_comm z,hE,smul_sub]
    abel
  · intro v
    have h : res C (a.dilation i) v = v + step(a,i) • D.D i v := D.action i v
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
  refine ⟨?_,a.shift_right_comp T r hr i,?_,fun x => ?_⟩
  · apply b.ext_map T.test
    · erw [← b.inc_q,← RingHom.comp_apply,RingHom.comp_assoc,hl,sigma_left,T.endpoints.first]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [RingHom.comp_assoc,hl,sigma_left]
  · erw [map_mul,← a.inc_t,← RingHom.comp_apply,hr,a.h_eq,map_sub,map_one,← a.inc_q,
      ← RingHom.comp_apply,hr,T.endpoints.second]
  obtain ⟨n,hn⟩ := pairD_eventually T i 1 x
  rw [pow_one] at hn
  exact ⟨n,hn⟩

private theorem pqc_diag_pair (P : Mixed a b) (m : ℕ) (hm : 1 ≤ m)
    (T : MixedTest G F p.val) (l : B(b.T) →+* T.test.B) (r : B(a.T) →+* T.test.B)
    (hl : l.comp b.includeBase = T.left) (hr : r.comp a.includeBase = T.right) :
    ∃ t : T.test.B →+* K(p,R,m), t.comp l = π(b,p,R,m) ∧ t.comp r = π(a,p,R,m) ∧
      Uniform p.val loc(p,R,m) t := by
  let A := reversePair T
  let u := A.toTest P.ends
  let t := (diagonalMap (T := P.T) P.E P.ring m hm).comp u
  have he := A.toTest_spec P.ends
  obtain ⟨N,hN⟩ := evaluation_bound P.E hm
  have ht (z) : ∃ y, (p.val : K(p,R,m)) ^ N * t z = loc(p,R,m) y := hN (P.ring (u z))
  refine ⟨t,?_,?_,N,ht⟩
  · refine b.bounded_ext m _ ?_ ⟨N,fun z => ht (l z)⟩
    erw [RingHom.comp_assoc,hl]
    change ((diagonalMap (T := P.T) P.E P.ring m hm).comp u).comp A.right = _
    erw [RingHom.comp_assoc,he.2.2.2,← P.leg₁ m hm]
    rfl
  refine a.bounded_ext m _ ?_ ⟨N,fun z => ht (r z)⟩
  erw [RingHom.comp_assoc,hr]
  change ((diagonalMap (T := P.T) P.E P.ring m hm).comp u).comp A.left = _
  erw [RingHom.comp_assoc,he.2.2.1,← P.leg₀ m hm]
  rfl

private theorem pqc_k (a : Lift p F) (b : Lift p G) (m : ℕ) :
    ∃ k : Bm(R,m) →+* K(p,R,m), k.comp (precMap R m) = π(a,p,R,m).comp a.includeBase ∧
      k.comp (precMap R m) = π(b,p,R,m).comp b.includeBase := by
  have hh : (π(a,p,R,m).comp a.includeBase (algebraMap S Ah(R) h)) ^ m = 0 := by
    rw [RingHom.comp_apply,a.inc_h,← map_pow]
    exact (a.ker _ _).mpr dvd_rfl
  obtain ⟨k,hk⟩ := precision_factor _ hh
  exact ⟨k,hk,hk.trans ((a.same a m).symm.trans (a.same b m))⟩

private structure Double (a : Lift p F) (b : Lift p G) where
  T : MixedTest G F p.val
  u : B(b.T) →+* T.test.B
  v : B(a.T) →+* T.test.B
  hu : u.comp b.includeBase = T.left
  hv : v.comp a.includeBase = T.right
  ud : ∀ x, u (b.T.pair.delta.delta x) = T.test.delta.delta (u x)
  ui : b.T.pair.ideal ≤ T.test.J.comap u
  uq : u (qElt p B(b.T)) = T.test.q
  l : b.T ⟶ pqc_site b T.test (pair_regular T).1 u ud ui uq
  r : a.T ⟶ pqc_site b T.test (pair_regular T).1 u ud ui uq
  hl : ρ(l) = u
  hr : ρ(r) = v

private def Double.site (W : Double a b) :=
  pqc_site b W.T.test (pair_regular W.T).1 W.u W.ud W.ui W.uq

private theorem pqc_double (a : Lift p F) (b : Lift p G) : Nonempty (Double a b) := by
  let T := mixedTest G F p.val
  obtain ⟨u,hu⟩ := b.leg T.test T.left T.endpoints.first
  obtain ⟨v,hv⟩ := a.leg T.test T.right T.endpoints.second
  obtain ⟨ud,ui,uq⟩ := pqc_delta_leg b T.test T.left T.endpoints.first T.endpoints.x u hu
  let reg := (pair_regular T).1
  obtain ⟨l,hl⟩ := pqc_leg_arrow b T.test reg u ud ui uq
  obtain ⟨r,hr⟩ := pqc_other b a T.test reg u ud ui uq v (by rw [hu,hv]; exact T.endpoints)
  exact ⟨⟨T,u,v,hu,hv,ud,ui,uq,l,r,hl,hr⟩⟩

private theorem Double.directions (W : Double a b) (C : Crystal(p,R)) (D : Operators C a)
    (D' : Operators C b) (i : Fin d) :
    let : Module W.T.test.B (value C W.site) := inferInstanceAs (Module B(W.site) (value C W.site))
    let : Module (reversePair W.T).test.B (value C W.site) := inferInstanceAs (Module W.T.test.B (value C W.site))
    ∃ (J : Direction W.T (value C W.site) i)
      (L : (j : Fin e) → Direction (reversePair W.T) (value C W.site) j),
      (∀ z, J.op (res C W.r z) = res C W.r (D.D i z)) ∧ (∀ z, J.op (res C W.l z) = 0) ∧
      (∀ j z, (L j).op (res C W.r z) = 0) ∧
      ∀ j z, (L j).op (res C W.l z) = res C W.l (D'.D j z) := by
  obtain ⟨T,u,v,hu,hv,ud,ui,uq,l,r,hl,hr⟩ := W
  let Y := pqc_site b T.test (pair_regular T).1 u ud ui uq
  have hq : qElt p B(Y) = T.test.q := uq
  let : Module T.test.B (value C Y) := inferInstanceAs (Module B(Y) (value C Y))
  let : Module (reversePair T).test.B (value C Y) := inferInstanceAs (Module T.test.B (value C Y))
  obtain ⟨hs,hs',hz,hn⟩ := pqc_coeff a b T u v hu hv i
  obtain ⟨J,hJ,hJr,hJl⟩ := pqc_direction b D i l r (sigma T i) (pairD T i) _
    (sigma_delta T i).map_delta (rightShift T i).ideal (by erw [hl]; exact hs)
    (by erw [hr]; exact hs') (right_coordinate T i).1 (by erw [hr]; exact hz)
    (pairD_spec T i) (by erw [hq]; exact hn)
  have hL (j : Fin e) : ∃ L : Direction (reversePair T) (value C Y) j,
      (∀ z, L.op (res C r z) = 0) ∧ ∀ z, L.op (res C l z) = res C l (D'.D j z) := by
    let A := reversePair T
    obtain ⟨hs,hs',hz,hn⟩ := pqc_coeff b a A v u hv hu j
    obtain ⟨L,hL,hl',hr'⟩ := pqc_direction a D' j r l (sigma A j) (pairD A j) _
      (sigma_delta A j).map_delta (rightShift A j).ideal (by erw [hr]; exact hs)
      (by erw [hl]; exact hs') (right_coordinate A j).1 (by erw [hl]; exact hz)
      (pairD_spec A j) (by erw [hq]; exact hn)
    exact ⟨⟨L,hL⟩,hr',hl'⟩
  choose L hLr hLl using hL
  let W₁ : Direction T (value C Y) i := ⟨J,hJ⟩
  exact ⟨W₁,L,hJr,hJl,hLr,hLl⟩

/-- Evaluate both directional actions on a single mixed test, then use
the logarithmic chain rule after specialization. -/
private theorem pqc_horizontal_at (C : Crystal(p,R)) (P : Mixed a b) (m : ℕ) (hm : 1 ≤ m)
    (k : Bm(R,m) →+* K(p,R,m))
    (hk : k.comp (precMap R m) = π(a,p,R,m).comp a.includeBase)
    (hk' : k.comp (precMap R m) = π(b,p,R,m).comp b.includeBase)
    (D : Operators C a) (D' : Operators C b)
    (E : AtFrame F k π(a,p,R,m) (value C a.T) coords(a) D.D D.scalar)
    (E' : AtFrame G k π(b,p,R,m) (value C b.T) (fun j => b.chart c(p,R,x(G,j))) D'.D D'.scalar)
    (i : Fin d) (z) :
    ((finiteLog R m).map k).log (π(a,p,R,m) (a.chart c(p,R,x(F,i)))) (E.op i)
      ((comparison C P m hm).hom z) =
    ∑ j : Fin e, ((finiteLog R m).map k).log (π(a,p,R,m) (a.chart c(p,R,x(F,i)))) (E.scalar i)
      (π(b,p,R,m) (b.chart c(p,R,x(G,j)))) •
      (comparison C P m hm).hom (((finiteLog R m).map k).log
        (π(b,p,R,m) (b.chart c(p,R,x(G,j)))) (E'.op j) z) := by
  obtain ⟨W⟩ := pqc_double a b
  obtain ⟨J,L,hJr,hJl,hLr,hLl⟩ := W.directions C D D' i
  obtain ⟨T,u,v,hu,hv,ud,ui,uq,l,r,hl,hr⟩ := W
  let Y := pqc_site b T.test (pair_regular T).1 u ud ui uq
  let coeff := (finiteLog R m).map k
  have ha : coeff.h = π(a,p,R,m) (a.chart PowerSeries.X) :=
    (RingHom.congr_fun hk (algebraMap S Ah(R) h)).trans (congrArg π(a,p,R,m) a.inc_h)
  obtain ⟨t,htl,htr,ht⟩ := pqc_diag_pair P m hm T u v hu hv
  have tl : (show B(Y) →+* K(p,R,m) from t).comp ρ(l) = π(b,p,R,m) := by erw [hl]; exact htl
  have tr : (show B(Y) →+* K(p,R,m) from t).comp ρ(r) = π(a,p,R,m) := by erw [hr]; exact htr
  have hp : coeff.h = t (T.test.q-1) := by
    rw [ha,← htr,RingHom.comp_apply,← a.inc_h,← RingHom.comp_apply v,hv,mixed_h]
  let φ := pqc_at C r t tr
  let ψ := pqc_at C l t tl
  have hw := pqc_triangle C P m hm r l t tr tl ht
  let : Module T.test.B (value C Y) := inferInstanceAs (Module B(Y) (value C Y))
  let : Module (reversePair T).test.B (value C Y) := inferInstanceAs (Module T.test.B (value C Y))
  let g := ((extendRestrictScalarsAdj t).unit.app (value C Y)).hom.toAddMonoidHom
  let := loc(p,R,m).toAlgebra
  have := root_localization (pqc_inclusion_injective F p m)
  obtain ⟨_,_⟩ := lattice_complete (p := p.val) (m := m) F
  have h₀ : Uniform p.val loc(p,R,m) π(a,p,R,m) := by
    refine ⟨0,fun z => ⟨ι(a,m) z,?_⟩⟩
    rw [pow_zero,one_mul]
    exact (RingHom.congr_fun (a.integral m) z).symm
  have h₁ (z) : ∃ y, loc(p,R,m) z = π(a,p,R,m) y := by
    obtain ⟨y,rfl⟩ := pqc_reduce_surjective a m z
    exact ⟨y,RingHom.congr_fun (a.integral m) y⟩
  refine horizontal E E' T t g (res C r) (res C l) φ ψ (comparison C P m hm).hom
    i J L (W := cut(Rp(p,R),m)) h₀ h₁ (b.fraction m) ht ?_ ?_ hp
    (pqc_at_gen C r t tr) (pqc_at_gen C l t tl) hw ?_ ?_ hJr hJl hLr hLl
    (gen_scalar t (value C Y)) (pqc_induct C r) z
  · rw [hk',← hu,← RingHom.comp_assoc,htl]
  · rw [hk,← hv,← RingHom.comp_assoc,htr]
  · intro z
    erw [res_smul,hr,← a.inc_t,← RingHom.comp_apply,hv]
    rfl
  · intro j z
    erw [res_smul,hl,← b.inc_t,← RingHom.comp_apply,hu]
    rfl

private theorem pqc_horizontal (C : Crystal(p,R)) (P : Mixed a b) (m : ℕ) (hm : 1 ≤ m) :
    Horizontal C a b m π(a,p,R,m) π(b,p,R,m) (comparison C P m hm).hom := by
  obtain ⟨k,hk,hk'⟩ := pqc_k a b m
  obtain ⟨D,hd,_⟩ := pqc_ops C a
  obtain ⟨D',hd',_⟩ := pqc_ops C b
  obtain ⟨E⟩ := pqc_data D hd k hk
  obtain ⟨E'⟩ := pqc_data D' hd' k hk'
  let coeff := (finiteLog R m).map k
  have ha : coeff.h = π(a,p,R,m) (a.chart PowerSeries.X) :=
    (RingHom.congr_fun hk (algebraMap S Ah(R) h)).trans (congrArg π(a,p,R,m) a.inc_h)
  have hb : coeff.h = π(b,p,R,m) (b.chart PowerSeries.X) :=
    (RingHom.congr_fun hk' (algebraMap S Ah(R) h)).trans (congrArg π(b,p,R,m) b.inc_h)
  refine ⟨⟨D,coeff,ha,E.scalar,E.op,E.gen_scalar,E.gen_op,E.rule,E.scalar_rule⟩,
    ⟨D',coeff,hb,E'.scalar,E'.op,E'.gen_scalar,E'.gen_op,E'.rule,E'.scalar_rule⟩,?_⟩
  exact pqc_horizontal_at C P m hm k hk hk' D D' E E'

end HorizontalProof

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c2. The mixed map
is horizontal for the ordinary connections given by finite logarithms. -/
theorem comparison_horizontal (A : Associated p X) (P : Mixed A.source b)
    (m : ℕ) (hm : 1 ≤ m) :
    Horizontal A.crystal A.source b m π(A.source,p,R,m) π(b,p,R,m)
      (comparison A.crystal P m hm).hom := by
  exact pqc_horizontal A.crystal P m hm

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c3. The three
evaluated comparisons on a triple of frames satisfy (I.3.5.7.5). -/
theorem comparison_mul (A : Associated p X) (P : Mixed A.source b)
    (Q : Mixed b c) (W : Mixed A.source c) (m : ℕ) (hm : 1 ≤ m) :
    (comparison A.crystal Q m hm).hom ≫ (comparison A.crystal P m hm).hom =
      (comparison A.crystal W m hm).hom := by
  exact pqc_mul A.crystal P Q W m hm

local notation "down(" p "," R "," h ")" => parameterMap (RingHom.id rat(p,R)) h

/-- Specializing a lift and then lowering precision is specialization at
the lower precision. -/
theorem reduce_truncate (a : Lift p F) {l m : ℕ} (hl : m ≤ l) :
    down(p,R,hl).comp π(a,p,R,l) = π(a,p,R,m) := by
  exact a.reduce_change _ (RingHom.id _) hl

section Precision

/-- A map from the overlap is determined on the completed lift, since
the only extra scalar inverted there is p. -/
private theorem pqc347_overlap_ext (a : Lift p F) (l : ℕ)
    {W : Type} [CommRing W] {u v : K(p,R,l) →+* W}
    (h : u.comp π(a,p,R,l) = v.comp π(a,p,R,l)) : u = v := by
  have eq (z : Polynomial Rp(p,R)) :
      π(a,p,R,l) (a.chart z) =
        AdjoinRoot.mk _ (z.map (algebraMap Rp(p,R) rat(p,R))) := by
    change AdjoinRoot.mk _ (PowerSeries.trunc l (PowerSeries.map _
      (a.chart.symm (a.chart _)))) = _
    rw [RingEquiv.symm_apply_apply, AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hi, PowerSeries.coeff_map,
      Polynomial.coeff_coe, Polynomial.coeff_map, sub_self]
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (Submonoid.powers (p.val : Rp(p,R)))
    ext1 x
    have he := RingHom.congr_fun h (a.chart (Polynomial.C x : Polynomial Rp(p,R)))
    rw [RingHom.comp_apply, RingHom.comp_apply, eq, Polynomial.map_C, AdjoinRoot.mk_C] at he
    exact he
  · have he := RingHom.congr_fun h (a.chart (Polynomial.X : Polynomial Rp(p,R)))
    rw [RingHom.comp_apply, RingHom.comp_apply, eq, Polynomial.map_X, AdjoinRoot.mk_X] at he
    exact he

/-- The order-zero jet transition agrees with ordinary parameter truncation.
It suffices to compare the two maps on one leg of the envelope. -/
private theorem pqc347_diag_truncate (P : Mixed a b) {l m : ℕ} (hm : 1 ≤ m) (hl : m ≤ l) :
    down(p,R,hl).comp (diagonalMap (T := P.T) P.E P.ring l (hm.trans hl)) =
      diagonalMap (T := P.T) P.E P.ring m hm := by
  let e := RingEquiv.ofBijective (toDiagonal p.val 2 R l)
    (toDiagonal_bijective (0 : Fin 2) l)
  let t := truncateJet (p := p.val) (n := 2) (R := R) (le_refl 0) hl
  let u := (toDiagonal p.val 2 R m).comp (t.comp e.symm.toRingHom)
  have hu : u.comp (diagonalMap (T := P.T) P.E P.ring l (hm.trans hl)) =
      diagonalMap (T := P.T) P.E P.ring m hm := by
    ext1 z
    change toDiagonal p.val 2 R m (t
      (e.symm (e (evaluate P.E 0 l (hm.trans hl) (P.ring z))))) =
        toDiagonal p.val 2 R m (evaluate P.E 0 m hm (P.ring z))
    rw [RingEquiv.symm_apply_apply]
    exact congrArg (toDiagonal p.val 2 R m)
      (RingHom.congr_fun (evaluation_truncate P.E (le_refl 0) hl hm) (P.ring z))
  have h : down(p,R,hl) = u := by
    apply pqc347_overlap_ext a l
    rw [reduce_truncate, ← P.leg₀ l (hm.trans hl), ← RingHom.comp_assoc, hu, P.leg₀]
  rw [h, hu]

/-- Changing the target of a two-sided scalar extension commutes with
specializing the isomorphism, even for different source rings. -/
private theorem pqc347_evaluate_change {A D E K W : Type}
    [CommRing A] [CommRing D] [CommRing E] [CommRing K] [CommRing W]
    {M : ModuleCat.{0} A} {N : ModuleCat.{0} D} {a : A →+* E} {b : D →+* E}
    {s : A →+* K} {t : D →+* K} {s' : A →+* W} {t' : D →+* W}
    {g : E →+* K} {g' : E →+* W} (f : K →+* W) (hf : f.comp g = g')
    (hs : g.comp a = s) (ht : g.comp b = t) (hs' : g'.comp a = s') (ht' : g'.comp b = t')
    (ha : f.comp s = s') (hb : f.comp t = t')
    (w : (extendScalars b).obj N ≅ (extendScalars a).obj M) (x : (extendScalars t).obj N) :
    (TaylorCrystal.evaluate g' hs' ht' w).hom (changeScalars f hb N x) =
      changeScalars f ha M ((TaylorCrystal.evaluate g hs ht w).hom x) := by
  subst g'
  have he : push f hb N ≫ (restrictScalars f).map (TaylorCrystal.evaluate _ hs' ht' w).hom =
      (TaylorCrystal.evaluate _ hs ht w).hom ≫ push f ha M := by
    apply ExtendScalars.hom_ext
    intro v
    change (TaylorCrystal.evaluate _ hs' ht' w).hom (push f hb N (gen t N v)) =
      changeScalars f ha M ((TaylorCrystal.evaluate _ hs ht w).hom (gen t N v))
    rw [push_gen, TaylorCrystal.evaluate_gen, TaylorCrystal.evaluate_gen, changeScalars_comp g f hs ha hs']
  exact congrArg (fun l ↦ l x) he

end Precision

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c4. For all positive
precisions m ≤ l the mixed comparisons commute with reduction. -/
theorem comparison_truncate (A : Associated p X) (P : Mixed A.source b)
    {l m : ℕ} (hm : 1 ≤ m) (hl : m ≤ l)
    (v : (extendScalars π(b,p,R,l)).obj (value A.crystal b.T)) :
    (comparison A.crystal P m hm).hom
        (changeScalars down(p,R,hl) (reduce_truncate b hl) _ v) =
      changeScalars down(p,R,hl) (reduce_truncate A.source hl) _
        ((comparison A.crystal P l (hm.trans hl)).hom v) := by
  exact pqc347_evaluate_change _ (pqc347_diag_truncate P hm hl)
    (P.leg₀ l (hm.trans hl)) (P.leg₁ l (hm.trans hl)) (P.leg₀ m hm) (P.leg₁ m hm)
    (reduce_truncate A.source hl) (reduce_truncate b hl) (mixedIso A.crystal P) v

/-- Specialization on the integral lattice recovers rational specialization
after applying the canonical inclusion of coefficients. -/
theorem reduce_inclusion (a : Lift p F) (m : ℕ) :
    (diagonalInclusion p.val R m).comp ι(a,m) = π(a,p,R,m) := by
  exact a.reduce_change (RingHom.id _) _ (le_refl m)

section IntegralComparison

open TaylorCrystal (LogData moved moved_gen moved_scalar)

variable {U V : Type} [CommRing U] [CommRing V] {m : ℕ}

private theorem pqc_gen_surjective {A : Type} [CommRing A] {j : A →+* U}
    (hj : Function.Surjective j) (N : ModuleCat.{0} A) : Function.Surjective (gen j N) := by
  let := j.toAlgebra
  intro x
  change U ⊗[A] N at x
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, ((extendRestrictScalarsAdj j).unit.app N).hom.map_add _ _⟩
  | tmul u v =>
    obtain ⟨a, rfl⟩ := hj u
    refine ⟨a • v, ?_⟩
    change (1 : U) ⊗ₜ[A] (a • v) = j a ⊗ₜ[A] v
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl

private theorem pqc_moved_injective {A : Type} [CommRing A] {j : A →+* U} {l : A →+* V}
    {f : U →+* V} (hf : Function.Injective f) (hl : f.comp j = l)
    (N : ModuleCat.{0} A) [Module.Projective A N] :
    Function.Injective (moved j f hl N) := by
  let := j.toAlgebra
  let := l.toAlgebra
  let t : U →ₐ[A] V := { f with commutes' := RingHom.congr_fun hl }
  let e := MixedTriple.tensorIso j rfl N
  have he (x : U ⊗[A] N) : moved j f hl N (e.hom x) =
      (MixedTriple.tensorIso l rfl N).hom (t.toLinearMap.rTensor N x) :=
    TaylorCrystal.tensor_change N rfl rfl t hl x
  intro x y hxy
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective x
  obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective y
  rw [he, he] at hxy
  exact congrArg e.hom (Module.Flat.rTensor_preserves_injective_linearMap t.toLinearMap hf
    ((ConcreteCategory.bijective_of_isIso (MixedTriple.tensorIso l rfl N).hom).injective hxy))

/-- The denominator bound makes every required integer invertible on the lattice. -/
private theorem pqc_factorial_unit (p : Nat.Primes) (R : Type) [CommRing R] {m : ℕ}
    (hp : m + 1 < p.val) : IsUnit ((m+1).factorial : cut(Rp(p,R),m)) := by
  let N := (m+1).factorial
  have hn : ¬ p.val ∣ N := mt p.property.dvd_factorial.mp (not_le.mpr hp)
  have h := (Nat.isCoprime_iff_coprime.mpr
    (p.property.coprime_iff_not_dvd.mpr hn).symm).map (Int.castRingHom Rp(p,R))
  simp only [map_natCast] at h
  obtain ⟨a, b, he⟩ := h
  have := MixedJets.padic_complete p.val R
  have hu : IsUnit (N : Rp(p,R)) := by
    apply isUnit_of_mul_isUnit_right (x := a)
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    rw [show a * (N : Rp(p,R)) - 1 = -(b * p.val) by
      rw [← he, sub_add_eq_sub_sub, sub_self, zero_sub]]
    exact IsAdicComplete.le_jacobson (Ideal.span {(p.val : Rp(p,R))})
      (neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  simpa only [map_natCast] using hu.map (AdjoinRoot.of ((Polynomial.X : Polynomial Rp(p,R)) ^ m))

private theorem pqc_log_data (hm : 1 ≤ m) (hu : IsUnit ((m+1).factorial : U))
    (t : U) (ht : t ^ m = 0) : ∃ P : LogData m U, P.h = t := by
  let inv (k : ℕ) := Ring.inverse (k : U)
  let u := ∑ j ∈ Finset.range m, (-1 : U)^j * t^j * inv (j+1)
  have unit : IsUnit u := by
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hm)
    | succ n =>
      have ht' : t ∈ nilradical U := mem_nilradical.mpr ⟨_, ht⟩
      dsimp only [u, inv]
      rw [Finset.sum_range_succ', pow_zero, pow_zero, one_mul, one_mul, zero_add,
        Nat.cast_one, Ring.inverse_one]
      refine IsNilpotent.isUnit_add_one (mem_nilradical.mp ?_)
      refine Ideal.sum_mem _ fun k _ => ?_
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ ht' _ (Nat.succ_pos k)))
  refine ⟨⟨t, inv, u, Ring.inverse u, ht, ?_, rfl, Ring.mul_inverse_cancel _ unit⟩, rfl⟩
  intro k _ hk
  exact Ring.mul_inverse_cancel _ (isUnit_of_dvd_unit (Nat.cast_dvd_cast hk) hu)

/-- Restrict an additive operator that preserves a lattice, using a surjection
onto that lattice to test stability. -/
private theorem pqc_restrict_op {M N W : Type} [AddCommGroup M] [AddCommGroup N]
    (g : M →+ N) (hg : Function.Injective g) (s : W → M) (hs : Function.Surjective s)
    (T : N →+ N) (D : W → W) (h : ∀ w, T (g (s w)) = g (s (D w))) :
    ∃ t : M →+ M, (∀ w, t (s w) = s (D w)) ∧ ∀ x, g (t x) = T (g x) := by
  have he (x : M) : ∃ y, g y = T (g x) := by
    obtain ⟨w, rfl⟩ := hs x
    exact ⟨_, (h w).symm⟩
  choose t ht using he
  refine ⟨AddMonoidHom.mk' t (fun x y => hg ?_), fun w => hg ((ht _).trans (h w)), ht⟩
  rw [ht, map_add g, map_add T, map_add g, ht, ht]

/-- Inverses appearing in the finite series are unique, even though LogData
also stores a choice of values at unused indices. -/
private theorem pqc_log_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module U M] [Module V N] (P : LogData m U) (Q : LogData m V)
    (f : U →+* V) (hh : f P.h = Q.h) (g : M →+ N) (hg : ∀ a v, g (a • v) = f a • g v)
    (D : M →+ M) (T : N →+ N) (hd : ∀ v, g (D v) = T (g v)) (x : U) (v : M) :
    g (P.log x D v) = Q.log (f x) T (g v) := by
  have hi (j : ℕ) (hj : j ∈ Finset.range m) : f (P.inv (j+1)) = Q.inv (j+1) := by
    have hdiv := Nat.dvd_factorial (Nat.succ_pos j)
      (Nat.succ_le_succ (Finset.mem_range.mp hj).le)
    apply inv_unique _ (Q.cancel _ (Nat.succ_pos j) hdiv)
    rw [← map_natCast f, ← map_mul, P.cancel _ (Nat.succ_pos j) hdiv, map_one]
  have hu : f P.u = Q.u := by
    rw [P.series, Q.series, map_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hh, hi j hj]
  have hw : f P.w = Q.w := by
    apply inv_unique _ Q.unit
    rw [← hu, ← map_mul, P.unit, map_one]
  have he (n : ℕ) : g ((fun y => x • D y)^[n] v) =
      (fun y => f x • T y)^[n] (g v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hg, hd, ih]
  rw [LogData.log_apply, LogData.log_apply, hg, hw, map_sum]
  apply congrArg (Q.w • ·)
  exact Finset.sum_congr rfl fun j hj => by
    rw [hg, hd, he, map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hh, hi j hj]

/-- Restrict the rational Jackson operators and their rules to an integral
quotient, then compare both divided logarithms. -/
private theorem pqc_restrict_log (C : Crystal(p,R)) (L : Lift p F)
    {j : B(L.T) →+* U} {l : B(L.T) →+* V} {f : U →+* V}
    (hf : Function.Injective f) (hl : f.comp j = l) (hj : Function.Surjective j)
    (hm : 1 ≤ m) (hu : IsUnit ((m+1).factorial : U)) (Q : Logarithm C L m l) :
    let g := moved j f hl (value C L.T)
    ∃ P : Logarithm C L m j, ∀ i x,
      (∀ v, g (P.coeff.log x (P.D i) v) = Q.coeff.log (f x) (Q.D i) (g v)) ∧
      (∀ z, f (P.coeff.log x (P.scalar i) z) = Q.coeff.log (f x) (Q.scalar i) (f z)) := by
  let g := moved j f hl (value C L.T)
  have : Module.Projective B(L.T) (value C L.T) := (C.property.2 (op (op L.T))).2
  have hg : Function.Injective g := pqc_moved_injective hf hl _
  have hh : f (j (L.chart PowerSeries.X)) = Q.coeff.h :=
    (RingHom.congr_fun hl _).trans Q.parameter.symm
  obtain ⟨P, hp⟩ := pqc_log_data hm hu (j (L.chart PowerSeries.X))
    (hf (by rw [map_pow, hh, Q.coeff.nil, map_zero]))
  have hP : f P.h = Q.coeff.h := (congrArg f hp).trans hh
  choose s hs hs' using fun i => pqc_restrict_op f.toAddMonoidHom hf j hj (Q.scalar i)
    (Q.original.scalar i) (fun r => by
      exact (congrArg (Q.scalar i) (RingHom.congr_fun hl r)).trans
        ((Q.scalar_base i r).trans (RingHom.congr_fun hl _).symm))
  choose D hD hD' using fun i => pqc_restrict_op g hg (gen j (value C L.T))
    (pqc_gen_surjective hj _) (Q.D i) (Q.original.D i) (fun v => by
      rw [moved_gen, moved_gen, Q.generators])
  have hsf (i) (z : U) : f (s i z) = Q.scalar i (f z) := hs' i z
  refine ⟨⟨Q.original, P, hp, s, D, hs, hD, ?_, ?_⟩, fun i x => ⟨?_, ?_⟩⟩
  · intro i r v
    apply hg
    rw [hD', moved_scalar, Q.rule, map_add, moved_scalar, moved_scalar, hsf, hD',
      map_add, map_mul, map_mul, hP, hsf, ← RingHom.comp_apply f j, hl]
  · intro i r z
    apply hf
    rw [hsf, map_mul, Q.scalar_rule, map_add, map_mul, hsf, map_mul, map_add, map_mul,
      map_mul, hP, hsf, ← RingHom.comp_apply f j, hl, hsf]
  · exact pqc_log_map P Q.coeff f hP g (moved_scalar _ _ _ _) (D i) (Q.D i) (hD' i) x
  · exact pqc_log_map P Q.coeff f hP f.toAddMonoidHom (map_mul f)
      (s i) (Q.scalar i) (hsf i) x

/-- Descend the horizontal identity through the injective map of lattices. -/
private theorem pqc_horizontal_of_inclusion (C : Crystal(p,R)) (a : Lift p F) (b : Lift p G)
    {j : B(a.T) →+* U} {l : B(b.T) →+* U} {j' : B(a.T) →+* V} {l' : B(b.T) →+* V}
    {f : U →+* V} (hf : Function.Injective f)
    (ha : f.comp j = j') (hb : f.comp l = l') (hj : Function.Surjective j)
    (hl : Function.Surjective l) (hm : 1 ≤ m) (hu : IsUnit ((m+1).factorial : U))
    (u : (extendScalars l).obj (value C b.T) ⟶ (extendScalars j).obj (value C a.T))
    (v : (extendScalars l').obj (value C b.T) ⟶ (extendScalars j').obj (value C a.T))
    (hv : Horizontal C a b m j' l' v)
    (he : ∀ x, v (moved l f hb _ x) = moved j f ha _ (u x)) :
    Horizontal C a b m j l u := by
  obtain ⟨A, B', h⟩ := hv
  obtain ⟨P, hP⟩ := pqc_restrict_log C a hf ha hj hm hu A
  obtain ⟨Q, hQ⟩ := pqc_restrict_log C b hf hb hl hm hu B'
  have : Module.Projective B(a.T) (value C a.T) := (C.property.2 (op (op a.T))).2
  refine ⟨P, Q, fun i x => ?_⟩
  apply pqc_moved_injective hf ha (value C a.T)
  rw [(hP i _).1, ← he, ← RingHom.comp_apply f j, ha, h, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [moved_scalar, (hP i _).2, ← he, (hQ t _).1, ← RingHom.comp_apply f j, ha,
    ← RingHom.comp_apply f l, hb]

/-- Recover both legs from the integral image of the diagonal. -/
private theorem pqc_integral_map (P : Mixed a b) (hm : 1 ≤ m) (hp : m + 1 < p.val)
    (hi : Function.Injective (diagonalInclusion p.val R m)) :
    ∃ t : B(P.T) →+* cut(Rp(p,R),m),
      (diagonalInclusion p.val R m).comp t = diagonalMap (T := P.T) P.E P.ring m hm ∧
      t.comp ρ(P.left) = ι(a,m) ∧ t.comp ρ(P.right) = ι(b,m) := by
  let f := diagonalInclusion p.val R m
  let q := diagonalMap (T := P.T) P.E P.ring m hm
  have h (x : B(P.T)) : ∃ y, f y = q x :=
    (evaluation_integral P.E hm hp).2 ⟨P.ring x, rfl⟩
  choose t ht using h
  let u : B(P.T) →+* cut(Rp(p,R),m) :=
    { toFun := t
      map_zero' := hi ((ht 0).trans ((map_zero q).trans (map_zero f).symm))
      map_one' := hi ((ht 1).trans ((map_one q).trans (map_one f).symm))
      map_mul' := fun x y => hi ((ht (x * y)).trans ((map_mul q x y).trans
        ((congrArg₂ (· * ·) (ht x) (ht y)).symm.trans (map_mul f _ _).symm)))
      map_add' := fun x y => hi ((ht (x + y)).trans ((map_add q x y).trans
        ((congrArg₂ (· + ·) (ht x) (ht y)).symm.trans (map_add f _ _).symm))) }
  have he : f.comp u = q := RingHom.ext ht
  refine ⟨u, he, ?_, ?_⟩
  · have e : f.comp (u.comp ρ(P.left)) = f.comp ι(a,m) := by
      rw [← RingHom.comp_assoc, he]
      exact (P.leg₀ m hm).trans (reduce_inclusion a m).symm
    exact RingHom.ext fun z => hi (RingHom.congr_fun e z)
  · have e : f.comp (u.comp ρ(P.right)) = f.comp ι(b,m) := by
      rw [← RingHom.comp_assoc, he]
      exact (P.leg₁ m hm).trans (reduce_inclusion b m).symm
    exact RingHom.ext fun z => hi (RingHom.congr_fun e z)

end IntegralComparison

/-- Paper: Complete Lemma I.3.5.7.3, p. 113. Clause c5. For p > m+1
the comparison and its inverse are integral. The integral isomorphism is
horizontal for the integral logarithms and induces the specified rational
comparison under the lattice inclusions. -/
theorem comparison_integral (A : Associated p X) (P : Mixed A.source b)
    (m : ℕ) (hm : 1 ≤ m) (hp : m + 1 < p.val) :
    ∃ f : (extendScalars ι(b,m)).obj (value A.crystal b.T) ≅
        (extendScalars ι(A.source,m)).obj (value A.crystal A.source.T),
      Horizontal A.crystal A.source b m ι(A.source,m) ι(b,m) f.hom ∧
      ∀ v, (comparison A.crystal P m hm).hom
        (changeScalars (diagonalInclusion p.val R m) (reduce_inclusion b m) _ v) =
        changeScalars (diagonalInclusion p.val R m) (reduce_inclusion A.source m) _ (f.hom v) := by
  have hi := pqc_inclusion_injective F p m
  obtain ⟨t, ht, ha, hb⟩ := pqc_integral_map P hm hp hi
  let f := TaylorCrystal.evaluate t ha hb (mixedIso A.crystal P)
  have he := pqc347_evaluate_change _ ht ha hb (P.leg₀ m hm) (P.leg₁ m hm)
    (reduce_inclusion A.source m) (reduce_inclusion b m) (mixedIso A.crystal P)
  refine ⟨f, ?_, he⟩
  exact pqc_horizontal_of_inclusion A.crystal A.source b hi
    (reduce_inclusion A.source m) (reduce_inclusion b m)
    (pqc_reduce_surjective A.source m) (pqc_reduce_surjective b m) hm
    (pqc_factorial_unit p R hp) f.hom _ (comparison_horizontal A P m hm) he

section Witness

private theorem pqc347_nonzero_extension {U V : Type} [CommRing U] [CommRing V] [Nontrivial V]
    (f : U →+* V) : Nontrivial ((extendScalars f).obj (ModuleCat.of U U)) := by
  let M := ModuleCat.of U U
  let N := ModuleCat.of V V
  let u : M ⟶ (restrictScalars f).obj N :=
    ModuleCat.ofHom (X := U) (Y := (restrictScalars f).obj N)
      { toFun := f, map_add' := map_add f, map_smul' := fun a b ↦ map_mul f a b }
  refine ⟨gen f M 1, gen f M 0, fun h ↦ ?_⟩
  have eq := congrArg (TaylorCrystal.extension f u) h
  rw [TaylorCrystal.extension_gen, TaylorCrystal.extension_gen] at eq
  change f 1 = f 0 at eq
  exact one_ne_zero ((map_one f).symm.trans (eq.trans (map_zero f)))

local notation "plane" => MvPolynomial (Fin 2) ℤ

private theorem pqc347_x_ne_zero :
    algebraMap plane (AdicCompletion (Ideal.span {(5 : plane)}) plane) (MvPolynomial.X 0) ≠ 0 := by
  let f : plane →+* ZMod 5 := MvPolynomial.eval₂Hom (Int.castRingHom _) (fun _ ↦ 1)
  have hf : Ideal.span {(5 : plane)} ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_ofNat]
    decide
  let g := (Ideal.Quotient.lift _ f hf).comp (AdicCompletion.evalOneₐ _).toRingHom
  intro h
  have eq := (congrArg g h).trans (map_zero g)
  change Ideal.Quotient.lift _ f hf (AdicCompletion.evalOneₐ _
    (AdicCompletion.of _ _ (MvPolynomial.X 0))) = 0 at eq
  rw [AdicCompletion.evalOneₐ_of] at eq
  change f (MvPolynomial.X 0) = 0 at eq
  simp only [f, MvPolynomial.eval₂Hom_X'] at eq
  exact (by decide : (1 : ZMod 5) ≠ 0) eq

/-- The first coordinate of the standard plane really moves under dilation
on the 5-completed lift. -/
private theorem pqc347_moves :
    let p : Nat.Primes := ⟨5, Nat.prime_five⟩
    ∀ a : Lift p (ZFrame.polynomial 2), a.dilation 0 ≠ 𝟙 a.T := by
  intro p a
  let x : Rp(p,plane) := algebraMap plane Rp(p,plane) (MvPolynomial.X 0)
  have hx : x ≠ 0 := pqc347_x_ne_zero
  have hh : qElt p B(a.T) - 1 = a.chart PowerSeries.X := by
    rw [a.parameter]
    simp only [hElt, qElt, h, map_sub, map_one]
  intro he
  have eq := a.scale 0 0
  rw [he, ite_eq_left rfl] at eq
  change a.chart (PowerSeries.C x) = qElt p B(a.T) * a.chart (PowerSeries.C x) at eq
  have hz : (qElt p B(a.T) - 1) * a.chart (PowerSeries.C x) = 0 := by
    rw [sub_mul, one_mul, ← eq, sub_self]
  rw [hh, ← map_mul, ← map_zero a.chart] at hz
  have ht := a.chart.injective hz
  exact hx (PowerSeries.C_injective (PowerSeries.X_mul_injective
    (ht.trans (by simp only [map_zero, mul_zero]))))

/-- A joint instance at p = 5 and m = 2 on the affine plane. The crystal of the unit
object has nonzero evaluation, the first dilation moves a coordinate, and
the second frame interchanges the two parameters. The same comparison
is horizontal on the overlap and admits an integral horizontal lift. -/
theorem plane_witness :
    let p : Nat.Primes := ⟨5, Nat.prime_five⟩
    let F := ZFrame.polynomial 2
    ∃ (A : Associated p (QObj.unit F)) (G : ZFrame 2 plane) (b : Lift p G)
      (P : Mixed A.source b),
      G ≠ F ∧ A.source.dilation 0 ≠ 𝟙 A.source.T ∧
      Nontrivial (value A.crystal A.source.T) ∧
      Horizontal A.crystal A.source b 2 π(A.source,p,plane,2) π(b,p,plane,2)
        (comparison A.crystal P 2 (by decide)).hom ∧
      ∃ f : (extendScalars ι(b,2)).obj (value A.crystal b.T) ≅
          (extendScalars ι(A.source,2)).obj (value A.crystal A.source.T),
        Horizontal A.crystal A.source b 2 ι(A.source,2) ι(b,2) f.hom ∧
        ∀ v, (comparison A.crystal P 2 (by decide)).hom
          (changeScalars (diagonalInclusion p.val plane 2) (reduce_inclusion b 2) _ v) =
          changeScalars (diagonalInclusion p.val plane 2) (reduce_inclusion A.source 2) _ (f.hom v) := by
  intro p F
  obtain ⟨G, _, hG, _⟩ := FramePermutation.swapped_plane
  obtain ⟨A⟩ := crystal_exists p (QObj.unit F)
  obtain ⟨b⟩ := lift_exists p G
  obtain ⟨P⟩ := mixed_exists A.source b
  refine ⟨A, G, b, P, hG, pqc347_moves A.source, ?_, comparison_horizontal A P 2 (by decide),
    comparison_integral A P 2 (by decide) (by decide)⟩
  let : Nontrivial Rp(p,plane) := ⟨_, _, pqc347_x_ne_zero⟩
  let : Nontrivial B(A.source.T) := A.source.chart.injective.nontrivial
  let : Nontrivial ((extendScalars A.source.includeBase).obj (QObj.unit F).M) :=
    pqc347_nonzero_extension A.source.includeBase
  exact (ConcreteCategory.bijective_of_isIso A.iso.hom).1.nontrivial

end Witness
end Masullo.ADII.Scholze.PComplete
