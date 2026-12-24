module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChTest
public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Power
public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Prism
public import Masullo.PartI.Chapter3.FrameChange.TestIdealComplete

/-! # The site of thickenings with identified residue
Complete I.3.5.6.2 and I.3.5.7.3, pp. 110 and 113.
-/

public section
noncomputable section

namespace Masullo.ADII.Scholze.PComplete.Ch

open CategoryTheory Opposite ModuleCat
open Masullo.ADI.AffineDiagram Masullo.ADI.Comparison Masullo.ADI.Primewise
open MixedTest MixedFrameJets
open scoped TensorProduct

local notation "S" => Polynomial ℤ
local notation "Dp(" p ")" => AdicCompletion (phIdeal p S) S
local notation "Rp(" p "," R ")" => AdicCompletion (Ideal.span {((Subtype.val p : ℕ) : R)}) R
local notation "Ah(" R ")" =>
  AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)

local instance instPrimeFactChSite (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "χ(" f ")" => ρ(InducedCategory.Hom.hom f)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. In the site of Chatzistamatiou
the point identifies the entire quotient with the completed base. -/
@[expose] def ChTest (p : Nat.Primes) (R : Type) [CommRing R] :=
  ObjectProperty.FullSubcategory (fun T : Test p R => Function.Bijective T.point)

variable {p : Nat.Primes} {R : Type} [CommRing R]

instance instCategoryChTest : Category.{0} (ChTest p R) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory
    (fun T : Test p R => Function.Bijective T.point)))

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The structure sheaf on the
opposite of the category of pointed pairs has value E at (E,J). -/
@[expose] def chRings (p : Nat.Primes) (R : Type) [CommRing R] :
    (ChTest p R)ᵒᵖᵒᵖ ⥤ CommRingCat.{0} where
  obj T := CommRingCat.of B(T.unop.unop.obj)
  map f := CommRingCat.ofHom χ(f.unop.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Finite projective cartesian
modules over the diagram of Chatzistamatiou thickenings. -/
@[expose] def ChCrystal (p : Nat.Primes) (R : Type) [CommRing R] :=
  ObjectProperty.FullSubcategory (Site.finiteCartesian (chRings p R))

instance instCategoryChCrystal : Category (ChCrystal p R) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory (Site.finiteCartesian (chRings p R))))

/-- Evaluation on an object of the pointed site. -/
@[expose] def chValue (C : ChCrystal p R) (T : ChTest p R) : ModuleCat.{0} B(T.obj) :=
  C.obj.obj (op (op T))

variable {d e : ℕ} {F : ZFrame d R} {G : ZFrame e R}

local notation "x(" F "," i ")" => ZFrame.x F (MvPolynomial.X i)
local notation "c(" p "," R "," x ")" => PowerSeries.C (algebraMap R Rp(p,R) x)

/-- A toric lift with the residue identification of its power series chart. -/
@[expose, implicit_reducible] def Lift.chTest (a : Lift p F) : ChTest p R :=
  ⟨a.T, a.point_bijective⟩

/-- The toric dilation as an endomorphism in the full subcategory. -/
@[expose] def Lift.chDilation (a : Lift p F) (i : Fin d) : Lift.chTest a ⟶ Lift.chTest a :=
  ⟨a.dilation i⟩

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. Jackson operators read off
from the crystal restrictions to the individual dilations. The scalar
difference quotient and its action are recorded before any reduction. -/
structure ChOperators (C : ChCrystal p R) (L : Lift p F) where
  scalar : Fin d → (B(L.T) →+ B(L.T))
  D : Fin d → (chValue C (Lift.chTest L) →+ chValue C (Lift.chTest L))
  quotient : ∀ i r, ρ(L.dilation i) r = r +
    (L.chart PowerSeries.X * L.chart c(p,R,x(F,i))) * scalar i r
  action : ∀ i (v : chValue C (Lift.chTest L)),
    (C.obj.map (Lift.chDilation L i).op.op v : chValue C (Lift.chTest L)) =
    v + (L.chart PowerSeries.X * L.chart c(p,R,x(F,i))) • D i v
  leibniz : ∀ i r v, D i (r • v) = scalar i r • v + ρ(L.dilation i) r • D i v
  commute : ∀ i j v, D i (D j v) = D j (D i v)

/-- Paper: Complete Lemma I.3.5.6.2, p. 110. The association includes
Mₚ ≃ 𝓜(a) and the compatibility with each given Jackson operator on the
generators 1 ⊗ v. -/
structure ChAssociated (p : Nat.Primes) (X : QObj F) where
  crystal : ChCrystal p R
  source : Lift p F
  op : ChOperators crystal source
  iso : (extendScalars source.includeBase).obj X.M ≅ chValue crystal (Lift.chTest source)
  recover : ∀ i v, op.D i (iso.hom (gen source.includeBase X.M v)) =
    iso.hom (gen source.includeBase X.M (X.conn.D i v))

section Pointed
open TauCeti TaylorCrystal
local notation "qT(" Y ")" => qElt p B(Y)
local notation "J(" T ")" => Ideal.span {(p.val : PDTest.B T), PDTest.q T - 1}
local notation "Q" => algebraMap S Ah(R) Polynomial.X

/-- The power series chart underlying a toric lift. -/
@[expose] def Lift.power (a : Lift p F) : PowerFrame p F :=
  ⟨a.T.pair,a.chart,a.parameter,a.ideal,a.toric⟩

/-- The series parameter is q − 1 in the lifted ring. -/
theorem Lift.h_eq (a : Lift p F) : a.chart PowerSeries.X = qT(a.T) - 1 :=
  (Lift.power a).h_eq

/-- The inclusion of the base sends h to the chart parameter. -/
theorem Lift.inc_h (a : Lift p F) :
    a.includeBase (algebraMap S Ah(R) h) = a.chart PowerSeries.X :=
  (Lift.power a).inc_h

/-- The inclusion of the base respects q. -/
theorem Lift.inc_q (a : Lift p F) : a.includeBase Q = qT(a.T) :=
  (Lift.power a).inc_q

/-- The chart maps constants to the chosen lifts of coefficients. -/
theorem Lift.inc_const (a : Lift p F) (r : R) :
    a.includeBase (constIncl R r) = a.chart c(p,R,r) :=
  (Lift.power a).inc_const r

/-- The base inclusion takes the frame coordinates to their toric lifts. -/
theorem Lift.inc_t (a : Lift p F) (i : Fin d) :
    a.includeBase (F.lift.t i) = a.chart c(p,R,x(F,i)) :=
  (Lift.power a).inc_t i

/-- The element q is toric. -/
theorem Lift.q_delta (a : Lift p F) : a.T.pair.delta.delta (qT(a.T)) = 0 :=
  (Lift.power a).q_delta

/-- The q-PD test of the power series chart. -/
@[expose] def Lift.pd (a : Lift p F) : PDTest p.val := (Lift.power a).pd

/-- A lift supplies a pair of coincident endpoints. -/
theorem Lift.endpoint (a : Lift p F) :
    Endpoints (Lift.pd a) F F a.includeBase a.includeBase :=
  (Lift.power a).endpoint

/-- Two maps to a complete test agree if they agree on the base and
the image of the parameter belongs to the ideal of definition. -/
theorem Lift.ext_map (a : Lift p F) (U : PDTest p.val) {u v : B(a.T) →+* U.B}
    (hq : u (qT(a.T))-1 ∈ J(U)) (he : u.comp a.includeBase = v.comp a.includeBase) :
    u = v :=
  (Lift.power a).ext_map U hq he

private theorem Lift.map_delta (a : Lift p F) (U : PDTest p.val) (f : B(a.T) →+* U.B)
    (hq : f (qT(a.T)) = U.q) (ht : ∀ i, U.delta.delta (f (a.chart c(p,R,x(F,i)))) = 0) :
    ∀ z, f (a.T.pair.delta.delta z) = U.delta.delta (f z) :=
  (Lift.power a).map_delta U f hq ht

/-- Extend a map of the base respecting q to a map on the entire chart. -/
theorem Lift.leg (a : Lift p F) (U : PDTest p.val) (b : Ah(R) →+* U.B)
    (hq : b Q = U.q) :
    ∃ f : B(a.T) →+* U.B, f.comp a.includeBase = b :=
  (Lift.power a).leg U b hq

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

/-- An arrow of tests is determined by its ring map. -/
theorem pqc_ext {Y Z : Test p R} {f g : Y ⟶ Z} (he : ρ(f) = ρ(g)) : f = g := by
  apply Arrow.ext
  apply QPDTest.Hom.ext
  apply CommAlgCat.hom_ext
  exact AlgHom.ext fun x => RingHom.congr_fun he x

/-- Every arrow of tests preserves q. -/
theorem pqc_q {Y Z : Test p R} (u : Y ⟶ Z) : ρ(u) (qT(Y)) = qT(Z) :=
  u.hom.map.hom.commutes _

/-- A map extending a toric endpoint preserves δ, the ideal and q. -/
theorem pqc_delta_leg (a : Lift p F) (U : PDTest p.val)
    (b : Ah(R) →+* U.B) (hq : b Q = U.q)
    (ht : ∀ i, U.delta.delta (b (F.lift.t i)) = 0) (f : B(a.T) →+* U.B)
    (hf : f.comp a.includeBase = b) :
    (∀ z, f (a.T.pair.delta.delta z) = U.delta.delta (f z)) ∧
    a.T.pair.ideal ≤ U.J.comap f ∧ f (qT(a.T)) = U.q := by
  have he : f (qT(a.T)) = U.q := by rw [← Lift.inc_q a, ← RingHom.comp_apply,hf,hq]
  refine ⟨Lift.map_delta a U f he (fun i => ?_),?_,he⟩
  · rw [← Lift.inc_t a, ← RingHom.comp_apply,hf,ht]
  · rw [a.ideal,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,Lift.h_eq a,map_sub,map_one,he]
    exact U.base

/-- Use a leg from the lift to equip a regular q-PD test with its
base algebra structure and its point over the completed residue ring. -/
@[expose] def pqc_site (a : Lift p F) (U : PDTest p.val)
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
        ideal_complete := by rw [he]; exact pd_idealComplete_qInt U
        special_regular := by rw [hh]; exact hU.2.1
        tor_amplitude := quotientTor (show IsLeftRegular (hElt p Z) from hh.symm ▸ hU.1) _
        point := pnt.comp a.T.pair.point
        over_base := fun s => by rw [RingHom.comp_apply,a.T.pair.over_base]; rfl }
    point := pnt.comp a.T.point
    over := fun x => by rw [RingHom.comp_apply,a.T.over]; rfl }

/-- The leg used to transport the point gives an arrow of tests. -/
theorem pqc_leg_arrow (a : Lift p F) (U : PDTest p.val)
    (hr : RingTheory.Sequence.IsWeaklyRegular U.B [U.q-1,(p.val : U.B)])
    (f : B(a.T) →+* U.B)
    (hd : ∀ z, f (a.T.pair.delta.delta z) = U.delta.delta (f z))
    (hi : a.T.pair.ideal ≤ U.J.comap f) (hq : f (qT(a.T)) = U.q) :
    ∃ l : a.T ⟶ pqc_site a U hr f hd hi hq, ρ(l) = f := by
  refine pqc_arrow (Y := a.T) (Z := pqc_site a U hr f hd hi hq) f hd hi rfl ?_
  intro r x hx
  exact congrArg (Ideal.quotientMap U.J f hi) hx

/-- Compatibility on a lifted chart suffices to check the base
and point conditions for a map of q-PD pairs. -/
theorem pqc_arrow_over {Y Z : Test p R} (a : Lift p F) (s : a.T ⟶ Y) (t : a.T ⟶ Z)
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

/-- The other endpoint of the mixed diagram gives a second arrow
to the test whose point was defined using the first lift. -/
theorem pqc_other (a : Lift p F) (b : Lift p G) (U : PDTest p.val)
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
      rw [RingHom.comp_apply,RingHom.comp_apply,Lift.inc_const a,Lift.inc_const b] at hz
      exact hz) r
  have hx' := gi (Ideal.Quotient.eq.mp ((b.residue r).symm.trans hx))
  rw [Ideal.mem_comap,map_sub] at hx'
  change Ideal.quotientMap U.J f hi (a.T.point r) = _
  rw [a.residue,Ideal.quotientMap_mk]
  exact (Ideal.Quotient.eq.mpr he).trans (Ideal.Quotient.eq.mpr hx')

end Pointed

end Masullo.ADII.Scholze.PComplete.Ch

-- Dot notation on the original lifts for the two site constructions.
namespace Masullo.ADII.Scholze.PComplete.Lift
export Masullo.ADII.Scholze.PComplete.Ch.Lift (chTest chDilation)
end Masullo.ADII.Scholze.PComplete.Lift
