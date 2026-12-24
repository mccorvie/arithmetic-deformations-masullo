module

public import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Site
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_ChMixed_Coproduct_Imports

/-! # The mixed coproduct in the Chatzistamatiou category
Complete I.3.5.7.3, p. 113. Use both actual restrictions to determine the
map on the completed ring and the identification of the residue quotient.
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

local instance instPrimeFactChCoproduct (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

local notation "B(" T ")" => QPDTest.ring (Test.pair T)
local notation "ρ(" f ")" => AlgHom.toRingHom (CommAlgCat.Hom.hom (QPDTest.Hom.map (Arrow.hom f)))
local notation "χ(" f ")" => ρ(InducedCategory.Hom.hom f)
variable {p : Nat.Primes} {R : Type} [CommRing R]
variable {d e : ℕ} {F : ZFrame d R} {G : ZFrame e R}

open TauCeti
local notation "qT(" Y ")" => qElt p B(Y)

variable {a : Lift p F} {b : Lift p G}

/-- Morphisms are determined by their underlying ring homomorphisms. -/
theorem ch_ext {Y Z : ChTest p R} {f g : Y ⟶ Z} (he : χ(f) = χ(g)) : f = g :=
  InducedCategory.hom_ext (pqc_ext he)

section Receiving

private theorem lift_ext_complete (a : Lift p F) (Y : Test p R) {u v : B(a.T) →+* B(Y)}
    (hq : u (qT(a.T)) = qT(Y)) (he : u.comp a.includeBase = v.comp a.includeBase) :
    u = v := by
  have := receiver_complete Y
  have : IsAdicComplete (Ideal.span {(p.val : B(Y))}) B(Y) :=
    IsAdicComplete.span_singleton_of_mem (I := Ideal.span {(p.val : B(Y)),qT(Y)-1})
      (Ideal.subset_span (Set.mem_insert ..))
  have he' (x) : u (a.includeBase x) = v (a.includeBase x) := RingHom.congr_fun he x
  have hc : (u.comp a.chart.toRingHom).comp PowerSeries.C =
      (v.comp a.chart.toRingHom).comp PowerSeries.C := by
    apply AdicCompletion.ringHom_ext (J := Ideal.span {(p.val : B(Y))}) (Submodule.fg_span_singleton _)
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,Ideal.map_span,Set.image_singleton,map_natCast]
    · rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,Ideal.map_span,Set.image_singleton,map_natCast]
    exact RingHom.ext fun r => by
      have h := he' (constIncl R r)
      rw [Lift.inc_const a] at h
      exact h
  have h : u.comp a.chart.toRingHom = v.comp a.chart.toRingHom := by
    apply RingHom.ext_powerSeries_of_isHausdorff (I := Ideal.span {(p.val : B(Y)),qT(Y)-1}) (RingHom.congr_fun hc)
    · have hh := he' (algebraMap S Ah(R) h)
      rw [Lift.inc_h a] at hh
      exact hh
    · change u (a.chart PowerSeries.X) ∈ _
      rw [Lift.h_eq a,map_sub,map_one,hq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  exact RingHom.ext fun z => by
    obtain ⟨x,rfl⟩ := a.chart.surjective z
    exact RingHom.congr_fun h x

private theorem point_leg (a : Lift p F) {Y : Test p R} (l : a.T ⟶ Y) (r : R) :
    Y.point (algebraMap R Rp(p,R) r) =
      Ideal.Quotient.mk _ (ρ(l) (a.includeBase (constIncl R r))) := by
  rw [Lift.inc_const a]
  exact l.point _ _ (a.residue _)

private theorem legs_agree {Y : Test p R} (l : a.T ⟶ Y) (r : b.T ⟶ Y) (z : Ah(R)) :
    ρ(l) (a.includeBase z) - ρ(r) (b.includeBase z) ∈ Y.pair.ideal := by
  let v := Ideal.Quotient.mk Y.pair.ideal
  have h : qT(Y) - 1 ∈ Y.pair.ideal := by
    have h := l.hom.map_ideal a.T.pair.base_mem
    erw [Ideal.mem_comap,← a.parameter,Lift.h_eq a,map_sub,map_one,pqc_q] at h
    exact h
  have he : v.comp (ρ(l).comp a.includeBase) = v.comp (ρ(r).comp b.includeBase) := by
    apply MixedTest.lift_ext ⊥
    · rw [RingHom.comp_apply,RingHom.comp_apply,Lift.inc_q a,pqc_q,← map_one v,← map_sub,
        Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
      exact h
    · simp only [RingHom.comp_apply,Lift.inc_q a,Lift.inc_q b,pqc_q]
    exact fun x => (point_leg a l x).symm.trans (point_leg b r x)
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun he z)

private theorem desc_ideal (A : MixedTest F G p.val) (Y : ChTest p R)
    (l : a.T ⟶ Y.obj) (r : b.T ⟶ Y.obj) (u : A.test.B →+* B(Y.obj))
    (hl : u.comp A.left = ρ(l).comp a.includeBase)
    (hr : u.comp A.right = ρ(r).comp b.includeBase) :
    (mixedTestChPD A).J ≤ Y.obj.pair.ideal.comap u := by
  let e := RingEquiv.ofBijective Y.obj.point Y.property
  let v := e.symm.toRingHom.comp (Ideal.Quotient.mk Y.obj.pair.ideal)
  have hq : (v.comp u) A.test.q = 1 := by
    rw [← A.endpoints.first,RingHom.comp_apply v,← RingHom.comp_apply u A.left,hl,RingHom.comp_apply ρ(l),
      Lift.inc_q a,pqc_q]
    have h := l.hom.map_ideal a.T.pair.base_mem
    erw [Ideal.mem_comap,← a.parameter,Lift.h_eq a,map_sub,map_one,pqc_q] at h
    rw [← sub_eq_zero,← map_one v,← map_sub,RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero]
  have hv (x) : v (ρ(l) (a.includeBase (constIncl R x))) = algebraMap R Rp(p,R) x := by
    rw [RingHom.comp_apply,← point_leg]
    exact e.symm_apply_apply _
  have hs := mixedTest_aug_spec A
  have he : v.comp u = A.special_augmentation.choose := by
    apply mixedTest_aug_unique A _ _ hq hs.2.2.2.2
    · apply MixedTest.lift_ext ⊥
      · rw [RingHom.comp_apply,A.endpoints.first,hq,sub_self]; exact zero_mem _
      · rw [RingHom.comp_apply,A.endpoints.first,hq,RingHom.comp_apply,A.endpoints.first,hs.2.2.2.2]
      intro x
      rw [RingHom.comp_assoc,hl]
      exact (hv x).trans (hs.2.2.1 x).symm
    apply MixedTest.lift_ext ⊥
    · rw [RingHom.comp_apply,A.endpoints.second,hq,sub_self]; exact zero_mem _
    · rw [RingHom.comp_apply,A.endpoints.second,hq,RingHom.comp_apply,A.endpoints.second,hs.2.2.2.2]
    intro x
    rw [RingHom.comp_assoc,hr]
    exact (congrArg e.symm (point_leg b r x).symm).trans
      ((e.symm_apply_apply _).trans (hs.2.2.2.1 x).symm)
  intro z hz
  change u z ∈ Y.obj.pair.ideal
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply e.symm.injective
  rw [map_zero]
  exact (RingHom.congr_fun he z).trans hz

private theorem desc_map (A : MixedTest F G p.val) (Y : ChTest p R)
    (l : a.T ⟶ Y.obj) (r : b.T ⟶ Y.obj) :
    ∃ u : A.test.B →+* B(Y.obj),
      (∀ z, u (A.test.delta.delta z) = Y.obj.pair.delta.delta (u z)) ∧
      (mixedTestChPD A).J ≤ Y.obj.pair.ideal.comap u ∧
      u.comp A.left = ρ(l).comp a.includeBase ∧ u.comp A.right = ρ(r).comp b.includeBase := by
  let := Y.obj.pair.delta
  have := receiver_complete Y.obj
  have hx (i : Fin d) : Y.obj.pair.delta.delta (ρ(l) (a.includeBase (F.lift.t i))) = 0 := by
    rw [Lift.inc_t a]
    exact (l.hom.map_delta _).symm.trans ((congrArg ρ(l) (a.toric i)).trans (map_zero _))
  have hpre := Y.obj.pair.gamma_mem.trans (QCrys.gammaIdeal_le_frobeniusPreimageIdeal _ _)
  obtain ⟨u,hd,hl,hr⟩ := receiver_map A (Lift.pd b) _ (Lift.endpoint b) (show B(b.T) →+* B(Y.obj) from ρ(r)) ⟨r.hom.map_delta⟩
    (pqc_q r) (ρ(l).comp a.includeBase) ((congrArg ρ(l) (Lift.inc_q a)).trans (pqc_q l)) hx
    (fun z => hpre (legs_agree (a := a) (b := b) l r z))
  exact ⟨u,hd.map_delta,desc_ideal (a := a) (b := b) A Y l r u hl hr,hl,hr⟩

end Receiving

section Pair

/-- The common test built using the first lift to transport the base action. -/
@[expose, implicit_reducible] def pairSite (a : Lift p F) (A : MixedTest F G p.val)
    (f : B(a.T) →+* A.test.B) (hf : f.comp a.includeBase = A.left) : ChTest p R :=
  let h := pqc_delta_leg a A.test A.left A.endpoints.first A.endpoints.x f hf
  let hi : a.T.pair.ideal ≤ (mixedTestChPD A).J.comap f :=
    fun _ hz => mixedTestChPD_le A (h.2.1 hz)
  let T := pqc_site a (mixedTestChPD A) (pair_regular A).1 f h.1 hi h.2.2
  ⟨T,mixedTestChPD_point_bijective_of_const A T.point (fun x => by
    obtain ⟨l,hl⟩ := pqc_leg_arrow a (mixedTestChPD A) (pair_regular A).1 f h.1 hi h.2.2
    refine (l.point _ _ (a.residue _)).trans ?_
    apply congrArg (Ideal.Quotient.mk (mixedTestChPD A).J)
    exact (RingHom.congr_fun hl _).trans ((congrArg f (Lift.inc_const a x).symm).trans (RingHom.congr_fun hf _)))⟩

/-- The two actual arrows into the pair extend the specified dense maps. -/
theorem pair_legs (a : Lift p F) (b : Lift p G) (A : MixedTest F G p.val)
    (f : B(a.T) →+* A.test.B) (hf : f.comp a.includeBase = A.left)
    (g : B(b.T) →+* A.test.B) (hg : g.comp b.includeBase = A.right) :
    ∃ (l : a.chTest ⟶ pairSite a A f hf) (r : b.chTest ⟶ pairSite a A f hf),
      χ(l) = f ∧ χ(r) = g := by
  obtain ⟨hd,hi,hq⟩ := pqc_delta_leg a A.test A.left A.endpoints.first A.endpoints.x f hf
  have hj : a.T.pair.ideal ≤ (mixedTestChPD A).J.comap f :=
    fun _ hz => mixedTestChPD_le A (hi hz)
  let reg := (pair_regular A).1
  obtain ⟨l,hl⟩ := pqc_leg_arrow a (mixedTestChPD A) reg f hd hj hq
  obtain ⟨r,hr⟩ := pqc_other a b (mixedTestChPD A) reg f hd hj hq g (by
    erw [hf,hg]
    exact ⟨A.endpoints.first,A.endpoints.second,fun z => mixedTestChPD_le A (A.endpoints.agree z),
      A.endpoints.x,A.endpoints.y⟩)
  exact ⟨⟨l⟩,⟨r⟩,hl,hr⟩

private theorem pair_desc
    (A : MixedTest F G p.val) (f : B(a.T) →+* A.test.B) (hf : f.comp a.includeBase = A.left)
    (l : a.chTest ⟶ pairSite a A f hf) (r : b.chTest ⟶ pairSite a A f hf)
    (hl : χ(l).comp a.includeBase = A.left)
    (hr : χ(r).comp b.includeBase = A.right) (Y : ChTest p R)
    (i : a.chTest ⟶ Y) (j : b.chTest ⟶ Y) :
    ∃ u : pairSite a A f hf ⟶ Y, l ≫ u = i ∧ r ≫ u = j := by
  obtain ⟨t,hd,hi,ht,ht'⟩ := desc_map (a := a) (b := b) A Y i.hom j.hom
  let t₁ : B((pairSite a A f hf).obj) →+* B(Y.obj) := t
  have ht₁ : t₁.comp A.left = χ(i).comp a.includeBase := ht
  have ht₂ : t₁.comp A.right = χ(j).comp b.includeBase := ht'
  have h₁ : t₁.comp χ(l) = χ(i) := by
    apply lift_ext_complete a Y.obj
    · erw [← Lift.inc_q a,← RingHom.comp_apply,RingHom.comp_assoc,hl,ht₁,RingHom.comp_apply,Lift.inc_q a]
      exact pqc_q i.hom
    erw [RingHom.comp_assoc,hl,ht₁]
  have h₂ : t₁.comp χ(r) = χ(j) := by
    apply lift_ext_complete b Y.obj
    · erw [← Lift.inc_q b,← RingHom.comp_apply,RingHom.comp_assoc,hr,ht₂,RingHom.comp_apply,Lift.inc_q b]
      exact pqc_q j.hom
    erw [RingHom.comp_assoc,hr,ht₂]
  obtain ⟨u,hu⟩ := pqc_arrow_over (Y := (pairSite a A f hf).obj) (Z := Y.obj) a l.hom i.hom t hd hi h₁
  exact ⟨⟨u⟩,ch_ext ((congrArg (fun v => RingHom.comp v χ(l)) hu).trans h₁),
    ch_ext ((congrArg (fun v => RingHom.comp v χ(r)) hu).trans h₂)⟩

/-- Universal property against every Chatzistamatiou test. -/
theorem pair_coproduct
    (A : MixedTest F G p.val) (f : B(a.T) →+* A.test.B) (hf : f.comp a.includeBase = A.left)
    (l : a.chTest ⟶ pairSite a A f hf) (r : b.chTest ⟶ pairSite a A f hf)
    (hl : χ(l).comp a.includeBase = A.left)
    (hr : χ(r).comp b.includeBase = A.right) :
    Nonempty (Limits.IsColimit (Limits.BinaryCofan.mk l r)) := by
  choose u hu hv using fun s : Limits.BinaryCofan a.chTest b.chTest =>
    pair_desc A f hf l r hl hr s.pt s.inl s.inr
  refine ⟨Limits.BinaryCofan.isColimitMk u hu hv ?_⟩
  intro s v h₁ h₂
  let := s.pt.obj.pair.delta
  have := receiver_complete s.pt.obj
  apply ch_ext
  refine receiver_unique s.pt.obj.pair.regular A.generated ⟨_,A.endpoints.first⟩ _ _
    ⟨v.hom.hom.map_delta⟩ ⟨(u s).hom.hom.map_delta⟩ ?_ ?_ ?_
  · rw [← A.endpoints.first,← hl]
    exact (congrArg χ(l ≫ v) (Lift.inc_q a)).trans (pqc_q (l ≫ v).hom)
  · rw [← hl]
    exact congrArg (fun w => χ(w).comp a.includeBase) (h₁.trans (hu s).symm)
  rw [← hr]
  exact congrArg (fun w => χ(w).comp b.includeBase) (h₂.trans (hv s).symm)

end Pair

end Masullo.ADII.Scholze.PComplete.Ch
