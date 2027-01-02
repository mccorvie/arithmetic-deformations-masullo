module

public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.DeltaRing.Completion
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria
import StacksFrontier.RingTheory.Flat.QuotientMap
import StacksFrontier.RingTheory.Localization.AtPrimeQuotient
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Iterated
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.Flat.AdicComplete
import TauCeti.RingTheory.MvPolynomial.Flat
import TauCeti.RingTheory.Prismatic.Orientation
import TauCeti.RingTheory.Prismatic.Rigidity
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.Pair

/-!
# Density and comparison on powers

Paper: Complete Theorem II.3.6.4.1, p. 197. General lemmas adapted from the proofs
in Chapter 1, Adams/Divisions. They are independent of any completeness assumption on A.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits

universe u

/-- An open quotient is unchanged by completion at a finitely generated ideal. -/
theorem completion_open_quotient {B : Type*} [CommRing B] {I J : Ideal B}
    (hI : I.FG) (hJ : ∃ n : ℕ, I ^ n ≤ J) :
    let C := AdicCompletion I B
    ∃ e : B ⧸ J ≃+* C ⧸ J.map (algebraMap B C),
      ∀ x : B, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap B C x) := by
  let q := AdicCompletion.toQuotient I hJ
  have hs : Function.Surjective q := fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨AdicCompletion.of I B x, AdicCompletion.toQuotient_of I hJ x⟩
  let e := (Ideal.quotEquivOfEq (AdicCompletion.ker_toQuotient I hJ hI).symm).trans
    (RingHom.quotientKerEquivOfSurjective hs)
  refine ⟨e.symm, fun x => ?_⟩
  have hx : e (Ideal.Quotient.mk _ (AdicCompletion.of I B x)) = Ideal.Quotient.mk _ x :=
    AdicCompletion.toQuotient_of I hJ x
  exact (congrArg e.symm hx.symm).trans (e.symm_apply_apply _)

/-- The map of completions induced by a δ-map is a δ-map. -/
theorem completionMap_delta {B C S : Type*} [CommRing S] [CommRing B] [CommRing C]
    [Algebra S B] [Algebra S C] {q : ℕ} [Fact q.Prime] [DeltaRing q B] [DeltaRing q C]
    {I : Ideal B} {J : Ideal C} (hp : (q : B) ∈ I) (hp' : (q : C) ∈ J)
    (f : B →ₐ[S] C) (hf : I ≤ J.comap f) (hd : DeltaRing.IsDeltaMap q f.toRingHom) :
    @DeltaRing.IsDeltaMap q _ _ _ _ (DeltaRing.adicCompletion hp) (DeltaRing.adicCompletion hp')
      (AdicCompletion.mapₐ f hf).toRingHom := by
  let := DeltaRing.adicCompletion hp
  let := DeltaRing.adicCompletion hp'
  refine ⟨fun x => ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n+1) x)
  change AdicCompletion.evalₐ J n (AdicCompletion.mapₐ f hf ((DeltaRing.adicCompletion hp).delta x)) =
    AdicCompletion.evalₐ J n ((DeltaRing.adicCompletion hp').delta (AdicCompletion.mapₐ f hf x))
  simp only [AdicCompletion.evalₐ_mapₐ, DeltaRing.evalₐ_delta_adicCompletion,
    ← ha, Ideal.quotientMap_mk, DeltaRing.quotientDelta_mk, hd.map_delta]

/-- Compatible isomorphisms on all positive reductions induce the specified equivalence of completions. -/
theorem completion_equiv_of_quotients {S B C : Type*} [CommRing S] [CommRing B] [CommRing C]
    [Algebra S B] [Algebra S C] (I : Ideal B) (J : Ideal C) (f : B →ₐ[S] C) (hf : I ≤ J.comap f)
    (h : ∀ b : ℕ+, ∃ e : B ⧸ I ^ b.val ≃+* C ⧸ J ^ b.val,
      ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x)) :
    ∃ e : AdicCompletion I B ≃ₐ[S] AdicCompletion J C, ∀ x,
      e (AdicCompletion.of I B x) = AdicCompletion.of J C (f x) := by
  refine ⟨AdicCompletion.mapEquivOfBijective f hf ?_, fun x =>
    (AdicCompletion.mapEquivOfBijective_apply _ _ _ _).trans (AdicCompletion.mapₐ_of f hf x)⟩
  intro n
  cases n with
  | zero =>
    have hB : Subsingleton (B ⧸ I ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
    have hC : Subsingleton (C ⧸ J ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
    exact ⟨Function.injective_of_subsingleton _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n =>
    obtain ⟨e, he⟩ := h ⟨n+1, Nat.succ_pos _⟩
    let g := Ideal.quotientMap (J ^ (n+1)) f.toRingHom
      ((Ideal.pow_right_mono hf _).trans (Ideal.le_comap_pow _ _))
    have eq : (e : B ⧸ I ^ (n+1) → C ⧸ J ^ (n+1)) = g := by
      funext x
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact he z
    exact eq ▸ e.bijective

/-- Completeness transfers to a finitely generated ideal with the same radical after base change. -/
theorem cofinal_complete {B C : Type*} [CommRing B] [CommRing C] (f : B →+* C)
    {I J : Ideal B} (hI : I.FG) (hJ : J.FG) (h : I.radical = J.radical)
    [IsAdicComplete (I.map f) C] : IsAdicComplete (J.map f) C := by
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h ▸ I.le_radical : I ≤ J.radical) hI
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h.symm ▸ J.le_radical : J ≤ I.radical) hJ
  apply IsAdicComplete.of_pow_le_of_pow_le (I := I.map f) (k := n) (l := m)
  · rw [← Ideal.map_pow]; exact Ideal.map_mono hn
  · rw [← Ideal.map_pow]; exact Ideal.map_mono hm

section

/-- Derived completeness of a ring passes to the radical of the ideal. -/
theorem derived_radical {R : Type*} [CommRing R] {I : Ideal R}
    (hc : TauCeti.IsDerivedComplete I R) : TauCeti.IsDerivedComplete I.radical R := by
  apply TauCeti.isDerivedComplete_iff.mpr
  intro r hr
  obtain ⟨n,hn⟩ := hr
  let W := LinearMap.funLeft R R Nat.succ
  let V : Module.End R (ℕ → R) := r • W
  have hh : Function.Bijective ⇑(1 - V ^ n) := by
    rw [show V ^ n = r ^ n • W ^ n from smul_pow ..]
    exact (TauCeti.IsDerivedComplete.pi (fun _ : ℕ => hc)).bijective_one_sub_smul hn _
  have hneg : Function.Bijective ⇑(V ^ n - 1) :=
    (Module.End.isUnit_iff _).mp (by simpa only [neg_sub] using ((Module.End.isUnit_iff _).mpr hh).neg)
  have hb : Function.Bijective ⇑(V - 1) := by
    constructor
    · intro x y hxy
      apply hneg.injective
      rw [← geom_sum_mul V n, mul_apply_eq_comp, mul_apply_eq_comp, hxy]
    · intro y
      obtain ⟨x,hx⟩ := hneg.surjective y
      rw [← mul_geom_sum V n, mul_apply_eq_comp] at hx
      exact ⟨_, hx⟩
  have hEq : telescope R r = 1 - V := LinearMap.ext fun s => funext fun n => by
    rw [telescope_apply]; rfl
  rw [hEq]
  exact (Module.End.isUnit_iff _).mp (by simpa only [neg_sub] using ((Module.End.isUnit_iff _).mpr hb).neg)

private theorem dense_linear_zero {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]
    {I : Ideal R} (hI : I.FG) (hc : TauCeti.IsDerivedComplete I T)
    (u : AdicCompletion I R →ₗ[R] T) (h : ∀ x, u (AdicCompletion.of I R x) = 0) :
    ∀ x, u x = 0 := by
  let X := AdicCompletion I R
  let K := u.ker
  have : IsAdicComplete I X := AdicCompletion.isAdicComplete hI
  have hd : TauCeti.IsDerivedComplete I X := TauCeti.IsDerivedComplete.of_isAdicComplete
  have hQ : TauCeti.IsDerivedComplete I (X ⧸ K) := by
    have h' := (hd.ker hc u).quotient_range hd K.subtype
    rwa [Submodule.range_subtype] at h'
  have hle : (AdicCompletion.of I R).range ≤ K := fun _ ⟨a,ha⟩ => ha ▸ h a
  have hs : K ⊔ I • (⊤ : Submodule R X) = ⊤ :=
    top_unique ((AdicCompletion.range_of_sup_smul_top_eq_top hI R).ge.trans
      (sup_le_sup_right hle _))
  have hz : Subsingleton (X ⧸ K) := hQ.subsingleton_of_smul_top_eq_top hI (by
    have hK : K.map K.mkQ = ⊥ := bot_unique fun _ ⟨a,ha,he⟩ => he ▸ (Submodule.Quotient.mk_eq_zero _).mpr ha
    have hm := congrArg (Submodule.map K.mkQ) hs
    simpa only [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr K.mkQ_surjective, hK, bot_sup_eq] using hm)
  exact fun x => (Submodule.Quotient.mk_eq_zero _).mp (hz.elim (K.mkQ x) 0)

/-- Maps out of ordinary completion into derived-complete rings are determined by restriction. -/
theorem derived_completion_ext {R T : Type*} [CommRing R] [CommRing T]
    {I : Ideal R} (hI : I.FG) (g f : AdicCompletion I R →+* T)
    (he : g.comp (algebraMap R _) = f.comp (algebraMap R _))
    (hc : TauCeti.IsDerivedComplete (I.map (f.comp (algebraMap R _))) T) : g = f := by
  let b := f.comp (algebraMap R _)
  let := b.toAlgebra
  let g' : AdicCompletion I R →ₐ[R] T := { toRingHom := g, commutes' := RingHom.congr_fun he }
  let f' : AdicCompletion I R →ₐ[R] T := { toRingHom := f, commutes' := fun _ => rfl }
  exact RingHom.ext fun x => sub_eq_zero.mp (dense_linear_zero hI
    (TauCeti.IsDerivedComplete.of_map (I := I) (S := T) hc) (g'.toLinearMap - f'.toLinearMap)
    (fun a => sub_eq_zero.mpr (RingHom.congr_fun he a)) x)

/-- A ring map from an adic completion to a derived-complete ring is a δ-map if its restriction is. -/
theorem derived_delta_dense {R B T : Type*} [CommRing R] [CommRing B] [CommRing T]
    {p : ℕ} [Fact p.Prime] [DeltaRing p R] [DeltaRing p B] [DeltaRing p T]
    {I : Ideal R} (hI : I.FG) (hp : (p : R) ∈ I)
    (e : AdicCompletion I R ≃+* B) (g : B →+* T)
    (hk : DeltaRing.IsDeltaMap p (e.toRingHom.comp (algebraMap R _)))
    (hb : DeltaRing.IsDeltaMap p ((g.comp e.toRingHom).comp (algebraMap R _)))
    (hc : TauCeti.IsDerivedComplete (I.map ((g.comp e.toRingHom).comp (algebraMap R _))) T) :
    DeltaRing.IsDeltaMap p g := by
  let X := AdicCompletion I R
  let b := (g.comp e.toRingHom).comp (algebraMap R X)
  let k := e.toRingHom.comp (algebraMap R X)
  let φ := DeltaRing.frobenius p T
  let := (φ.comp b).toAlgebra
  let u : X →ₗ[R] T :=
    { toFun x := g (DeltaRing.delta p (e x)) - DeltaRing.delta p (g (e x))
      map_add' x y := by
        simp only [map_add, DeltaRing.delta_add, DeltaRing.map_addCorrection]; abel
      map_smul' a x := by
        rw [Algebra.smul_def, Algebra.smul_def]
        simp only [map_mul, DeltaRing.delta_mul, map_add, map_pow, map_natCast,
          RingHom.id_apply, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
          DeltaRing.frobenius_apply, φ, b]
        have he : g (DeltaRing.delta p (e (algebraMap R X a))) =
            DeltaRing.delta p (g (e (algebraMap R X a))) :=
          (congrArg g (hk.map_delta a)).symm.trans (hb.map_delta a)
        rw [he]; simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]; ring }
  have hφ : I.map (φ.comp b) ≤ I.map b := Ideal.map_le_iff_le_comap.mpr fun x hx => by
    change φ (b x) ∈ I.map b
    rw [DeltaRing.frobenius_apply]
    apply Ideal.add_mem
    · exact Ideal.pow_mem_of_mem _ (Ideal.mem_map_of_mem b hx) _ (Fact.out : p.Prime).pos
    · apply Ideal.mul_mem_right
      simpa only [map_natCast] using Ideal.mem_map_of_mem b hp
  have hzero := dense_linear_zero hI
    (TauCeti.IsDerivedComplete.of_map (S := T) (I := I) (hc.of_le hφ)) u
    (fun a => sub_eq_zero.mpr ((congrArg g (hk.map_delta a)).symm.trans (hb.map_delta a)))
  refine ⟨fun x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  exact sub_eq_zero.mp (hzero y)
end

end Masullo.ADIV.AllOrders.AdamsCompletion
