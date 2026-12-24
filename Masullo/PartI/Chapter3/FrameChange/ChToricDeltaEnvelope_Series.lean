module

public import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope_Completion
public import Mathlib.RingTheory.MvPowerSeries.Equiv
import Masullo.PartI.Chapter3.FrameChange.ChToricDeltaEnvelope_Series_Imports

/-!
# The full series presenter

Ch, Proposition 1.1.2, p. 3. Give the difference series ring its actual δ
by completing in the coefficients and the variables together. For maps out
of it we may enlarge the target ideal of definition by finitely many
topologically nilpotent elements.
-/

public section
noncomputable section
namespace Masullo.ADII.Scholze.PComplete.ChToric

open TauCeti DeltaRing MvPolynomial AdicCompletion
variable {S D : Type*} [CommRing S] [CommRing D] {d p : ℕ} {I : Ideal S}
local notation "P" => MvPolynomial (Fin d) S
local notation "W" => MvPowerSeries (Fin d) S

section Complete

private theorem complete_comap {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (K : Ideal B) [IsAdicComplete K B] :
    IsAdicComplete (K.comap e) A := by
  rw [← IsAdicComplete.congr_ringEquiv _ e, Ideal.map_comap_of_surjective e e.surjective]
  infer_instance

variable (d) in
/-- Completeness for the ideal of series whose constant coefficient lies in I. -/
theorem series_complete (I : Ideal S) [IsAdicComplete I S] :
    IsAdicComplete (I.comap (MvPowerSeries.constantCoeff : W →+* S)) W := by
  induction d with
  | zero => exact complete_comap (MvPowerSeries.isEmptyEquiv (Fin 0) S).toRingEquiv I
  | succ n ih =>
    let J := I.comap (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) S →+* S)
    let e := (MvPowerSeries.finSuccEquiv S n).toRingEquiv
    have : IsAdicComplete (J.comap PowerSeries.constantCoeff) _ :=
      PowerSeries.isAdicComplete_comap_constantCoeff J
    have he : (I.comap (MvPowerSeries.constantCoeff : MvPowerSeries (Fin (n+1)) S →+* S)) =
        (J.comap PowerSeries.constantCoeff).comap e := by
      ext x
      have hx := MvPowerSeries.coeff_coeff_finSuccEquiv x (k := 0) (x := 0)
      rw [Finsupp.cons_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_zero_eq_constantCoeff] at hx
      exact iff_of_eq (congrArg (· ∈ I) hx.symm)
    rw [he]
    exact complete_comap e _

end Complete

variable (d) in
/-- The joint ideal of definition on the polynomial ring in the differences. -/
@[expose] def mixedIdeal (I : Ideal S) : Ideal P :=
  I.map C ⊔ idealOfVars (Fin d) S

theorem mixedIdeal_fg (fg : I.FG) (d : ℕ) : (mixedIdeal d I).FG :=
  Submodule.FG.sup (Ideal.FG.map fg C) (fg_idealOfVars _ _)

variable (d) in
theorem mixedIdeal_p (hp : (p : S) ∈ I) : (p : P) ∈ mixedIdeal d I := by
  rw [← map_natCast (C : S →+* P)]
  exact Ideal.mem_sup_left (Ideal.mem_map_of_mem C hp)

section Joint
local notation "V" => idealOfVars (Fin d) S
local notation "Jmix" => mixedIdeal d I
local notation "A" => AdicCompletion Jmix P
local notation "ι" => algebraMap P A
local notation "π" => (coeToMvPowerSeries.ringHom : P →+* W)
local notation "K" => Ideal.map ι Jmix
local notation "M" => Ideal.comap (MvPowerSeries.constantCoeff : W →+* S) I

private theorem series_map_le : Ideal.map π Jmix ≤ M := by
  rw [mixedIdeal, Ideal.map_sup, Ideal.map_map, sup_le_iff]
  constructor
  · apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    change MvPowerSeries.constantCoeff ((C s : P) : W) ∈ I
    rwa [coe_C, MvPowerSeries.constantCoeff_C]
  rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le, Set.range_subset_iff]
  intro i
  change MvPowerSeries.constantCoeff ((X i : P) : W) ∈ I
  rw [coe_X, MvPowerSeries.constantCoeff_X]
  exact zero_mem _

private theorem complete_map {R : Type*} [CommRing R] {L : Ideal R} (fg : L.FG) :
    IsAdicComplete (L.map (algebraMap R (AdicCompletion L R))) (AdicCompletion L R) :=
  (IsAdicComplete.map_algebraMap_iff _ _).mpr (AdicCompletion.isAdicComplete fg)

private theorem adic_ext {R B : Type*} [CommRing R] [CommRing B] {L : Ideal R} (fg : L.FG)
    (N : Ideal B) [IsHausdorff N B] {f g : AdicCompletion L R →+* B}
    (h : ∀ x, f (algebraMap R _ x) = g (algebraMap R _ x))
    (hm : L.map (g.comp (algebraMap R _)) ≤ N) : f = g := by
  have e : f.comp (algebraMap R _) = g.comp (algebraMap R _) := RingHom.ext h
  refine AdicCompletion.ringHom_ext (J := N) fg ?_ ?_ e
  · rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map, e]
  · rwa [← Ideal.map_le_iff_le_comap, Ideal.map_map]

private theorem series_ext {f : W →+* W} (h : ∀ x : P, f x = x) : f = RingHom.id _ := by
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) S).toRingEquiv
  have ev (x : P) : e x = algebraMap P _ x := MvPowerSeries.toAdicCompletion_coe x
  let g := e.symm.toRingHom
  have eg (x : P) : g (algebraMap P _ x) = x := by
    rw [← ev]
    exact e.symm_apply_apply _
  let N := Ideal.span (Set.range (MvPowerSeries.X : Fin d → W))
  have eq : f.comp g = g := by
    apply adic_ext (fg_idealOfVars _ _) N
    · intro x
      rw [RingHom.comp_apply, eg, h]
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    apply Set.range_subset_iff.mpr
    intro i
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, eg, coe_X]
    exact Ideal.subset_span ⟨i,rfl⟩
  exact RingHom.ext fun z => by
    obtain ⟨w,rfl⟩ := e.symm.surjective z
    exact RingHom.congr_fun eq w

variable (d) in
/-- The joint completion is exactly the full formal series ring over a
complete base. Neither Noetherianity nor flatness of an infinite product is needed. -/
def seriesEquiv [IsAdicComplete I S] (fg : I.FG) : W ≃+* A := by
  have := complete_map (mixedIdeal_fg fg d)
  have := series_complete d I
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) S).toRingEquiv
  let f := (liftOfComplete ι (show Ideal.map ι V ≤ K from Ideal.map_mono le_sup_right)).comp e.toRingHom
  let g := liftOfComplete π (series_map_le (I := I) (d := d))
  have hf (x : P) : f x = ι x := by
    have ev : e x = algebraMap P _ x := MvPowerSeries.toAdicCompletion_coe x
    change liftOfComplete _ _ (e x) = _
    rw [ev, liftOfComplete_algebraMap]
  have hg (x : P) : g (ι x) = x := liftOfComplete_algebraMap _ _ _
  have h1 : g.comp f = RingHom.id _ := series_ext fun x => by rw [RingHom.comp_apply, hf, hg]
  have h2 : f.comp g = RingHom.id _ := by
    apply adic_ext (mixedIdeal_fg fg d) K
    · intro x
      rw [RingHom.comp_apply, hg, hf, RingHom.id_apply]
    exact le_rfl
  exact RingEquiv.ofRingHom f g h2 h1

theorem seriesEquiv_coe [IsAdicComplete I S] (fg : I.FG) (x : P) :
    seriesEquiv d fg x = ι x := by
  have := complete_map (mixedIdeal_fg fg d)
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin d) S).toRingEquiv
  have ev : e x = algebraMap P _ x := MvPowerSeries.toAdicCompletion_coe x
  change liftOfComplete ι (show Ideal.map ι V ≤ K from Ideal.map_mono le_sup_right) (e x) = _
  rw [ev, liftOfComplete_algebraMap]

end Joint

section Evaluation
variable [Fact p.Prime] [DeltaRing p S] [IsAdicComplete I S]

/-- The δ on Ch's full power series ring for a toric frame. -/
@[instance_reducible] def seriesDelta (fg : I.FG) (hp : (p : S) ∈ I)
    (a : Fin d → S) : DeltaRing p W :=
  letI := completedDelta (p := p) a (mixedIdeal_p d hp)
  pullDelta p (seriesEquiv d fg)

theorem series_toric (fg : I.FG) (hp : (p : S) ∈ I) (a : Fin d → S) (i : Fin d) :
    letI := seriesDelta fg hp a
    delta p (MvPowerSeries.X i + MvPowerSeries.C (a i)) = 0 := by
  let e := seriesEquiv d fg
  let := completedDelta (p := p) a (mixedIdeal_p d hp)
  let := seriesDelta fg hp a
  have h := (pullDelta_map p e).map_delta (MvPowerSeries.X i + MvPowerSeries.C (a i))
  apply e.injective
  rw [_root_.map_zero]
  refine h.trans ?_
  have hX : e.toRingHom (MvPowerSeries.X i) = algebraMap P _ (X i) :=
    by rw [← coe_X]; exact seriesEquiv_coe fg _
  have hC : e.toRingHom (MvPowerSeries.C (a i)) = algebraMap P _ (C (a i)) :=
    by rw [← coe_C]; exact seriesEquiv_coe fg _
  rw [_root_.map_add, hX, hC, ← _root_.map_add]
  exact completed_toric a (mixedIdeal_p d hp) i

theorem series_coeff (fg : I.FG) (hp : (p : S) ∈ I) (a : Fin d → S) :
    letI := seriesDelta fg hp a
    IsDeltaMap p (MvPowerSeries.C : S →+* W) := by
  let e := seriesEquiv d fg
  let := completedDelta (p := p) a (mixedIdeal_p d hp)
  let := seriesDelta fg hp a
  have hC (s : S) : e.toRingHom (MvPowerSeries.C s) = algebraMap P _ (C s) :=
    by rw [← coe_C]; exact seriesEquiv_coe fg _
  refine ⟨fun x => e.injective ?_⟩
  change e.toRingHom _ = e.toRingHom _
  rw [(pullDelta_map p e).map_delta, hC, hC]
  exact (completed_coeff a (mixedIdeal_p d hp)).map_delta x

variable [DeltaRing p D] {K : Ideal D} [IsAdicComplete K D]

/-- The finitely many nilpotent images admit a common bound at each precision. -/
theorem variable_bound (y : Fin d → D) (hn : ∀ i, y i ∈ K.radical) :
    ∃ k : ℕ, ∀ n : ℕ, Ideal.span (Set.range y) ^ (k*n) ≤ K ^ n := by
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr hn)) (Submodule.fg_span (Set.finite_range _))
  exact ⟨k, fun n => by rw [pow_mul]; exact Ideal.pow_right_mono hk n⟩

/-- Evaluation in a complete δ-ring at a topologically nilpotent tuple.
Uniqueness is among all ring homomorphisms satisfying the indicated conditions. -/
theorem series_lift (fg : I.FG) (hp : (p : S) ∈ I) (a : Fin d → S)
    {c : S →+* D} (hc : IsDeltaMap p c) (hm : I.map c ≤ K) (y : Fin d → D)
    (hn : ∀ i, y i ∈ K.radical) (hy : ∀ i, delta p (y i + c (a i)) = 0) :
    letI := seriesDelta fg hp a
    ∃! f : W →+* D, IsDeltaMap p f ∧ f.comp MvPowerSeries.C = c ∧
      ∀ i, f (MvPowerSeries.X i) = y i := by
  let N := K ⊔ Ideal.span (Set.range y)
  obtain ⟨k,hk⟩ := variable_bound y hn
  have : IsAdicComplete N D := IsAdicComplete.sup_of_pow_le
    (show Ideal.span (Set.range y) ^ k ≤ K by simpa only [mul_one, pow_one] using hk 1)
  have he : (mixedIdeal d I).map (eval₂Hom c y) ≤ N := by
    rw [mixedIdeal, Ideal.map_sup, Ideal.map_map,
      show (eval₂Hom c y).comp C = c from RingHom.ext (eval₂Hom_C _ _)]
    apply sup_le_sup hm
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    apply Set.range_subset_iff.mpr
    intro i
    rw [SetLike.mem_coe, Ideal.mem_comap, eval₂Hom_X']
    exact Ideal.subset_span ⟨i,rfl⟩
  let := completedDelta (p := p) a (mixedIdeal_p d hp)
  let := seriesDelta fg hp a
  let e := seriesEquiv d fg
  have hd : IsDeltaMap p e.toRingHom := pullDelta_map p e
  have hC (s : S) : e (MvPowerSeries.C s) = algebraMap P _ (C s) :=
    by rw [← coe_C]; exact seriesEquiv_coe fg _
  have hX (i : Fin d) : e (MvPowerSeries.X i) = algebraMap P _ (X i) :=
    by rw [← coe_X]; exact seriesEquiv_coe fg _
  obtain ⟨g,⟨gd,gc,gx⟩,gu⟩ := completed_lift a (mixedIdeal_p d hp) (mixedIdeal_fg fg d)
    hc y hy he
  refine ⟨g.comp e.toRingHom, ⟨gd.comp hd, RingHom.ext fun s => ?_, fun i => ?_⟩, ?_⟩
  · change g (e (MvPowerSeries.C s)) = _
    rw [hC]
    exact RingHom.congr_fun gc s
  · change g (e (MvPowerSeries.X i)) = _
    rw [hX, gx]
  rintro f ⟨fd,fc,fx⟩
  have ef : (f.comp e.symm.toRingHom).comp e.toRingHom = f :=
    RingHom.ext fun x => congrArg f (e.symm_apply_apply x)
  have eq : f.comp e.symm.toRingHom = g := by
    apply gu
    refine ⟨(hd.comp_iff_of_surjective e.surjective).mp (by rw [ef]; exact fd), ?_, ?_⟩
    · apply RingHom.ext
      intro s
      change f (e.symm (algebraMap P _ (C s))) = _
      rw [← hC, e.symm_apply_apply]
      exact RingHom.congr_fun fc s
    intro i
    change f (e.symm (algebraMap P _ (X i))) = _
    rw [← hX, e.symm_apply_apply, fx]
  rw [eq] at ef
  exact ef.symm

end Evaluation
end Masullo.ADII.Scholze.PComplete.ChToric
