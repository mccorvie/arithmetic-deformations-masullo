module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Series
import TauCeti.RingTheory.Huber.LocalizationTopology.Evaluation
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Laurent.Basic

/-!
# Sums on the Laurent overlap

Paper: Complete I.3.5.3.1, pp. 102–103.
Present the overlap by two restricted variables whose product is one. Splitting
a Laurent series into its positive and negative parts gives surjectivity of the
sum of the restrictions over a complete Tate ring.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial

open TauCeti.Huber Filter Topology

open PairOfDefinition TauCeti.Localization

local notation "T[" k "," A "]" =>
  (weightedRestrictedSubring (fun _ : Fin k => ({1} : Set A)) isWeightFamily_one_weight)
local notation "C[" k "," A "]" =>
  weightedC (fun _ : Fin k => ({1} : Set A)) isWeightFamily_one_weight
local notation "X[" k "," A "]" =>
  weightedX (fun _ : Fin k => ({1} : Set A)) isWeightFamily_one_weight

section

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
  [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
  [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [T2Space A] [T2Space B] [T2Space C] [T2Space D]
variable {a : A} {i : A →+* B} {j : A →+* C} {d : A →+* D}

private theorem presentation (h : Piece Set.univ a d) :
    ∃ p : T[2,A] →+* D, Continuous p ∧ Function.Surjective p ∧
      (∀ x, p (C[2,A] x) = d x) ∧ p (X[2,A] 0) = d a ∧ d a * p (X[2,A] 1) = 1 := by
  classical
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  let S := Localization.Away a
  let T : Finset A := {a * a, 1}
  have ht : (1 : A) ∈ T := by simp [T]
  have hu : Ideal.span (T : Set A) = ⊤ := (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ht)
  have hden := hasDenominatorPower_of_isOpen_span P T a S (by rw [hu]; exact isOpen_univ)
  let _ := locUniformSpace P T a S hden
  have := isUniformAddGroup_locUniformSpace P T a S hden
  have := isTopologicalRing_locUniformSpace P T a S hden
  have := isHuberRing_completion_locTopology P T a S hden
  have hl := pieceLoc (J := Set.univ) (a := a) P T a S hden (fun l => fitsBoth a l)
  have : IsTateRing (UniformSpace.Completion S) := IsTateRing.of_continuous hl.cont
  obtain ⟨e, he, _, ed⟩ := hl.compare h
  let t : Fin 2 → A := ![a * a, 1]
  have hm (n : Fin 2) : t n ∈ T := by fin_cases n <;> simp [t, T]
  have hs : Ideal.span (insert a (Set.range t)) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
  have hsurj := rationalEvalHom_surjective P T a S hden t hm hs (by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩)
  let v := rationalEvalHom P T a S hden t hm
  let u := (restrictedMvPowerSeriesCompletionEquiv 2 A).symm
  refine ⟨e.toRingHom.comp (v.comp u.toRingHom),
    he.comp ((continuous_rationalEvalHom P T a S hden t hm).comp
      (uniformContinuous_restrictedMvPowerSeriesCompletionEquiv_symm (k := 2) (A := A)).continuous),
    e.surjective.comp (hsurj.comp u.surjective), ?_, ?_, ?_⟩
  · intro x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, u,
      restrictedMvPowerSeriesCompletionEquiv_symm_apply, v, rationalEvalHom_coe_weightedC]
    exact DFunLike.congr_fun ed x
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, u,
      restrictedMvPowerSeriesCompletionEquiv_symm_apply, v, rationalEvalHom_coe_weightedX]
    change e ((divBy (a * a) a : S) : UniformSpace.Completion S) = d a
    rw [divBy_mul_cancel_left, ← toCompletionLoc_apply P T a S hden]
    exact DFunLike.congr_fun ed a
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, u,
      restrictedMvPowerSeriesCompletionEquiv_symm_apply, v, rationalEvalHom_coe_weightedX]
    have ee : e (P.toCompletionLoc T a S hden a) = d a := DFunLike.congr_fun ed a
    change d a * e ((divBy 1 a : S) : UniformSpace.Completion S) = 1
    rw [← ee, ← map_mul, toCompletionLoc_apply, ← UniformSpace.Completion.coe_mul,
      algebraMap_mul_divBy, map_one, UniformSpace.Completion.coe_one, map_one]

private theorem splitSeries (p : T[2,A] →+* D) (hp : Continuous p)
    (ep : p (X[2,A] 0) * p (X[2,A] 1) = 1) (f : B →+* D) (g : C →+* D)
    (hf : Continuous f) (hg : Continuous g)
    (l : T[1,A] →+* B) (r : T[1,A] →+* C) (hl : Continuous l) (hr : Continuous r)
    (el : ∀ x, f (l (C[1,A] x)) = p (C[2,A] x))
    (er : ∀ x, g (r (C[1,A] x)) = p (C[2,A] x))
    (xl : f (l (X[1,A] 0)) = p (X[2,A] 0))
    (xr : g (r (X[1,A] 0)) = p (X[2,A] 1)) (z : T[2,A]) :
    ∃ b c, f b + g c = p z := by
  have e₁ : f.comp l = p.comp (weightedRename Fin.castSuccEmb _ _ (fun _ => subset_rfl)) := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous _ (hf.comp hl)
      (hp.comp (continuous_weightedRename _ _ _ _)) (fun x => ?_) (fun n => ?_)
    · simpa using el x
    · fin_cases n
      simpa using xl
  have e₂ : g.comp r = p.comp (weightedRename (Fin.succEmb 1) _ _ (fun _ => subset_rfl)) := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous _ (hg.comp hr)
      (hp.comp (continuous_weightedRename _ _ _ _)) (fun x => ?_) (fun n => ?_)
    · simpa using er x
    · fin_cases n
      simpa using xr
  obtain ⟨⟨x, y⟩, h⟩ := laurentDiff_surjective A (Ideal.Quotient.mk (laurentIdeal A) z)
  rw [laurentDiff_apply, Ideal.Quotient.eq, mem_laurentIdeal] at h
  obtain ⟨w, hw⟩ := h
  refine ⟨l x, -r y, ?_⟩
  rw [map_neg, ← sub_eq_add_neg, ← RingHom.comp_apply, ← RingHom.comp_apply g r, e₁, e₂,
    RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ← sub_eq_zero, ← map_sub, hw, map_mul,
    map_sub, map_one, map_mul, ep, sub_self, zero_mul]

/-- Surjectivity of the sum on a Laurent cover. -/
theorem sumSurjective (hi : Piece {true} a i) (hj : Piece {false} a j)
    (h : Piece Set.univ a d) (f : B →+* D) (g : C →+* D)
    (hf : Continuous f) (hg : Continuous g) (ef : f.comp i = d) (eg : g.comp j = d) :
    Function.Surjective (fun u : B × C => f u.1 + g u.2) := by
  obtain ⟨p, hp, surj, ec, ex, ey⟩ := presentation h
  obtain ⟨y, eq, hy⟩ := (show ∃ y, j a * y = 1 ∧ IsPowerBounded y from hj.bound false rfl)
  obtain ⟨l, hl, el, xl⟩ := seriesEval 1 hi.cont (fun _ => i a) (fun _ => hi.bound true rfl)
  obtain ⟨r, hr, er, xr⟩ := seriesEval 1 hj.cont (fun _ => y) (fun _ => hy)
  intro z
  obtain ⟨w, rfl⟩ := surj z
  suffices ∃ b c, f b + g c = p w by
    obtain ⟨b, c, e⟩ := this
    exact ⟨(b, c), e⟩
  refine splitSeries p hp (by rw [ex, ey]) f g hf hg l r hl hr ?_ ?_ ?_ ?_ w
  · intro x; rw [el, ec, ← RingHom.comp_apply, ef]
  · intro x; rw [er, ec, ← RingHom.comp_apply, eg]
  · rw [xl, ex, ← RingHom.comp_apply, ef]
  · rw [xr]
    apply (IsUnit.of_mul_eq_one _ ey).mul_left_cancel
    rw [ey, ← eg, RingHom.comp_apply, ← map_mul, eq, map_one]

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial
