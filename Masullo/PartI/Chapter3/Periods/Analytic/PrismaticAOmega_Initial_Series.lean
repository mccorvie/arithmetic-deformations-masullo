module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Piece
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition

/-!
# Restricted series over Laurent pieces

Paper: Complete I.3.5.3.1, pp. 102–103.
Adjoining finitely many restricted variables preserves Laurent localization.
The induced topology on the equalizer ensures that the glued coefficients
still tend to zero.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial

open TauCeti.Huber Filter Topology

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
variable (k : ℕ) {J : Set Bool} {a : A}
  {i : A →+* B} {j : A →+* C} {f : B →+* D} {g : C →+* D}

/-- Extension of a continuous map by acting on coefficients. -/
@[expose] def seriesMap (i : A →+* B) (hi : Continuous i) : T[k,A] →+* T[k,B] :=
  weightedMap hi isWeightFamily_one_weight isWeightFamily_one_weight (fun _ => by simp)

theorem seriesCont (hi : Continuous i) : Continuous (seriesMap k i hi) :=
  continuous_weightedMap hi _ _ _

theorem seriesC (hi : Continuous i) (x : A) : seriesMap k i hi (C[k,A] x) = C[k,B] (i x) :=
  weightedMap_weightedC hi _ x

theorem seriesX (hi : Continuous i) (l : Fin k) : seriesMap k i hi (X[k,A] l) = X[k,B] l :=
  weightedMap_weightedX hi _ l

/-- Evaluation at any tuple of power-bounded elements. -/
theorem seriesEval (hi : Continuous i) (v : Fin k → B) (hv : ∀ l, IsPowerBounded (v l)) :
    ∃ e : T[k,A] →+* B, Continuous e ∧ (∀ x, e (C[k,A] x) = i x) ∧
      ∀ l, e (X[k,A] l) = v l :=
  (existsUnique_continuous_ringHom_weightedRestrictedSubring isWeightFamily_one_weight
    hi.continuousAt ((isWeightBounded_one_weight_iff_forall_isPowerBounded i v).mpr hv)).exists

/-- Laurent localization commutes with adjoining restricted variables. -/
theorem Piece.series (hi : Piece J a i) :
    Piece J (C[k,A] a) (seriesMap k i hi.cont) where
  cont := seriesCont k hi.cont
  bound b h := by rw [seriesC]; exact (hi.bound b h).map (continuous_weightedC _)
  lift {E} _ _ _ _ _ _ _ p hp hb := by
    have hA : Continuous (C[k,A]) := continuous_weightedC _
    have hB : Continuous (C[k,B]) := continuous_weightedC _
    obtain ⟨l, ⟨hl, el⟩, _⟩ := hi.lift (p.comp (C[k,A])) (hp.comp hA) hb
    obtain ⟨q, hq, ec, ex⟩ := seriesEval k hl (fun n => p (X[k,A] n)) fun n =>
      (isPowerBounded_weightedX_one_weight n).map_of_isTateRing hp.continuousAt
    have eq : q.comp (seriesMap k i hi.cont) = p := by
      refine weightedRestrictedSubring_ringHom_ext_of_continuous _ (hq.comp (seriesCont k hi.cont))
        hp (fun x => ?_) (fun n => ?_)
      · rw [RingHom.comp_apply, seriesC, ec]
        exact DFunLike.congr_fun el x
      · rw [RingHom.comp_apply, seriesX, ex]
    refine ⟨q, ⟨hq, eq⟩, fun m hm => ?_⟩
    have e : m.comp (seriesMap k i hi.cont) = q.comp (seriesMap k i hi.cont) := hm.2.trans eq.symm
    have eC : m.comp (C[k,B]) = q.comp (C[k,B]) := by
      refine hi.ext (hm.1.comp hB) (hq.comp hB) ?_
      exact RingHom.ext fun x => by
        simpa only [RingHom.comp_apply, seriesC] using DFunLike.congr_fun e (C[k,A] x)
    refine weightedRestrictedSubring_ringHom_ext_of_continuous _ hm.1 hq
      (fun x => DFunLike.congr_fun eC x) (fun n => ?_)
    simpa only [RingHom.comp_apply, seriesX] using DFunLike.congr_fun e (X[k,A] n)

private theorem coeff (hi : Continuous i) (x : T[k,A]) (l : Fin k →₀ ℕ) :
    MvPowerSeries.coeff l (seriesMap k i hi x).val = i (MvPowerSeries.coeff l x.val) := by
  rw [seriesMap, coe_weightedMap, MvPowerSeries.coeff_map]

theorem seriesComm (hi : Continuous i) (hj : Continuous j) (hf : Continuous f)
    (hg : Continuous g) (e : ∀ a, f (i a) = g (j a)) (x : T[k,A]) :
    seriesMap k f hf (seriesMap k i hi x) = seriesMap k g hg (seriesMap k j hj x) := by
  apply Subtype.ext
  ext l
  simp only [coeff, e]

theorem seriesInj (hi : Continuous i) (hj : Continuous j)
    (h : Function.Injective (i.prod j)) :
    Function.Injective ((seriesMap k i hi).prod (seriesMap k j hj)) := by
  intro x y he
  apply Subtype.ext
  ext l
  apply h
  have a := congrArg (fun z : T[k,B] × T[k,C] => MvPowerSeries.coeff l z.1.val) he
  have b := congrArg (fun z : T[k,B] × T[k,C] => MvPowerSeries.coeff l z.2.val) he
  simp only [RingHom.prod_apply, coeff] at a b
  exact Prod.ext a b

/-- The sheaf equalizer persists coefficientwise if the global topology
is induced by the two restriction maps. -/
theorem seriesGlue (hi : Continuous i) (hj : Continuous j) (hf : Continuous f)
    (hg : Continuous g) (ht : IsInducing (i.prod j))
    (glue : ∀ b c, f b = g c → ∃ a, i a = b ∧ j a = c)
    (b : T[k,B]) (c : T[k,C]) (e : seriesMap k f hf b = seriesMap k g hg c) :
    ∃ a, seriesMap k i hi a = b ∧ seriesMap k j hj a = c := by
  have h (l : Fin k →₀ ℕ) :
      f (MvPowerSeries.coeff l b.val) = g (MvPowerSeries.coeff l c.val) := by
    rw [← coeff k hf, ← coeff k hg, e]
  choose x h₁ h₂ using fun l => glue _ _ (h l)
  have hb := isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp b.property)
  have hc := isWeightedRestricted_one_weight_iff.mp (mem_weightedRestrictedSubring.mp c.property)
  have hx : Tendsto x cofinite (𝓝 0) := by
    rw [ht.tendsto_nhds_iff, map_zero]
    simpa only [Function.comp_def, RingHom.prod_apply, h₁, h₂] using! hb.prodMk_nhds hc
  let a : MvPowerSeries (Fin k) A := x
  have ha : a ∈ T[k,A] := mem_weightedRestrictedSubring.mpr
    (isWeightedRestricted_one_weight_iff.mpr hx)
  refine ⟨⟨a, ha⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · ext l
    rw [coeff]
    exact h₁ l
  · ext l
    rw [coeff]
    exact h₂ l

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial
