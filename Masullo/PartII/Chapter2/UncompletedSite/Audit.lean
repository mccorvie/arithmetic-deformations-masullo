module

public import Masullo.PartII.Chapter2.UncompletedSite.Tower
import Masullo.PartII.Chapter2.UncompletedSite_Imports

/-!
# Joint non-vacuity witnesses for the uncompleted site

Complete, Part II, Definition II.2.1.1.1, p. 158, the comparisons of p. 159 and Lemma II.2.2.3.1,
p. 163.

* `nilWitness`: the hypotheses of Lemma II.2.2.3.1 together (surjective transitions, elementwise
  nilpotent kernels, finite cartesian module system, bounded generators, nonzero level) hold for
  the constant `ℤ` tower with the unit module system (identity transitions, so every kernel
  element is zero).
* `jointWitness`: smoothness of `f`, a nonzero chart and a nonzero level, the two covering
  predicates, quasi-coherence on charts and the Zariski model hold together for the integral
  identity chart over the integral prism.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open TauCeti AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

universe u

section Audit

open Limits

attribute [local instance] HasDerivedCategory.standard

/-- Non-vacuity witness for Lemma II.2.2.3.1, p. 163: surjective transitions, elementwise nilpotent
kernels of the transitions to level `1`, finite cartesian module system, bounded generators and a
nontrivial module, all at once (the constant `ℤ` tower with the unit module system). -/
theorem nilWitness :
    ∃ (R : ℕ+ᵒᵖ ⥤ CommRingCat.{0}) (M : ModuleSystem R),
      SurjectiveTransitions R ∧
      (∀ r : ℕ+, ∀ x ∈ RingHom.ker (R.map (homOfLE (one_le : 1 ≤ r)).op).hom,
        IsNilpotent x) ∧ ADIV.FiniteCartesian R M ∧
      BoundedGenerators R M ∧ Nontrivial (M.obj (op 1)) := by
  let R := (Functor.const (ℕ+ᵒᵖ)).obj (CommRingCat.of ℤ)
  refine ⟨R, PresheafOfModules.unit _, fun _ x => ⟨x, rfl⟩, ?_,
    (unit_mem_boundedSystems R).1, (unit_mem_boundedSystems R).2, ?_⟩
  · intro r x hx
    exact ⟨1, by rw [pow_one]; exact hx⟩
  · exact inferInstanceAs (Nontrivial ℤ)

/-- Joint non-vacuity witness for Definition II.2.1.1.1, p. 158 and the comparisons of p. 159: an
integral prism, the identity chart over `Spec (ℤ/I)` (smooth, with nonzero chart ring), and for
both fraction kinds a nonzero level, a Zariski chart covering `⊤` for both topologies,
quasi-coherence of the unit module on charts and its Zariski model. -/
theorem jointWitness :
    ∃ (G : ADIV.AllOrders.Prism ℤ) (N : ADIV.AllOrders.Normalized G)
      (f : Spec (CommRingCat.of (ℤ ⧸ G.I)) ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I)))
      (C : Chart f), Smooth f ∧ Nontrivial C.U.left.unop ∧
      ∀ k : ADIV.AllOrders.Choice, Nontrivial (C.Level N k 0 1) ∧
        ∃ Y : ZariskiChart f N k, EtaleChart.Covers Y.obj ⊤ ∧
          ZariskiChart.Covers Y ⊤ ∧
          (∀ q : ℤ, QuasiCoherentOnCharts
            ((inDegreeZero (SheafOfModules.unit (EtaleChart.ringSheaf f N k))).obj.homology q)) ∧
          IsZariskiModel (K := underlyingComplex
            (inDegreeZero (SheafOfModules.unit (EtaleChart.ringSheaf f N k)))) (𝟙 _) := by
  obtain ⟨G,h,⟨N⟩⟩ := exists_integralPrism
  have hi : G.I = ⊥ := by simp [← G.J_one, h, Polynomial.cyclotomic_one]
  let B := CommRingCat.of (ℤ ⧸ G.I)
  let f := 𝟙 (Spec B)
  obtain ⟨C,hC⟩ := exists_chart (f := f) (AffineEtale.whole B)
  have hn : Nontrivial C.U.left.unop := by
    rw [hC]
    change Nontrivial (ℤ ⧸ G.I)
    rw [hi]
    exact (RingEquiv.quotientBot ℤ).symm.injective.nontrivial
  refine ⟨G, N, f, C, inferInstance, hn, fun k => ?_⟩
  let Y : ZariskiChart f N k :=
    ⟨.whole N k ((C, .mk 0), OrderDual.toDual 1), inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))⟩
  obtain ⟨e, -⟩ := level_one N k C 0
  exact ⟨e.symm.injective.nontrivial, Y, (EtaleChart.topology f N k).top_mem _,
    (ZariskiChart.topology f N k).top_mem _, unit_isZariskiModel (f := f) (N := N) (k := k)⟩

end Audit

end Masullo.PartII.Chapter2
