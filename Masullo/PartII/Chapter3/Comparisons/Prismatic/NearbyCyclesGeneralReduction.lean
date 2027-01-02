module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Fibre
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RegularResult
import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed.Fibre

/-!
# Integral sections and the actual finite fibre

A regular presentation at p suffices to compare the reduction of the
source to the fibre after reduction at every power of p. We check the
zero homotopy under signed interchange of the two mapping cones.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison Masullo.ADIV.Interpolation.NearbyCycles.Descent
open NearbyRoof LiftConstants

attribute [local implicit_reducible] mappingCocone

variable {C : Type*} [Category* C] [Abelian C]

open FiniteFixed

private theorem into_f (S : ShortComplex (CochainComplex C ℤ)) (q : ℤ) :
    (ResidueFibre.into S).f q = S.f.f q ≫ (mappingCocone.inl S.g).v q q (add_zero q) := by
  rw [← comp_id ((ResidueFibre.into S).f q), ← mappingCocone.id_X S.g q (q + -1) rfl]
  simp [ResidueFibre.into, Preadditive.comp_add, ← assoc]

section

variable {Z K : CochainComplex C ℤ}

private theorem into_exchange (φ : K ⟶ K) (z : Z ⟶ K) (hz : z ≫ (𝟙 _ - φ) = 0)
    (m : ℕ) (h : (FiniteFixed.reduction m).map z ≫ (𝟙 _ - (FiniteFixed.reduction m).map φ) = 0) :
    ResidueFibre.into (ShortComplex.mk _ _ h) ≫ (fibreIso φ m).hom =
      (FiniteFixed.reduction m).map (ResidueFibre.into (ShortComplex.mk _ _ hz)) := by
  refine hom_ext _ _ fun q => ?_
  have he := fibreIso_inclusions φ m q
  dsimp only at he
  rw [comp_f, into_f]
  apply (mappingCone.ext_from_iff (m • 𝟙 Z) (q+1) q rfl _ _).mpr
  simp [FiniteFixed.reduction, mappingCone.map, into_f]
  exact ⟨congrArg (z.f (q+1) ≫ ·) he.1, congrArg (z.f q ≫ ·) he.2⟩


private theorem section_reduce (φ : K ⟶ K) (z : Z ⟶ K) (hz : z ≫ (𝟙 _ - φ) = 0)
    (m : ℕ) (h : QuasiIso ((FiniteFixed.reduction m).map (ResidueFibre.into
      (ShortComplex.mk _ _ hz)))) :
    QuasiIso (finiteSection m z _ hz) := by
  have he : reduceMap m (𝟙 _ - φ) = 𝟙 _ - (FiniteFixed.reduction m).map φ :=
    by
      change (FiniteFixed.reduction m).map (𝟙 _ - φ) = _
      rw [Functor.map_sub, CategoryTheory.Functor.map_id]
  have ht : reduceMap m z ≫ reduceMap m (𝟙 _ - φ) = 0 := by
    rw [← reduceMap_comp, hz]
    exact (FiniteFixed.reduction m).map_zero Z K
  change QuasiIso (ResidueFibre.into (ShortComplex.mk _ _ ht))
  revert ht
  rw [he]
  intro ht
  have h₁ := into_exchange φ z hz m ht
  have h₂ := (congrArg (fun f => QuasiIso f) h₁).mpr h
  exact quasiIso_of_comp_right (ResidueFibre.into (ShortComplex.mk _ _ ht)) (fibreIso φ m).hom (hφφ' := h₂)

end

/-- A regular exact reduction gives the finite comparison on complexes
with the specified section and zero homotopy. -/
theorem finiteSection_quasi {Z K : C} (φ : K ⟶ K) (z : Z ⟶ K)
    (hz : z ≫ (𝟙 _ - φ) = 0) {p : ℕ} {d : ShortComplex C}
    {w : ShortComplex.mk _ _ hz ⟶ d} (hw : ExactReduction p w) (r : ℕ)
    (hs : (singleFunctor C 0).map z ≫ (𝟙 _ - (singleFunctor C 0).map φ) = 0) :
    QuasiIso (finiteSection (p ^ r) _ _ hs) := by
  apply section_reduce
  have ht := quasiIso_reduction_pow _ p (ResidueFibre.quasi_of_exact_reduction hw) r
  have e : (ShortComplex.mk _ _ hz).map (singleFunctor C 0) = ShortComplex.mk _ _ hs := by
    have h : (singleFunctor C 0).map (𝟙 _ - φ) = 𝟙 _ - (singleFunctor C 0).map φ := by
      rw [Functor.map_sub, CategoryTheory.Functor.map_id]
    have hg : (singleFunctor C 0).map z ≫ (singleFunctor C 0).map (𝟙 _ - φ) = 0 := by
      rw [h]; exact hs
    change ShortComplex.mk _ _ hg = _
    revert hg
    rw [h]
    intro
    rfl
  rw [e] at ht
  exact ht

end Masullo.Foundations.PrismaticSite.NearbyAssembly
