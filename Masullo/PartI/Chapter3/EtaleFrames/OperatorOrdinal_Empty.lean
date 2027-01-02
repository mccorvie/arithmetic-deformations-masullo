module

public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra

/-!
# Detect discrete maps at the empty finite set

Paper: Complete I.1.6.4.3, p. 46 and I.3.5.3.1, pp. 102–103. A map out of a discrete input is determined by its component at the empty set. Here the orientation of cell weights is unique.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorOrdinal

open CategoryTheory Limits HomologicalComplex AlgebraicTopology
open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Masullo.ADII.Scholze
open scoped Simplicial

attribute [local instance] FintypeCat.fintype

variable {R : Type} [CommRing R]

local notation "Δ" => SimplexCategory
local notation "RS" => CommRingCat.of R
local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Dm" => DiscreteAlgebras.embed (RelativeAlgebra.discrete R)
local notation "W" => RelativeAlgebra.functor R
local notation "zi" => FintypeCat.of (Fin 0)
local notation "oi" => FintypeCat.of (Fin 1)
local notation "C₀" => (Functor.const SimplexCategory : Alg ⥤ SimplexCategory ⥤ Alg)
local notation "X₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (Dm ⋙ SimplexWeights.coefficients zi)

theorem from_discrete {A : Alg} {B : ChainAlgebra (RS)}
    (f g : (Dm).obj A ⟶ B) (h : f.app zi = g.app zi) : f = g := by
  apply ChainAlgebra.Hom.ext
  funext I
  let u : (Fin 0) ↪ I := Function.Embedding.ofIsEmpty
  have a := f.natural (I := zi) (J := I) u
  rw [h, ← g.natural] at a
  ext p : 1
  by_cases hp : p = 0
  · subst p
    have h0 := (RelativeAlgebra.discrete R).injection A (I := zi) (J := I) u
    have hi : IsIso ((((Dm).obj A).rename (I := zi) (J := I) u).f 0) :=
      IsIso.of_isIso_fac_right h0
    apply (cancel_epi ((((Dm).obj A).rename (I := zi) (J := I) u).f 0)).mp
    exact congrArg (fun k => HomologicalComplex.Hom.f k 0) a
  exact ((RelativeAlgebra.discrete R).zero_off A I p hp).eq_of_src _ _

theorem empty_order (o o' : Cell.Orders) : o zi = o' zi := by
  apply LinearOrder.ext
  intro a
  exact Fin.elim0 a

variable (R) in
theorem empty_explicit (o : Cell.Orders) :
    W ⋙ SimplexWeights.coefficients zi = (X₀) ⋙ (Cell.diagram RS o).toSimplexWeights.total zi := by
  obtain ⟨o',h⟩ := RelativeAlgebra.levelPresentation R
  have h' := h zi
  rw [← empty_order o o'] at h'
  rw [RelativeAlgebra.discrete_level]
  exact h'

end Masullo.Complete.EInfinity.OperatorOrdinal
