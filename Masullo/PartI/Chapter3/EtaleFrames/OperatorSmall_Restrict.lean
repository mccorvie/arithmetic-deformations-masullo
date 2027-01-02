module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Transport
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Inversion

/-!
# Restriction preserves the comparison and both endpoint maps

Paper: Complete I.3.5.3.1, pp. 102–103. Restrict the coherent family of arrows. Evaluation in the
ordinary arrow category commutes with this operation.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDescent.Strings

open CategoryTheory SSet SSet.HomotopyCategory OperatorSingleton
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite
open scoped Simplicial

local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)
local notation "v₁" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)
local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {Q : SSet.{1}}
local notation "Ar" => Functor.obj (ihom Δ[1]) Q

open Masullo.ADII.Affine.DerivedPilot (intoNerve)
open AlgebraRoof.Family

variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
local notation "eval₀" => mapHomotopyCategory (𝟙 (Ar) ≫ evalAt v₀ Q)
local notation "eval₁" => mapHomotopyCategory (𝟙 (Ar) ≫ evalAt v₁ Q)


theorem restrict_equivalence [Quasicategory Q] (P : C ⥤ D)
    {F G : nerve D ⟶ Q} (z : Edge pt(F) pt(G)) (h : z.IsEquivalence) :
    ∃ (A B : nerve C ⟶ Q) (w : Edge pt(A) pt(B)),
      w.IsEquivalence ∧ arrows w = nerveMap P ≫ arrows z ∧
      Arrow.mk (readMap w) = Arrow.mk (Functor.whiskerLeft P (readMap z)) := by
  refine ⟨_, _, edgeOfArrows (nerveMap P ≫ arrows z), ?_, readArrows _, ?_⟩
  · have t := (image_iff z).mpr h
    rw [← image_iff, readArrows, range_le_isom_iff]
    rw [range_le_isom_iff] at t
    exact fun x => t ((nerveMap P).app _ x)
  · rw [← ordinaryArrow_eq, readArrows, ordinaryArrow_pre, ordinaryArrow_eq]
    rfl

end Masullo.Complete.EInfinity.OperatorDescent.Strings
