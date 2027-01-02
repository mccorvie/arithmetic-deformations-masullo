module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Markings

/-!
# Transport across a coherent equivalence of arrow diagrams

Paper: Complete I.3.5.3.1, pp. 102–103. Apply the universal transformation to an equivalence in the diagram of arrows. This produces both endpoint identifications together with their commuting square.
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

theorem iso_of_equivalent {F G : nerve C ⟶ Q} (e : Equivalent Q F G) :
    Nonempty (OperatorSingleton.read F ≅ OperatorSingleton.read G) := by
  obtain ⟨t, ht⟩ := e
  have := CAlgEndpoint.isIso_transform t ht
  exact ⟨Functor.isoWhiskerLeft (intoNerve C) (asIso (CAlgEndpoint.transform t))⟩

theorem ordinaryArrow_congr {F G : nerve C ⟶ (ihom Δ[1]).obj Q}
    (e : Equivalent _ F G) :
    Nonempty (ordinaryArrow F ≅ ordinaryArrow G) := by
  obtain ⟨i⟩ := iso_of_equivalent e
  refine ⟨Arrow.isoMk' _ _ (Functor.isoWhiskerRight i eval₀)
    (Functor.isoWhiskerRight i eval₁) ?_⟩
  ext x
  exact (universalArrow Q).naturality (i.hom.app x)

theorem arrow_square {F G : nerve C ⟶ Q} {A B : nerve D ⟶ Q}
    (P : C ⥤ D) (e : Edge pt(F) pt(G)) (z : Edge pt(A) pt(B))
    (h : Equivalent _ (arrows e) (nerveMap P ≫ arrows z)) :
    Nonempty (Arrow.mk (readMap e) ≅ Arrow.mk (Functor.whiskerLeft P (readMap z))) := by
  have g := ordinaryArrow_congr h
  rw [ordinaryArrow_eq, ordinaryArrow_pre, ordinaryArrow_eq] at g
  exact g

end Masullo.Complete.EInfinity.OperatorDescent.Strings
