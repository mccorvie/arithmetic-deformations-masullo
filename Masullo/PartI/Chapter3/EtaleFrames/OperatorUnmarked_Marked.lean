module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorUnmarked_Transport

/-!
# The comparison on marked algebras and the arrow on the base

Paper: Complete I.3.5.3.1, pp. 102–103. An equivalence in the diagram of arrows recovers the ordinary natural transformation on the base together with a specified commuting square after restriction to the markings.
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

open Masullo.ADII.Higher

theorem readMap_iso {F G : nerve C ⟶ Q} (e : Edge pt(F) pt(G)) (he : e.IsEquivalence) :
    IsIso (readMap e) := by
  have := CAlgEndpoint.isIso_transform e he
  exact (Functor.isoWhiskerLeft (intoNerve C) (asIso (CAlgEndpoint.transform e))).isIso_hom

variable {R : CommRingCat.{0}} {A B : C ⥤ ChainAlgebra R}
local notation "Op" => OperatorRealization.algebras R

theorem readEdge_eq (e : Edge (point A) (point B)) :
    Arrow.mk (readEdge e) = Arrow.mk
      (readMap (F := nerveMap A ≫ (Op)) (G := nerveMap B ≫ (Op)) e) := by
  erw [readEdge, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  rfl

theorem marked_square {F G : nerve D ⟶ (TotalLoc.derivedAlgebras R).obj} (P : C ⥤ D)
    (e : Edge (point A) (point B)) (z : Edge pt(F) pt(G))
    (h : Equivalent _ (arrows (F := nerveMap A ≫ (Op)) (G := nerveMap B ≫ (Op)) e)
      (nerveMap P ≫ arrows z)) :
    Nonempty (Arrow.mk (readEdge e) ≅ Arrow.mk (Functor.whiskerLeft P (readMap z))) := by
  rw [readEdge_eq]
  exact arrow_square P _ _ h

end Masullo.Complete.EInfinity.OperatorDescent.Strings
