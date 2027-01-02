module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorArity_Automorphisms

/-!
# Trivial automorphisms on nerves

Paper: Complete I.3.5.3.1, pp. 102–103. Pass the absence of automorphisms of an ordinary functor to the corresponding vertex of the entire simplicial functor category.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent.Arity

open CategoryTheory SSet TauCeti
open scoped Simplicial CategoryTheory.Prod
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open SSet.HomotopyCategory

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

theorem fixed_ho (h : Fixed P) : Fixed (mapHomotopyCategory (nerveMap P)) := by
  let c (E : Type u) [SmallCategory E] := nerveHomotopyCategoryEquiv E
  apply fixed_of_faithful ((Functor.whiskeringRight _ _ _).obj (c D).functor)
  change Fixed (mapHomotopyCategory (nerveMap P) ⋙ (c D).functor)
  rw [mapHomotopyCategory_nerveMap_comp_nerveHomotopyCategoryEquiv_functor]
  apply fixed_of_faithful ((Functor.whiskeringLeft _ _ _).obj (c C).inverse)
  exact fixed_of_iso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (c C).counitIso P ≪≫ P.leftUnitor) h

theorem fixed_vertex (h : Fixed P) :
    Fixed (SSet.HomotopyCategory.mk point(nerveMap P)) := by
  apply fixed_of_faithful (ihomHoFunctor (nerve C) (nerve D))
  rw [ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm]
  exact fixed_ho P h

theorem fixed_edge (h : Fixed P) (e : Edge point(nerveMap P) point(nerveMap P))
    (he : e.IsEquivalence) : e = Edge.id _ := by
  have := he.isIso_homotopyCategoryHomMk
  apply homMk_injective
  rw [homMk_id]
  exact fixed_vertex P h _ inferInstance

end Masullo.Complete.EInfinity.OperatorDescent.Arity
