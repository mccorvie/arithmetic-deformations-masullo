module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRigidity_Vertical

/-!
# Equality morphisms in diagrams

The components of a natural transformation along equality morphisms have the same underlying arrow.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

open SSet.HomotopyCategory

namespace Rigid

variable {K X : SSet.{u}} {B : Type u} [SmallCategory B]

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)

/-- An identity up to propositional equality of its endpoints. -/
@[expose] def Equality {x y : C} (f : x ⟶ y) : Prop :=
  ∃ e : x = y, f = eqToHom e

theorem same_arrow {x y : C} {F G : C ⥤ D} (a : F ⟶ G) (f : x ⟶ y)
    (hf : Equality (F.map f)) (hg : Equality (G.map f)) :
    Arrow.mk (a.app x) = Arrow.mk (a.app y) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine (Arrow.mk_eq_mk_iff _ _).mpr ⟨p,q,?_⟩
  rw [← hp,← Category.assoc,a.naturality,hq,Category.assoc,eqToHom_trans,
    eqToHom_refl,Category.comp_id]

theorem equality_hom {x y t : X _⦋0⦌} (e : Edge x y)
    (h : e.edge = (Edge.id t).edge) : Equality (homMk e) := by
  obtain rfl : x = t := by rw [← e.src_eq,h,(Edge.id t).src_eq]
  obtain rfl : y = x := by rw [← e.tgt_eq,h,(Edge.id x).tgt_eq]
  have hh : e = Edge.id y := Edge.ext h
  exact ⟨rfl,by rw [hh,homMk_id,eqToHom_refl]⟩

theorem nerve_equality {x y : C} (f : x ⟶ y) (h : Equality f) :
    (nerve.edgeMk f).edge = (Edge.id (nerveEquiv.symm x)).edge := by
  obtain ⟨rfl,rfl⟩ := h
  rw [eqToHom_refl,nerve.edgeMk_id]

end Rigid

end Masullo.Complete.EInfinity.OperatorDescent
