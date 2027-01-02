module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSingleton_Parameters

/-!
# Reading a family with large homs

The homotopy category of the operator family still remembers the original algebra parameter.
-/

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorSingleton

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators
open Masullo.ADII.Higher OperatorLevels OperatorLabels OperatorDescent
open OperatorTuples SSet MonoidalClosed CartesianMonoidalCategory
open Series
open scoped Simplicial CategoryTheory.Prod
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}

open Masullo.ADII.Affine.DerivedPilot (intoNerve)

variable {C : Type 1} [SmallCategory C] {D : Type 1} [Category.{0} D] {X Y : SSet.{1}}

/-- Read coherently varying vertices and arrows in the homotopy category. -/
@[expose] def read (p : nerve C ⟶ X) : C ⥤ X.HomotopyCategory :=
  intoNerve C ⋙ mapHomotopyCategory p

theorem read_post (p : nerve C ⟶ X) (q : X ⟶ Y) :
    read (p ≫ q) = read p ⋙ mapHomotopyCategory q := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem read_lower (F : C ⥤ D) (p : nerve D ⟶ X) :
    read (lower F ≫ p) = F ⋙ CAlgEndpoint.diagram p := by
  refine CategoryTheory.Functor.ext
    (fun A => congrArg (fun x => SSet.HomotopyCategory.mk (p.app _ x))
      (lower_vertex F A)) fun A B f => ?_
  have h : Arrow.mk ((read (lower F ≫ p)).map f) = Arrow.mk ((F ⋙ CAlgEndpoint.diagram p).map f) :=
    SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk
      ((nerve.edgeMk f).map (lower F ≫ p)).toTruncated
      ((nerve.edgeMk (F.map f)).map p).toTruncated (by
        change (lower F ≫ p).app _ (nerve.edgeMk f).edge = p.app _ (nerve.edgeMk _).edge
        rw [NatTrans.comp_app_apply, nerve.edgeMk_edge, lower_edge, nerve.edgeMk_edge])
  obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  exact h'

end Masullo.Complete.EInfinity.OperatorSingleton
