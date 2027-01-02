module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_NaturalIso
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Compose
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Prism

/-!
# Recognizing coCartesian composites

Two edges with equal classes in the homotopy category have the same coCartesian property for an inner fibration.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory SSet SSet.HomotopyCategory
open scoped Simplicial

variable {K X : SSet.{u}} {F H : K ⟶ X}

local notation "point(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)

open SectionLimit

variable [Quasicategory X] {S : SSet.{u}} [Quasicategory S] (p : X ⟶ S) [InnerFibration p]

theorem cocart_of_class {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {a : Edge x z}
    (hf : f.IsCoCartesian p) (hg : g.IsCoCartesian p) (h : homMk f ≫ homMk g = homMk a) :
    a.IsCoCartesian p := by
  have hcomp := isCoCartesian_of_compStruct (f.compStruct g) hf hg
  have eq := (homMk_comp_homMk (f.compStruct g)).symm.trans h
  obtain ⟨c⟩ := (homMk_eq_homMk_iff _ _).mp eq
  exact isCoCartesian_of_compStruct c
    (isCoCartesian_of_isEquivalence p _ (Edge.isEquivalence_id x)) hcomp

end Masullo.Complete.EInfinity.OperatorDescent
