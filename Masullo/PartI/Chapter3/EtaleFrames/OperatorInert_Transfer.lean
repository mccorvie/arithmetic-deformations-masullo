module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorInert_Conjugate

/-!
# Transport of coCartesian images of edges

A natural equivalence of diagrams transports the coCartesian property of corresponding edges.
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

theorem cocart_transfer {d : Edge point(F) point(H)} (h : d.IsEquivalence)
    {x y : K _⦋0⦌} (e : Edge x y) (he : (e.map F).IsCoCartesian p) :
    (e.map H).IsCoCartesian p :=
  cocart_conjugate p _ _ ((comparisonIso h).app (.mk x))
    ((comparisonIso h).app (.mk y)) he ((comparisonIso h).hom.naturality (homMk e))

end Masullo.Complete.EInfinity.OperatorDescent
