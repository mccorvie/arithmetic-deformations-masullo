module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorDescent_Lifting
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Cobase change along a monic weak homotopy equivalence

Factor into a fibrant target and use a retract. Only fibrations with fibrant base enter the argument.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

variable {A B X Y : SSet.{u}}

theorem anodyne_good (i : A ⟶ B) (hi : anodyneExtensions i) : good.llp i := by
  intro X Y p hp
  have := hp.1
  exact hi p (mem_fibrations p)

theorem weak_of_good (i : A ⟶ B) (hi : good.llp i) :
    IsWeakHomotopyEquivalence i := by
  let h := factorizationData anodyneExtensions (fibrations SSet.{u}) (terminal.from B)
  have h1 := (fibration_iff _).2 h.hp
  have h2 : KanComplex h.Z := (isFibrant_iff_of_isTerminal h.p terminalIsTerminal).mpr h1
  let k := factorizationData anodyneExtensions (fibrations SSet.{u}) (i ≫ h.i)
  have hm := good.llp.comp_mem _ _ hi (anodyne_good _ h.hi)
  have hk := (fibration_iff _).2 k.hp
  have := hm k.p ⟨hk,h2⟩
  have ht : anodyneExtensions (i ≫ h.i) :=
    MorphismProperty.of_retract (P := (fibrations SSet.{u}).llp)
      (RetractArrow.ofLeftLiftingProperty k.fac) k.hi
  have := h.hi.isWeakHomotopyEquivalence
  have := ht.isWeakHomotopyEquivalence
  exact IsWeakHomotopyEquivalence.of_postcomp i h.i

theorem weak_push {f : A ⟶ X} {i : A ⟶ B} {j : X ⟶ Y} {g : B ⟶ Y}
    (sq : IsPushout f i j g) [Mono i] [IsWeakHomotopyEquivalence i] :
    IsWeakHomotopyEquivalence j := by
  apply weak_of_good
  intro U V p hp
  have := good_llp i p hp
  exact sq.hasLiftingProperty p

end Masullo.Complete.EInfinity.OperatorDescent
