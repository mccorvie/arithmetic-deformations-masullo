module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Lifting against Kan fibrations with fibrant base

A monic weak homotopy equivalence lifts against such fibrations even when its own target is not fibrant.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

variable {A B X Y : SSet.{u}}

/-- Kan fibrations with fibrant base. -/
@[expose] def good : MorphismProperty SSet.{u} :=
  fun _ D p => Fibration p ∧ KanComplex D

theorem good_llp (i : A ⟶ B) [Mono i] [IsWeakHomotopyEquivalence i] :
    good.llp i := by
  intro X Y p hp
  obtain ⟨hp,hY⟩ := hp
  constructor
  intro a b sq
  let h := factorizationData anodyneExtensions (fibrations SSet.{u}) b
  have hp' := (fibration_iff _).2 h.hp
  have hz : KanComplex h.Z := isFibrant_of_fibration h.p
  have hm : Mono h.i := anodyneExtensions_le_monomorphisms _ h.hi
  have hw := h.hi.isWeakHomotopyEquivalence
  have ht := (anodyneExtensions_iff_isWeakHomotopyEquivalence (i ≫ h.i)).2 inferInstance
  have := ht p (mem_fibrations p)
  have sq' : CommSq a (i ≫ h.i) p h.p :=
    ⟨by rw [Category.assoc,h.fac,sq.w]⟩
  exact ⟨⟨h.i ≫ sq'.lift,by rw [← Category.assoc,sq'.fac_left],
    by rw [Category.assoc,sq'.fac_right,h.fac]⟩⟩

end Masullo.Complete.EInfinity.OperatorDescent
