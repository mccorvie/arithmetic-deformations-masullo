module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Matching

/-!
# One step of the extension argument

Lift the latching square against the matching fibration. The two triangles give the old values and all simplicial identities.
-/

public section
noncomputable section

universe u

namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open SSet SSet.modelCategoryQuillen
open scoped Simplicial

open Opposite SimplicialObject

variable {X Y : SimplicialObject SSet.{u}} (i : X ⟶ Y)

variable {Z : SimplicialObject SSet.{u}} (f : X ⟶ Z)

variable {n : ℕ}

theorem step (hi : Rowwise i) (hz : Fibrant Z) (p : Partial i f (n+1)) :
    ∃ a : Y _⦋n+1⦌ ⟶ Z _⦋n+1⦌, i.app (op ⦋n+1⦌) ≫ a = f.app (op ⦋n+1⦌) ∧
      (∀ k : Fin (n+2), Y.δ k ≫ p.row n (by omega) = a ≫ Z.δ k) ∧
      ∀ j : Fin (n+1), Y.σ j ≫ a = p.row n (by omega) ≫ Z.σ j := by
  obtain ⟨m⟩ := hz.next n
  obtain ⟨g,ho,hd⟩ := glue_latch i f hi p
  obtain ⟨b,hb⟩ := m.lift _ (faces i f p)
  have sq := match_square i f p m g ho hd b hb
  have := m.kan
  have := m.fib
  have hl : HasLiftingProperty (latch i (n+1)).ι m.proj := latching_lift i hi _ _
  refine ⟨sq.lift,?_,?_,?_⟩
  · rw [← sq.fac_left,← Category.assoc] at ho
    exact ho
  · intro k
    rw [← m.comm,← Category.assoc,sq.fac_right,hb]
  · intro j
    have hj := hd j
    rw [← sq.fac_left,← Category.assoc] at hj
    exact hj

theorem start (hi : Rowwise i) (hz : Fibrant Z) :
    ∃ a : Y _⦋0⦌ ⟶ Z _⦋0⦌, i.app (op ⦋0⦌) ≫ a = f.app (op ⦋0⦌) := by
  have hm := hi.inject 0
  have hw := hi.weak 0
  have := hz.start
  have hterm : KanComplex (⊤_ SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) terminalIsTerminal).mpr inferInstance
  have hl := good_llp (i.app (op ⦋0⦌)) (terminal.from (Z _⦋0⦌)) ⟨inferInstance,hterm⟩
  let sq : CommSq (f.app (op ⦋0⦌)) (i.app (op ⦋0⦌)) (terminal.from _) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift,sq.fac_left⟩

end Masullo.Complete.EInfinity.OperatorDescent
