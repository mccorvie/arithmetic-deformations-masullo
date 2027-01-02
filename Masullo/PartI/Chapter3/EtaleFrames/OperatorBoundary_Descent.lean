module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorEmpty_Contractions
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Inversion
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorExtension_NaturalIso

/-!
# Descent across markings and an adjoined empty chart

Paper: Complete I.3.5.3.1, pp. 102–103. An equivalence of whole diagrams descends as an equivalence
once its source sends all vertical maps to equivalences.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.OperatorDescent.Union

open CategoryTheory WithTerminal
universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
local notation "W" => WithTerminal.map P

open SSet MonoidalClosed
open scoped Simplicial
local notation "atF(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)

variable {Q : SSet.{u}} [Quasicategory Q] {F G : nerve (WithTerminal C) ⟶ Q}

theorem terminal_equivalence (r : Reach P) (a : Addition P)
    (e : Edge atF(F) atF(G)) (he : e.IsEquivalence)
    (h : Strings.Inverts (W) F) :
    ∃ (A B : nerve (WithTerminal D) ⟶ Q) (z : Edge atF(A) atF(B)),
      z.IsEquivalence ∧ Equivalent _ (Strings.arrows e) (nerveMap (W) ≫ Strings.arrows z) := by
  have k : Strings.Inverts (W) G := fun _ _ f hf =>
    invert_transfer (F := F) (H := G) (d := e) he (nerve.edgeMk f) (h f hf)
  obtain ⟨A, B, z, hz⟩ := Strings.descend_comparison (W) (terminal_contractions P r a) e h k
  exact ⟨A, B, z, Strings.reflect_arrow (W) ((terminal_reach P r).hits _) he hz, hz⟩

end Masullo.Complete.EInfinity.OperatorDescent.Union
