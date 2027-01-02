module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCharts_Arrow

/-!
# Descending both diagrams and their comparison together

Paper: Complete I.3.5.3.1, pp. 102–103. The arrow category detects equivalences at the source and target. Apply descent to one diagram of arrows, without selecting maps after descending its endpoints.
-/

universe u

public section
noncomputable section


namespace Masullo.Complete.EInfinity.OperatorDescent

open CategoryTheory SSet SSet.modelCategoryQuillen
open scoped Simplicial
open Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace Strings

local notation "point(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
local notation "v₀" => stdSimplex.obj₀Equiv.symm (0 : Fin 2)
local notation "v₁" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (P : C ⥤ D)
variable {Q : SSet.{u}} [Quasicategory Q] {F G : nerve C ⟶ Q}

theorem arrows_invert (e : Edge point(F) point(G)) (hF : Inverts P F) (hG : Inverts P G) :
    Inverts P (arrows e) := by
  intro x y f hf
  apply (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr
  intro a
  obtain ⟨i,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  fin_cases i
  · have eq : (((nerve.edgeMk f).map (arrows e)).map (evalAt v₀ Q)).edge =
        ((nerve.edgeMk f).map F).edge :=
      congrArg (fun l => l.app (op ⦋1⦌) (nerve.edgeMk f).edge) (arrows_source e)
    exact (Edge.isEquivalence_iff_of_edge_eq eq).mpr (hF f hf)
  · have eq : (((nerve.edgeMk f).map (arrows e)).map (evalAt v₁ Q)).edge =
        ((nerve.edgeMk f).map G).edge :=
      congrArg (fun l => l.app (op ⦋1⦌) (nerve.edgeMk f).edge) (arrows_target e)
    exact (Edge.isEquivalence_iff_of_edge_eq eq).mpr (hG f hf)

theorem descend_arrows (hc : ∀ n : ℕ, Nonempty (Contraction P n))
    (e : Edge point(F) point(G)) (hF : Inverts P F) (hG : Inverts P G) :
    ∃ t : nerve D ⟶ (ihom Δ[1]).obj Q,
      Equivalent _ (arrows e) (nerveMap P ≫ t) :=
  descend_relative P _ (arrows_invert P e hF hG) hc

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
