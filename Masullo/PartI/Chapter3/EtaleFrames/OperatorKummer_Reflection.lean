module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorKummer_Descent

/-!
# Reflection for whole arrows

Paper: Complete I.3.5.3.1, pp. 102–103. A componentwise equivalence stays invertible along an equivalence of arrow-valued diagrams.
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

variable {K Q : SSet.{u}} [Quasicategory Q] {F G : K ⟶ Q}
  {s t : K ⟶ (ihom Δ[1]).obj Q}

theorem image_iff (e : Edge point(F) point(G)) :
    Subcomplex.range (arrows e) ≤ isom Q ↔ e.IsEquivalence := by
  have w : arrows e = ihomSwapEquiv K Δ[1] Q (SSet.yonedaEquiv.symm e.edge) := by
    rw [arrows, ihomEdgeEquiv_apply_h, ihomSwapEquiv_apply]
  rw [w, range_ihomSwapEquiv_le_isom_iff, Equiv.apply_symm_apply]
  exact Edge.isEquivalence_mk'_edge_iff e

theorem transfer_range (h : Equivalent _ s t) (hs : Subcomplex.range s ≤ isom Q) :
    Subcomplex.range t ≤ isom Q := by
  obtain ⟨d,hd⟩ := h
  rw [range_le_isom_iff] at hs ⊢
  intro x
  let m := ihomObj₀Equiv _ Q (s.app _ x)
  let n := ihomObj₀Equiv _ Q (t.app _ x)
  have equiv : Equivalent Q m n := by
    let z := d.map (evalAt x ((ihom Δ[1]).obj Q))
    have hz := hd.map (evalAt x ((ihom Δ[1]).obj Q))
    have a : (evalAt x ((ihom Δ[1]).obj Q)).app _ point(s) = point(m) := by
      rw [evalAt_app_ihomObj₀Equiv_symm]
      exact (Equiv.symm_apply_apply _ _).symm
    have b : (evalAt x ((ihom Δ[1]).obj Q)).app _ point(t) = point(n) := by
      rw [evalAt_app_ihomObj₀Equiv_symm]
      exact (Equiv.symm_apply_apply _ _).symm
    exact ⟨z.ofEq a b, (Edge.isEquivalence_ofEq_iff a b).mpr hz⟩
  obtain ⟨u,hu⟩ := equiv
  let a := Edge.mk' (stdSimplex.edge.{u} 1 0 1 (Fin.zero_le _))
  have hx : (a.map m).IsEquivalence := (Edge.isEquivalence_iff_of_edge_eq (by rfl)).mpr (hs x)
  have hy := invert_transfer hu a hx
  exact (Edge.isEquivalence_iff_of_edge_eq (by rfl)).mpr hy

end Strings

end Masullo.Complete.EInfinity.OperatorDescent
