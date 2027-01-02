module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorCechLimit_Family

/-!
# A comparison with its given parametrization

Paper: Complete I.3.5.3.1, pp. 102–103. Keep the specified map on the whole cylinder. This will be the boundary condition in the extension to cones.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CechLimit

open CategoryTheory Limits TauCeti SSet SSet.HomotopyCategory Opposite Simplicial
open Masullo.ADII.Higher
open CAlgEndpoint SectionLimit Holim
open scoped Simplicial

attribute [local instance] uliftCategory


open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

local notation "pt(" F ")" => Equiv.symm (ihomObj₀Equiv _ _) (F)
variable {K Y : SSet.{1}} {f g : K ⟶ Y}

/-- The homotopy of the chosen edge with the parameter first. -/
@[expose] def cylinder (e : Edge pt(f) pt(g)) : Δ[1] ⊗ K ⟶ Y :=
  (β_ Δ[1] K).hom ≫ (ihomEdgeEquiv f g e).h

private theorem ends (i : Fin 2) : atEnd i K ≫ (β_ Δ[1] K).hom =
    lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  ext : 1 <;> simp [atEnd]

theorem cylinder_left (e : Edge pt(f) pt(g)) : atEnd 0 K ≫ cylinder e = f := by
  rw [cylinder, ← Category.assoc, ends]
  exact (ihomEdgeEquiv f g e).h₀

theorem cylinder_right (e : Edge pt(f) pt(g)) : atEnd 1 K ≫ cylinder e = g := by
  rw [cylinder, ← Category.assoc, ends]
  exact (ihomEdgeEquiv f g e).h₁

theorem cylinder_track (e : Edge pt(f) pt(g)) (x : K _⦋0⦌) :
    (e.map (evalAt x Y)).edge = track (cylinder e) x := by
  let G := ihomEdgeEquiv f g e
  have he : (ihomEdgeEquiv f g).symm G = e := Equiv.symm_apply_apply _ _
  refine (congrArg (fun a => (Edge.map a (evalAt x Y)).edge) he).symm.trans ?_
  rw [ihomEdgeEquiv_symm_map_evalAt_edge, track, cylinder]
  congr 1

theorem cylinder_invertible [Quasicategory Y] (e : Edge pt(f) pt(g)) (h : e.IsEquivalence) :
    Invertible (cylinder e) := fun x =>
  (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e.map (evalAt x Y))
    (cylinder_track e x).symm).2 ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).1 h x)

end Masullo.Complete.EInfinity.CechLimit
