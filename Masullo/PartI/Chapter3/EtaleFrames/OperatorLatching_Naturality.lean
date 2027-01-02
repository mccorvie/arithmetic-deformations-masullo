module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorLatching_Sequence
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# Naturality on the full simplex category

The two generating families suffice by multiplicative closure.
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

/-- The maps for which the chosen rows satisfy naturality. -/
@[expose] def natural (hi : Rowwise i) (hz : Fibrant Z) : MorphismProperty SimplexCategory := fun s t g =>
  Y.map g.op ≫ row i f hi hz s.len = row i f hi hz t.len ≫ Z.map g.op

theorem all_natural (hi : Rowwise i) (hz : Fibrant Z) : natural i f hi hz = ⊤ := by
  have : (natural i f hi hz).IsMultiplicative := by
    refine { id_mem := ?_, comp_mem := ?_ }
    · intro s
      change Y.map (𝟙 s).op ≫ _ = _ ≫ Z.map (𝟙 s).op
      simp
    · intro s t u a b ha hb
      change Y.map a.op ≫ _ = _ ≫ Z.map a.op at ha
      change Y.map b.op ≫ _ = _ ≫ Z.map b.op at hb
      change Y.map (a ≫ b).op ≫ _ = _ ≫ Z.map (a ≫ b).op
      rw [op_comp,Y.map_comp,Z.map_comp,Category.assoc,ha,← Category.assoc,hb,Category.assoc]
  exact SimplexCategory.morphismProperty_eq_top _ (fun k => row_face i f hi hz k)
    (fun k => row_degen i f hi hz k)

end Masullo.Complete.EInfinity.OperatorDescent
