module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Fold
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Difference

/-!
# Reduction of the signed difference along the diagonal
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory AlgebraicGeometry Crystalline DividedPowers
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal SmoothLift
open scoped Simplicial Pointwise

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth g] (C : Chart g)
  (v : Derivation (A ⧸ G.I) (baseChartRing C) (baseChartRing C))

open PerfectTower CoefficientIdentification
variable {X : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
  (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

local notation "R" => baseChartRing C
local notation "targetD" => dualTarget R
local notation "P(" a ")" => basePresentation C a

open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
attribute [local instance] HasDerivedCategory.standard

/-- The common retraction of the vertex pullbacks. -/
@[expose] def foldArrow :=
  transfer (constant_square C v f N k) (completedBaseChange f N k (𝟙 C) foldFace)

theorem face_fold (i : Fin 2) : face i ≫ foldFace = 𝟙 ⦋0⦌ := by
  exact SimplexCategory.Hom.ext _ _ <| OrderHom.ext _ _ <| funext fun _ ↦
    @Subsingleton.elim (Fin 1) _ _ _

local notation "aug" => towerAugmentation N k C ⦋0⦌

private theorem identity_transfer (t : C ⟶ C) (θ : ⦋0⦌ ⟶ ⦋0⦌)
    (ht : t = 𝟙 C) (he : θ = 𝟙 ⦋0⦌)
    (h : (RingHom.id R).comp aug = (aug).comp (completedBaseMap N k t θ)) :
    transfer h (completedBaseChange f N k t θ) =
      scalarId (RingHom.id R) rfl ((totalDerivedExtensionScalars.{u,u,0} aug).functor.obj
        (completedComplex f N k C ⦋0⦌)) := by
  subst t θ
  rw [completedBaseChange_id]
  exact transfer_id _ rfl h _

/-- The stratification reduces to the identity at ε = 0, for either vertex. -/
theorem vertex_fold (i : Fin 2) :
    scalarComp (constant_vertex C v i) (vertexArrow C v f N k i) (foldArrow C v f N k) =
      scalarId (RingHom.id R) rfl ((totalDerivedExtensionScalars.{u,u,0} aug).functor.obj
        (completedComplex f N k C ⦋0⦌)) := by
  let s := 𝟙 C ≫ 𝟙 C
  let θ := face i ≫ foldFace
  have h : (RingHom.id R).comp aug = (aug).comp (completedBaseMap N k s θ) := by
    dsimp only [s, θ]
    rw [Category.id_comp, face_fold, completedBaseMap_id]
    rfl
  refine (transfer_comp (completedPoint_square C v f N k i) (constant_square C v f N k)
    (completedBaseMap_comp N k (𝟙 C) (𝟙 C) (face i) foldFace) (constant_vertex C v i) h
    (completedBaseChange f N k (𝟙 C) (face i)) (completedBaseChange f N k (𝟙 C) foldFace)).trans ?_
  rw [completedBaseChange_comp]
  exact identity_transfer C f N k s θ (Category.id_comp _) (face_fold i) h

/-- The signed difference maps to zero under evaluation at ε = 0. -/
theorem difference_zero (d : ℤ) (x : atOrigin C f N k d) :
    Cohomology.change (constantPart C) d (foldArrow C v f N k) (difference C v f N k d x) = 0 := by
  have e (i : Fin 2) : Cohomology.change (constantPart C) d (foldArrow C v f N k)
      (vertexClass C v f N k d i x) = x := by
    exact (Cohomology.change_comp d (constant_vertex C v i) (vertexArrow C v f N k i)
      (foldArrow C v f N k) x).symm.trans
        ((congrArg (fun p ↦ Cohomology.change (RingHom.id R) d p x)
          (vertex_fold C v f N k i)).trans (Cohomology.change_id d _ rfl _ x))
  exact (map_sub (Cohomology.change (constantPart C) d (foldArrow C v f N k)).hom
    (vertexClass C v f N k d 1 x) (vertexClass C v f N k d 0 x)).trans
      (sub_eq_zero.mpr ((e 1).trans (e 0).symm))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
