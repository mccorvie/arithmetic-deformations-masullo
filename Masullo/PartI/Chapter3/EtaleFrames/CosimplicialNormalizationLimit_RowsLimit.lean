module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsRealize

/-!
# Strict resolutions compute limits in the differential graded nerve

Paper: Complete I.2.1.2.1, pp. 55–56. If each row is acyclic for the limit functor,
the strict cone on a uniformly bounded below complex is a homotopy limit.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


open TauCeti TauCeti.DGNerve Opposite SSet Simplicial Splice
open CochainComplex CochainComplex.HomComplex
open Limits SectionLimit
attribute [local instance] CategoryTheory.uliftCategory

local notation "Y" => dgNerve R (KInj R)

variable {A : Type 1} [Category.{0} A] (U : J ⥤ A) (B : Cone U)
  (G : A ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
local notation "D" => Diagram.ofFunctor (U ⋙ G)
local notation "Z" => replacement (G.obj B.pt)

theorem realized_eq :
    realized U B G = throughLimit (U ⋙ G) (G.mapCone B) := by
  have hl : join.inl _ _ ≫ realized U B G =
      join.inl _ _ ≫ throughLimit (U ⋙ G) (G.mapCone B) :=
    (realized_left U B G).trans (edgeCone_left D (X := Z) _).symm
  have hr : join.inr _ _ ≫ realized U B G =
      join.inr _ _ ≫ throughLimit (U ⋙ G) (G.mapCone B) :=
    (realized_right U B G).trans (edgeCone_right D (X := Z) _).symm
  refine ext_part hl fun k κ ↦ ?_
  refine ext_joined (by rw [part_left, part_left, hl]) (by rw [part_right, part_right, hr])
    fun i S j T d hS hT hd ↦ ?_
  obtain rfl : i = 0 := Fin.ext (by omega)
  obtain rfl := Diagram.eq_empty_of_subset_Ioi hS
  rcases T.eq_empty_or_nonempty with rfl | ht
  · obtain rfl : d = 0 := by simpa using hd
    exact (realized_empty U B G κ j).trans (throughLimit_empty (U ⋙ G) (G.mapCone B) κ j).symm
  · obtain rfl : d = -#T := by rw [card_empty] at hd; omega
    exact (realized_pos U B G κ j T hT ht).trans
      (throughLimit_pos (U ⋙ G) (G.mapCone B) κ j T hT ht).symm

/-- Paper: Complete I.2.1.2.1, pp. 55–56. A strict cone realizes the coherent limit
provided it is a strict limit of uniformly bounded below, rowwise acyclic complexes. -/
theorem realized_limit (h : IsLimit (G.mapCone B))
    (ha : ∀ d, RoAcyclic ((U ⋙ G) ⋙ HomologicalComplex.eval _ _ d)) (b : ℤ)
    (hb : ∀ d < b, ∀ i, IsZero ((G.obj (U.obj i)).X d)) :
    IsLimitCone (strict U B ≫ nerveMap G ≫ replaced R) := by
  rw [← realized, realized_eq]
  exact edge_limit D (X := Z) _ (comparison_quasiIso _ _ h ha b hb)

end Masullo.Complete.EInfinity.Holim.RowLimit
