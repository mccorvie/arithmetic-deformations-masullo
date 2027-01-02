module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Faces

/-!
# Intersecting a variable chart with an entire diagram of opens

Complete II.3.5.2.2, p. 189. On the product of the chart category with
the index category of the cover, the projections to both factors are
natural. Along the graph the two projections coincide.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory AlgebraicGeometry ChartIntersection
open Masullo.PartII.Chapter2 (Chart)

universe u v w

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g} [IsProper f]
  {J : Type v} [Category.{w} J] (Z : J ⥤ Chart (fibreStructure f C))

local notation "Charts" => Chart (fibreStructure f C)
local notation "pr" => CategoryTheory.Prod.fst Charts J
local notation "idx" => CategoryTheory.Prod.snd Charts J

/-- Intersect simultaneously with each open in a diagram. -/
@[expose] def joint (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) : Charts × J ⥤ Charts where
  obj x := (L (Z.obj x.2)).obj x.1
  map {x y} t :=
    haveI := h x.2
    join (t.1 ≫ (p (Z.obj y.2)).app y.1) (Z.map t.2 ≫ (q (Z.obj y.2)).app y.1)
  map_id x := by
    have := h x.2
    have := projection_epi (Z.obj x.2) x.1
    apply (cancel_epi ((p (Z.obj x.2)).app x.1)).mp
    rw [join_left, Category.comp_id]
    exact Category.id_comp _
  map_comp {x y z} t u := by
    have := h x.2
    have := h y.2
    have := projection_epi (Z.obj x.2) x.1
    apply (cancel_epi ((p (Z.obj x.2)).app x.1)).mp
    rw [join_left, ← Category.assoc, join_left, Category.assoc, join_left]
    exact Category.assoc _ _ _

/-- The compatible maps from the variable chart. -/
@[expose] def first (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) : pr ⟶ joint Z h where
  app x := (p (Z.obj x.2)).app x.1
  naturality x y t := by
    have := h x.2
    exact (join_left _ (Z.map t.2 ≫ (q (Z.obj y.2)).app y.1)).symm

/-- The compatible maps from the chosen open. -/
@[expose] def second (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) : idx ⋙ Z ⟶ joint Z h where
  app x := (q (Z.obj x.2)).app x.1
  naturality x _ _ := by
    have := h x.2
    exact from_open (V := Z.obj x.2) _ _

/-- The two restrictions agree on the graph, without discarding the labels. -/
theorem joint_graph (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) (j : J) :
    (first Z h).app (Z.obj j, j) = (second Z h).app (Z.obj j, j) :=
  haveI := h j
  p_eq_q (Z.obj j)

/-- The projection to an intersection is invertible after intersecting again. -/
theorem joint_twice (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) (x : Charts × J) :
    IsIso ((joint Z h).map (Prod.mkHom ((first Z h).app x) (𝟙 x.2))) := by
  have := h x.2
  have := projection_epi (Z.obj x.2) x.1
  let t : x ⟶ ((joint Z h).obj x, x.2) := Prod.mkHom ((first Z h).app x) (𝟙 x.2)
  have e : (joint Z h).map t = (p (Z.obj x.2)).app ((joint Z h).obj x) :=
    (cancel_epi ((p (Z.obj x.2)).app x.1)).mp ((first Z h).naturality t).symm
  exact e.symm ▸ projection_isIso (Z.obj x.2) ((q (Z.obj x.2)).app x.1)

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
