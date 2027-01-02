module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Joint
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof_Graph

/-!
# Derived sections over all intersections

Complete II.3.5.2.2, p. 189. For an entire family of labelled open
charts the simultaneous restriction over every affine étale test has
the same derived limit as the diagram of values at the chosen opens.
The map from global sections is restriction along that diagram.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory AlgebraicGeometry ChartIntersection DiagramRoof
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g} [IsProper f]
  {J : Type v} [Category.{u} J] (Z : J ⥤ Chart (fibreStructure f C))
  {R : Type u} [CommRing R] (M : CochainComplex.Plus (Chart (fibreStructure f C) ⥤ ModuleCat.{u} R))

local notation "Charts" => Chart (fibreStructure f C)
local notation "pr" => CategoryTheory.Prod.fst Charts J
local notation "idx" => CategoryTheory.Prod.snd Charts J
local notation "graph" => Z.prod' (𝟭 J)
local notation "cx(" F ")" => Functor.mapCochainComplexPlus (DiagramRoof.pre F R)

variable [EssentiallySmall.{u} J] [EssentiallySmall.{u} (Chart (fibreStructure f C) × J)]

/-- Restrict the diagram to the self-intersections of the chosen opens. -/
@[expose] def diagonal (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) :
    Z ⟶ graph ⋙ joint.{u,v,u} Z h :=
  Functor.whiskerLeft graph (first.{u,v,u} Z h)

/-- On every self-intersection the map of the diagram is invertible. -/
theorem diagonal_isIso (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) :
    IsIso (induced (along (diagonal Z h) M)) := by
  have hi : IsIso (along (diagonal Z h) M) := by
    apply iso_components
    intro n j
    have := h j
    have := projection_isIso (Z.obj j) (𝟙 (Z.obj j))
    exact (M.obj.X n).map_isIso ((p (Z.obj j)).app (Z.obj j))
  exact (derivedLimit R J).map_isIso (DerivedCategory.Plus.Q.map (along (diagonal Z h) M))


/-- The derived limit over charts and indices contracts to the graph. -/
theorem graph_isIso (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) :
    IsIso (pull graph (cx(joint.{u,v,u} Z h).obj M)) := by
  let B := (joint.{u,v,u} Z h).prod' idx
  let a : 𝟭 (Charts × J) ⟶ B := (first.{u,v,u} Z h).prod' (𝟙 idx)
  let b : idx ⋙ graph ⟶ B := (second.{u,v,u} Z h).prod' (𝟙 idx)
  apply pull_graph Z a b
  · exact fun j ↦ Prod.ext (joint_graph Z h j) rfl
  · apply iso_components
    intro n x
    have := joint_twice Z h x
    exact (M.obj.X n).map_isIso ((joint.{u,v,u} Z h).map (Prod.mkHom ((first.{u,v,u} Z h).app x) (𝟙 x.2)))

/-- Paper: Complete II.3.5.2.2, p. 189. Derived sections on the simultaneous
intersections are the derived limit of values on the labelled opens. -/
@[expose] def facesIso (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) :
    sections (cx(joint.{u,v,u} Z h).obj M) ≅ sections (cx(Z).obj M) :=
  haveI := graph_isIso Z M h
  haveI := diagonal_isIso Z M h
  asIso (pull graph (cx(joint.{u,v,u} Z h).obj M)) ≪≫ (asIso (induced (along (diagonal Z h) M))).symm

section

private theorem factor {T : Type*} [Category* T] {A B C D : T}
    (a : A ⟶ B) (i : B ⟶ C) (b : A ⟶ D) (j : D ⟶ C) [hi : IsIso i] [hj : IsIso j]
    (e : a ≫ i = b ≫ j) : a ≫ (asIso i ≪≫ (asIso j).symm).hom = b := by
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
  exact e

end

/-- Under the contraction the given restriction to the product diagram
corresponds to restriction along the chosen labelled opens. -/
theorem facesIso_restriction (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom) :
    pull (joint.{u,v,u} Z h) M ≫ (facesIso Z M h).hom = pull Z M := by
  refine factor (hi := graph_isIso Z M h) (hj := diagonal_isIso Z M h) (pull (joint.{u,v,u} Z h) M)
    (pull graph (cx(joint.{u,v,u} Z h).obj M)) (pull Z M) (induced (along (diagonal Z h) M)) ?_
  exact (pull_comp (joint.{u,v,u} Z h) graph M).trans (pull_along (diagonal Z h) M).symm

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
