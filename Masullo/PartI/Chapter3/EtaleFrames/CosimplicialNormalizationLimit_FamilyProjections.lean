module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_FamilySides
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_IndexLink
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_IndexJoin

/-!
# A single cone of all the higher projections

Paper: Complete I.1.6.4.3, p. 46. The coherent cone in the functor
category evaluates to the previously constructed cone on each strict diagram.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve

namespace Masullo.Complete.EInfinity.Holim

open Splice

variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {n m : ℕ}


open Simplicial SSet Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace Indexed

attribute [local instance] uliftCategory

variable {J : Type} [Category.{0} J] (F : C ⥤ J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

local notation "D" => Diagram.ofFunctor

/-- Join the vertex and the diagram using the actual coherent projections. -/
@[expose] def projections (κ : (nerve (ULift.{1} J)) _⦋n⦌) :
    Bridge (pointFamily F) (baseFamily F κ) where
  link a := (D (F.obj a)).projLink (Diagram.down κ)
  coherent a := (D (F.obj a)).projLink_isCoherent _
  natural {a b} f i S j T d := by
    by_cases h : S = ∅
    · subst S
      rw [Diagram.projLink_empty, Diagram.projLink_empty]
      exact Diagram.pr_natural (F.map f) _ _ _ _
    · dsimp only [Diagram.projLink]
      erw [ite_eq_right h, ite_eq_right h, mul_zero_left, mul_zero_right]

theorem projections_map (β : ⦋m⦌ ⟶ ⦋n⦌) (κ : (nerve (ULift.{1} J)) _⦋n⦌) :
    (projections F ((nerve (ULift.{1} J)).map β.op κ)).combine =
      (projections F κ).combine.pullback (star OrderHom.id β.toOrderHom) := by
  refine ext_data (fun a ↦ ?_) ?_
  · change _ = ((projections F κ).combine.value a).map _
    rw [Bridge.combine_value, Bridge.combine_value]
    exact (D (F.obj a)).cone_natural β κ
  · intro i a b f
    let κ' := (nerve (ULift.{1} J)).map β.op κ
    change (projections F κ').combine.edge i f ≍
      (projections F κ).combine.edge (star OrderHom.id β.toOrderHom i) f
    rcases lv_or_rv i with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [star_lv]
      exact ((projections F κ').edge_lv t f).trans ((projections F κ).edge_lv t f).symm
    · rw [star_rv]
      exact ((projections F κ').edge_rv t f).trans ((projections F κ).edge_rv (β.toOrderHom t) f).symm

/-- The family cone of the strict diagrams after replacing the complexes. -/
@[expose] def projectionParts : ConeParts R C 0 (nerve (ULift.{1} J)) where
  base := pointFamily F
  faces κ := (projections F κ).combine
  left κ := (projections F κ).combine_left
  reindex β κ := projections_map F β κ

/-- The coherent family with the given strict functor of cone points. -/
@[expose] def projectionCone : join Δ[0] (nerve (ULift.{1} J)) ⟶
    (ihom (nerve C)).obj (dgNerve R (KInj R)) := (projectionParts F).stitch

theorem projectionCone_left :
    join.inl _ _ ≫ projectionCone F = (pointFamily F).simplexMap :=
  (projectionParts F).stitch_left

theorem projectionCone_eval (a : C) :
    projectionCone F ≫ evalAt (nerveEquiv.symm a) _ = (D (F.obj a)).cone := by
  refine ext_part ?_ fun k κ ↦ ?_
  · rw [← Category.assoc, projectionCone_left, simplexMap_eval, Diagram.inl_cone]
    rfl
  · refine ((projectionParts F).stitch_eval_part κ a).trans ?_
    exact ((projections F κ).combine_value a).trans ((D (F.obj a)).part_cone κ).symm

theorem projectionCone_right :
    join.inr _ _ ≫ projectionCone F = CAlgEndpoint.families (replacedFamily F) (closedNerve R) := by
  ext ⟨⟨k⟩⟩ κ
  refine ((projectionParts F).stitch_right κ).trans ?_
  change yonedaEquiv ((projections F κ).combine.pullback (rh 0 k)).simplexMap = _
  rw [Bridge.combine_right, baseFamily_eq]
  exact strict_simplexMap (replacedFamily F) κ

end Indexed
end Masullo.Complete.EInfinity.Holim
