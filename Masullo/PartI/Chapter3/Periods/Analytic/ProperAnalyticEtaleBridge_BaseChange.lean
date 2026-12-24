module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Site
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous

/-!
# Base change for the site functor

Paper: Complete Theorem I.3.5.3.2, p. 104. The universal property of the
analytic pullback identifies the analytification of the algebraic fibre
product with the analytic change of base, naturally in the étale object.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Stacks.EtaleCohomology
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} {t : Y ⟶ Spec (CommRingCat.of K)}
  (D : SchemeCover s) (E : SchemeCover t) (f : X ⟶ Y)

local notation "B" => smallEtaleBaseChange f
local notation "hD" => locallyNoetherian D

/-- The analytification of the first projection of the algebraic fibre product. -/
@[expose] def anFst (hf : f ≫ t = s) (U : Y.Etale) :
    (etaleCover D ((B).obj U)).space ⟶ (etaleCover E U).space :=
  (etaleCover D _).map (etaleCover E U) (pullback.fst U.hom f) (by
    change _ = pullback.snd U.hom f ≫ s
    exact (pullback.condition_assoc (f := U.hom) (g := f) t).trans (congrArg _ hf))

theorem anFst_square (hf : f ≫ t = s) (U : Y.Etale) :
    anProjection D ((B).obj U) ≫ (D.map E f hf) = anFst D E f hf U ≫ anProjection E U := by
  unfold anFst anProjection
  erw [SchemeCover.map_comp, SchemeCover.map_comp]
  congr 1
  exact (pullback.condition (f := U.hom) (g := f)).symm

theorem anFst_natural (hf : f ≫ t = s) {U V : Y.Etale} (g : U ⟶ V) :
    anMap D ((B).map g) ≫ anFst D E f hf V = anFst D E f hf U ≫ anMap E g := by
  unfold anFst anMap
  erw [SchemeCover.map_comp, SchemeCover.map_comp]
  congr 1
  exact pullback.lift_fst _ _ _

/-- The specific squares needed for functoriality over a morphism of schemes. -/
@[expose] def Cartesian (hf : f ≫ t = s) : Prop :=
  ∀ U : Y.Etale, IsPullback (anProjection D ((B).obj U)) (anFst D E f hf U) (D.map E f hf) (anProjection E U)

/-- Base change squares remain cartesian for every morphism over the field. -/
theorem cartesian (hf : f ≫ t = s) : Cartesian D E f hf := by
  intro U
  have h : IsPullback ((B).obj U).hom (pullback.fst U.hom f) f U.hom :=
    (IsPullback.of_hasPullback U.hom f).flip
  exact map_isPullback D (etaleCover E U) E (etaleCover D ((B).obj U)) rfl
    (by change _ = pullback.snd U.hom f ≫ s
        exact (pullback.condition_assoc (f := U.hom) (g := f) t).trans (congrArg _ hf))
    hf rfl h

section Comparison

open AnalyticEtale

private def objectIso (hf : f ≫ t = s) [d : Geometry D] [e : Geometry E]
    (q : Cartesian D E f hf) (U : Y.Etale) :
    (anEtale D).obj ((B).obj U) ≅ changeObj (D.map E f hf) hD ((anEtale E).obj U) :=
  let r := changeSquare (D.map E f hf) hD ((anEtale E).obj U)
  let i := (q U).isoIsPullback _ _ r
  { hom := homMk i.hom ((q U).isoIsPullback_hom_fst _ _ r)
    inv := homMk i.inv ((q U).isoIsPullback_inv_fst _ _ r)
    hom_inv_id := (toAdic D.space).map_injective (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]
      exact i.hom_inv_id)
    inv_hom_id := (toAdic D.space).map_injective (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]
      exact i.inv_hom_id) }

private theorem objectIso_proj (hf : f ≫ t = s) [_d : Geometry D] [e : Geometry E]
    (q : Cartesian D E f hf) (U : Y.Etale) :
    (toAdic D.space).map (objectIso D E f hf q U).hom ≫
      proj (D.map E f hf) hD ((anEtale E).obj U) = anFst D E f hf U :=
  (q U).isoIsPullback_hom_snd _ _ (changeSquare (D.map E f hf) hD ((anEtale E).obj U))

/-- The canonical site isomorphism from the analytic fibre product property. -/
def anEtale_baseChange (hf : f ≫ t = s) [d : Geometry D] [e : Geometry E]
    : B ⋙ anEtale D ≅ anEtale E ⋙ baseChange (D.map E f hf) hD := by
  have q := cartesian D E f hf
  refine NatIso.ofComponents (objectIso D E f hf q) ?_
  intro U V g
  apply (toAdic D.space).map_injective
  apply (changeSquare (D.map E f hf) hD ((anEtale E).obj V)).hom_ext
  · exact (w _).trans (w _).symm
  · erw [Functor.map_comp, Functor.map_comp, Functor.comp_map, Functor.comp_map,
      Category.assoc, objectIso_proj, Category.assoc, baseChange_proj,
      ← Category.assoc, objectIso_proj]
    exact anFst_natural D E f hf g

end Comparison

end Masullo.Complete.BettiLattices.ProperBeta
