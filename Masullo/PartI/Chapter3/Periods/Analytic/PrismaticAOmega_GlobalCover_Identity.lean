module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Opens

/-!
# Identity refinements of the original affine cover

Paper: Complete I.3.5.3.2, p. 104. The reindexing takes the image of
a set under the identity. Its coordinate map is the map of the resulting
equality of intersections. This also compares distinct principal systems.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover

open CategoryTheory DerivedCategory AlgebraicGeometry
open Masullo.ADII Masullo.Complete.BettiLattices FiniteAffines
open IntegralQPeriod.Principal
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard Chart.immersion

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

variable {X : SmSch} {V : FiniteAffines X.obj}
local notation "r" => FiniteAffines.refl V
local notation "K" => Refinement.reindex r
local notation "ρ" => Refinement.ringMap (𝟙 X) r

theorem identity_obj (i : V.intersections) : (K).obj i = i :=
  Subtype.ext (Set.image_id _)

theorem identity_ring (i : V.intersections) :
    (ρ).app i = (rings X V).map (eqToHom (identity_obj i)) := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  have := (Chart.intersection X V ((K).obj i)).immersion
  have := IsOpenImmersion.mono (Chart.intersection X V ((K).obj i)).j
  apply (cancel_mono (Chart.intersection X V ((K).obj i)).j).mp
  exact ((Refinement.square (𝟙 X) r i).trans (Category.comp_id _)).trans
    (Chart.intersection_map X V _).symm

/-- Use a vertical change as a change above the actual identity refinement. -/
@[expose] def identityChange (B C : CoverDiagram (rings X V))
    (d : CoverDiagram.Change (𝟙 (rings X V)) B C) :
    CoverDiagram.Change ρ (B.restrict K) C where
  pick i x := B.pick (eqToHom (identity_obj i)) (d.pick i x)
  natural {i j} g x := by
    change B.pick ((K).map g) (B.pick (eqToHom (identity_obj j)) (d.pick j x)) =
      B.pick (eqToHom (identity_obj i)) (d.pick i (C.pick g x))
    rw [← B.comp, ← d.natural, ← B.comp]
    exact congrArg (fun a => B.pick a (d.pick j x)) (Subsingleton.elim _ _)
  respects i x := by
    rw [identity_ring]
    exact (B.respects (eqToHom (identity_obj i)) (d.pick i x)).after (d.respects i x)

/-- The identity refinement is invertible on the q-diagram, even though
the original indexing functor is not definitionally the identity. -/
theorem identity_q {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)
    (X : SmSch) (V : FiniteAffines X.obj) :
    IsIso (qDiagramPullMap b (𝟙 X) (FiniteAffines.refl V)) := by
  have hq : IsIso (qCoverMap b (𝟙 X) (FiniteAffines.refl V)) := by
    have e : ∀ i, IsIso ((qCoverMap b (𝟙 X) (FiniteAffines.refl V)).app i) := by
      intro i
      change IsIso ((qLowerComplex b).map ((Refinement.ringMap (𝟙 X) (FiniteAffines.refl V)).app i))
      rw [identity_ring]
      exact ((qLowerComplex b).mapIso ((rings X V).mapIso (eqToIso (identity_obj i)))).isIso_hom
    exact NatIso.isIso_of_isIso_app _
  unfold qDiagramPullMap qDiagramPull
  have := collectQ.map_isIso (qCoverMap b (𝟙 X) (FiniteAffines.refl V))
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (((Functor.whiskeringLeft _ _
    (ModuleCat.{1} b.ring)).obj (FiniteAffines.refl V).reindex).mapDerivedCategoryFactors.hom.app
      (collectQ.obj (rings X V ⋙ qLowerComplex b))))) (Q.map_isIso _)

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover
