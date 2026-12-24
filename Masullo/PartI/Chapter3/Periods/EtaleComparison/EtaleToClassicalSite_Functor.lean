module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Points
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Opens
import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Functor_Imports

/-!
# Complex realization as a continuous functor of sites

Paper: Complete Theorem I.3.5.3.2, pp. 103–104.
We first work on the entire small étale site so the induced inverse
image has the same domain as finite étale cohomology.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits AlgebraicGeometry Masullo.ADI.Scholze
open Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} (s : X ⟶ pt)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Send a scheme étale over
`X` to its space of complex points over `X(ℂ)`. -/
@[expose] public def realize : X.Etale ⥤ localHomeo.Over ⊤ (complexPointSpace s) :=
  MorphismProperty.Comma.lift
    (Scheme.Etale.forget X ⋙ (Over.iteratedSliceEquiv (Over.mk s)).inverse ⋙
      Over.post points) (fun U ↦ isLocalHomeomorph_pointMap U.hom (t := s) rfl)
        (fun _ ↦ trivial) (fun _ ↦ trivial)

/-- Realization acts on the underlying points by postcomposition. -/
public theorem realize_map {U V : X.Etale} (f : U ⟶ V) :
    ((realize s).map f).left =
      pointMap f.left (t := V.hom ≫ s) (s := U.hom ≫ s)
        (by rw [← Category.assoc, MorphismProperty.Over.w f]) := by rfl

/-- The forgetful inclusion creates finite limits, and the functor
on slices is induced by the left exact complex point functor. -/
public instance realizeFiniteLimits : PreservesFiniteLimits (realize s) := by
  let G := MorphismProperty.Over.forget localHomeo ⊤ (complexPointSpace s)
  have : PreservesFiniteLimits (realize s ⋙ G) :=
    inferInstanceAs (PreservesFiniteLimits (Scheme.Etale.forget X ⋙
      (Over.iteratedSliceEquiv (Over.mk s)).inverse ⋙ Over.post points))
  exact preservesFiniteLimits_of_reflects_of_preserves _ G

/-- A covering sieve remains jointly surjective on complex points. -/
public theorem realize_covers :
    CoverPreserving X.smallEtaleTopology (localTopology (complexPointSpace s)) (realize s) where
  cover_preserve {U S} h x := by
    let y : complexPointSpace (U.hom ≫ s) := x
    obtain ⟨V, f, hf, hx⟩ := (mem_smallEtaleTopology_iff S).mp h
      (y.val (IsLocalRing.closedPoint ℂ))
    have hw : f.left ≫ U.hom ≫ s = V.hom ≫ s := by
      rw [← Category.assoc, MorphismProperty.Over.w f]
    obtain ⟨z, hz⟩ := pointMap_lift f.left hw y hx
    exact ⟨_, (realize s).map f, Presieve.image_mem_functorPushforward _ _ hf, z, hz⟩

public instance realizeFlat : RepresentablyFlat (realize s) :=
  flat_of_preservesFiniteLimits _

public instance realizeContinuous :
    (realize s).IsContinuous X.smallEtaleTopology (localTopology (complexPointSpace s)) :=
  (Functor.isContinuous_iff_coverPreserving (F := realize s)).mpr (realize_covers s)

end Masullo.Complete.EtaleToClassicalSite
