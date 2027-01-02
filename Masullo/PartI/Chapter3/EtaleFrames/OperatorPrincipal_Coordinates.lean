module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorPrincipal_Generation

/-!
# Intersection of two framed principal charts

Paper: Complete I.3.5.3.1, pp. 102–103. Use the original étale coordinates from the first chart with the
union of the two generating sets. Taking a pair does not enlarge the
lists beyond their images.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory
open scoped Classical
open VerySmallFrame

variable {A : Type} [CommRing A] {a b : A}
  (F : VerySmallFrame (Localization.Away a)) (G : VerySmallFrame (Localization.Away b))

/-- Frame of an intersection with precisely the union of generators. -/
@[expose] def pairFrame : VerySmallFrame (Localization.Away (a * b)) where
  d := F.d
  x := (fst a b).comp F.x
  etale := by
    rw [show (fst a b).comp F.x = (F.intersection b).x from (F.intersection_x b).symm]
    exact (F.intersection b).etale
  units := together F G
  coord_mem i := by
    obtain ⟨u, hu, e⟩ := F.coord_mem i
    exact ⟨_, first_mem F G (unitImage_mem _ hu), congrArg (fst a b) e⟩
  generate := together_generate F G

theorem pairFrame_units : (pairFrame F G).units = together F G := rfl

theorem pair_unit {S : Type} [CommRing S] (f : Localization.Away (a * b) →+* S)
    (U : Finset Sˣ) (h : ∀ u ∈ F.units, Units.map (f.comp (fst a b)).toMonoidHom u ∈ U)
    (k : ∀ u ∈ G.units, Units.map (f.comp (snd a b)).toMonoidHom u ∈ U)
    (u : (Localization.Away (a * b))ˣ) (hu : u ∈ (pairFrame F G).units) :
    Units.map f.toMonoidHom u ∈ U := by
  rcases Finset.mem_union.mp hu with hx|hy
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact h _ hv
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact k _ hv

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
