module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmallCovers_Model

/-!
# Recovering a marking on all covers

Paper: Complete I.3.5.3.1, pp. 102–103. Restriction to a small model is fully faithful on functor categories. This permits a single simultaneous treatment of all simplicial terms, cover refinements and changes of base.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas

open CategoryTheory Masullo.Foundations.ChartSite
open scoped Classical


attribute [local instance] essentiallySmall

/-- The collection of representatives used in taking derived limits of diagrams. -/
@[expose] def models : SmallModel Atlas ⥤ Atlas :=
  (equivSmallModel Atlas).inverse

variable {D : Type*} [Category* D] {F G : Atlas ⥤ D}

theorem hom_ext (f g : F ⟶ G) (h : Functor.whiskerLeft models f =
    Functor.whiskerLeft models g) : f = g :=
  ((equivSmallModel Atlas).congrLeft (E := D)).functor.map_injective h

/-- Extend an isomorphism on the representatives, with its specified components. -/
@[expose] def extendIso (e : models ⋙ F ≅ models ⋙ G) : F ≅ G :=
  ((equivSmallModel Atlas).congrLeft (E := D)).functor.preimageIso e

theorem restrict_extendIso (e : models ⋙ F ≅ models ⋙ G) :
    Functor.whiskerLeft models (extendIso e).hom = e.hom :=
  ((equivSmallModel Atlas).congrLeft (E := D)).functor.map_preimage e.hom

theorem extendIso_unique (e : models ⋙ F ≅ models ⋙ G) (i : F ≅ G)
    (h : Functor.whiskerLeft models i.hom = e.hom) : i = extendIso e :=
  Iso.ext (hom_ext _ _ (h.trans (restrict_extendIso e).symm))

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas
