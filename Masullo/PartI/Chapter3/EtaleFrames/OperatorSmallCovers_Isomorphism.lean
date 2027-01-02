module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSmallCovers_Refine

/-!
# A common code gives an isomorphism of marked covers

Paper: Complete I.3.5.3.1, pp. 102–103. The two refinements have inverse ring maps and inverse label maps. These determine all the data of a morphism in the atlas category.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas

open CategoryTheory Masullo.Foundations.ChartSite
open scoped Classical

namespace Record

variable {X Y : Atlas} {t : Code} (a : Record X t) (b : Record Y t)


theorem change_inverse : refineTo a b ≫ refineTo b a = 𝟙 X := by
  apply Atlas.ext
  · apply ObjectProperty.hom_ext
    apply CommRingCat.hom_ext
    ext z
    change a.root (b.root.symm (b.root (a.root.symm z))) = z
    rw [b.root.symm_apply_apply, a.root.apply_symm_apply]
  · intro i
    change a.label (b.label.symm (b.label (a.label.symm i))) = i
    rw [b.label.symm_apply_apply, a.label.apply_symm_apply]

/-- The inverse label maps commute with every chosen localization. -/
def iso : X ≅ Y :=
  ⟨refineTo a b, refineTo b a, change_inverse a b, change_inverse b a⟩

end Record

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Atlas
